#!/usr/bin/env python3
"""Upload the dimension-seven min-modulus proof to Prove2Me (private by default).

Run from the workspace root:

    python3 submit/prove2me_submit.py            # upload everything as PRIVATE, resumable
    python3 submit/prove2me_submit.py --status   # refresh and print the current state
    python3 submit/prove2me_submit.py --make-public   # irreversible, asks to confirm
    python3 submit/prove2me_submit.py --connect       # after --make-public: attach n = 7 to the
                                                      # open leaf below_145 (public, asks to confirm)

The API key is read from the environment variable PROVE2ME_TOKEN, or typed at a hidden prompt.
It is never printed and never written to disk. Progress is kept in submit/state.json, so the
script can be stopped (Ctrl-C) and started again at any time.
"""
import getpass, json, os, sys, time, urllib.error, urllib.request, uuid

API = os.environ.get("PROVE2ME_API", "https://prove2.me/api/v1")
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
STATE = os.environ.get("PROVE2ME_STATE", os.path.join(HERE, "state.json"))
MANIFEST = json.load(open(os.path.join(HERE, "manifest.json")))
MAX_PENDING = 80          # platform limit is 100 pending jobs / submissions per user
POLL = float(os.environ.get("PROVE2ME_POLL", "10"))   # seconds between polls
DONE_JOB = {"PUBLISHED", "FAILED", "ERROR"}
OK_PROOF = {"ACCEPTED", "SKETCH_ACCEPTED"}
DONE_PROOF = OK_PROOF | {"CE", "WA", "SORRY", "FAILED", "ERROR"}

API_KEY = None
TOKEN = None
TOKEN_EXP = 0.0


def say(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def refresh_token():
    """Exchange the API key (p2m_...) for a one-hour access token (POST /agent/refresh)."""
    global TOKEN, TOKEN_EXP
    if API_KEY.startswith("eyJ"):          # an access token was pasted directly
        TOKEN, TOKEN_EXP = API_KEY, time.time() + 3000
        return
    body = json.dumps({"api_key": API_KEY}).encode()
    for attempt in range(8):
        req = urllib.request.Request(API + "/agent/refresh", data=body, method="POST",
                                     headers={"Content-Type": "application/json",
                                              "User-Agent": "prove2me-submit/1.0"})
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                d = json.loads(r.read().decode())
            TOKEN = d["access_token"]
            TOKEN_EXP = float(d.get("expires_at") or time.time() + 3600)
            return
        except urllib.error.HTTPError as e:
            if e.code in (401, 403):
                sys.exit("The API key was rejected by /agent/refresh (expired or mistyped).\n"
                         "Copy a fresh key from the website (account menu > API key) and run again.")
            if e.code in (429, 500, 502, 503, 504):
                time.sleep(15 * (attempt + 1)); continue
            sys.exit(f"/agent/refresh failed ({e.code}): {e.read().decode(errors='replace')[:300]}")
        except (urllib.error.URLError, TimeoutError) as e:
            say(f"  network problem ({e}); retrying"); time.sleep(15 * (attempt + 1))
    sys.exit("Could not reach /agent/refresh; run the script again later.")


def request(method, path, body=None, headers=None, raw=None):
    data = None
    base = {"User-Agent": "prove2me-submit/1.0"}
    if body is not None:
        data = json.dumps(body, ensure_ascii=False).encode()
        base["Content-Type"] = "application/json"
    if raw is not None:
        data = raw
    base.update(headers or {})
    renewed = False
    for attempt in range(8):
        if time.time() > TOKEN_EXP - 300:
            refresh_token()
        h = dict(base, Authorization=f"Bearer {TOKEN}")
        req = urllib.request.Request(API + path, data=data, headers=h, method=method)
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                txt = r.read().decode()
                return r.status, (json.loads(txt) if txt else {})
        except urllib.error.HTTPError as e:
            txt = e.read().decode(errors="replace")
            if e.code == 401 and not renewed:
                renewed = True
                refresh_token()
                continue
            if e.code == 401:
                sys.exit(f"Request {method} {path} was refused (401) even with a fresh token: {txt[:300]}")
            if e.code in (429, 500, 502, 503, 504):
                wait = 15 * (attempt + 1)
                say(f"  server answered {e.code}; retrying in {wait}s")
                time.sleep(wait)
                continue
            try:
                return e.code, json.loads(txt)
            except ValueError:
                return e.code, {"error": txt[:500]}
        except (urllib.error.URLError, TimeoutError) as e:
            wait = 15 * (attempt + 1)
            say(f"  network problem ({e}); retrying in {wait}s")
            time.sleep(wait)
    sys.exit("Giving up after repeated network errors; run the script again later.")


def multipart(fields, files):
    b = uuid.uuid4().hex
    out = []
    for k, v in fields.items():
        out.append(f'--{b}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n'.encode()
                   + v.encode() + b"\r\n")
    for k, (fname, content) in files.items():
        out.append(f'--{b}\r\nContent-Disposition: form-data; name="{k}"; filename="{fname}"\r\n'
                   f"Content-Type: text/plain\r\n\r\n".encode() + content + b"\r\n")
    out.append(f"--{b}--\r\n".encode())
    return b"".join(out), {"Content-Type": f"multipart/form-data; boundary={b}"}


def load_state():
    if os.path.exists(STATE):
        return json.load(open(STATE))
    return {"definition": {}, "problems": {}, "proofs": {}}


def save(st):
    tmp = STATE + ".tmp"
    json.dump(st, open(tmp, "w"), indent=1)
    os.replace(tmp, STATE)


# ------------------------------------------------------------------------------------------------
def poll_job(job_id):
    _, r = request("GET", f"/publish-jobs/{job_id}")
    return r


def step_definition(st):
    d = st["definition"]
    if d.get("status") == "PUBLISHED":
        return
    if not d.get("job_id") or d.get("status") in ("FAILED", "ERROR"):
        body = dict(MANIFEST["definition"])
        body["private"] = True
        code, r = request("POST", "/submit-definition", body)
        if code >= 300 or "job_id" not in r:
            sys.exit(f"submit-definition refused ({code}): {r}")
        d.clear(); d.update(job_id=r["job_id"], status="PENDING"); save(st)
        say("definition queued:", body["definition_name"])
    while d["status"] not in DONE_JOB:
        time.sleep(POLL)
        r = poll_job(d["job_id"])
        d["status"] = r.get("status", d["status"]); d["error"] = r.get("error_message", "")
        save(st)
    if d["status"] != "PUBLISHED":
        sys.exit(f"The definition did not publish ({d['status']}):\n{d.get('error')}")
    say("definition PUBLISHED")


def step_problems(st):
    P = st["problems"]
    def needs_submit(p):
        v = P.get(p["theorem_name"])
        return v is None or v.get("status") in ("FAILED", "ERROR")
    todo = [p for p in MANIFEST["problems"] if needs_submit(p)]
    while True:
        pending = [n for n, v in P.items() if v.get("job_id") and v.get("status") not in DONE_JOB]
        room = MAX_PENDING - len(pending)
        if todo and room >= 10:
            batch, todo = todo[:min(room, 40)], todo[min(room, 40):]
            code, r = request("POST", "/submit-problem", {"problems": batch, "private": True})
            if code >= 300:
                sys.exit(f"submit-problem refused ({code}): {r}")
            for err in r.get("errors", []):
                say("  rejected before queueing:", err)
            for j in r.get("jobs", []):
                P[j["name"]] = {"job_id": j["job_id"], "status": "PENDING"}
            save(st)
            say(f"queued {len(r.get('jobs', []))} problems ({len(todo)} still to queue)")
            if r.get("errors"):
                sys.exit("Some problems were rejected before queueing; see the messages above.")
            continue
        if not pending and not todo:
            break
        time.sleep(POLL)
        for n in pending:
            r = poll_job(P[n]["job_id"])
            P[n]["status"] = r.get("status", P[n]["status"])
            if r.get("theorem_id"):
                P[n]["theorem_id"] = r["theorem_id"]
            if P[n]["status"] in ("FAILED", "ERROR"):
                P[n]["error"] = r.get("error_message", "")
                say(f"  {P[n]['status']}: {n}\n    {P[n]['error'][:800]}")
        save(st)
        done = sum(1 for v in P.values() if v.get("status") == "PUBLISHED")
        say(f"problems published: {done}/{len(MANIFEST['problems'])}")
    bad = [n for n, v in P.items() if v.get("status") != "PUBLISHED"]
    if bad:
        sys.exit(f"{len(bad)} problem(s) did not publish (first: {bad[0]}). Fix and run again.")


def submit_proof(st, pr):
    name = pr["theorem_name"]
    tid = st["problems"][name]["theorem_id"]
    content = open(os.path.join(ROOT, pr["solution"]), "rb").read()
    raw, hdr = multipart({"theorem_id": tid, "explanation": pr["explanation"]},
                         {"file": ("solution.lean", content)})
    code, r = request("POST", "/verify", raw=raw, headers=hdr)
    if code >= 300 or "submission_id" not in r:
        sys.exit(f"/verify refused for {name} ({code}): {r}")
    st["proofs"][name] = {"submission_id": r["submission_id"], "status": "PENDING"}
    save(st)


def poll_proofs(st, names):
    for n in names:
        sid = st["proofs"][n]["submission_id"]
        _, r = request("GET", f"/verify?submission_id={sid}")
        st["proofs"][n]["status"] = r.get("status", st["proofs"][n]["status"])
        if st["proofs"][n]["status"] in DONE_PROOF - OK_PROOF:
            st["proofs"][n]["error"] = r.get("error_message", "")
            say(f"  {st['proofs'][n]['status']}: {n}\n    {st['proofs'][n]['error'][:1500]}")
    save(st)


def run_proofs(st, group):
    """Submit and wait for a list of manifest proofs, at most MAX_PENDING at once."""
    Q = st["proofs"]
    def needs_submit(pr):
        v = Q.get(pr["theorem_name"])
        return v is None or v.get("status") == "ERROR"     # ERROR = server-side fault: resubmit
    todo = [pr for pr in group if needs_submit(pr)]
    # resubmit only what failed with a server-side ERROR; stop on genuine failures
    hard = [pr["theorem_name"] for pr in group
            if Q.get(pr["theorem_name"], {}).get("status") in ("CE", "WA", "SORRY", "FAILED")]
    if hard:
        sys.exit(f"Earlier proof failures need attention first: {hard[:5]}")
    names = [pr["theorem_name"] for pr in group]
    while True:
        pending = [n for n in names if Q.get(n, {}).get("submission_id")
                   and Q[n]["status"] not in DONE_PROOF]
        while todo and len(pending) < MAX_PENDING:
            pr = todo.pop(0)
            submit_proof(st, pr)
            pending.append(pr["theorem_name"])
            say("submitted proof:", pr["theorem_name"])
        if not pending:
            break
        time.sleep(POLL)
        poll_proofs(st, pending)
        ok = sum(1 for n in names if Q.get(n, {}).get("status") in OK_PROOF)
        say(f"proofs accepted in this group: {ok}/{len(names)}")
        failed = [n for n in names if Q.get(n, {}).get("status") in DONE_PROOF - OK_PROOF]
        if failed:
            sys.exit(f"Stopping: {len(failed)} proof(s) failed, first {failed[0]}.")


def status(st):
    P, Q = st["problems"], st["proofs"]
    pending = [n for n, v in Q.items() if v.get("status") not in DONE_PROOF]
    if pending:
        poll_proofs(st, pending)
    from collections import Counter
    print("definition:", st["definition"].get("status"))
    print("problems  :", dict(Counter(v.get("status") for v in P.values())))
    print("proofs    :", dict(Counter(v.get("status") for v in Q.values())))
    main = MANIFEST["problems"][-1]["theorem_name"]
    tid = P.get(main, {}).get("theorem_id")
    if tid:
        _, r = request("GET", f"/theorems/{tid}")
        print(f"{main}: {r.get('status')}  ({r.get('visibility')})  theorem id {tid}")


def make_public(st):
    main = MANIFEST["problems"][-1]["theorem_name"]
    tid = st["problems"].get(main, {}).get("theorem_id")
    if not tid:
        sys.exit("The main theorem has not been created yet.")
    _, r = request("GET", f"/theorems/{tid}")
    print(f"{main}: status {r.get('status')}, visibility {r.get('visibility')}")
    if r.get("status") != "Proved":
        sys.exit("The main theorem is not Proved yet; not making anything public.")
    print("\nThis publishes the main theorem and EVERYTHING it depends on (the definition and all")
    print("163 theorems with their proofs). It CANNOT be undone.")
    if input('Type PUBLIC to continue: ').strip() != "PUBLIC":
        sys.exit("Cancelled; nothing was changed.")
    code, r = request("POST", f"/theorems/{tid}/make-public")
    print(code, json.dumps(r, indent=1)[:2000])


def connect(st):
    """After make-public: attach the n = 7 result to the open leaf below_145 (PUBLIC submissions)."""
    C = json.load(open(os.path.join(HERE, "connect.json")))
    cs = st.setdefault("connect", {})
    for name in C["requires_public"]:
        tid = st["problems"].get(name, {}).get("theorem_id")
        if not tid:
            sys.exit(f"{name} was never created; run the main upload first.")
        _, r = request("GET", f"/theorems/{tid}")
        if r.get("visibility") != "public" or r.get("status") != "Proved":
            sys.exit(f"{name} is {r.get('status')} / {r.get('visibility')}: run --make-public first.")
    _, r = request("GET", f"/theorems/{C['parent']['theorem_id']}")
    print(f"target: {C['parent']['theorem_name']}  status {r.get('status')}")
    if r.get("status") != "Open":
        sys.exit("The target is no longer Open; nothing to do.")
    if not cs.get("child_id"):
        print("\nThis creates the PUBLIC open problem")
        print("  " + C["child"]["theorem_name"])
        print("and submits a PUBLIC reduction of the target to it. It cannot be undone.")
        if input("Type CONNECT to continue: ").strip() != "CONNECT":
            sys.exit("Cancelled; nothing was changed.")
        if not cs.get("job_id") or cs.get("job_status") in ("FAILED", "ERROR"):
            code, r = request("POST", "/submit-problem", {"problems": [C["child"]]})
            if code >= 300 or not r.get("jobs"):
                sys.exit(f"submit-problem refused ({code}): {r}")
            cs["job_id"] = r["jobs"][0]["job_id"]; cs["job_status"] = "PENDING"; save(st)
        while cs["job_status"] not in DONE_JOB:
            time.sleep(POLL)
            r = poll_job(cs["job_id"])
            cs["job_status"] = r.get("status", cs["job_status"])
            if r.get("theorem_id"):
                cs["child_id"] = r["theorem_id"]
            save(st)
        if cs["job_status"] != "PUBLISHED":
            sys.exit(f"The child did not publish: {r.get('error_message')}")
        say("child problem PUBLISHED")
    if not cs.get("submission_id") or cs.get("status") == "ERROR":
        content = open(os.path.join(ROOT, C["parent"]["solution"]), "rb").read()
        raw, hdr = multipart({"theorem_id": C["parent"]["theorem_id"],
                              "explanation": C["parent"]["explanation"]},
                             {"file": ("solution.lean", content)})
        code, r = request("POST", "/verify", raw=raw, headers=hdr)
        if code >= 300 or "submission_id" not in r:
            sys.exit(f"/verify refused ({code}): {r}")
        cs["submission_id"] = r["submission_id"]; cs["status"] = "PENDING"; save(st)
        say("reduction submitted")
    while cs["status"] not in DONE_PROOF:
        time.sleep(POLL)
        _, r = request("GET", f"/verify?submission_id={cs['submission_id']}")
        cs["status"] = r.get("status", cs["status"]); cs["error"] = r.get("error_message", ""); save(st)
    print("reduction:", cs["status"], cs.get("error", "")[:1500])
    if cs["status"] in OK_PROOF:
        say("Done: dimension seven is now part of the mission tree.")


def main():
    global API_KEY
    API_KEY = os.environ.get("PROVE2ME_TOKEN") or getpass.getpass("Prove2Me API key (hidden): ").strip()
    if not API_KEY:
        sys.exit("No API key given.")
    refresh_token()
    say("API key accepted; access token obtained.")
    st = load_state()
    if "--status" in sys.argv:
        return status(st)
    if "--make-public" in sys.argv:
        return make_public(st)
    if "--connect" in sys.argv:
        return connect(st)
    say("1/4 definition (private)")
    step_definition(st)
    say(f"2/4 {len(MANIFEST['problems'])} theorem statements (private)")
    step_problems(st)
    proofs = MANIFEST["proofs"]
    by = lambda k: [p for p in proofs if p["kind"] == k]
    say("3/4 proofs: soundness first")
    run_proofs(st, by("soundness"))
    say("    search blocks and moduli")
    run_proofs(st, by("part") + by("modulus"))
    say("4/4 even assembly and the main theorem")
    run_proofs(st, by("even"))
    run_proofs(st, by("main"))
    status(st)
    say("All proofs accepted. Everything is still PRIVATE. Make it public with --make-public.")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("\nStopped. Run the same command again to continue where it left off.")
