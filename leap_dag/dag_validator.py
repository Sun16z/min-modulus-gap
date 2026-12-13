#!/usr/bin/env python3
"""DeepMind LEAP-style AND-OR DAG validator: checks acyclicity, root reachability, and Lean file existence."""

import json
import sys
from pathlib import Path


def validate_dag(dag_path: Path):
    data = json.loads(dag_path.read_text(encoding="utf-8"))
    nodes = {n["id"]: n for n in data["nodes"]}
    root = data["root_node"]
    assert root in nodes, f"Missing root node {root}"

    # Check acyclicity via DFS
    state = {}  # 0=visiting, 1=visited

    def dfs(nid):
        if state.get(nid) == 0:
            raise AssertionError(f"Cycle detected at {nid}")
        if state.get(nid) == 1:
            return
        state[nid] = 0
        for ch in nodes[nid].get("children", []):
            assert ch in nodes, f"Missing child {ch} referenced by {nid}"
            dfs(ch)
        state[nid] = 1

    dfs(root)
    assert len(state) == len(nodes), f"Unreachable nodes: {set(nodes) - set(state)}"

    # Verify every PROVED_LEAN leaf points to an existing Lean file in repo root
    repo_root = dag_path.parent.parent
    proved, open_targets = 0, 0
    for n in nodes.values():
        if n["status"] == "PROVED_LEAN":
            proved += 1
            lf = repo_root / n["lean_file"]
            assert lf.exists(), f"Missing Lean file: {lf}"
        elif n["status"] == "OPEN_TARGET":
            open_targets += 1

    print(
        f"PASS [{data['project']}]: {len(nodes)} nodes, 0 cycles, "
        f"{proved} PROVED_LEAN leaves verified on disk, {open_targets} OPEN_TARGET leaves."
    )


if __name__ == "__main__":
    dag_file = Path(sys.argv[1]) if len(sys.argv) > 1 else next(Path(__file__).parent.glob("*.json"))
    validate_dag(dag_file)
