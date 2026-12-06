# 第七輪紅隊修正提案（`CORRECTIONS.md`）

基準版本：`RESEARCH_NOTES.md`（commit `0b3eac2`）。  
所有變更皆採用「**原文 → 建議改成**」格式，標明精確 `§節號` 與行號，並附嚴重度與可直接執行的驗證程式。未直接修改既有檔案。

---

## 修正 1（嚴重度：重大）— §6.41 行 2384–2387 與 §6.42 行 2466–2468：星形循環子情形遺漏排除 `(2^ℓ − 1)` 的真因數階 `q`

### 問題說明與具體反例
`(2^ℓ − 1)x ≡ 0 (mod 2^m − 1)` 加上 `×2` 軌道最小週期為 `ℓ`，代數上只能推出 `ℓ | m` 以及 `x` 的加法階 `ord_+(x) = q` 整除 `2^ℓ − 1` 且 `ord_q(2) = ℓ`，**不能直接推出 `ord_+(x) = 2^ℓ − 1`**。當 `2^ℓ − 1` 為合成數（甚至當 `ℓ = 11` 為質數、`2^11 − 1 = 23 × 89` 時！）存在具體反例使 `|⟨x⟩| = q < 2^ℓ − 1`，此時 §6.42 Step 1（「`2^ℓ` 個子集和蓋滿大小為 `2^ℓ − 1` 的子群且非零元各中一次」）直接失效：
- **具體反例 B（`n = 13, m = 12, M = 4095, ℓ = 6`）**：取 `x = 195`，`V = {195, 390, 780, 1560, 3120, 2145}` 的 `×2` 最小週期確為 `ℓ = 6`，且 `{0} ∪ V` 在 `Z/4095` 中**沒有任何避開 `0` 的 AP 邊**（確為以 `0` 為中心的真星形），但 `|⟨x⟩| = 21 ≠ 2^6 − 1 = 63`。
- **具體反例 C（質數 `ℓ = 11`，`n = 23, m = 22, M = 2^22 − 1`）**：取 `x = M / 89 = 47127`，`×2` 軌道長 `ℓ = 11`，`{0} ∪ V` 亦為以 `0` 為中心的真星形，但 `|⟨x⟩| = 89 ≠ 2047`。
- **修補方法**：因 `2^ℓ − 1` 為奇數，任何真因數 `q | (2^ℓ − 1)` 必滿足 `q ≤ (2^ℓ − 1)/3`，故 `V` 的 `2^ℓ` 個子集和落在大小 `q < 2^ℓ / 3` 的子群 `⟨x⟩` 內，由鴿籠原理在錨點 `0` 產生大小 `≥ 4` 的纖維，違反 §6.34 無三重纖維引理。補上此三行後 `ord_+(x) = 2^ℓ − 1` 即嚴格成立。
- **檢驗程式**：`agy_round7/r7_redteam_audit.c`（區塊 `[Audit 1]`）。

### §6.41 行 2384–2387
**原文：**
```markdown
**Cycle case with `W ≠ ∅`.** `V = x·{1, 2, …, 2^(ℓ−1)}` is a full orbit with `(2^ℓ − 1)x = 0`. An
orbit of length `ℓ` inside the subgroup of order `2^gcd(ℓ,m) − 1` forces `ℓ | m`. So `{0} ∪ V` is a
binary set of the subgroup of order `2^ℓ − 1`, and `ℓ` is a proper divisor of `m`. Example: `ℓ = 2`
is a coset of the order-3 subgroup, which is case (b).
```

**建議改成：**
```markdown
**Cycle case with `W ≠ ∅`.** `V = x·{1, 2, …, 2^(ℓ−1)}` is a full orbit with `(2^ℓ − 1)x = 0`. An
orbit of minimal length `ℓ` inside the subgroup of order `2^gcd(ℓ,m) − 1` forces `ℓ | m`, and the
additive order `q` of `x` divides `2^ℓ − 1`. If `q < 2^ℓ − 1`, then `q ≤ (2^ℓ − 1)/3` (as `2^ℓ − 1`
is odd), so the `2^ℓ` subset sums of `V ⊆ C \ {0}` lie in `⟨x⟩` of size `q < 2^ℓ/3`, creating an
anchor-0 fibre of size `≥ 4` and contradicting "no triple fibres" (§6.34). Hence `q = 2^ℓ − 1`, so
`{0} ∪ V` is the binary set of the subgroup of order `2^ℓ − 1`, and `ℓ` is a proper divisor of `m`.
(Note `ℓ = 2` gives `3x = 0` and the edge `{x, 2x}`, which is the triangle case (b), so a star cycle
has `ℓ ≥ 3`.)
```

---

## 修正 2（嚴重度：重大）— §6.42 行 2473–2479：星形循環子情形未證明商映射在 `W` 上單射且避開 `0`（`W ∩ G = ∅`）及 `error = 0, d₀ ≥ 0` 分支

### 問題說明與具體反例
與情形 (b) 不同（情形 (b) 中 `K` 即整個 3 階子群，故 `R = C \ K` 自動滿足 `0 ∉ π(R)`），在星形循環子情形中 `|B_G| = ℓ + 1 < 2^ℓ − 1 = |G|`（當 `ℓ ≥ 3`）。集合論上 `W` **可能含有 `G \ B_G` 的元素**而不產生任何新 AP 邊：
- **具體例子（`n = 11, m = 10, M = 1023, ℓ = 5, q = 31`）**：取 `x = 33`，`B_G = 33·{0,1,2,4,8,16}`，並取 `w = 21·33 = 693 ∈ G \ B_G`。驗算知 `B_G ∪ {w}` 沒有任何避開 `0` 的 AP 邊（仍為真星形），但 `π(w) = 0 (mod 33)`！
- 若不先對重集關係 `e_w − e_0`（當 `π(w) = 0`）與 `e_{w₁} − e_{w₂}`（當 `π(w₁) = π(w₂)`）套用 Step 2 提升，就不能直接斷言集合 `R' = π(W) ∪ {0}` 有 `n − ℓ` 個相異元素。此外，當 `error = 0` 且 `d₀ ≥ 0` 時，`J = ∅`（`|J| = 0` 而非 `|J| ≥ 1`），此時 `d̃₀ = d₀ ≥ 0` 仍成立且 `N(d̃) ∩ B_G = ∅`。
- **檢驗程式**：`agy_round7/r7_redteam_audit.c`（區塊 `[Audit 2]`）。

### §6.42 行 2473–2479
**原文：**
```markdown
2. Take a relation `d` on `R' = π(W) ∪ {0}` in `Z/(M/q)`. Lift it by adding
   `−1_J + |J|·e_0` (with `ΣJ =` the error).
   * The coefficient of `0` stays `≥ 0` (it was `≥ −1`, and `|J| ≥ 1`).
   * `N(d̃) ∩ B_G = J ≠ V`, so `d̃` misses the edge `{0, v}` for `v ∉ J`.
3. If the error is 0 and `d₀ = −1`, then `N(d̃) ∩ B_G = {0}`. In that case use the CUBE relation
   `ℓ·0 = ΣV` (`N = V`) as the partner instead.
4. So `R'` is a valid `(n − ℓ)`-set mod `M/q = 2^(m−ℓ) + 2^(m−2ℓ) + … + 1`. That is less than
```

**建議改成：**
```markdown
2. View `R'` first as the `(n − ℓ)`-tuple `(π(w) : w ∈ W)` together with `0`, and take any nonzero
   `Δ`-relation `d` on `R'` in `Z/(M/q)` with error `E = Σ_{w∈W} d_w w ∈ G`.
   * If `E ≠ 0`, write `E = ΣJ` for a proper nonempty `J ⊊ V` and lift `d` to `C` by setting
     `d̃|_W = d|_W`, `d̃|_V = −1_J`, `d̃_0 = d_0 + |J| ≥ 0` (as `d_0 ≥ −1` and `|J| ≥ 1`). Then
     `N(d̃) ∩ B_G = J ⊊ V`, missing `{0, v}` for `v ∉ J`.
   * If `E = 0` and `d_0 ≥ 0`, take `J = ∅`: then `d̃ ≠ 0` and `N(d̃) ∩ B_G = ∅`, missing every `{0, v}`.
3. If `E = 0` and `d_0 = −1`, take `J = ∅`, so `N(d̃) ∩ B_G = {0}`. Pair `d̃` with the anchor-0 CUBE
   relation `ℓ·0 = ΣV` (`N = V`; its negative `−ℓ·e_0 + 1_V ∉ Δ`).
4. Applying steps 2–3 to `e_w − e_0` (if `π(w) = 0`, where `E = w ∈ G \ {0}`) and `e_{w₁} − e_{w₂}`
   (if `π(w₁) = π(w₂)`, where `E = w₁ − w₂ ∈ G \ {0}`) shows `π(W)` consists of `n − ℓ − 1` distinct
   nonzero elements, and then that `R' = π(W) ∪ {0}` is a valid `(n − ℓ)`-set mod
   `M/q = 2^(m−ℓ) + 2^(m−2ℓ) + … + 1`. That is less than
```

---

## 修正 3（嚴重度：輕微）— §6.42 行 2436–2438：情形 (b) 中 `π(r) = 0` 的理由敘述不精確

### 問題說明
在情形 (b) 中 `ker(π) = {0, t, 2t} = K` 且 `R = C \ K`，因此對 `r ∈ R` 而言 `π(r) = 0` 在集合論上已直接不可能（`π⁻¹(0) = K`），無須也不應說「`π(r) = 0` 給出 step 3 那種關係」（若 `r ∈ K` 則 `r` 不在 `R` 的座標中）。

### §6.42 行 2436–2438
**原文：**
```markdown
4. **`R'` is valid.**
   * The elements of `R'` are distinct and nonzero: `π(r₁) = π(r₂)` or `π(r) = 0` gives a relation of
     the kind in step 3.
```

**建議改成：**
```markdown
4. **`R'` is valid.**
   * Since `ker π = K` and `R = C \ K`, every `π(r)` (`r ∈ R`) is nonzero; and `π(r₁) = π(r₂)` for
     distinct `r₁, r₂ ∈ R` gives `e_{r₁} − e_{r₂}` (`d_0 = 0`), which lifts by step 3 to a violation.
```

---

## 修正 4（嚴重度：輕微）— §6.41 行 2398–2399：`starprofile.c` 的角色統計是按殘餘數值最小的第一個擊殺錨點分割，與 §6.42 數據易生混淆

### 問題說明
`starprofile.c` 行 13、33 在 `C[1] < C[2] < … < C[n−1]`（按數值 `1..M−1` 遞增）上掃描並於第一個擊殺錨點立即 `return 1`，因此 §6.41 行 2399 的 `13,963 / 5,108 / 37,809` 只是「數值最小擊殺錨點落在葉／中點／`W`」的分割，並非各角色能否擊殺的比例（實際上葉錨點能擊殺 `51,264` 組＝90%，見 §6.42 行 2458）。直接並列會讓讀者誤以為葉錨點只排除 24.5%。

### §6.41 行 2398–2399
**原文：**
```markdown
All non-binary ones are killed at another anchor: by a leaf, a midpoint, or a vertex of `W`
(`ℓ = 1` at `n = 7`: 13,963 / 5,108 / 37,809).
```

**建議改成：**
```markdown
All non-binary ones are killed at another anchor; recording the *numerically smallest* killing
residue in `C \ {0}` partitions `ℓ = 1` at `n = 7` into leaf / midpoint / other-`W` =
13,963 / 5,108 / 37,809 (for full per-role capability counts, where `v` alone kills 51,264 = 90%,
see `oneap.c` in §6.42).
```

---

## 修正 5（嚴重度：輕微）— §6.39 行 2258–2259（§6.40 訂正處）：`E` 的求和指標 `±r` 應明定雙向皆在 `L ∩ Δ`（即 `{−1,0,1}` 關係）

### 問題說明
公式 `E = Σ_{±r} 2^(n − 2|N(r)|)` 只對滿足 `{r, −r} ⊆ (L ∩ Δ) \ {0}`（等價於 `r ∈ (L ∩ {−1, 0, 1}^C) \ {0}` 模正負號）的對稱關係對求和。若誤將含係數 `≥ 2`（例如 AP `2·1 = 0 + 2`，`|N| = 2`，但 `−r ∉ Δ`）的關係也計入，`{0, 1, 2, 5, 7}` mod 15 的 `E` 會算錯。

### §6.39 行 2258–2260
**原文：**
```markdown
The exact count is `|𝒰| = 2^(n−1) − E + B`. Here `B` counts splits with both sides unique
and `E = Σ_{±r} 2^(n − 2|N(r)|)` counts the doubly non-unique splits (one term per antipodal pair).
```

**建議改成：**
```markdown
The exact count is `|𝒰| = 2^(n−1) − E + B`. Here `B` counts unordered splits with both sides unique
and `E = Σ_{{r,−r} ⊆ (L ∩ Δ)\{0}} 2^(n − 2|N(r)|)` counts the doubly non-unique unordered splits
(one term per `{−1, 0, 1}`-valued antipodal pair `±r`).
```

---

## 修正 6（嚴重度：輕微）— §6.43 行 2500–2511、2517–2522：引理 E、P 的負 `k` 對稱性、引理 Q2 重名與適用範圍、以及四切片判準的明確公式

### 問題說明
1. **引理 E 與引理 P 的 `k < 0` 分支與量詞**：兩段證明都只寫了 `k ≥ 1`（或 `k = 1, …, 5`），未點出 `k ≤ −1` 由反射 `x ↦ 2y − x` 同時交換 `(U, V) ↦ (2y − V, 2y − U)`（該映射保持方程 `Σ_{U'}(u'−y) − Σ_{V'}(v'−y) = +2y` 並將 `k` 變為 `−k`）對稱地推得。此外，引理 P 的「In the same situation」其實**不需要**引理 E 的端點錨點條件，只要 `C` 含該條 AP 且滿足完整 Rule 1 即成立（且對 `|k| ≤ 3`，`r − p` 本身就是端點錨點的 CUBE 關係，只有 `|k| ≥ 4` 才真正用到 S\*）。
2. **引理名稱衝突與適用範圍**：`Lemma Q2` 已在 §6.35 行 1952 用於「兩條不同 QUAD ⇒ S-見證」，§6.43 行 2517 再次命名為 `Lemma Q2` 造成重名；建議改稱 `Lemma QP`（parallel QUAD hitting），並註明排除平行 QUAD 本身的兩個正負方向 `±q`，且此引理在 S 與 S\* 下皆成立（但不在僅含 AP × CUBE 的 Star-AC 測試下成立）。
3. **帶基數四切片判準（行 2520–2522）**：「sums of `D \ {b}`」必須指明是**錨點平移子集和** `φ_b(U) = Σ_{x∈U}(x − b)`（非未平移和 `Σ_U x`），且三個秩不等式為：當 `φ_b(U) = φ_b(V) − b` 或 `φ_b(V) + (2y − b)` 時 `|U| ≤ |V| − 1`，當 `φ_b(U) = φ_b(V) + (2y − 2b)` 時 `|U| ≤ |V|`。

### §6.43 行 2501–2522
**原文：**
```markdown
* Proof: `ΣU − ΣV = (k + 2)y`. Reflect `x ↦ 2y − x`, which swaps the endpoint anchors. The
  difference becomes `(k − 2)y`.
* For `k = 1, …, 5` this is `−y, 0, y, 2y, 3y`. Each is a forbidden anchor-0 collision: the slices
  `A'` and `A' + y` are disjoint, `W`-sums are distinct, and the side holding `2y` (or `{y, 2y}`) is
  the smaller one.

**Lemma P (full Rule 1, all `n`).** In the same situation `k = 0`.
* Proof: the midpoint relation is `r = k e_y + e_{2y} + 1_V − e_0 − 1_U`. With the AP
  `p = 2e_y − e_0 − e_{2y}`, `r − p = (k − 2)e_y + 2e_{2y} + 1_V − 1_U ∈ L ∩ Δ` for `k ≥ 1`.
* `N(r − p) ⊆ U ∪ {y}` misses `N(p)`, so full Rule 1 is violated.
* `r − p` can have two coefficients `≥ 2`, so this is an S\* lemma, not an S lemma.

**Lemma Q (at most one parallel pair).** Two pairs `{w, w + 2y}` and `{t, t + 2y}` in `W` give either a
second AP (if they share an element) or the disjoint QUADs `0 + (w+2y) = 2y + w` and
`2y + t = 0 + (t+2y)`, with `N = {2y, w}` and `{0, t+2y}`.

**Lemma Q2.** If the parallel QUAD is present, every other relation's `N` must meet all three of
`{0, 2y}`, `{2y, w}`, `{0, w + 2y}`.

The ranked four-slice criterion (anchor `b ∈ W`: injective sums of `D \ {b}`, where
`D = C \ {0, 2y}`, plus three rank inequalities at the shifts `−b`, `2y − b`, `2y − 2b`) is a correct
restatement of "anchor `b` gives no AP × CUBE kill".
```

**建議改成：**
```markdown
* Proof: `ΣU − ΣV = (k + 2)y`. For `k = −1, …, −5` this gives `ΣV − ΣU = −y, 0, y, 2y, 3y` with
  `|V| = |U| + |k|`, each a forbidden anchor-0 CUBE collision (`A'` and `A' + y` are disjoint,
  `W`-sums are distinct, and the side holding `2y` or `{y, 2y}` is strictly smaller). Reflecting
  `x ↦ 2y − x` and swapping `(U, V) ↦ (2y − V, 2y − U)` negates `k` and rules out `k = 1, …, 5`
  at anchor `2y`. (Uses AP × CUBE only; holds under both S and S\*.)

**Lemma P (full Rule 1, all `n`).** For any set `C` satisfying full Rule 1 with AP `0 + 2y = 2·y`
(no endpoint-anchor hypothesis needed), any disjoint `U, V ⊆ C \ {0, y, 2y}` with
`Σ_U (u − y) − Σ_V (v − y) = 2y` has `k = |U| − |V| = 0`.
* Proof: for `k ≥ 1`, `r = k e_y + e_{2y} + 1_V − e_0 − 1_U` and `p = 2e_y − e_0 − e_{2y}` give
  `r − p = (k − 2)e_y + 2e_{2y} + 1_V − 1_U ∈ L ∩ Δ` with `N(r − p) ⊆ U ∪ {y}` disjoint from
  `N(p) = {0, 2y}`. Reflecting `x ↦ 2y − x` and `(U, V) ↦ (2y − V, 2y − U)` handles `k ≤ −1`.
* For `|k| ≤ 3`, `r − p` is already an endpoint CUBE relation; for `|k| ≥ 4` it has two positive
  coefficients `≥ 2`, so full `k = 0` is an S\* lemma, not an S lemma.

**Lemma Q (at most one parallel pair; holds under S and S\*).** Two distinct pairs `{w, w + 2y}` and
`{t, t + 2y}` in `W` give either a second AP avoiding `{0, 2y}` (if they share an element) or the
disjoint QUADs `0 + (w+2y) = 2y + w` and `2y + t = 0 + (t+2y)`, with `N = {2y, w}` and `{0, t+2y}`.

**Lemma QP (parallel-QUAD hitting; holds under S and S\*, renamed to avoid §6.35 Lemma Q2).** If the
parallel QUAD `q : 0 + (w+2y) = 2y + w` is present, every nonzero relation `r ∉ {±q}` in the tested
family has `N(r)` meeting all three of `{0, 2y}`, `{2y, w}`, `{0, w + 2y}`.

The ranked four-slice criterion at anchor `b ∈ W` (with `D_b = C \ {0, 2y, b}` and anchored sums
`φ_b(U) = Σ_{x∈U}(x − b)` for `U ⊆ D_b`: `φ_b` injective on `2^{D_b}`, `|U| ≤ |V| − 1` whenever
`φ_b(U) = φ_b(V) − b` or `φ_b(V) + (2y − b)`, and `|U| ≤ |V|` whenever `φ_b(U) = φ_b(V) + (2y − 2b)`)
is an exact restatement of "anchor `b` gives no AP × CUBE kill".
```
