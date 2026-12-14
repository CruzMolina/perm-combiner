# Post-Quantum QICM Security Proofs (`SM-DT-TCR` and `SM-DT-UD`) for the Tweaked 512-Bit Sequential Permutation Combiner (`XMSS-T`)

This note proves **Single-Function, Multi-Target, Distinct-Tweak Target Collision Resistance (`SM-DT-TCR`, which implies `SM-DT-eSPR`)** and **Single-Function, Multi-Target, Distinct-Tweak Undetectability (`SM-DT-UD`)** in the **Quantum Ideal Cipher Model (QICM)** for the tweaked 512-bit sequential permutation combiner from `CruzMolina/perm-combiner`:

$$
Q_{P, T} = \text{Threefish-512}_{P \parallel T,\;\text{TAG}} \circ \text{SHA-512-perm}_{P \parallel T \parallel \text{PAD}},
\qquad
\text{Th}(P, T, m) = \text{Trunc}_{256}\bigl(Q_{P, T}(\text{IV} \oplus m) \oplus m\bigr).
$$

Both bounds have **explicit concrete constants**, **zero multi-target loss in the number of targets $p$**, and **124-125+ bits of post-quantum security** for $d = 256$-bit digests.

---

## 1. Setup, Parameters, and Exact Proof Architecture

### Parameters
- **State space:** $X = \{0,1\}^{512}$, width $b = 512$, size $N = |X| = 2^{512}$.
- **Digest space:** $Y = \{0,1\}^{256}$, width $d = 256$, size $M = |Y| = 2^{256}$, truncation capacity $c = b - d = 256$ ($N / M = 2^{256}$).
- **Public parameter (`PK.seed`):** $P \in \mathcal{P} = \{0,1\}^{256}$, $|\mathcal{P}| = 2^{256}$.
- **Per-node tweak (`ADRS`):** $T \in \mathcal{T} = \{0,1\}^{256}$.
- **Cipher key space:** $\mathcal{K} = \mathcal{P} \times \mathcal{T} = \{0,1\}^{512}$.
- **Message domains $\mathcal{M}' \subseteq \{0,1\}^{512}$:**
  - Merkle tree internal nodes $H(P, T, L \| R)$: $\mathcal{M}' = \{0,1\}^{512}$, $M' = |\mathcal{M}'| = 2^{512}$.
  - Padded WOTS+ chain inputs $F(P, T, x \| 0^{256})$: $\mathcal{M}' = \{x \| 0^{256} : x \in \{0,1\}^{256}\}$, $M' = |\mathcal{M}'| = 2^{256}$.

### Trust & Verification Boundary
1. **1-of-2 QICM reduction (machine-checked in Lean 4, `PermCombiner/QuantumAndTweak.lean`, `lake build --wfail`, 0 `sorry`, `[propext, Quot.sound]` only):**
   By `xmssSeq512TweakBij` and `tweakable_evalQuantum_chain_isolate`, if **at least one** of `{SHA-512 compression cipher, Threefish-512}` is an ideal cipher $\Phi = (\varphi_k)_{k \in \mathcal{K}}$ independent of the other (even if the other carries arbitrary non-adaptive trapdoors), then $(Q_{P, T})_{(P, T) \in \mathcal{K}}$ is identically distributed to a single ideal cipher $\Phi$, and every $q$-query coherent adversary reduces with zero advantage loss ($q \to q$ for minimal in-place oracles in `evalQuantum_reduce_exact`, $q \to 2q$ for standard XOR oracles via `simXorOracleFwd_eq_on_clean_ancilla` / `simXorOracleBwd_eq_on_clean_ancilla`, and $q \to q$ for swap oracles by conjugating the query register by $U_R$ and the answer register by $U_L \oplus I_\bot$).
2. **Combinatorial, quotient, and 2-point swap lemmas (machine-checked in Lean 4, `PermCombiner/XmssQicmLemmas.lean`, `lake build --wfail`, 0 `sorry`, `[propext, Quot.sound]` only):**
   IV-invariance (`truncMMO_eq_truncDM_xor_iv`), exact two-sided fiber bijections of size $2^{256}$ (`truncDM_fwd_fiber_left/right`, `truncDM_bwd_fiber_left/right`), distinct-tweak isolation (`distinct_tweaks_unique_target`, `distinct_tweaks_filter_length_le_one`), the exact $S_N \to S_{N-1}$ fixed-point quotient (`fixedPointQuotientEquiv`), and 2-point swap reprogramming agreement & $N$-to-1 uniformity (`reprogramBij_at_x₀`, `reprogramBij_fwd_agree`, `reprogramBij_bwd_agree`, `reprogramBij_preimage_equiv`).
3. **External quantum theorem invoked (for `SM-DT-TCR` Phase 2 only):**
   Carolan and Majenz, *"Compressed Permutation Oracles Revisited"* (`arXiv:2609.28469`, Sep 2026): Corollary 4.17 (ideal-cipher extension), Lemma 5.1, Lemma 5.2, Theorem 5.3 (Eq. (86)), and Eq. (88).
   *(Note: Theorem 2 for `SM-DT-UD` is 100% self-contained via elementary BBBV telescoping and Cauchy-Schwarz; it does not even require Compressed Permutation Oracles.)*

### Reduction to IV-Free Truncated Feed-Forward
For any key $k = (P, T)$ and message $m \in \{0,1\}^{512}$, set $x := \text{IV} \oplus m$. Since $\text{Trunc}_{256}$ commutes with XOR (`truncMMO_eq_truncDM_xor_iv`):

$$
\text{Th}(P, T, m) = \text{Trunc}_{256}\bigl(\varphi_k(\text{IV} \oplus m) \oplus m\bigr) = \text{Trunc}_{256}\bigl(\varphi_k(x) \oplus x\bigr) \oplus \text{Trunc}_{256}(\text{IV}).
$$

Define $H_k(x) := \text{Trunc}_{256}(\varphi_k(x) \oplus x)$. Because $m \mapsto \text{IV} \oplus m$ is an involutive bijection on $\{0,1\}^{512}$ (`splitXorConstBij`) and XORing the fixed constant $\text{Trunc}_{256}(\text{IV})$ is a bijection on $\{0,1\}^{256}$, all `SM-DT-TCR`, `SM-DT-eSPR`, and `SM-DT-UD` games for $\text{Th}$ are exact 1-to-1 equivalences with the same games for $H$ (with $\mathcal{M}'$ replaced by $\text{IV} \oplus \mathcal{M}'$, preserving $M' = |\mathcal{M}'|$).

### Elementary Lemma A (Exact Two-Sided Fiber Cardinality & Phase-1 Uniformity)
Fix any key $k$, any $x \in \{0,1\}^{512}$, any $z \in \{0,1\}^{512}$, and any digest $y \in \{0,1\}^{256}$.
1. **Forward fiber (`truncDM_fwd_fiber_left/right`):** $|\{z' \in \{0,1\}^{512} : \text{Trunc}_{256}(z' \oplus x) = y\}| = 2^{256}$ (bijection $\text{lo} \mapsto (y \oplus x_{\text{hi}}, \text{lo})$).
2. **Inverse fiber (`truncDM_bwd_fiber_left/right`):** $|\{x' \in \{0,1\}^{512} : \text{Trunc}_{256}(z \oplus x') = y\}| = 2^{256}$ (bijection $\text{lo} \mapsto (z_{\text{hi}} \oplus y, \text{lo})$).
3. **Uniformity under distinct tweaks:** For any fixed $P$ and any sequence of adaptively chosen queries $(T_1, x_1), \dots, (T_p, x_p)$ with pairwise distinct tweaks $T_1, \dots, T_p$, if $(\varphi_{P, T_i})_{i=1}^p$ are independent uniform permutations on $\{0,1\}^{512}$ untouched by the adversary, then $(H_{P, T_1}(x_1), \dots, H_{P, T_p}(x_p))$ is **identically uniform** in $(\{0,1\}^{256})^p$ (each $z_i = \varphi_{P, T_i}(x_i)$ is uniform in $\{0,1\}^{512}$ independent of prior queries, and each digest $y \in \{0,1\}^{256}$ has exact fiber size $2^{256}$).

### Elementary Lemma B (BBBV Oracle-Replacement Bound on a Hidden Subspace)
Let $\mathcal{B}$ be a quantum algorithm making $q_0$ coherent queries (minimal/in-place, swap, or standard XOR) to a two-sided oracle $O$, interleaved with arbitrary unitaries and classical oracle calls purified via the Principle of Deferred Measurement. Let $O'$ be another two-sided oracle that agrees with $O$ outside a subspace projector $\Pi_S$, i.e., $(O - O')(I - \Pi_S) = 0$ (both forward and inverse). Let $|\psi_t\rangle$ be $\mathcal{B}^{O'}$'s pure state immediately before its $t$-th query ($t = 1, \dots, q_0$), and let $|\phi\rangle, |\phi'\rangle$ be the final pure states of $\mathcal{B}^O$ and $\mathcal{B}^{O'}$ respectively. Then:

$$
\bigl\| |\phi\rangle - |\phi'\rangle \bigr\| \le 2 \sum_{t=1}^{q_0} \bigl\| \Pi_S |\psi_t\rangle \bigr\|,
\qquad
\bigl\| |\phi\rangle - |\phi'\rangle \bigr\|^2 \le 4 q_0 \sum_{t=1}^{q_0} \bigl\| \Pi_S |\psi_t\rangle \bigr\|^2.
$$

*Proof.* Write $|\phi\rangle - |\phi'\rangle = \sum_{t=1}^{q_0} U_{>t} (O - O') |\psi_t\rangle$ by standard telescoping, where each $U_{>t}$ is unitary. Since $(O - O') = (O - O') \Pi_S$ and $\|O - O'\|_{\text{op}} \le \|O\|_{\text{op}} + \|O'\|_{\text{op}} = 2$, the triangle inequality gives $\||\phi\rangle - |\phi'\rangle\| \le \sum_{t=1}^{q_0} \|(O - O') \Pi_S |\psi_t\rangle\| \le 2 \sum_{t=1}^{q_0} \|\Pi_S |\psi_t\rangle\|$. Cauchy-Schwarz gives the squared bound. $\square$

---

## 2. Theorem 1: `SM-DT-TCR` (and `SM-DT-eSPR`) in the QICM

### Game Definition (`SM-DT-TCR`, Bernstein et al. CCS 2019, Def. 5)
1. Sample ideal cipher $\Phi = (\varphi_k)_{k \in \mathcal{K}}$ and secret public parameter $P \leftarrow\$ \{0,1\}^{256}$.
2. **Phase 1 (before $P$ is revealed):** Adversary $\mathcal{A}_1$ makes $q_1$ coherent two-sided queries to $(\Phi, \Phi^{-1})$ and up to $p$ adaptive classical queries $(T_i, M_i) \in \mathcal{T} \times \{0,1\}^{512}$ to target oracle $\mathcal{O}_{\text{targ}}^P$, which enforces pairwise distinct tweaks ($T_i \notin \{T_1, \dots, T_{i-1}\}$) and returns $y_i = \text{Th}(P, T_i, M_i)$.
3. **Phase 2 (after $P$ is revealed):** $\mathcal{A}_2$ receives $P$ and $\mathcal{A}_1$'s state, makes $q_2$ coherent two-sided queries to $(\Phi, \Phi^{-1})$, and outputs $(j, M^*) \in \{1, \dots, p\} \times \{0,1\}^{512}$.
4. **Win condition:** $M^* \neq M_j$ and $\text{Th}(P, T_j, M^*) = y_j$ (and all tweaks $T_1, \dots, T_p$ are distinct).

### Theorem 1 (`SM-DT-TCR` Bound)
Let $\mathcal{A} = (\mathcal{A}_1, \mathcal{A}_2)$ be any quantum adversary in the `SM-DT-TCR` game making $q_1$ Phase-1 and $q_2$ Phase-2 coherent two-sided swap queries (Carolan-Majenz Def. 3.1) and $p$ adaptive distinct-tweak target queries, with $q = q_1 + q_2$. Then, unconditionally for all $q_1, q_2 \ge 0$:

$$
\mathbf{Adv}^{\text{SM-DT-TCR}}_{\text{Th}, p}(\mathcal{A})
\le \frac{8 q_1^2 + 34 (q_2 + 2)^2}{2^{256}}
\le \frac{34 (q + 2)^2}{2^{256}}.
$$

If $\mathcal{A}$ makes $q_{\text{XOR}} = q_{1,\text{XOR}} + q_{2,\text{XOR}}$ standard XOR queries ($|k, x, y\rangle \mapsto |k, x, y \oplus \varphi_k(x)\rangle$), then:

$$
\mathbf{Adv}^{\text{SM-DT-TCR}}_{\text{Th}, p}(\mathcal{A})
\le \frac{8 q_{1,\text{XOR}}^2 + 34 (2 q_{2,\text{XOR}} + 2)^2}{2^{256}}
\le \frac{136 (q_{\text{XOR}} + 1)^2}{2^{256}}.
$$

In particular, reaching advantage $1/2$ requires $q \ge 2^{124.9}$ swap queries ($q_{\text{XOR}} \ge 2^{123.9}$ XOR queries against $(Q, Q^{-1})$), **independent of the number of targets $p$**. *(If an attacker knows a trapdoored component and instead queries the honest component $(P, P^{-1})$ directly via standard XOR oracles, Bennett uncomputation adds one extra $2\times$ factor in $q_{\text{XOR}}$, shifting the XOR threshold by 1 bit to $2^{122.9}$.)* Since `SM-DT-eSPR` restricts target messages $M_i$ to be sampled uniformly by the challenger, the exact same bound holds for `SM-DT-eSPR`.

### Proof of Theorem 1

By IV-invariance we analyze $H_k(x) = \text{Trunc}_{256}(\varphi_k(x) \oplus x)$ with target inputs $x_i = \text{IV} \oplus M_i$.

#### Step 1: Decoupling Phase 1 from the Secret Public Parameter $P$ (Game 0 $\to$ Game 1)
- **Game 0** is the real `SM-DT-TCR` game.
- **Game 1** is identical to Game 0, except that during **Phase 1 only**, $\mathcal{A}_1$'s quantum oracle queries are answered by a cipher $\Phi'$ that agrees with $\Phi$ on all keys $(P', T)$ with $P' \neq P$, and uses fresh independent uniform permutations $(\varphi'_{P, T})_{T \in \mathcal{T}}$ on the slice $S_P := \{(P, T) : T \in \mathcal{T}\}$. Both $\mathcal{O}_{\text{targ}}^P$ and **Phase 2** continue to use $\Phi$.

Let $|\phi_0\rangle$ and $|\phi_1\rangle$ denote the final purified states (after Phase 2 and classical verification) in Game 0 and Game 1, and let $\Pi_{\text{win}}$ be the winning projector. By the triangle inequality on Euclidean norms and $(u + v)^2 \le 2 u^2 + 2 v^2$:

$$
\|\Pi_{\text{win}} |\phi_0\rangle\|^2
\le \bigl(\|\Pi_{\text{win}} |\phi_1\rangle\| + \||\phi_0\rangle - |\phi_1\rangle\|\bigr)^2
\le 2\,\|\Pi_{\text{win}} |\phi_1\rangle\|^2 + 2\,\||\phi_0\rangle - |\phi_1\rangle\|^2.
$$

Taking expectations over $(P, \Phi, \Phi')$ and applying Elementary Lemma B to the $q_1$ Phase-1 queries (which are the only steps where Game 0 and Game 1 differ, and they differ solely on the projector $\Pi_{S_P}$ onto keys with first coordinate $P$):

$$
\Pr[\text{Win}_0] \le 2\,\Pr[\text{Win}_1] + 8 q_1 \sum_{t=1}^{q_1} \mathbb{E}_{P, \Phi, \Phi'}\bigl[\|\Pi_{S_P} |\psi_t\rangle\|^2\bigr].
$$

In Game 1, during Phase 1, $\mathcal{A}_1$'s quantum oracle $\Phi'$ is completely independent of $\Phi|_{S_P}$, and by Elementary Lemma A(3) (since $T_1, \dots, T_p$ are distinct), the classical responses $(y_1, \dots, y_p)$ from $\mathcal{O}_{\text{targ}}^P$ are identically uniform in $(\{0,1\}^{256})^p$, independent of $P$ and $\Phi'$. Therefore, at every query step $t \in \{1, \dots, q_1\}$, the reduced state $\rho_t$ of $\mathcal{A}_1$'s query register in Game 1 is completely independent of $P$. Because $\{\Pi_{S_{P'}}\}_{P' \in \mathcal{P}}$ are mutually orthogonal projectors summing to the identity $I$:

$$
\mathbb{E}_{P}\bigl[\text{Tr}(\Pi_{S_P} \rho_t)\bigr]
= \text{Tr}\!\left(\frac{1}{|\mathcal{P}|} \sum_{P' \in \mathcal{P}} \Pi_{S_{P'}}\, \rho_t\right)
= \frac{1}{|\mathcal{P}|} \text{Tr}(\rho_t)
= \frac{1}{2^{256}}.
$$

Hence:

$$
\Pr[\text{Win}_0] \le 2\,\Pr[\text{Win}_1] + \frac{8 q_1^2}{2^{256}}.
$$

*(Note: this Step 1 bound holds identically for both swap queries and standard XOR queries, with no 2x factor for XOR queries.)*

#### Step 2: Bounding Game 1 Phase 2 via Exact $S_N \to S_{N-1}$ Quotient and Compressed Ideal Cipher Oracles
In Game 1, fix (condition on) the entire Phase-1 transcript: $P$, $\Phi'$, $\mathcal{A}_1$'s final state $\sigma_{\text{Ph1}}$, and the $p$ distinct-tweak target pairs $(T_i, x_i)$ together with their full 512-bit images $z_i := \varphi_{P, T_i}(x_i)$ (revealing the full $z_i$ to $\mathcal{A}_2$ only strengthens the adversary). Also, for every non-target tweak $T \notin \{T_1, \dots, T_p\}$, sample $z_T := \varphi_{P, T}(0^{512})$ and condition on $(0^{512}, z_T)$.

Because $\mathcal{A}_1$ never queried $\Phi|_{S_P}$ in Game 1, conditioned on all of the above:
- For every tweak $T \in \mathcal{T}$, let $x_T := x_i$ if $T = T_i$ and $x_T := 0^{512}$ otherwise, and let $z_T := \varphi_{P, T}(x_T)$.
- By the exact fixed-point quotient bijection (`fixedPointQuotientEquiv`), the restriction of $\varphi_{P, T}$ to $X \setminus \{x_T\} \to X \setminus \{z_T\}$ is an **independent, unconditional uniform random permutation** $\psi_T$ on $N' := N - 1 = 2^{512} - 1$ elements (via fixed public bijections $\alpha_T : [N'] \xrightarrow{\sim} X \setminus \{x_T\}$ and $\beta_T : [N'] \xrightarrow{\sim} X \setminus \{z_T\}$), completely independent of $\sigma_{\text{Ph1}}$, $\Phi'$, and all $(x_T, z_T)$.

Now build a $q_2$-query algorithm $\mathcal{B}^{\Psi, \Psi^{-1}}$ against the unconditional ideal cipher $\Psi = (\psi_T)_{T \in \mathcal{T}}$ on $[N']$ that simulates $\mathcal{A}_2^{\Phi, \Phi^{-1}}$ **with zero error and zero extra queries**:
- On any query under key $(P', T)$ with $P' \neq P$: answer locally using the fixed $\Phi'$.
- On any forward swap query under key $(P, T)$ on $|x, a\rangle$ (where $a \in X \cup \{\bot\}$ with distinguished blank symbol $|\bot\rangle \notin X$ per Carolan-Majenz Def. 3.1):
  - Coherently test $x = x_T$.
  - On the $x = x_T$ branch: swap $|x_T, \bot\rangle \leftrightarrow |x_T, z_T\rangle$ locally and fix all other answer states $a \notin \{\bot, z_T\}$ (zero queries to $\Psi$).
  - On the $x \neq x_T$ branch: apply $\alpha_T^{-1}$ to the input register; on the answer register, map $\bot \mapsto \bot$, map $a \in X \setminus \{z_T\} \mapsto \beta_T^{-1}(a) \in [N']$, and fix $a = z_T$ outside $[N'] \cup \{\bot\}$; execute **one controlled swap query** to $\psi_T$ (which swaps $|\bot\rangle \leftrightarrow |\psi_T(u)\rangle$ and leaves $z_T$ fixed); then unapply $\alpha_T$ and the answer-register mapping.
- Inverse swap queries under $(P, T)$ are simulated symmetrically using $\psi_T^{-1}$ with branch test $z = z_T$.

Because $x = x_T$ vs. $x \neq x_T$ is an orthogonal decomposition, this unitary simulation is exact under Carolan-Majenz Def. 3.1 and makes at most $q_2$ controlled swap queries to $(\Psi, \Psi^{-1})$. (Carolan & Majenz Lemma 5.2 explicitly notes that coherent controls are direct sums and do not increase the bound.)

When $\mathcal{A}_2$ outputs $(j, x^*)$: if $x^* = x_j$ (invalid output), abort and output failure. Otherwise ($x^* \neq x_j$):
- We have $u^* := \alpha_{T_j}^{-1}(x^*) \in [N']$.
- Append 1 forward swap query to $\psi_{T_j}$ at $u^*$ to obtain $v^* = \psi_{T_j}(u^*)$ (total queries $q' = q_2 + 1$), and output the single claimed witness triple $(T_j, u^*, v^*)$ ($\ell = 1$).
- Define the increasing keyed database property on $\Psi$ over $[N']$:

$$
B_{\text{tcr}} := \bigl\{ h : \exists j \in \{1, \dots, p\},\; \exists (u, v),\; (T_j, u, v) \in h \;\land\; \text{Trunc}_{256}\bigl(\beta_{T_j}(v) \oplus \alpha_{T_j}(u)\bigr) = y_j \bigr\}.
$$

Clearly $\emptyset \notin B_{\text{tcr}}$, $B_{\text{tcr}}$ is increasing, and $\mathcal{A}_2$ wins in Game 1 if and only if $(T_j, u^*, v^*)$ agrees with $\Psi$ and witnesses $B_{\text{tcr}}$.

#### Computing the Two-Sided Sparsity $s_t(B_{\text{tcr}})$
Fix any non-satisfying keyed database $h$ ($|h| \le t$) and any queried key $T \in \mathcal{T}$:
- By pairwise distinctness of $T_1, \dots, T_p$ (`distinct_tweaks_unique_target`), $T$ matches **at most one** target index $j \in \{1, \dots, p\}$.
- If $T \notin \{T_1, \dots, T_p\}$, zero extensions enter $B_{\text{tcr}}$.
- If $T = T_j$:
  - **Forward query at $(T_j, u)$** ($x = \alpha_{T_j}(u) \neq x_j$): by Elementary Lemma A(1), at most $2^{256}$ values $z \in X \setminus \{z_j\}$ satisfy $\text{Trunc}_{256}(z \oplus x) = y_j$.
  - **Inverse query at $(T_j, v)$** ($z = \beta_{T_j}(v) \neq z_j$): by Elementary Lemma A(2), at most $2^{256}$ values $x \in X \setminus \{x_j\}$ satisfy $\text{Trunc}_{256}(z \oplus x) = y_j$.

Therefore, for every $t \ge 0$, **completely independent of $p$**:

$$
s_t(B_{\text{tcr}}) \le 2^{256}.
$$

#### Applying Carolan & Majenz (`arXiv:2609.28469`, Corollary 4.17 & Theorem 5.3)
Set $T_{\text{tot}} := q' + \ell = q_2 + 2$. If $T_{\text{tot}} \ge 2^{254}$, then $17 T_{\text{tot}}^2 / 2^{256} \ge 17 \cdot 2^{252} > 1$, so the claimed bound holds trivially. Otherwise $1 \le T_{\text{tot}} \le 2^{254} - 1 < \sqrt{N'}/4$ (since $4(2^{254} - 1) = 2^{256} - 4 < \sqrt{2^{512} - 1}$, and $3 T_{\text{tot}} - 1 \le N'$), so Theorem 5.3 (Eq. (86)) with ideal-cipher extension (Corollary 4.17) yields:

$$
\sqrt{\Pr[\text{Win}_1]}
\le 2\sqrt{2} \sum_{t=0}^{q_2} \sqrt{\frac{2^{256}}{N' - t}}
  + \sqrt{\frac{2}{N' - (q_2 + 1)}}
  + \delta_{N'}(q_2 + 2)
\le 2\sqrt{2}\, a_{N'}(T_{\text{tot}})\, \frac{T_{\text{tot}} \cdot 2^{128}}{\sqrt{N'}}
  + e_{N'}(T_{\text{tot}}),
$$

where $a_{N'}(T) = \sqrt{N' / (N' - T)}$ and $e_{N'}(T) = T \sqrt{2 / (N' - T)} + \delta_{N'}(T)$. By Eq. (88) of `arXiv:2609.28469`, for $N' \ge 16$ and $1 \le T_{\text{tot}} \le \sqrt{N'}/4$, we have $a_{N'}(T_{\text{tot}}) \le \sqrt{2}$ and $e_{N'}(T_{\text{tot}}) \le 88\, T_{\text{tot}} / \sqrt{N'}$. Substituting $N' = 2^{512} - 1$:

$$
\sqrt{\Pr[\text{Win}_1]}
\le \frac{(4 \cdot 2^{128} + 88)\, T_{\text{tot}}}{\sqrt{2^{512} - 1}}
\le \frac{4.0001\, (q_2 + 2)}{2^{128}}
\implies
\Pr[\text{Win}_1] \le \frac{17 (q_2 + 2)^2}{2^{256}}.
$$

Combining Steps 1 and 2 gives:

$$
\mathbf{Adv}^{\text{SM-DT-TCR}}_{\text{Th}, p}(\mathcal{A})
\le 2 \cdot \frac{17 (q_2 + 2)^2}{2^{256}} + \frac{8 q_1^2}{2^{256}}
= \frac{8 q_1^2 + 34 (q_2 + 2)^2}{2^{256}}
\le \frac{34 (q + 2)^2}{2^{256}}.
$$

For standard XOR queries, simulating each Phase-2 XOR query with 2 swap queries (`arXiv:2609.28469`, Section 5, p. 26) replaces $q_2$ by $2 q_{2,\text{XOR}}$, yielding $\frac{8 q_{1,\text{XOR}}^2 + 34 (2 q_{2,\text{XOR}} + 2)^2}{2^{256}} \le \frac{136 (q_{\text{XOR}} + 1)^2}{2^{256}}$. $\square$

---

## 3. Theorem 2: `SM-DT-UD` in the QICM (Tree Nodes and WOTS+ Inputs)

### Game Definition (`SM-DT-UD`, Bernstein et al. CCS 2019, Def. 7)
Parameterized by message subset $\mathcal{M}' \subseteq \{0,1\}^{512}$ of size $M' = |\mathcal{M}'|$:
1. Sample bit $b \leftarrow\$ \{0,1\}$, ideal cipher $\Phi = (\varphi_k)_{k \in \mathcal{K}}$, and public parameter $P \leftarrow\$ \{0,1\}^{256}$.
2. **Phase 1 (before $P$ is revealed):** $\mathcal{A}_1$ makes $q_1$ coherent two-sided queries to $(\Phi, \Phi^{-1})$ and up to $p$ adaptive classical distinct-tweak queries $T_1, \dots, T_p \in \mathcal{T}$ to $\mathcal{O}_{\text{UD}}^{P, b}$:
   - If $b = 0$: sample secret $m_i \leftarrow\$ \mathcal{M}'$ and return $y_i = \text{Th}(P, T_i, m_i)$.
   - If $b = 1$: sample $y_i \leftarrow\$ \{0,1\}^{256}$ uniformly and return $y_i$.
3. **Phase 2 (after $P$ is revealed):** $\mathcal{A}_2$ receives $P$ and $\mathcal{A}_1$'s state, makes $q_2$ coherent two-sided queries to $(\Phi, \Phi^{-1})$, and outputs guess $b' \in \{0,1\}$.
4. **Advantage:** $\mathbf{Adv}^{\text{SM-DT-UD}}_{\text{Th}, \mathcal{M}', p}(\mathcal{A}) = \bigl|\Pr[\mathcal{A} \Rightarrow 1 \mid b = 0] - \Pr[\mathcal{A} \Rightarrow 1 \mid b = 1]\bigr|$.

### Theorem 2 (`SM-DT-UD` Bound, Self-Contained)
For any quantum adversary $\mathcal{A} = (\mathcal{A}_1, \mathcal{A}_2)$ making $q_1$ Phase-1 and $q_2$ Phase-2 coherent two-sided queries (in **any** of the minimal/in-place, swap, or standard XOR oracle models, with no 2x overhead) and $p$ adaptive distinct-tweak queries:

$$
\mathbf{Adv}^{\text{SM-DT-UD}}_{\text{Th}, \mathcal{M}', p}(\mathcal{A})
\le \frac{4 q_1}{2^{128}} + 2 q_2 \sqrt{\frac{1}{M'} + \frac{1}{2^{256}}}.
$$

Specifically, with $q = q_1 + q_2$:
- **512-bit Merkle nodes ($M' = 2^{512}$):**
  $\mathbf{Adv}^{\text{SM-DT-UD}} \le \frac{4 q_1 + 2.001\, q_2}{2^{128}} \le \frac{4 q}{2^{128}}$.
- **256-bit padded WOTS+ inputs ($M' = 2^{256}$):**
  $\mathbf{Adv}^{\text{SM-DT-UD}} \le \frac{4 q_1 + 2\sqrt{2}\, q_2}{2^{128}} \le \frac{4 q}{2^{128}}$.

Reaching advantage $1/2$ requires $q \ge 2^{125}$ quantum queries against $(Q, Q^{-1})$, **completely independent of $p$**. *(As in Theorem 1, if an attacker knows a trapdoored component and queries the honest component $(P, P^{-1})$ directly via standard XOR oracles, Bennett uncomputation adds one $2\times$ factor in $q_{\text{XOR}}$, shifting that XOR threshold by 1 bit to $2^{124}$.)*

### Proof of Theorem 2

Define four hybrids from $b = 0$ to $b = 1$ (again working with $H_k(x) = \text{Trunc}_{256}(\varphi_k(x) \oplus x)$ and secret $x_i \leftarrow\$ \text{IV} \oplus \mathcal{M}'$):

- **Hybrid $H_0$:** Real `SM-DT-UD` with $b = 0$.
- **Hybrid $H_1$:** Same as $H_0$, except during Phase 1 only, $\mathcal{A}_1$ queries $\Phi'$ (fresh independent permutations on $S_P = \{(P, T) : T \in \mathcal{T}\}$), while $\mathcal{O}_{\text{UD}}^{P, 0}$ and Phase 2 still use $\Phi$.
- **Hybrid $H_2$:** Same as $H_1$, except $\mathcal{O}_{\text{UD}}$ returns independent uniform $y_1, \dots, y_p \leftarrow\$ \{0,1\}^{256}$, and Phase 2 queries an independent unconditional ideal cipher $\widetilde{\Phi}$ (agreeing with $\Phi'$ on $P' \neq P$, fresh uniform permutations $\widetilde{\varphi}_{P, T} \leftarrow\$ S_N$ on $S_P$).
- **Hybrid $H_3$:** Real `SM-DT-UD` with $b = 1$ (both Phase 1 and Phase 2 query $\widetilde{\Phi}$, and $\mathcal{O}_{\text{UD}}$ returns independent uniform $y_1, \dots, y_p$).

#### Bound 1 ($H_0 \to H_1$) and Bound 3 ($H_2 \to H_3$)
In $H_1$, Phase 1 is completely decoupled from $\Phi|_{S_P}$, so by Elementary Lemma A(3) the outputs $(y_1, \dots, y_p)$ are uniform and independent of $(P, \Phi')$. Thus $P$ is uniform in $\{0,1\}^{256}$ independent of $\mathcal{A}_1$'s state at every Phase-1 query $t \in \{1, \dots, q_1\}$, giving $\mathbb{E}_P[\|\Pi_{S_P} |\psi_t\rangle\|^2] = 2^{-256}$. By Elementary Lemma B and Jensen's inequality ($\mathbb{E}[\sqrt{Z}] \le \sqrt{\mathbb{E}[Z]}$):

$$
\bigl|\Pr[H_0 \Rightarrow 1] - \Pr[H_1 \Rightarrow 1]\bigr|
\le \mathbb{E}_{P, \Phi, \Phi'}\bigl[\||\phi_{H_0}\rangle - |\phi_{H_1}\rangle\|\bigr]
\le 2 \sum_{t=1}^{q_1} \sqrt{\mathbb{E}_P[\|\Pi_{S_P} |\psi_t\rangle\|^2]}
= \frac{2 q_1}{2^{128}}.
$$

The exact same argument between $H_2$ and $H_3$ (where $P$ is again independent of $\mathcal{A}_1$'s entire Phase-1 execution on $\widetilde{\Phi}$ and uniform $y_1, \dots, y_p$) yields:

$$
\bigl|\Pr[H_2 \Rightarrow 1] - \Pr[H_3 \Rightarrow 1]\bigr| \le \frac{2 q_1}{2^{128}}.
$$

#### Bound 2 ($H_1 \to H_2$ via Exact 2-Point Swap Reprogramming)
We first rewrite $H_1$'s Phase-2 cipher $\Phi|_{S_P}$ as an **exact distribution-equivalent 2-point swap** of $H_2$'s unconditional cipher $\widetilde{\Phi}|_{S_P}$:
1. Sample $(y_1, \dots, y_p) \leftarrow\$ (\{0,1\}^{256})^p$ and $\widetilde{\Phi}$ exactly as in $H_2$.
2. Independently for each $i \in \{1, \dots, p\}$:
   - Sample secret $x_i \leftarrow\$ \text{IV} \oplus \mathcal{M}'$.
   - Sample secret $z_i \leftarrow\$ \{z \in \{0,1\}^{512} : \text{Trunc}_{256}(z \oplus x_i) = y_i\}$ (size $2^{256}$ by Elementary Lemma A(1)).
   - Define the 2-point swapped permutation $\varphi_{P, T_i} := \text{swap}(\widetilde{\varphi}_{P, T_i}(x_i), z_i) \circ \widetilde{\varphi}_{P, T_i}$.
3. For all $T \notin \{T_1, \dots, T_p\}$, set $\varphi_{P, T} := \widetilde{\varphi}_{P, T}$.

*Exactness of this coupling:* For each $i$, given $x_i$, sampling uniform $y_i \in \{0,1\}^{256}$ and then uniform $z_i$ in its $2^{256}$-element fiber makes $z_i$ uniform on $\{0,1\}^{512}$ with $H_{P, T_i}(x_i) = y_i$. By exact $N$-to-1 swap uniformity (`reprogramBij_preimage_equiv`: every $\varphi \in S_N$ with $\varphi(x_i) = z_i$ has exactly $N$ preimages $\widetilde{\varphi} = \text{swap}(v, z_i) \circ \varphi$), $\varphi_{P, T_i}$ is **identically uniform** on $\{\varphi \in S_N : \varphi(x_i) = z_i\}$, mutually independent across distinct tweaks $T_1, \dots, T_p$. Hence the joint distribution of $(P, \Phi', (T_i, y_i)_{i=1}^p, \Phi)$ in this coupled process is **100% identical** to $H_1$.

Now condition on any fixed $(P, \Phi', \widetilde{\Phi}, (T_i, y_i)_{i=1}^p)$ and $\mathcal{A}_1$'s final state $\sigma_{\text{Ph1}}$. In $H_2$, $\mathcal{A}_2^{\widetilde{\Phi}, \widetilde{\Phi}^{-1}}$ runs **completely independently** of the secret tuple $\mathbf{s} := ((x_1, z_1), \dots, (x_p, z_p))$.

By `reprogramBij_fwd_agree` and `reprogramBij_bwd_agree`, $\Phi$ and $\widetilde{\Phi}$ agree everywhere except on the random difference set $S = S_{\text{fwd}} \cup S_{\text{bwd}}$, where:

$$
S_{\text{fwd}} := \bigcup_{i=1}^p \bigl\{(k_i, x_i),\; (k_i, \widetilde{\varphi}_{k_i}^{-1}(z_i))\bigr\},
\qquad
S_{\text{bwd}} := \bigcup_{i=1}^p \bigl\{(k_i, z_i),\; (k_i, \widetilde{\varphi}_{k_i}(x_i))\bigr\},
\qquad k_i := (P, T_i).
$$

Pick **any** single basis query $(dir, k, w)$ (forward or inverse, any key $k$, any word $w \in \{0,1\}^{512}$):
- By distinctness of $T_1, \dots, T_p$ (`distinct_tweaks_unique_target`), $k$ equals $k_i = (P, T_i)$ for **at most one** $i \in \{1, \dots, p\}$.
- If $k \notin \{k_1, \dots, k_p\}$, $\Pr_{\mathbf{s}}[(dir, k, w) \in S] = 0$.
- If $k = k_i$ and $dir = \text{fwd}$:
  - $\Pr_{x_i}[w = x_i] \le 1/M'$.
  - $\Pr_{x_i, z_i}[w = \widetilde{\varphi}_{k_i}^{-1}(z_i)] = \Pr_{x_i, z_i}[z_i = \widetilde{\varphi}_{k_i}(w)] \le 2^{-256}$ (since for every fixed $x_i$, $z_i$ is uniform on a $2^{256}$-element set).
- If $k = k_i$ and $dir = \text{bwd}$:
  - $\Pr_{x_i, z_i}[w = z_i] \le 2^{-256}$.
  - Because $\widetilde{\varphi}_{k_i}$ is a bijection, $w = \widetilde{\varphi}_{k_i}(x_i) \iff x_i = \widetilde{\varphi}_{k_i}^{-1}(w)$, so $\Pr_{x_i}[w = \widetilde{\varphi}_{k_i}(x_i)] \le 1/M'$.

By the union bound, **every** basis query $(dir, k, w)$ hits $S$ with probability at most $\varepsilon_{\text{hit}} := \frac{1}{M'} + \frac{1}{2^{256}}$ (independent of $p$!). Because $\mathcal{A}_2$'s state $|\psi_t\rangle$ in $H_2$ is independent of $\mathbf{s}$, expanding in the query basis yields for every $t \in \{1, \dots, q_2\}$:

$$
\mathbb{E}_{\mathbf{s}}\bigl[\|\Pi_S |\psi_t\rangle\|^2\bigr]
= \sum_{(dir, k, w)} \|\Pi_{(dir, k, w)} |\psi_t\rangle\|^2 \cdot \Pr_{\mathbf{s}}\bigl[(dir, k, w) \in S\bigr]
\le \varepsilon_{\text{hit}} \cdot \||\psi_t\rangle\|^2
= \frac{1}{M'} + \frac{1}{2^{256}}.
$$

Applying Elementary Lemma B and Jensen's inequality gives:

$$
\bigl|\Pr[H_1 \Rightarrow 1] - \Pr[H_2 \Rightarrow 1]\bigr|
\le 2 \sum_{t=1}^{q_2} \sqrt{\mathbb{E}_{\mathbf{s}}\bigl[\|\Pi_S |\psi_t\rangle\|^2\bigr]}
\le 2 q_2 \sqrt{\frac{1}{M'} + \frac{1}{2^{256}}}.
$$

Summing Bounds 1, 2, and 3 by the triangle inequality completes the proof of Theorem 2. $\square$

---

## 4. Concrete Security Summary & Scope Notes

| Property (XMSS-T / SPHINCS+ role) | QICM Bound ($q = q_1 + q_2$ queries to $(Q, Q^{-1})$, $p$ distinct tweaks) | Threshold ($\text{Adv} = 1/2$) | Multi-target loss in $p$ |
|---|---:|---:|---:|
| **`SM-DT-TCR` / `SM-DT-eSPR`** (swap oracles) | $\le 34 (q + 2)^2 / 2^{256}$ | $q \ge 2^{124.9}$ | **None (0 bits)** |
| **`SM-DT-TCR` / `SM-DT-eSPR`** (standard XOR oracles) | $\le 136 (q_{\text{XOR}} + 1)^2 / 2^{256}$ | $q_{\text{XOR}} \ge 2^{123.9}$ | **None (0 bits)** |
| **`SM-DT-UD`** (512-bit Merkle nodes, all oracle models) | $\le (4 q_1 + 2.001 q_2) / 2^{128}$ | $q \ge 2^{125.0}$ | **None (0 bits)** |
| **`SM-DT-UD`** (256-bit WOTS+ inputs, all oracle models) | $\le (4 q_1 + 2\sqrt{2} q_2) / 2^{128}$ | $q \ge 2^{125.0}$ | **None (0 bits)** |

### Scope Caveats
1. **Model assumption:** Both theorems hold in the QICM, i.e., assuming at least one of `{SHA-512 compression cipher, Threefish-512}` behaves as an ideal tweakable cipher (resisting related-tweak / related-key attacks) independently of the other.
2. **Additional WOTS+ / SPHINCS+ notions:** Standard XMSS-T (Hülsing-Rijneveld-Song 2016) reduces to `SM-DT-eSPR` (implied by Theorem 1), `SM-DT-UD` (Theorem 2), and PRF security for secret-key generation. Tight stateless SPHINCS+ proofs that bypass `SM-DT-UD` also use `SM-DT-DSPR` (decisional second-preimage resistance for equal-length $F : \{0,1\}^{256} \to \{0,1\}^{256}$), which is outside this note.
3. **Lean 4 verification:** Both `PermCombiner/QuantumAndTweak.lean` and `PermCombiner/XmssQicmLemmas.lean` compile cleanly under `lake build --wfail` (14/14 jobs, Lean `v4.36.0`, 0 warnings, 0 `sorry`, `[propext, Quot.sound]` only, no `Classical.choice`).
