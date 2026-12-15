# AI-Assisted Lean 4 Proof of Cho–Choi–Park Conjecture 1.6 (Independent Domination)

This repository provides a **machine-checked Lean 4 formal proof** (using only the three standard Lean axioms) of both parity cases of **Cho–Choi–Park Conjecture 1.6** (`arXiv:2107.00295`; proved analytically by Eun-Kyung Cho, Jinha Kim, Minki Kim, and Sang-il Oum in `arXiv:2202.09594`, *J. Combin. Theory Ser. B* 158 (2023), 341–352, Corollary 1.3; and tracked in Google DeepMind's `formal-conjectures` at `FormalConjectures/Arxiv/2107.00295/IndependentDomination.lean`):

- **Even $\Delta$:** $(\Delta + 2)^2\, i(G) \le (\Delta^2 + 4)\, |V|$
- **Odd $\Delta$:** $(\Delta + 1)(\Delta + 3)\, i(G) \le (\Delta^2 + 3)\, |V|$

for every finite simple graph $G$ on $n = |V|$ vertices without isolated vertices (`0 < G.minDegree`) and maximum degree $\Delta = \text{\texttt{G.maxDegree}}$. Both inequalities follow immediately from the unified integer bound established here:

$$\left(\left\lfloor \frac{\Delta^2}{4} \right\rfloor + \Delta + 1\right) i(G) \le \left(\left\lfloor \frac{\Delta^2}{4} \right\rfloor + 1\right) |V|.$$

It is packaged for independent verification and Palomar Registry submission (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, axiom audit, and single-command checks).

---

## Target Theorem Statements

In [`Challenge.lean`](./Challenge.lean) (self-contained, importing only Mathlib, with inlined `SimpleGraph` definitions matching [`IndepDomination/Defs.lean`](./IndepDomination/Defs.lean)) and proved in [`Solution.lean`](./Solution.lean) (via [`IndepDomination/MainTheorem.lean`](./IndepDomination/MainTheorem.lean)):

```lean
theorem independentDominationEven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2) ^ 2 * i ≤ (D ^ 2 + 4) * n

theorem independentDominationOdd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D ^ 2 + 3) * n
```

`Challenge.lean` (`76` lines, zero `sorry` in definitions) is self-contained over Mathlib so Palomar can compile it in isolation, while [`IndepDomination/Defs.lean`](./IndepDomination/Defs.lean) (`48` lines) provides the matching `SimpleGraph.indepDominationNumber` and `SimpleGraph.IsNIndepDominatingSet` definitions used by `Solution.lean`.

---

## Proof Architecture

The formal proof spans `9,137` lines across modular Lean 4 files adapting Cho–Kim–Kim–Oum's inductive theorem (`Theorem 4.1`, `arXiv:2202.09594`):

1. **Definitions & Subcubic Base Case ([`IndepDomination/Defs.lean`](./IndepDomination/Defs.lean), [`IndepDomination/Basic.lean`](./IndepDomination/Basic.lean)):**
   Exact independent domination number definitions, graph-partition additivity (`indepDominationNumber_eq_add_of_partition`), closed-neighborhood deletion bounds, one-sum gluing, and the subcubic bound $2\,i(G) \le |V|$ (`subcubic_indepDominationNumber`) for isolate-free graphs (every vertex having positive degree, derived from `0 < G.minDegree`) with $\Delta(G) \le 3$.
2. **Brooks Coloring & Large Independent Sets ([`IndepDomination/Brooks.lean`](./IndepDomination/Brooks.lean)):**
   Connected greedy coloring for sub-$\Delta$ degree, a formal proof of Brooks' theorem (`brooks_colorable`), and independent-set extraction (`exists_indepSet_mul_ge_card_of_brooks`).
3. **$\Delta$-Special Graphs ([`IndepDomination/SpecialGraphs.lean`](./IndepDomination/SpecialGraphs.lean)):**
   Defines cycle membership `InCycle` and the exceptional family `IsDeltaSpecial`, deriving their exact inequality (`prop_special`) and minimum vertex count (`card_ge_of_nontrivial_special`), plus odd-cycle color-class deletion.
4. **Degree-1 Counting & Selection Lemmas ([`IndepDomination/SelectionLemmas.lean`](./IndepDomination/SelectionLemmas.lean)):**
   Formalizes the uniform degree-1 neighbor analysis (`lemma_all_d1`), unequal-degree vertex selection (`lemma_select`, `lemma_select2`), and quadratic/arithmetic weight inequalities (`lemma_ineq`).
5. **Component Accounting & Zero-Leaf Case ([`IndepDomination/ComponentCount.lean`](./IndepDomination/ComponentCount.lean), [`IndepDomination/ClaimOne.lean`](./IndepDomination/ClaimOne.lean)):**
   Tracks $\Delta$-special component counts across component partitions and closed-neighborhood deletions, and resolves the connected case with a degree $\ge 2$ vertex having zero degree-$1$ neighbors (`claim_degree1`, `Claim 4.2`).
6. **Main Induction & Unified Bound ([`IndepDomination/MainTheorem.lean`](./IndepDomination/MainTheorem.lean), [`Solution.lean`](./Solution.lean)):**
   Proves `thm_main` by strong induction on $|V| + |E|$ with weights `(cA Δ, cB Δ)`, deduces the unified isolated-free bound `indepDominationNumber_le_of_minDegree_pos`, and specializes to `independentDominationEven` and `independentDominationOdd`.

---

## One-Command Reviewer Verification

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2`
- **Mathlib4 revision:** pinned in [`lake-manifest.json`](./lake-manifest.json) (`6ac5f8c0c080241a2bb1a2241cbb1d5a067e4cd7`)

From a fresh clone:

```bash
lake exe cache get
./scripts/verify_lean.sh
```

[`scripts/verify_lean.sh`](./scripts/verify_lean.sh) verifies:
1. Module headers and source file line-count limits (`scripts/check-lean-sources.py`).
2. Zero `sorry`, `admit`, custom `axiom`, or `native_decide` across `IndepDomination/`, `IndepDominationProof.lean`, and `Solution.lean`.
3. Clean compilation of `IndepDominationProof` and `Solution`.
4. Kernel axiom audit via [`IndepDomination/AxiomAudit.lean`](./IndepDomination/AxiomAudit.lean), confirming all audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Palomar Comparator Verification

Requires `bwrap` (bubblewrap):

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

Verified locally to accept `Solution` with `"Your solution is okay!"` across Lean's default kernel, `nanoda`, and `con-ron` (`10,039` declarations accepted).

---

## Repository Map

| Path | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 76 | Self-contained theorem statement surface for Palomar Comparator |
| [`Solution.lean`](./Solution.lean) | 63 | Parity specializations matching `Challenge.lean` |
| [`IndepDominationProof.lean`](./IndepDominationProof.lean) | 20 | Root module re-exporting all proof modules |
| [`IndepDomination/Defs.lean`](./IndepDomination/Defs.lean) | 48 | Exact `formal-conjectures` definitions (`indepDominationNumber`) |
| [`IndepDomination/Basic.lean`](./IndepDomination/Basic.lean) | 1,719 | Partition, closed-neighborhood, one-sum, and subcubic lemmas |
| [`IndepDomination/Brooks.lean`](./IndepDomination/Brooks.lean) | 1,127 | Brooks' theorem and large independent set extraction |
| [`IndepDomination/SpecialGraphs.lean`](./IndepDomination/SpecialGraphs.lean) | 1,902 | `InCycle`, `IsDeltaSpecial`, and odd-cycle reductions |
| [`IndepDomination/SelectionLemmas.lean`](./IndepDomination/SelectionLemmas.lean) | 1,376 | Degree-1 counting, `lemma_all_d1`, and vertex selection |
| [`IndepDomination/ComponentCount.lean`](./IndepDomination/ComponentCount.lean) | 737 | Special-component counting and partition additivity |
| [`IndepDomination/ClaimOne.lean`](./IndepDomination/ClaimOne.lean) | 1,034 | Inductive weights `(cA, cB)` and Claim 4.2 (`deg1Count = 0`) |
| [`IndepDomination/MainTheorem.lean`](./IndepDomination/MainTheorem.lean) | 1,060 | Theorem 4.1 (`thm_main`) and Corollary 1.3 |
| [`IndepDomination/AxiomAudit.lean`](./IndepDomination/AxiomAudit.lean) | 8 | Kernel `#print axioms` audit |
| [`comparator.json`](./comparator.json) | 15 | Palomar Comparator configuration |
| [`formalization.yaml`](./formalization.yaml) | 109 | Palomar v0.4 metadata manifest |
| [`paper/`](./paper) | — | Minimal summary PDF and build script |

---

## AI-Assisted Methodology & Limitations

This formalization was created with **Google Antigravity Orchestrator** using **Gemini 4 Neon Medium** (subscription-based usage; Lean builds run on a Dell Precision 7820 Tower workstation; roughly a couple of hours), with **GitHub Copilot Fusion (free tier, $0)** additionally used for a minor independent pre-submission verification pass on repository structure, benchmark correspondence, and Palomar metadata. Following a **black-box kernel-verification workflow**, the human author is not a specialist in graph theory or combinatorics and relied on inspecting the theorem statements in `Challenge.lean` and running the automated verifier and Comparator gates (`verify_lean.sh`, `verify-comparator.sh`), while AI drafted the internal Lean 4 proofs and exposition.

## Citation

See [`CITATION.cff`](./CITATION.cff) and [`paper/IndepDomination.pdf`](./paper/IndepDomination.pdf).
