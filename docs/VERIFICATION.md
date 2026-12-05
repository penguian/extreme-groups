# Verification Suite, Lean 4 Mapping, and Implementation Concordance

This document collects the script-level verification catalogue, the complete Lean 4 to GAP/ANUPQ and SymPy theorem mapping, the result-by-result provenance audit, and the GAP/ANUPQ implementation conventions accompanying this repository.

> Computational verification and classification datasets (v2.2, 23 deterministic files):
> [doi:10.5281/zenodo.24856909](https://doi.org/10.5281/zenodo.24856909) (concept DOI: [doi:10.5281/zenodo.24083344](https://doi.org/10.5281/zenodo.24083344))

---

## 1. Repository Layout, Scripts, and Deterministic Zenodo Outputs

All scripts are executed from the root of the repository (`extreme-groups/`), which comprises:

- `lib/`: the six shared GAP support modules:
  - `lib/extreme_lib.g` — package guards, `UltraFastF`, `TwoStepCentralizer`, ANUPQ, and tower-verification helpers (`VerifyExtremeTower`)
  - `lib/iso_orbits_lib.g` — automorphism orbits in $G(\alpha)$ and `iso_classes.txt` parser
  - `lib/klg_lib.g` — Kovacs--Leedham-Green positive Witt matrix groups $G(p,m)$ (`KLGpc(p,m)`)
  - `lib/param_5_7_lib.g` — order-$5^7$ parametric family $G(\alpha)$, `ConsistentAlphas`, and slice worker helpers
  - `lib/subst_lib.g` — polynomial substitution matrix generators
  - `lib/timings_lib.g` — optional runtime reporting (`--timings` / `SHOW_TIMINGS`)
- `scripts/`: the verification drivers listed below, the parameterized $5^7$ slice worker `scripts/exhaustive_5_7/run_slice.g`, and the top-level driver `scripts/reproduce_all_outputs.sh`.

Running `bash scripts/reproduce_all_outputs.sh <OUTDIR>` from the repository root regenerates all 23 deterministic dataset files deposited on Zenodo (v2.2):

- Summary tables (4 `.txt` files): `all.txt`, `iso_classes.txt`, `iso_class_invariants.txt`, and `iso_summary.txt`
- Execution logs (19 `.log` files): `count_max_class_totals_p5.log`, `count_max_class_totals_p7.log`, and one `.log` file per each of the other 17 non-tabular verification scripts (`verify_extreme_groups_lean.log` for Lean 4, and `<script_stem>.log` for each GAP/Python script)

| Script | Engine | Scope and verified assertion | Deterministic output file |
| --- | --- | --- | --- |
| `scripts/verify_e5_stabilizers.g` | GAP | $125$ candidate stabilizers $T(k,j,b)$ of $E_5$ ($5$ classes, $f=521$) | `verify_e5_stabilizers.log` |
| `scripts/verify_e5_substitution.g` | GAP | Substitution group $\bmod\, x^7$ over $\mathbb{F}_5$ isomorphic to $E_5 \cong G(5,5)$ | `verify_e5_substitution.log` |
| `scripts/verify_5_7_consistency_and_types.g` | GAP | $625$ consistent $\alpha$ tuples; $42$/$3$/$25$ Type I--III class split | `verify_5_7_consistency_and_types.log` |
| `scripts/verify_5_7_anupq_completeness.g` | GAP+ANUPQ | All $70$ ANUPQ $5^7$ descendants of $E_5$ fit $G(\alpha)$ | `verify_5_7_anupq_completeness.log` |
| `scripts/iso_orbits_classify.g` | GAP | Generates $70$ isomorphism classes and orbits at $5^7$ | `iso_classes.txt` |
| `scripts/iso_class_invariants.g` | GAP | $70$ classes, $\alpha_3$ constancy, exponent, derived length, $|Z|$, $|\operatorname{Aut}|$, $\#$cc | `iso_class_invariants.txt` |
| `scripts/exhaustive_5_7/run_slice.g` | GAP | Parameterized $5^7$ slice worker (`SLICE_REM=0..5`) | `all.txt` (merged `out0..5.txt`) |
| `scripts/iso_summary.py` | Python | Cross-validates $625$ tuples in `all.txt` against `iso_classes.txt` | `iso_summary.txt` |
| `scripts/verify_5_7_stabilizer_criterion.g` | GAP | Commutator/power laws and $|S_k| = 125$ criterion across $625$ tuples | `verify_5_7_stabilizer_criterion.log` |
| `scripts/verify_5_7_fixed_point_layers.g` | GAP | $f(G, S_{k_0}) = 13{,}021$ and fixed-point layers across $375$ tuples | `verify_5_7_fixed_point_layers.log` |
| `scripts/verify_5_7_extreme_tower.g` | GAP | Subdegrees, suborbit regularity, and normalizer-core towers on $24$ extreme classes | `verify_5_7_extreme_tower.log` |
| `scripts/classify_extreme_3_max_class.g` | GAP+ANUPQ | $3^3$ ($2$ extreme), $3^5$ ($3$ of $6$), $3^7$ ($0$ of $6$; $[P_1,P_4]=1$) | `classify_extreme_3_max_class.log` |
| `scripts/classify_extreme_5_5_to_5_9.g` | GAP+ANUPQ | Full $p=5$ spine ($5^3..5^9$: $2$, $1$ cap, $24$, $0$ of $141$) | `classify_extreme_5_5_to_5_9.log` |
| `scripts/classify_extreme_7_7_and_7_9.g` | GAP+ANUPQ | $35$ of $154$ at $7^7$; $3{,}677$ of $3{,}677$ `VerifyExtremeTower` checks at $7^9$ | `classify_extreme_7_7_and_7_9.log` |
| `scripts/verify_extreme_7_9.g` | GAP+ANUPQ | Certificate for $\rho=2$ group at $7^9$ (order-$7^7$ descendant $15$ of `g6` below `KLGpc(7,5)`) | `verify_extreme_7_9.log` |
| `scripts/check_capable_extreme_7_9.g` | GAP+ANUPQ | $0$ of $20$ capable $7^9$ groups in $\mathcal{B}_4$ are extreme | `check_capable_extreme_7_9.log` |
| `scripts/count_max_class_totals.g` | GAP+ANUPQ | Total maximal-class counts ($p=5$ up to $5^7$: $99$; $p=7$ up to $7^8$: $1{,}988$) | `count_max_class_totals_p5.log`, `count_max_class_totals_p7.log` |
| `scripts/branch_depth_extreme.g` | GAP+ANUPQ | Branch $\mathcal{B}_4$ census and depth audit for $p=3,5,7$ | `branch_depth_extreme.log` |
| `scripts/verify_mod_p_obstruction_anupq.g` | GAP+ANUPQ | $G(11,3..11)$ extreme; $G(5,5)$ $18$ ($1$ cap); $G(7,7)$ $472$ ($0$ cap); $G(11,11), G(13,13)$ $0$ cap | `verify_mod_p_obstruction_anupq.log` |
| `scripts/verify_auxiliary_assertions.g` | GAP+ANUPQ | Affine groups, $E_5$ lattice, Types II--III, $9$ Type-I reps, `d7[85]` ($409$), $W$ basis | `verify_auxiliary_assertions.log` |
| `scripts/verify_jacobi_witt_factorizations.py` | SymPy | Symbolic Vergne--Jacobi, mod-$p$ obstructions ($p$-adic poles), derivation system, $m=p+2, p+4$ ($p \le 47$) | `verify_jacobi_witt_factorizations.log` |
| `scripts/verify_extreme_groups.lean` | Lean 4 | $43$ standalone formal theorems plus `#print axioms` checks | `verify_extreme_groups_lean.log` |

---

## 2. Lean 4 vs. GAP/ANUPQ and SymPy Verification Map

### Division of Verification Roles and Validity Above $c = p$

The standalone script `scripts/verify_extreme_groups.lean` compiles cleanly under Lean 4.36.0 without any `Mathlib` import. It verifies 43 public theorems (plus 3 private helper lemmas) together with explicit `#print axioms` certificates confirming zero `sorryAx` and only the standard constructive/classical axioms (`propext`, `Classical.choice`, `Quot.sound`).

Kernel type-checking eliminates algebraic transcription errors on parametric identities without replacing finite search engines for non-abelian descendant trees. Above class $p$, Lazard's correspondence no longer embeds the entire $p$-group into a Lie algebra, so the two verification engines cover complementary regimes:

- Lean 4 and SymPy (graded Lie-ring and modular cutoffs): Whenever $\ell(G) \ge 1$, the homogeneous Jacobi relations in $L = \bigoplus_{k=2}^m P_{k-1}/P_k$ follow directly from the Hall--Witt identity in $G$. Lean 4's ring-arithmetic certificates over $\mathbb{Z}$ and $\mathbb{Z}[k,\lambda]$ therefore certify the non-existence cutoffs for $m \ge p+2$ ($p \ge 11$) and $m = p+4$ ($p \ge 5$) despite $c \ge p$.
- GAP 4 and ANUPQ ($p$-quotient collection at $5^7$ and $7^9$): Constructing the maximal-class descendants at $5^7$ and $7^9$ and certifying non-trivial $p$-th powers in $P_1$ sit in the non-linear $p$-quotient regime requiring ANUPQ's full power-commutator collection.

### Mapping of All 43 Lean 4 Theorems to GAP/ANUPQ and SymPy

| Mathematical scope | Lean 4 theorems (43 total) | GAP / ANUPQ / SymPy counterpart |
| --- | --- | --- |
| Affine chain-ring class and strict CKNP dichotomy | `affine_maximal_class_iff_n_eq_2`, `extreme_strict_ineq_iff_eq` | `verify_auxiliary_assertions.g` (Check 1: $\mathbb{Z}/p^n\mathbb{Z}$, $\mathbb{F}_p[y]/(y^n)$) |
| CKNP block sizes, layer sum, and quotient step | `pow_odd_succ`, `extremeLayerSum_identity`, `extremeLayerSum_rec`, `quotient_extremality_step`, `block_orbit_size_sum`, `transversal_geom_sum` | `verify_5_7_extreme_tower.g`, `verify_extreme_7_9.g` |
| Suborbit deficit and conjugate-layer partition counts | `layer_deficit_term_nonneg_and_zero_iff`, `concrete_layer_partition_counts` | `verify_auxiliary_assertions.g`, `verify_mod_p_obstruction_anupq.g` |
| Positive Witt brackets and $\ell(G) \ge 1$ triangular system | `witt_skew`, `witt_derivation`, `witt_jacobi`, `cDiag_derivation`, `commutativity_degree_triangular`, `commutativity_degree_universal_diagonal`, `commutativity_degree_cCoeff` | `verify_jacobi_witt_factorizations.py` (Checks 1, 4) |
| $\mathfrak{m}_2$-branch ($\mu_3 = 0$) stability and weight-12 Vergne--Jacobi rigidity | `m2Branch_cDiag_const`, `m2Branch_cCoeff_const`, `m2Branch_induction_step`, `jacobi_4_3_2_identity`, `weight_9_c72_factorization`, `jacobi_5_4_2_elimination`, `jacobi_5_4_3_elimination`, `vergne_weight_12_certificate`, `vergne_weight_12_vanishing` | `verify_jacobi_witt_factorizations.py` (Check 2) |
| Weight-$(p+2)$ mod-$p$ obstruction | `witt_top_weight_residue_certificate` | `verify_jacobi_witt_factorizations.py` (Checks 3, 5), `verify_mod_p_obstruction_anupq.g` |
| Order-$p^{p+4}$ cutoffs at $5^9$ and $7^{11}$ | `cutoff_p5_m9_certificate`, `cutoff_p5_m9_vanishing`, `cutoff_p7_m11_step1`, `cutoff_p7_m11_step2_branch1`, `cutoff_p7_m11_step2_branch2`, `cutoff_p7_m11_certificate`, `cutoff_p7_m11_vanishing` | `classify_extreme_5_5_to_5_9.g` ($141$ groups at $5^9$), `verify_jacobi_witt_factorizations.py` ($p \le 47$) |
| Order-$5^7$ Hall--Witt relations and tilted stabilizer $S_{k_0}$ | `consistency_5_7_relations`, `order_125_criterion_identity_mod`, `order_125_criterion_identity`, `order_125_criterion_mod5`, `order_125_unique_k0_mod5` | `verify_5_7_consistency_and_types.g`, `verify_5_7_stabilizer_criterion.g` ($625$ tuples) |
| Order-$7^9$ Hall--Petrescu, $\rho$-families, and $k_0$ congruence | `hall_petrescu_exponent_sums_5_and_7`, `order_7_9_congruence_invertible`, `order_2401_criterion_identity`, `order_2401_criterion_mod7` | `classify_extreme_7_7_and_7_9.g`, `verify_auxiliary_assertions.g` |

### Cleared-Denominator Residue Certificate

As an example of the polynomial certification above, `witt_top_weight_residue_certificate` proves over $\mathbb{Z}[k,\lambda]$ the identity:

```text
(wittNum(k) - 5 * wittDen(k)) * lam^2 = (2*k - 1) * (10*k^3 - 65*k^2 + 151*k - 132) * lam^2
```

Combining this certificate with the symbolic general-$(j,k)$ rational reductions for $\hat{L}_j$, $L_{k,3}$, and $\mu_k^{\mathrm{Witt}}$ in `verify_jacobi_witt_factorizations.py`, Wilson's theorem, and $\gcd(\mathrm{wittDen}(k), 2k-1) = 1$ yields $R_{k,3} \equiv 5\lambda^2 \pmod{p}$ at $p = 2k-1 \ge 11$.

---

## 3. Result-by-Result Verification and Provenance Audit

| Mathematical result / dataset | Provenance | Basis and independent machine checks |
| --- | --- | --- |
| Normalizer--intersection tower & suborbit rigidity | Reconstructed (1982) + Lean 4 + GAP | 1982 notes/report + CKNP Thm. 1E + Wielandt; Lean 4 sums; GAP ($5^7, 7^9$) |
| Inductive quotient extremality | Deductive + Lean 4 + GAP | Normalizer tower + modular law; Lean 4 step; GAP ($5^7, 7^9$) |
| Maximal-class normal lattice & $\mu_3 \ne 0$ / centralizer obstructions | Deductive (+ GAP) | Normal lattice + suborbit rigidity; cross-checked in GAP ($5^7, 7^7$) |
| Positive Witt $G(p,m)$ extremality ($3 \le m \le p$) & $\mathcal{B}_4$ confinement | Deductive + GAP/ANUPQ | Lazard--Witt proof + GAP check ($p=5,7,11$); ANUPQ $\mathcal{B}_4$ audit |
| $\ell(G) \ge 1$ and universal derivation system | Deductive + Lean 4 + SymPy | Hall--Witt triangular system; Lean 4 + SymPy verified |
| Weight-12 Vergne--Jacobi dichotomy & weight-$(p+2)$ mod-$p$ obstruction | Deductive + Lean 4 + SymPy + ANUPQ | Explicit Jacobi algebra + Wilson mod-$p$ obstruction; Lean 4 + SymPy; ANUPQ check |
| Cutoffs at $m \ge p+4$ ($p \ge 3$) and $m \ge p+2$ ($p \ge 11$) | Deductive + Lean 4 + SymPy + ANUPQ | Blackburn + cutoffs; Lean 4 ($5^9, 7^{11}$) + SymPy ($p \le 47$) + GAP ($3^7, 5^9, 7^{10}$) |
| Extreme stabilizers of $E_5$ ($125$ subgroups, $5$ classes) | Deductive + GAP | Conjugation normal form + `verify_e5_stabilizers.g` |
| Order-$5^7$ parametric confluence & stabilizer order-$125$ criterion | Deductive + Lean 4 + GAP/ANUPQ | Hall--Witt / Hall--Petrescu; Lean 4 + `verify_5_7_stabilizer_criterion.g` ($625$ tuples) + ANUPQ |
| Order-$5^7$ fixed-point layers & complete $24$-class classification | Deductive + GAP | Fixed-point layer proof + obstructions; $375$ extreme tuples in GAP |
| Order-$5^7$ invariant & $\alpha_3$ partition table (`iso_classes.txt`, `iso_summary.txt`) | Deterministic GAP/Py | `iso_orbits_classify.g`, `iso_class_invariants.g`, `iso_summary.py` |
| Order-$7^9$ normalizer tower, family selection, & $3{,}677$-class classification | Deductive + ANUPQ + Lean 4 | Hall--Petrescu + $7^9$ tower + ANUPQ ($7^7..7^9$, $3{,}677$ `VerifyExtremeTower`) + Lean 4 |
| Branch $\mathcal{B}_4$ census for $p = 3, 5, 7$ | Deterministic GAP/ANUPQ | `branch_depth_extreme.g`, `classify_extreme_3/5/7`, `check_capable_extreme_7_9.g` |
| Complete odd-order spectrum ($3 \le m \le p+2$ for $p \in \{3,5,7\}$; $3 \le m \le p$ for $p \ge 11$) | Deductive + ANUPQ + SymPy + Lean 4 | Witt $G(p,m)$ + cutoffs + $p = 3, 5, 7$ threshold classifications |

---

## 4. GAP / ANUPQ Implementation Conventions and Output Concordance

### GAP `PcGroup` and Witt Lie Algebra Conventions

- Standard maximal-class weighted presentations: For ANUPQ weighted $p$-quotient `PcGroup` presentations constructed from `ExtraspecialGroup(p^3, p)` (and for `PqWeightedPresentation(G, p)` whenever the input generators satisfy $x_1 \notin P_1$ and $x_2 \in P_1 \setminus P_2$), `x := Pcgs(G)` satisfies $x_1 \notin P_1$, $x_2 \in P_1 \setminus P_2$, and $[x_k, x_1] = x_{k+1}$ for $2 \le k \le m-1$, with $P_1$ returned by `TwoStepCentralizer(G)` in `lib/extreme_lib.g` ($m \ge 4$).
- Non-aligned presentations: By contrast, `KLGpc(p, m)` uses the matrix-exponential basis $g_i = \exp(u_i)$ directly (so $[g_k, g_1] \equiv g_{k+1}^{k-1} \pmod{P_{k+1}}$ with BCH tails), and generic `IsomorphismPcGroup` presentations need not respect $P_1$.
- Divided-power Witt basis in GAP: In GAP's modular Lie algebra package (`SimpleLieAlgebra("W", [1], GF(p))`) with divided-power basis $b_1, \dots, b_p$, `scripts/verify_auxiliary_assertions.g` verifies (for $p = 7, 11$) that setting
  $$u_i := -(i+1)!\, b_{i+2} \qquad (1 \le i \le p-2)$$
  produces the bracket $[u_i, u_j] = (i-j)u_{i+j}$ for $i+j \le p-2$.

### ANUPQ Descendant Index Concordance

- Capability predicate: On all coclass-1 chains computed for $p \in \{3, 5, 7\}$, capability in ANUPQ's `CapableDescendants` sense (lower $p$-central class $c+1$) coincides with capability in $\mathcal{T}(p)$.
- Coclass-1 mainline notation: Both the accompanying paper and the scripts (`scripts/branch_depth_extreme.g`, `scripts/check_capable_extreme_7_9.g`) write $M_r$ for the unique capable mainline group of order $p^r$ in $\mathcal{T}(p)$ (written $S_r$ in Dietrich 2010), avoiding any clash with the tilted stabilizer $S_k$.
- Order $5^7$ descendants of $E_5$: The unique capable extreme class at $5^7$ is ANUPQ descendant index `d7[60]`, which has $33$ immediate maximal-class descendants at order $5^8$ (all terminal).
- Nine canonical Type-I-only extreme presentations at $5^7$: Of the $24$ extreme classes at order $5^7$, $15$ admit Type IV presentations ($\delta \equiv 0 \pmod{5}$) while $9$ contain only Type I presentations ($\delta = \alpha_2 + \alpha_6 \not\equiv 0 \pmod{5}$). In `scripts/verify_auxiliary_assertions.g`, the 9 canonical representatives are:
  - `(0, 1, 2, 4, r, 0)` for $r \in \{0, 2, 3\}$
  - `(0, 2, 3, 3, r, 2)` for $r \in \{0, 1, 2\}$
  - `(0, 3, 4, 2, r, 4)` for $r \in \{0, 1, 2\}$
  all satisfying $\delta \not\equiv 0 \pmod{5}$ and unique tilt $k_0 = 3 \pmod{5}$.
- Order $7^7$ children of the unique capable order-$7^6$ parent `g6`: In `scripts/classify_extreme_7_7_and_7_9.g`, the capable ANUPQ child indices below `g6` partition by family $\rho \equiv \mu_3 \pmod{7}$ as follows:
  - $\rho = 0$ ($70$ total, $0$ extreme): capable children `d7[15, 29, 57]` ($770$ total / $19$ capable at $7^8$)
  - $\rho = 1$ ($14$ total, $0$ extreme): capable child `d7[1]` ($63$ total / $2$ capable at $7^8$)
  - $\rho = 2$ ($14$ total, $7$ extreme): capable child `d7[141]` ($63$ total / $2$ capable at $7^8$; $66 + 343 = 409$ extreme at $7^9$)
  - $\rho = 3$ ($14$ total, $7$ extreme): capable child `d7[127]` ($63$ total / $2$ capable at $7^8$; $66 + 343 = 409$ extreme at $7^9$)
  - $\rho = 4$ ($14$ total, $7$ extreme): capable child `d7[113]` ($63$ total / $2$ capable at $7^8$; $458 + 2{,}401 = 2{,}859$ extreme at $7^9$)
  - $\rho = 5$ ($14$ total, $7$ extreme): capable child `d7[99]` ($\cong G(7,7)$; $472$ terminal children at $7^8$; verified independently in `verify_mod_p_obstruction_anupq.g`)
  - $\rho = 6$ ($14$ total, $7$ extreme): capable child `d7[85]` ($63$ total / $2$ capable at $7^8$; all $409$ descendants at $7^9$ fail $[P_1, P_6] = 1$, verified in `verify_auxiliary_assertions.g`)
- Order $7^9$ tower checks: In `scripts/classify_extreme_7_7_and_7_9.g`, `VerifyExtremeTower` checks normalizer orders, trivial cores, and pairwise transversal intersections across all $3{,}677$ descendants in families $\rho \in \{2, 3, 4\}$, while `UltraFastF` directly evaluates $f = 5{,}044{,}201$ on the first descendant `d9[1]` of each of the six capable $7^8$ branches.
