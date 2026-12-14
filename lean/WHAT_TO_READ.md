# Reading the pure Legendre monodromy, SL₂(ℚ) Schur-cocycle splitting, and perfect-derived separation theorem

[LegendreMonodromy.legendre_monodromy_schur_splitting_and_perfect_separation](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the pure group-theoretic, representation-theoretic, Lie-algebraic, and abelian-group core of Section 3 in [*The Elliptic Schanuel Conjecture Holds, Completing All Seven Bertolin–Waldschmidt Conjectures*](https://doi.org/10.5281/zenodo.25150874) (also posted on [Hexagon](https://hexagonmath.org/2612.01656)). See the [public v1.01 source](https://github.com/david44hello/paper_elliptic-schanuel-conjecture-bertolin-waldschmidt/blob/468b14a5a96c3e29cf5920910bf21a97745b62a5/elliptic_schanuel_bertolin_waldschmidt_v1.01.tex), lines 449–459 (Lemma 3.1 algebraic core), lines 510–524 (Lemma 3.3 algebraic core), and lines 533–537, 543, and 553–555 (Section 3.3 perfect-derived separation and exact full differential rank).

## Setting and Mathlib primitives

Both the compared statement and the proof use zero custom definitions, zero custom interface structures, and zero custom axioms: every concept is taken directly from Mathlib (`Matrix.SpecialLinearGroup`, `Subgroup.closure`, `Polynomial`, `Matrix.trace`, `LinearMap.ker`, `Module.finrank`, and `AddGroup.FG`).

## Structure of the theorem

The single compared theorem proves three coupled algebraic parts:

1. **Pure Legendre monodromy algebraic core (Lemma 3.1, lines 449–459).**
   - For `u₀ = !![1, 2; 0, 1]` and `u₁ = !![1, 0; -2, 1]` in `SL₂(ℤ)`, the subgroup `{g ∈ SL₂(ℤ) : g₀₀ ≡ g₁₁ ≡ 1 (mod 4), g₀₁ ≡ g₁₀ ≡ 0 (mod 2)}` contains `u₀` and `u₁`, hence contains `Subgroup.closure {u₀, u₁}`, while `-1` has diagonal `-1 % 4 = 3 ≠ 1`, proving `-1 ∉ Subgroup.closure {u₀, u₁}` (without claiming index two in `Γ(2)`).
   - For every integer `ν ≥ 1`, any polynomial `P : Polynomial ℂ` vanishing on the infinite set `{2 ν k : k ∈ ℤ}` is identically `0`.
   - Every element of `SL₂(ℂ)` factors as a product of upper and lower elementary unipotent matrices `!![1, t; 0, 1]` and `!![1, 0; t, 1]`.
   - Every traceless `2 × 2` complex matrix lies in the `ℂ`-span of `E = !![0, 1; 0, 0]`, `F = !![0, 0; 1, 0]`, and `[E, F] = E F - F E`.
2. **`SL₂(ℚ)` Schur annihilator, cocycle splitting, and `2^n`-divisibility torsion criterion (Lemma 3.3 algebraic core, lines 510–524).**
   - Using elementary matrices in `SL₂(ℚ)`, any proper `SL₂(ℚ)`-invariant `ℚ`-subspace `U ⊊ (ℚ²)ᵐ` is annihilated by a nonzero integral row `d : Fin m → ℤ`.
   - For any `1`-cocycle `c : SL₂(ℚ) → ℚ²`, centrality of `-I₂ ∈ SL₂(ℚ)` forces `v = (1/2) c(-I₂)` to split `c` (`a v + c(a) = v` for all `a ∈ SL₂(ℚ)`), and clearing the denominators of `v` gives `N > 0` and integral `w : Fin 2 → ℤ` satisfying the cleared rational cocycle identity `a w + N • c(a) = w` (cf. eq. (3.5), line 516; the geometric identification of that cocycle remains outside scope).
   - In any finitely generated abelian group `MW` (`AddGroup.FG MW`), quotienting by `Submodule.torsion ℤ MW` yields a free finite-rank `ℤ`-module in which no nonzero element is divisible by `2 ^ n` for all `n : ℕ`; hence divisibility by every `2 ^ n` implies torsion (`∃ M > 0, M • Q = 0`, line 523).
3. **Perfect-derived separation and exact full differential rank (Section 3.3, eq. (3.6), lines 533–537, 543, and 553–555).**
   - Inside `gl₂(ℂ) × (ℂ²)ᵐ × ℂʳ` with semidirect bracket `[(X₁, u₁, v₁), (X₂, u₂, v₂)] = (X₁ X₂ - X₂ X₁, X₁ u₂ - X₂ u₁, tr(X₁) v₂ - tr(X₂) v₁)` and `dPiTor (X, u, v) = (tr(X), v)` (`pIdeal = ker dPiTor`), assuming `tr(X) = 0` on a `ℂ`-subspace `l` and surjective projection of `l` onto `pIdeal` (lines 145–150 of `RegistryChallenge.lean`), the `ℂ`-span of brackets `[l, l]` equals `pIdeal` (using the `sl₂`-weights of `H = [E, F]`).
   - `pIdeal ≃ₗ[ℂ] (Fin 3 → ℂ) × (Fin m → Fin 2 → ℂ)` yields `Module.finrank ℂ pIdeal = 3 + 2m`, and taking `pIdeal ≤ Ax` and `Module.finrank ℂ (Submodule.map dPiTor Ax) = 1 + r` as inputs (lines 152–155) gives `Module.finrank ℂ Ax = 4 + 2m + r` by rank-nullity.

## Scope boundary and supporting library

This comparison covers the pure algebraic core of Section 3 (lines 449–459, 510–524, 533–537, 543, and 553–555). Index-2 membership in `Γ(2)`, geometric monodromy pullback and Zariski-closure passage (Lemma 3.1), analytic graph closure `R°` and Maurer–Cartan ODE transport (Lemma 3.2, lines 467–494), the geometric identification of the cocycle at line 516, Lang–Néron finite generation of `E_λ(K)` and Riemann existence `2^n`-division lifting (lines 519–523), exponential differential independence (line 551), pole-free quasiperiods (Lemma 4.1), and Theorems 1.1, 1.2, 1.4 and Corollaries 1.3 and 1.5 (all seven Bertolin–Waldschmidt conjectures — none proved unconditionally in Lean) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the compared theorem plus 16 separate supporting declarations in `EllipticSchanuel`: 7 unconditional declarations (`C01`–`C04`, `C06`–`C07`, `C16`) and 9 conditional formal reductions (`C05`, `C08`–`C15`) parameterized by explicit external interfaces. The compared [proof](RegistrySolution.lean) imports only Mathlib and does not import `EllipticSchanuel`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 156) and is excluded from proof replay; the solution and supporting library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 16 proof modules (`EllipticSchanuel`, its 14 submodules, and `RegistrySolution`; 15 replayed modules and 1 confirmed declaration-free parent `EllipticSchanuel`). All 756 requested safe names (756 distinct safe names; 169 private) were covered with 0 missing and 0 skipped.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (31,668 declarations), `con-leche` (31,671 declarations), `con-ron` (31,671 declarations), and bundled NanoDa (33,269 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `EllipticSchanuel_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `80d6e84c3bb603151ca0f02af01332f12997c1d59fb08d7246c40cf469ed10e5` (31,671 declaration records, 198,400,531 bytes). Both versions of NanoDa reported 33,269 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`17` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
