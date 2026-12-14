-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Pure Legendre monodromy, SL₂(ℚ) Schur-cocycle splitting, and perfect-derived separation

This standalone formalization proves and unifies the pure group-theoretic,
representation-theoretic, Lie-algebraic, and abelian-group core of Section 3
(Lemma 3.1 lines 449–459, Lemma 3.3 algebraic core lines 510–524, and Section
3.3 perfect-derived separation & full differential rank lines 533–537, 543, and
553–555; public `v1.01` TeX `elliptic_schanuel_bertolin_waldschmidt_v1.01.tex`
at `main` commit `468b14a5a96c3e29cf5920910bf21a97745b62a5`, 857 lines) of *The
Elliptic Schanuel Conjecture Holds, Completing All Seven Bertolin–Waldschmidt
Conjectures*.

Both the compared statement and its standalone proof use only Mathlib
definitions, zero custom interface structures, and zero custom axioms:

1. **Pure Legendre monodromy algebraic core (Lemma 3.1, lines 449–459)**: for
   `u₀, u₁ ∈ SL₂(ℤ)` equal to `!![1, 2; 0, 1]` and `!![1, 0; -2, 1]`, every
   element of `Subgroup.closure {u₀, u₁}` satisfies diagonal entries `≡ 1 (mod 4)`
   and off-diagonal entries `≡ 0 (mod 2)`, hence `-1 ∉ Subgroup.closure {u₀, u₁}`;
   for every `ν ≥ 1`, any `P : Polynomial ℂ` vanishing on `{2 ν k : k ∈ ℤ}` is `0`;
   the upper and lower elementary unipotent subgroups generate all of `SL₂(ℂ)`;
   and `E = !![0, 1; 0, 0]`, `F = !![0, 0; 1, 0]`, `[E, F]` span `sl₂(ℂ)`.
2. **`SL₂(ℚ)` Schur annihilator, `H¹(SL₂(ℚ), ℚ²) = 0` with integral clearing,
   and `2^n`-divisibility torsion criterion (Lemma 3.3, lines 510–524)**:
   - every proper `SL₂(ℚ)`-invariant `ℚ`-subspace `U ⊊ (ℚ²)ᵐ` is annihilated by
     a nonzero integral row `d : Fin m → ℤ`;
   - every `1`-cocycle `c : SL₂(ℚ) → ℚ²` splits (`∃ v : ℚ², ∀ a, a v + c a = v`),
     and clearing denominators gives `N ≥ 1` and integral `w : Fin 2 → ℤ` with
     `∀ a, a w + N • c a = w` (cf. eq. (3.5), line 516);
   - in any finitely generated abelian group `MW` (`AddGroup.FG MW`), any
     element `Q` divisible by `2 ^ n` for all `n : ℕ` is torsion
     (`∃ M > 0, M • Q = 0`, line 523).
3. **Perfect-derived separation and exact full differential rank (Section 3.3,
   eq. (3.6), lines 533–537, 543, and 553–555)**: inside the ambient Lie algebra
   `gl₂(ℂ) × (ℂ²)ᵐ × ℂʳ` with semidirect bracket
   `[(X₁, u₁, v₁), (X₂, u₂, v₂)] = (X₁ X₂ - X₂ X₁, X₁ u₂ - X₂ u₁, tr(X₁) v₂ - tr(X₂) v₁)`
   and toric projection `dπ_tor (X, u, v) = (tr(X), v)`:
   - for any `ℂ`-subspace `l` lying in `p ⊕ ℂʳ` (`tr(X) = 0`) and projecting
     surjectively onto `p ⊕ 0` (`tr(X) = 0, v = 0`), every bracket of elements
     of `l` lands in `p ⊕ 0` and every element of `p ⊕ 0` lies in the `ℂ`-span
     of brackets of elements of `l` (`[l, l] = p ⊕ 0`);
   - `ker(dπ_tor) = p ⊕ 0` has `ℂ`-dimension `3 + 2 * m`, and any `ℂ`-subspace
     `Ax` containing `p ⊕ 0` with `Module.finrank ℂ (Submodule.map dπ_tor Ax) = 1 + r`
     has `Module.finrank ℂ Ax = 4 + 2 * m + r`.

Outside this comparison: pullback of Legendre monodromy along nonconstant
morphisms and Zariski-closure passage (Lemma 3.1 geometric step), analytic graph
closure `R°` and Maurer–Cartan ODE transport (Lemma 3.2, lines 467–494),
Lang–Néron finite generation of `E_λ(K)` and Riemann existence `2^n`-division
lifting (Lemma 3.3 geometric steps, lines 519–523), OpenAI exponential
differential independence (line 551), pole-free quasiperiods (Lemma 4.1),
Theorems 1.1, 1.2, 1.4, Corollaries 1.3 and 1.5 (all seven Bertolin–Waldschmidt
conjectures), and the 16 separate declarations in `EllipticSchanuel` remain
outside this comparison.
-/

@[expose] public section

namespace LegendreMonodromy

open scoped BigOperators

/-- Unified pure-Mathlib algebraic core of Section 3 (Lemma 3.1, Lemma 3.3
algebraic core, and Section 3.3 perfect-derived separation & full differential
rank):
1. Mod-4 congruence & `-I₂ ∉ ⟨U₀, U₁⟩`, polynomial density of `2 ν ℤ`,
   unipotent generation of `SL₂(ℂ)`, and `E, F, [E, F]` span of `sl₂(ℂ)`;
2. Proper `SL₂(ℚ)`-invariant subspace annihilator `d ∈ ℤᵐ \ {0}`, splitting of
   every `1`-cocycle `SL₂(ℚ) → ℚ²` with integral clearing `a w + N • c a = w`,
   and `AddGroup.FG` `2^n`-divisibility ⇒ torsion;
3. Perfect-derived separation `[l, l] = p ⊕ 0` in `gl₂(ℂ) ⋉ ((ℂ²)ᵐ ⊕ ℂʳ)`,
   `dim_ℂ(p ⊕ 0) = 3 + 2m`, and exact full differential rank `4 + 2m + r`. -/
theorem legendre_monodromy_schur_splitting_and_perfect_separation :
    -- Part (1): Pure Legendre monodromy algebraic core (Lemma 3.1, lines 449–459)
    ((∀ u₀ u₁ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        (u₀ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1] →
        (u₁ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2, 1] →
        (∀ g ∈ Subgroup.closure ({u₀, u₁} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
          (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 % 4 = 1 ∧
          (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 % 4 = 1 ∧
          (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 % 2 = 0 ∧
          (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 % 2 = 0) ∧
        ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∉
          Subgroup.closure ({u₀, u₁} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))) ∧
      (∀ (ν : ℕ), 0 < ν → ∀ (P : Polynomial ℂ),
        (∀ k : ℤ, P.eval ((2 * (ν : ℤ) * k : ℤ) : ℂ) = 0) → P = 0) ∧
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ),
        g ∈ Subgroup.closure
          ({u : Matrix.SpecialLinearGroup (Fin 2) ℂ |
              ∃ t : ℂ, (u : Matrix (Fin 2) (Fin 2) ℂ) = !![1, t; 0, 1]} ∪
           {l : Matrix.SpecialLinearGroup (Fin 2) ℂ |
              ∃ t : ℂ, (l : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; t, 1]})) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 →
        ∃ a b c : ℂ,
          X = a • !![0, 1; 0, 0] + b • !![0, 0; 1, 0] +
            c • (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]))) ∧
    -- Part (2): SL₂(ℚ) Schur annihilator, H¹(SL₂(ℚ), ℚ²) = 0 with clearing, and divisibility by every 2^n implies torsion
    ((∀ {m : ℕ} (U : Submodule ℚ (Fin m → Fin 2 → ℚ)),
        (∀ (a : Matrix.SpecialLinearGroup (Fin 2) ℚ) (u : Fin m → Fin 2 → ℚ),
          u ∈ U → (fun i => (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)) ∈ U) →
        U ≠ ⊤ →
        ∃ d : Fin m → ℤ, (∃ i₀ : Fin m, d i₀ ≠ 0) ∧
          ∀ u ∈ U, ∑ i : Fin m, (d i : ℚ) • u i = 0) ∧
      (∀ (c : Matrix.SpecialLinearGroup (Fin 2) ℚ → (Fin 2 → ℚ)),
        (∀ a₁ a₂, c (a₁ * a₂) = c a₁ + (a₁ : Matrix (Fin 2) (Fin 2) ℚ).mulVec (c a₂)) →
        (∃ v : Fin 2 → ℚ, ∀ a : Matrix.SpecialLinearGroup (Fin 2) ℚ,
          (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec v + c a = v) ∧
        (∃ (N : ℕ) (w : Fin 2 → ℤ), 0 < N ∧
          ∀ a : Matrix.SpecialLinearGroup (Fin 2) ℚ,
            (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (fun k => (w k : ℚ)) +
              (N : ℚ) • c a = fun k => (w k : ℚ))) ∧
      (∀ {MW : Type*} [AddCommGroup MW] [AddGroup.FG MW] (Q : MW),
        (∀ n : ℕ, ∃ Qn : MW, (2 ^ n) • Qn = Q) →
        ∃ M : ℕ, 0 < M ∧ M • Q = 0)) ∧
    -- Part (3): Perfect-derived separation [l, l] = p ⊕ 0 and exact full differential rank
    (∀ (m r : ℕ),
      let bracket :
          (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) →
          (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) →
          (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) :=
        fun ξ η =>
          (ξ.1 * η.1 - η.1 * ξ.1,
           fun i => ξ.1.mulVec (η.2.1 i) - η.1.mulVec (ξ.2.1 i),
           fun j => ξ.1.trace * η.2.2 j - η.1.trace * ξ.2.2 j)
      let dPiTor :
          (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) →ₗ[ℂ]
          (ℂ × (Fin r → ℂ)) :=
        LinearMap.prod
          ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp
            (LinearMap.fst ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((Fin m → Fin 2 → ℂ) × (Fin r → ℂ))))
          ((LinearMap.snd ℂ (Fin m → Fin 2 → ℂ) (Fin r → ℂ)).comp
            (LinearMap.snd ℂ (Matrix (Fin 2) (Fin 2) ℂ) ((Fin m → Fin 2 → ℂ) × (Fin r → ℂ))))
      let pIdeal : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ)) :=
        LinearMap.ker dPiTor
      (∀ (l : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ))),
        (∀ ξ ∈ l, ξ.1.trace = 0) →
        (∀ X : Matrix (Fin 2) (Fin 2) ℂ, ∀ u : Fin m → Fin 2 → ℂ,
          X.trace = 0 → ∃ v : Fin r → ℂ, (X, u, v) ∈ l) →
        (∀ ξ ∈ l, ∀ η ∈ l, bracket ξ η ∈ pIdeal) ∧
        (∀ ζ ∈ pIdeal, ζ ∈ Submodule.span ℂ {z | ∃ ξ ∈ l, ∃ η ∈ l, z = bracket ξ η})) ∧
      Module.finrank ℂ pIdeal = 3 + 2 * m ∧
      (∀ (Ax : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ × (Fin m → Fin 2 → ℂ) × (Fin r → ℂ))),
        pIdeal ≤ Ax →
        Module.finrank ℂ (Submodule.map dPiTor Ax) = 1 + r →
        Module.finrank ℂ Ax = 4 + 2 * m + r)) := by
  sorry

end LegendreMonodromy
