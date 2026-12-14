/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.Basic
public import EllipticSchanuel.Defs.AmbientGroup
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Scoped Upstream Inputs and Explicit Local Geometric Bridges

No custom postulates exist in this project. All external results and
unformalized geometric-analytic bridges are represented transparently as explicit
Lean hypothesis structures parameterized by genuine Mathlib `OrientedLattice` data.

We explicitly separate:
1. **Cited external/companion inputs** (explicit named hypotheses):
   - `[Goe26B]` (companion preprint): Setting II moving-sheet subgroup-inclusion
     transfer (Thm. 1.1) and universal-extension quotient compatibility (Lem. 4.1).
   - `[Goe26C]` (companion preprint): fixed algebraic curve Split Semi-Abelian
     Schanuel (Thm. 1.1) and Split Semi-Elliptic Lindemann–Weierstrass (Cor. 1.4, BW Conj. 2.3).
   - `[OAI-Sch26]` (preprint): exponential differential independence (Thm. 1.5).
   - Classical published literature: Legendre monodromy matrices (`[Cle03, Ch. 2]`, Peters et al.,
     Stix), Riemann's existence theorem (`[SGA1, Exp. XII, Thm. 5.1]`), Lang–Néron finite
     generation modulo trace (`[Con06, Thm. 7.1]`), Weierstrass identities (`[DLMF §23.2, §23.10]`),
     and Bertolin–Waldschmidt (`[BW25, Prop. 3.3, Cor. 3.4, §5]`).
2. **Explicitly labeled local geometric/analytic bridges** of the paper whose scheme-theoretic
   or complex-analytic constructions are carried as conditional premises rather than claimed
   to follow from the cited sources alone.
-/

@[expose] public section

namespace EllipticSchanuel

/-- Standard Legendre monodromy matrix `U₀ = [[1, 2], [0, 1]] ∈ SL₂(ℤ)`. -/
def legendreU0 : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 2; 0, 1], by decide⟩

/-- Standard Legendre monodromy matrix `U₁ = [[1, 0], [-2, 1]] ∈ SL₂(ℤ)`. -/
def legendreU1 : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; -2, 1], by decide⟩

/-- The elliptic-translation group `SL₂(ℚ) ⋉ (ℚ²)ᵐ` (rational points of the Zariski closure
of the integral elliptic-translation monodromy group, omitting the toric factor). -/
@[ext]
structure EllipticTransGroup (m : ℕ) where
  a : Matrix.SpecialLinearGroup (Fin 2) ℚ
  b : Fin m → Fin 2 → ℚ

namespace EllipticTransGroup

variable {m : ℕ}

instance : One (EllipticTransGroup m) := ⟨⟨1, 0⟩⟩

instance : Mul (EllipticTransGroup m) where
  mul g h := ⟨g.a * h.a, fun i => g.b i + (g.a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (h.b i)⟩

instance : Inv (EllipticTransGroup m) where
  inv g :=
    ⟨g.a⁻¹, fun i =>
      -((g.a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec (g.b i)⟩

@[simp] lemma one_a : (1 : EllipticTransGroup m).a = 1 := rfl
@[simp] lemma one_b : (1 : EllipticTransGroup m).b = 0 := rfl
@[simp] lemma mul_a (g h : EllipticTransGroup m) : (g * h).a = g.a * h.a := rfl
@[simp] lemma mul_b (g h : EllipticTransGroup m) (i : Fin m) :
    (g * h).b i = g.b i + (g.a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (h.b i) := rfl

instance : Group (EllipticTransGroup m) where
  mul_assoc g h k := by
    ext : 1
    · exact mul_assoc g.a h.a k.a
    · funext i
      simp only [mul_b, mul_a, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, add_assoc]
  one_mul g := by
    ext : 1
    · exact one_mul g.a
    · funext i; simp [mul_b]
  mul_one g := by
    ext : 1
    · exact mul_one g.a
    · funext i; simp [mul_b]
  inv_mul_cancel g := by
    ext : 1
    · exact inv_mul_cancel g.a
    · funext i
      show -((g.a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec (g.b i) +
        ((g.a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec (g.b i) = 0
      exact neg_add_cancel _

end EllipticTransGroup

/-- **Classical Weierstrass identities** for a genuine Mathlib `OrientedLattice`:
Legendre's relation (`DLMF 23.2.14`), nonvanishing discriminant, CM algebraicity of `j(Ω)`,
and the CM quasiperiod relation (`[BW25, Prop. 3.3 & eq. (3.5)]`). -/
structure ClassicalWeierstrassFacts (E : OrientedLattice) where
  legendre_rel : E.η₁ * E.ω₂ - E.η₂ * E.ω₁ = theta
  disc_ne_zero : E.g₂ ^ 3 - 27 * E.g₃ ^ 2 ≠ 0
  cm_j_alg : E.isCM → E.jInv ∈ Qbar
  cm_quasiperiod_rel : E.isCM →
    ∃ γ : ℂ, IsAlgebraic E.fieldInv γ ∧
      E.η₂ = starRingEnd ℂ E.tau * E.η₁ + γ * E.ω₁

/-- **Conditional Geometric-Arithmetic Bridge for Lemma 3.3:**
Combines:
- `[Con06, Thm. 7.1]` + the paper's zero `K/ℂ`-trace deduction from nonconstant `λ`
  to give finite generation `AddGroup.FG MW` of the Mordell–Weil group `MW = E_λ(K)`;
- `[SGA1, Exp. XII, Thm. 5.1]` (published monograph) + the paper's fixed-path construction on
  the `[2^n]`-division cover: an integral fixed-path identity `g.a * w + N ∑ dᵢ g.bᵢ = w`
  (`w : Fin 2 → ℤ` integral, `N ≥ 1`, `d : Fin m → ℤ`) lifts the homotopy class `δ` to
  algebraic `2^n`-division sections `Q_n ∈ MW` with `2^n • Q_n = N ∑ dᵢ Pᵢ` for all `n : ℕ`.

Our Lean proofs derive from scratch: (a) `SL₂(ℚ)`-irreducibility & Schur annihilator
`d ∈ ℤᵐ \ {0}`, (b) `H¹(SL₂(ℚ), ℚ²) = 0` with integral denominator clearing `(N ≥ 1, w ∈ ℤ²)`,
and (c) `AddGroup.FG MW` + `∀ n, 2^n ∣ Q` ⇒ `Q` is torsion. -/
structure LangNeronBridge (m : ℕ) (L : Subgroup (EllipticTransGroup m)) where
  MW : Type
  [mwGroup : AddCommGroup MW]
  [mwFG : AddGroup.FG MW]
  sections : Fin m → MW
  sections_indep_mod_tors :
    ∀ (c : Fin m → ℤ), (∃ M : ℕ, 0 < M ∧ M • (∑ i : Fin m, c i • sections i) = 0) →
      ∀ i, c i = 0
  riemann_existence_2div :
    ∀ (d : Fin m → ℤ) (N : ℕ) (w : Fin 2 → ℤ),
      0 < N →
      (∀ g ∈ L, (g.a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (fun k => (w k : ℚ)) +
        (N : ℚ) • (∑ i : Fin m, (d i : ℚ) • g.b i) = (fun k => (w k : ℚ))) →
      ∀ n : ℕ, ∃ Qn : MW, (2 ^ n) • Qn = (N : ℤ) • (∑ i : Fin m, d i • sections i)

attribute [instance] LangNeronBridge.mwGroup LangNeronBridge.mwFG

/-- **Conditional Geometric Bridge for Theorem 1.1 Case B (`j(Ω) ∉ Qbar`, transcendental modulus):**
For a given genuine `OrientedLattice` with `E.jInv ∉ Qbar` and independent-rank inputs
`(t : Fin r → ℂ, p : Fin m → ℂ)` (`s' = r`, `n' = m`), packages the local geometric/analytic
objects constructed on the smooth affine locus `W` and graph closure `R°`.
Explicitly separates what is imported vs what is an open local geometric bridge of the paper:
- `D, jAlg, lAlg, Ax` and the inclusions `D ≤ Ax`, `l ≤ j`, `[j, j] ⊆ D`, `l ≤ p ⊕ ℂʳ`:
  combines `[Goe26B, Thm. 1.1 Setting II]` (companion preprint: germ & moving `λ`-tangent)
  with the paper's analytic graph closure `R°`, constant-rank theorem, and Zariski-closure
  adjoint extension.
- `L_mon` (rational points of the Zariski closure of the integral elliptic-translation monodromy),
  `L_mon_surj_SL2`, `L_mon_trans_subspace`, `lnBridge`, `full_L_implies_l_surj_p`:
  combines `[Cle03, Ch. 2]` / `[SGA1]` / `[Con06]` with the paper's pullback to `R°`,
  generic section independence, and characteristic-0 Lie surjection.
- `oai_projected_rank`: combines `[OAI-Sch26, Thm. 1.5]` (preprint: universal Kähler
  differential rank) with the paper's pointwise cotangent lift and block-matrix projection.
- `dim_Ax_le_trdeg`: standard dimension bound `dim_ℂ A_x ≤ dim W ≤ trdeg_Qbar K(ω₁, ω₂, η₁, η₂)`
  (adjoining the homothety scale can at most leave the original period-extended field at least as large).

Note: our Lean proofs derive from scratch `[l, l] ≤ Ax`, `L_mon = ⊤`, `[l, l] = p ⊕ 0`,
`ker(dπ_tor) = p ⊕ 0`, `finrank ℂ (p ⊕ 0) = 3 + 2m`, `finrank ℂ Ax = 4 + 2m + r`, and the
resulting transcendence degree bound. -/
structure VaryingJBridge (E : OrientedLattice) {r m : ℕ}
    (t : Fin r → ℂ) (p : Fin m → ℂ) where
  Ax : Submodule ℂ (AmbientLie ℂ m r)
  D : LieSubalgebra ℂ (AmbientLie ℂ m r)
  jAlg : LieSubalgebra ℂ (AmbientLie ℂ m r)
  lAlg : LieSubalgebra ℂ (AmbientLie ℂ m r)
  D_le_Ax : (D : Submodule ℂ (AmbientLie ℂ m r)) ≤ Ax
  l_le_j : lAlg ≤ jAlg
  j_comm_le_D : ∀ x ∈ jAlg, ∀ y ∈ jAlg, ⁅x, y⁆ ∈ D
  l_le_monodromyAmbient : lAlg ≤ monodromyAmbient ℂ m r
  L_mon : Subgroup (EllipticTransGroup m)
  L_mon_surj_SL2 :
    ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℚ, ∃ b, (⟨g, b⟩ : EllipticTransGroup m) ∈ L_mon
  L_mon_trans_subspace : ∀ u₁ u₂ : Fin m → Fin 2 → ℚ, ∀ c : ℚ,
    (⟨1, u₁⟩ : EllipticTransGroup m) ∈ L_mon →
    (⟨1, u₂⟩ : EllipticTransGroup m) ∈ L_mon →
    (⟨1, fun i => u₁ i + u₂ i⟩ : EllipticTransGroup m) ∈ L_mon ∧
    (⟨1, fun i => c • u₁ i⟩ : EllipticTransGroup m) ∈ L_mon
  lnBridge : LangNeronBridge m L_mon
  full_L_implies_l_surj_p :
    (∀ g : EllipticTransGroup m, g ∈ L_mon) →
    ∀ ξ ∈ perfectIdeal ℂ m r, ∃ η ∈ lAlg, prAb m r η = ξ
  oai_projected_rank :
    Module.finrank ℂ (Submodule.map (dPiTor m r).toLinearMap Ax) = 1 + r
  dim_Ax_le_trdeg :
    (Module.finrank ℂ Ax : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldKPer t p)

/-- **Conditional Bridge for Theorem 1.1 Case A (`j(Ω) ∈ Qbar`, algebraic modulus):**
For a given genuine `OrientedLattice` with `E.jInv ∈ Qbar` and independent-rank inputs
`(t : Fin s → ℂ, p : Fin n → ℂ)` (`s' = s`, `n' = n`), packages the fixed-curve conclusion
combining `[Goe26C, Thm. 1.1]` (companion preprint, fixed algebraic curve `E₀/Qbar`)
with the paper's homothety rescaling `Ω = h Ω₀` (`h` algebraic over `Qbar(g₂, g₃)`) and
Poincaré complete-reducibility generation step. -/
structure FixedJBridge (E : OrientedLattice) {s n : ℕ}
    (t : Fin s → ℂ) (p : Fin n → ℂ) where
  /-- Differential image subspace `A_x` on the normalized algebraic locus `W` (exact full rank). -/
  Ax_fixed_dim : ℕ
  Ax_fixed_rank_eq : Ax_fixed_dim = 2 * E.b + 2 * n + s
  trdeg_bound : ((s + 2 * E.b + 2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldKPer t p)

/-- **Conditional Universal-Extension Bridge for Lemma 4.1 (per curve `E`):**
Combines `[Goe26B, Lem. 4.1]` (companion preprint: quotient compatibility on
universal vector extensions) with the paper's half-period shifted local sections, triangular
de Rham action `dβ^♮(z, w) = (β z, β̄ w - γ(β) z)` (where `γ` depends ONLY on the curve `E`
and endomorphism `β`, with `γ(β) = 0` for `β ∈ ℤ`), and nonzero-support algebraicity. -/
structure QuasiperiodBridge (E : OrientedLattice) where
  /-- Per-curve off-diagonal de Rham endomorphism coefficient `γ(β)` algebraic over `Qbar(g₂, g₃)`. -/
  gamma : ℂ → ℂ
  gamma_alg : ∀ β : ℂ, β ∈ E.endRing → IsAlgebraic E.fieldInv (gamma β)
  gamma_int_zero : ∀ z : ℤ, gamma (z : ℂ) = 0
  /-- Quotient-compatibility second-coordinate equation for any `f : E^n → E`, `∑ βᵢ pᵢ = w* ∈ Ω`. -/
  quotient_second_coord :
    ∀ {n : ℕ} (p : Fin n → ℂ) (β : Fin n → ℂ) (wStar : ℂ),
      (∀ i, p i ∉ E.lattice) →
      (∀ i, β i ∈ E.endRing) →
      wStar ∈ E.lattice →
      (∑ i : Fin n, β i * p i) = wStar →
      ∃ (a : Fin n → ℂ) (kf : ℂ),
        (∀ i, β i ≠ 0 →
          IsAlgebraic (IntermediateField.adjoin E.fieldInv ({E.wp (p i)} : Set ℂ)) (a i)) ∧
        IsAlgebraic (IntermediateField.adjoin E.fieldInv
          {x | ∃ i, β i ≠ 0 ∧ x = E.wp (p i)}) kf ∧
        -E.quasiperiod wStar =
          (∑ i : Fin n, (starRingEnd ℂ (β i) * (-E.zeta (p i) + (if β i = 0 then 0 else a i)) -
            gamma (β i) * p i)) - kf

/-- **Conditional Elliptic-Algebra Bridge for Theorem 1.4 (`g₂, g₃ ∈ Qbar`, per curve `E`):**
Combines classical torsion algebraicity (`wp(p) ∈ Qbar` for `p ∈ (Ω ⊗ ℚ) \ Ω`), the paper's
proper-subvariety `x`-projection algebraic dependence in Theorem 1.4(1) Subcase A, and
`[BW25, Prop. 3.3 & Cor. 3.4]` + the paper's pole-difference nonconstancy of `Ξ_α` in
Theorem 1.4(2) Case II. -/
structure EllipticAlgebraBridge (E : OrientedLattice)
    (hg2 : E.g₂ ∈ Qbar) (hg3 : E.g₃ ∈ Qbar) where
  torsion_wp_alg :
    ∀ p : ℂ, p ∈ E.latticeQ → p ∉ E.lattice → E.wp p ∈ Qbar
  subcaseA_wp_alg_dep :
    ∀ {n m : ℕ} (p : Fin n → ℂ) (β : Fin n → ℂ),
      (∀ i, p i ∉ E.lattice) →
      (∀ i, β i ∈ E.endRing) →
      (∑ i : Fin n, β i * p i) ∈ E.lattice →
      (∀ i : Fin n, i.val < m → E.wp (p i) ∈ Qbar) →
      (∃ j : Fin n, m ≤ j.val ∧ β j ≠ 0) →
      ∃ j₀ : Fin n, m ≤ j₀.val ∧
        IsAlgebraic (IntermediateField.adjoin Qbar
          {x | ∃ j : Fin n, m ≤ j.val ∧ j ≠ j₀ ∧ x = E.wp (p j)}) (E.wp (p j₀))
  /-- For `α ∈ k \ (Aut(E_Ω) ∪ {0})` and `p, αp ∉ Ω`, there exist `β₂ ∈ Qbar` and a nonzero
  bivariate polynomial `G ∈ Qbar[X][Y]` (outer variable `Y`, inner variable `X`) vanishing at
  `(wp(p), Ξ_α(p))` whose leading `Y`-coefficient vanishing at `wp(p)` implies `wp(p) ∈ Qbar`
  and whose `Y = c₀` specialization in `Qbar[X]` is nonzero for every `c₀ ∈ Qbar`
  (reflecting nonconstancy of `Ξ_α` from uncancelled simple poles in `(α⁻¹ Ω) △ Ω ≠ ∅`). -/
  xi_alpha_minpoly :
    ∀ (α p : ℂ), α ∈ E.endField → α ≠ 0 → α ∉ E.autGroup →
      p ∉ E.lattice → α * p ∉ E.lattice →
      ∃ (β₂ : ℂ) (G : Polynomial (Polynomial Qbar)),
        β₂ ∈ Qbar ∧
        G ≠ 0 ∧
        (Polynomial.aeval (E.zeta (α * p) - starRingEnd ℂ α * E.zeta p - β₂ * p)
          (G.map (Polynomial.aeval (E.wp p)).toRingHom) = 0) ∧
        (Polynomial.aeval (E.wp p) G.leadingCoeff = 0 → E.wp p ∈ Qbar) ∧
        (∀ c₀ : Qbar, G.eval (Polynomial.C c₀) ≠ 0)

/-- **External Hypothesis (companion preprint `[Goe26C, Cor. 1.4]` — BW Conj. 2.3):**
Split Semi-Elliptic Lindemann–Weierstrass for a fixed algebraic lattice `g₂, g₃ ∈ Qbar`:
for `ℚ`-linearly independent `t₁,…,tₛ ∈ Qbar` and `k`-linearly independent `p₁,…,pₙ ∈ Qbar`,
every `pᵢ` automatically avoids the lattice `Ω` AND the `s + 2n` values
`e^{t_l}, wp(p_i), zeta(p_i)` are algebraically independent over `Qbar(ω₁, ω₂, η₁, η₂)`. -/
def SplitSemiEllipticLW (E : OrientedLattice) : Prop :=
  E.g₂ ∈ Qbar → E.g₃ ∈ Qbar →
  ∀ {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ),
    (∀ l, t l ∈ Qbar) → (∀ i, p i ∈ Qbar) →
    LinearIndependent ℚ t → LinearIndependent E.endField p →
    (∀ i, p i ∉ E.lattice) ∧
    AlgebraicIndependent (IntermediateField.adjoin Qbar ({E.ω₁, E.ω₂, E.η₁, E.η₂} : Set ℂ))
      (Sum.elim (fun l => Complex.exp (t l))
        (Sum.elim (fun i => E.wp (p i)) (fun i => E.zeta (p i))))

/-- Per-lattice scoped premise bundle for Theorem 1.1 on a given genuine `OrientedLattice`.
Scoped per lattice so there is no uninstantiated global quantification, and every cited
source vs local geometric bridge is transparently labeled above. -/
structure Theorem11Premises (E : OrientedLattice) where
  classicalWeierstrass : ClassicalWeierstrassFacts E
  fixedJ : E.jInv ∈ Qbar →
    ∀ {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ),
      (∀ i, p i ∉ E.lattice) → sPrime t = s → E.nPrime p = n →
      Nonempty (FixedJBridge E t p)
  varyingJ : E.jInv ∉ Qbar →
    ∀ {r m : ℕ} (t : Fin r → ℂ) (p : Fin m → ℂ),
      (∀ i, p i ∉ E.lattice) → sPrime t = r → E.nPrime p = m →
      Nonempty (VaryingJBridge E t p)

/-- Per-lattice scoped premise bundle for the complete seven-conjecture resolution (Corollary 1.5). -/
structure FullSevenPremises (E : OrientedLattice) extends Theorem11Premises E where
  quasiperiodBridge : QuasiperiodBridge E
  ellipticAlgebra : (hg2 : E.g₂ ∈ Qbar) → (hg3 : E.g₃ ∈ Qbar) →
    EllipticAlgebraBridge E hg2 hg3
  splitSemiEllipticLW : SplitSemiEllipticLW E

end EllipticSchanuel
