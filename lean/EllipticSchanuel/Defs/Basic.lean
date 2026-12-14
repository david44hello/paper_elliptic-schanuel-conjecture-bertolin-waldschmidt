/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Oriented Complex Lattices, Weierstrass Functions, and Transcendence Fields

Grounds every complex lattice `Ω = ℤ ω₁ + ℤ ω₂ ⊂ ℂ` directly in Mathlib's
`PeriodPair`, its genuine lattice `L.lattice`, Weierstrass functions `L.weierstrassP` (`℘`),
`L.derivWeierstrassP` (`℘'`), Weierstrass invariants `L.g₂` and `L.g₃`, the Weierstrass
zeta function via DLMF 23.2.5, quasiperiods `η_i = 2 ζ(ω_i / 2)` via DLMF 23.2.11–12,
and the exact stabilizer endomorphism ring `End(E_Ω) = {α ∈ ℂ : α Ω ⊆ Ω}` and endomorphism
field `k = End⁰(E_Ω) = End(E_Ω) ⊗_ℤ ℚ`.
-/

@[expose] public section

namespace EllipticSchanuel

/-- `Qbar := algebraicClosure ℚ ℂ`, the field of algebraic numbers inside `ℂ`. -/
noncomputable abbrev Qbar : IntermediateField ℚ ℂ :=
  _root_.algebraicClosure ℚ ℂ

/-- `θ := 2πi ∈ ℂ`. -/
noncomputable def theta : ℂ := 2 * Real.pi * Complex.I

lemma theta_ne_zero : theta ≠ 0 := by
  unfold theta
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- The rational Tate period line `2πi ℚ ⊆ ℂ`. -/
noncomputable def toricPeriodLine : Submodule ℚ ℂ :=
  Submodule.span ℚ {theta}

/-- Independent toric rank `s' = dim_ℚ im(⟨t₁,…,tₛ⟩_ℚ → ℂ / 2πi ℚ)`. -/
noncomputable def sPrime {s : ℕ} (t : Fin s → ℂ) : ℕ :=
  Module.finrank ℚ
    (Submodule.map (Submodule.mkQ toricPeriodLine) (Submodule.span ℚ (Set.range t)))

/-- Toric period intersection `t₀ = dim_ℚ((2πi ℚ) ∩ ⟨t₁,…,tₛ⟩_ℚ)`. -/
noncomputable def t0 {s : ℕ} (t : Fin s → ℂ) : ℕ :=
  Module.finrank ℚ (toricPeriodLine ⊓ Submodule.span ℚ (Set.range t) : Submodule ℚ ℂ)

/-- An oriented complex period pair `Ω = ℤ ω₁ + ℤ ω₂ ⊂ ℂ` with `Im(ω₂ / ω₁) > 0`,
carrying Mathlib's genuine `PeriodPair`. Every Weierstrass invariant, Weierstrass function,
quasiperiod, endomorphism ring, and endomorphism field is determined canonically by `L`. -/
structure OrientedLattice where
  L : PeriodPair
  im_ratio_pos : 0 < (L.ω₂ / L.ω₁).im

namespace OrientedLattice

variable (E : OrientedLattice)

/-- First period `ω₁`. -/
abbrev ω₁ : ℂ := E.L.ω₁

/-- Second period `ω₂`. -/
abbrev ω₂ : ℂ := E.L.ω₂

/-- Period ratio `τ = ω₂ / ω₁` in the upper half-plane. -/
noncomputable abbrev tau : ℂ := E.L.ω₂ / E.L.ω₁

/-- Genuine period lattice `Ω = ℤ ω₁ + ℤ ω₂` from Mathlib's `PeriodPair.lattice`. -/
noncomputable abbrev lattice : Submodule ℤ ℂ := E.L.lattice

/-- Genuine Weierstrass invariant `g₂(Ω)` from Mathlib's `PeriodPair.g₂`. -/
noncomputable abbrev g₂ : ℂ := E.L.g₂

/-- Genuine Weierstrass invariant `g₃(Ω)` from Mathlib's `PeriodPair.g₃`. -/
noncomputable abbrev g₃ : ℂ := E.L.g₃

/-- Genuine Weierstrass `℘`-function from Mathlib's `PeriodPair.weierstrassP`. -/
noncomputable abbrev wp : ℂ → ℂ := E.L.weierstrassP

/-- Genuine Weierstrass `℘'`-function from Mathlib's `PeriodPair.derivWeierstrassP`. -/
noncomputable abbrev wpDeriv : ℂ → ℂ := E.L.derivWeierstrassP

/-- Genuine Weierstrass `ζ`-function defined by the DLMF 23.2.5 series excluding `0 ∈ Ω`:
`ζ(z) = 1/z + ∑'_{ω ∈ Ω \ {0}} (1/(z - ω) + 1/ω + z/ω²)`. -/
noncomputable def zeta (z : ℂ) : ℂ :=
  (1 / z) + ∑' (ω : {w : E.L.lattice // (w : ℂ) ≠ 0}),
    (1 / (z - (ω.1 : ℂ)) + 1 / (ω.1 : ℂ) + z / (ω.1 : ℂ) ^ 2)

/-- First quasiperiod `η₁ = 2 ζ(ω₁ / 2)` (DLMF 23.2.11). -/
noncomputable def η₁ : ℂ := 2 * E.zeta (E.L.ω₁ / 2)

/-- Second quasiperiod `η₂ = 2 ζ(ω₂ / 2)` (DLMF 23.2.12). -/
noncomputable def η₂ : ℂ := 2 * E.zeta (E.L.ω₂ / 2)

/-- Modular invariant `j(Ω) = 1728 g₂³ / (g₂³ - 27 g₃²)`. -/
noncomputable def jInv : ℂ :=
  1728 * E.g₂ ^ 3 / (E.g₂ ^ 3 - 27 * E.g₃ ^ 2)

lemma ω₁_ne_zero : E.ω₁ ≠ 0 := by
  intro h
  have h1 := E.im_ratio_pos
  simp [h] at h1

lemma ω₂_ne_zero : E.ω₂ ≠ 0 := by
  intro h
  have h1 := E.im_ratio_pos
  simp [h] at h1

lemma tau_im_pos : 0 < E.tau.im := E.im_ratio_pos

lemma ratio_not_real (r : ℝ) : E.tau ≠ (r : ℂ) := by
  intro h
  have h1 := E.tau_im_pos
  rw [h] at h1
  simp at h1

lemma ratio_not_rat (q : ℚ) : E.tau ≠ (q : ℂ) := by
  intro h
  exact E.ratio_not_real (q : ℝ) (by simpa using h)

lemma tau_sub_conj_ne_zero : E.tau - starRingEnd ℂ E.tau ≠ 0 := by
  intro h
  have him : (E.tau - starRingEnd ℂ E.tau).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add] at him
  linarith [E.im_ratio_pos]

/-- Exact stabilizer endomorphism ring `End(E_Ω) = {α ∈ ℂ : α Ω ⊆ Ω}`. -/
def endRing : Subring ℂ where
  carrier := {α : ℂ | ∀ w ∈ E.lattice, α * w ∈ E.lattice}
  mul_mem' {α β} hα hβ w hw := by
    rw [mul_assoc]
    exact hα _ (hβ w hw)
  one_mem' w hw := by simpa using hw
  add_mem' {α β} hα hβ w hw := by
    rw [add_mul]
    exact E.lattice.add_mem (hα w hw) (hβ w hw)
  zero_mem' w _ := by
    simp
  neg_mem' {α} hα w hw := by
    rw [neg_mul]
    exact E.lattice.neg_mem (hα w hw)

lemma mem_endRing_iff (α : ℂ) :
    α ∈ E.endRing ↔ ∀ w ∈ E.lattice, α * w ∈ E.lattice := Iff.rfl

/-- An element `α ∈ End(E_Ω)` acts on `(ω₁, ω₂)` by a unique integer `2 × 2` matrix. -/
lemma endRing_matrix {α : ℂ} (hα : α ∈ E.endRing) :
    ∃ a b c d : ℤ,
      α * E.ω₁ = a * E.ω₁ + b * E.ω₂ ∧
      α * E.ω₂ = c * E.ω₁ + d * E.ω₂ := by
  have h1 : α * E.ω₁ ∈ E.lattice := hα E.ω₁ E.L.ω₁_mem_lattice
  have h2 : α * E.ω₂ ∈ E.lattice := hα E.ω₂ E.L.ω₂_mem_lattice
  rw [PeriodPair.mem_lattice] at h1 h2
  rcases h1 with ⟨a, b, hab⟩
  rcases h2 with ⟨c, d, hcd⟩
  exact ⟨a, b, c, d, hab.symm, hcd.symm⟩

/-- Every `α ∈ End(E_Ω)` satisfies a monic quadratic equation over `ℤ` given by its action matrix. -/
lemma endRing_quad {α : ℂ} (hα : α ∈ E.endRing) :
    ∃ a b c d : ℤ,
      α * E.ω₁ = a * E.ω₁ + b * E.ω₂ ∧
      α * E.ω₂ = c * E.ω₁ + d * E.ω₂ ∧
      α ^ 2 - ((a + d : ℤ) : ℂ) * α + ((a * d - b * c : ℤ) : ℂ) = 0 := by
  rcases E.endRing_matrix hα with ⟨a, b, c, d, h1, h2⟩
  refine ⟨a, b, c, d, h1, h2, ?_⟩
  have h1' : (α - (a : ℂ)) * E.ω₁ = (b : ℂ) * E.ω₂ := by linear_combination h1
  have h2' : (α - (d : ℂ)) * E.ω₂ = (c : ℂ) * E.ω₁ := by linear_combination h2
  have hprod : ((α - (a : ℂ)) * (α - (d : ℂ)) - (b : ℂ) * (c : ℂ)) * E.ω₁ * E.ω₂ = 0 := by
    calc
      ((α - (a : ℂ)) * (α - (d : ℂ)) - (b : ℂ) * (c : ℂ)) * E.ω₁ * E.ω₂
          = ((α - (a : ℂ)) * E.ω₁) * ((α - (d : ℂ)) * E.ω₂) -
            ((b : ℂ) * E.ω₂) * ((c : ℂ) * E.ω₁) := by ring
      _ = ((b : ℂ) * E.ω₂) * ((c : ℂ) * E.ω₁) -
            ((b : ℂ) * E.ω₂) * ((c : ℂ) * E.ω₁) := by rw [h1', h2']
      _ = 0 := sub_self _
  have hfac : (α - (a : ℂ)) * (α - (d : ℂ)) - (b : ℂ) * (c : ℂ) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right E.ω₂_ne_zero)).resolve_right E.ω₁_ne_zero
  push_cast
  linear_combination hfac

/-- The trace of an endomorphism is an integer, and its complex conjugate lies in `End(E_Ω)`. -/
lemma endRing_conj_mem {α : ℂ} (hα : α ∈ E.endRing) : starRingEnd ℂ α ∈ E.endRing := by
  rcases E.endRing_quad hα with ⟨a, b, c, d, h1, h2, hq⟩
  by_cases him : α.im = 0
  · have hconj : starRingEnd ℂ α = α := Complex.conj_eq_iff_im.mpr him
    rw [hconj]; exact hα
  · have hsum : α + starRingEnd ℂ α = ((a + d : ℤ) : ℂ) := by
      have hq' := congrArg (starRingEnd ℂ) hq
      simp only [map_add, map_sub, map_pow, map_mul, map_intCast, map_zero] at hq'
      have hdiff : (α - starRingEnd ℂ α) * (α + starRingEnd ℂ α - ((a + d : ℤ) : ℂ)) = 0 := by
        linear_combination hq - hq'
      have hne : α - starRingEnd ℂ α ≠ 0 := by
        intro h0
        have hi : (α - starRingEnd ℂ α).im = 0 := by rw [h0]; simp
        simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add] at hi
        exact him (by linarith)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
    have hconj : starRingEnd ℂ α = ((a + d : ℤ) : ℂ) - α := by linear_combination hsum
    rw [hconj]
    exact E.endRing.sub_mem (intCast_mem E.endRing (a + d)) hα

/-- For any nonzero `α ∈ End(E_Ω)`, there is a positive integer `D` with `D * α⁻¹ ∈ End(E_Ω)`. -/
lemma endRing_inv_clear {α : ℂ} (hα : α ∈ E.endRing) (hα0 : α ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ (D : ℂ) * α⁻¹ ∈ E.endRing := by
  rcases E.endRing_quad hα with ⟨a, b, c, d, h1, h2, hq⟩
  have hbar : starRingEnd ℂ α ∈ E.endRing := E.endRing_conj_mem hα
  have hnorm_mem : α * starRingEnd ℂ α ∈ E.endRing := E.endRing.mul_mem hα hbar
  by_cases him : α.im = 0
  · -- `α` is real, hence `α * ω₁ = a ω₁ + b ω₂` forces `b = 0` and `α = a ∈ ℤ \ {0}`
    have hreal : α = (α.re : ℂ) := (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr him)).symm
    have hb0 : b = 0 := by
      by_contra hbn
      have hrat : E.tau = (((α.re - a) / b : ℝ) : ℂ) := by
        rw [div_eq_iff E.ω₁_ne_zero]
        have hbne : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hbn
        have h1' : (b : ℂ) * E.ω₂ = ((α.re : ℂ) - (a : ℂ)) * E.ω₁ := by
          rw [← hreal]; linear_combination -h1
        calc
          E.ω₂ = (b : ℂ)⁻¹ * ((b : ℂ) * E.ω₂) := by rw [inv_mul_cancel_left₀ hbne]
          _ = (b : ℂ)⁻¹ * (((α.re : ℂ) - (a : ℂ)) * E.ω₁) := by rw [h1']
          _ = (((α.re - a) / b : ℝ) : ℂ) * E.ω₁ := by push_cast; ring
      exact E.ratio_not_real ((α.re - a) / b) hrat
    subst hb0
    simp only [Int.cast_zero, zero_mul, add_zero] at h1
    have hαa : α = (a : ℂ) := by
      have := mul_right_cancel₀ E.ω₁_ne_zero h1
      exact this
    have ha0 : a ≠ 0 := by intro ha; apply hα0; rw [hαa, ha]; simp
    refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
    have hdiv : ((a.natAbs : ℕ) : ℂ) * α⁻¹ = if 0 ≤ a then 1 else -1 := by
      rw [hαa]
      split_ifs with hpos
      · have h1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hpos
        have h2 : ((a.natAbs : ℕ) : ℂ) = (a : ℂ) := by
          simpa using congrArg (Int.cast : ℤ → ℂ) h1
        rw [h2, mul_inv_cancel₀ (Int.cast_ne_zero.mpr ha0)]
      · have h1 : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hpos)
        have h2 : ((a.natAbs : ℕ) : ℂ) = -(a : ℂ) := by
          simpa using congrArg (Int.cast : ℤ → ℂ) h1
        rw [h2, neg_mul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr ha0)]
    rw [hdiv]
    split_ifs
    · exact E.endRing.one_mem
    · exact E.endRing.neg_mem E.endRing.one_mem
  · -- `α ∉ ℝ`, so `α * conj α = a*d - b*c ∈ ℤ` is strictly positive
    have hprod_eq : α * starRingEnd ℂ α = ((a * d - b * c : ℤ) : ℂ) := by
      have hq' := congrArg (starRingEnd ℂ) hq
      simp only [map_add, map_sub, map_pow, map_mul, map_intCast, map_zero] at hq'
      have hne : α - starRingEnd ℂ α ≠ 0 := by
        intro h0
        have hi : (α - starRingEnd ℂ α).im = 0 := by rw [h0]; simp
        simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add] at hi
        exact him (by linarith)
      have hsum : α + starRingEnd ℂ α = ((a + d : ℤ) : ℂ) := by
        have hdiff : (α - starRingEnd ℂ α) * (α + starRingEnd ℂ α - ((a + d : ℤ) : ℂ)) = 0 := by
          linear_combination hq - hq'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
      linear_combination -hq + α * hsum
    have hpos_real : (0 : ℝ) < (a * d - b * c : ℤ) := by
      have hre := congrArg Complex.re hprod_eq
      simp only [Complex.mul_conj, Complex.ofReal_re, Complex.intCast_re] at hre
      rw [← hre]
      exact Complex.normSq_pos.mpr hα0
    have hpos_int : (0 : ℤ) < a * d - b * c := by exact_mod_cast hpos_real
    refine ⟨(a * d - b * c).toNat, by omega, ?_⟩
    have hcast : (((a * d - b * c).toNat : ℕ) : ℂ) = ((a * d - b * c : ℤ) : ℂ) := by
      have : ((a * d - b * c).toNat : ℤ) = a * d - b * c := Int.toNat_of_nonneg (le_of_lt hpos_int)
      exact_mod_cast this
    rw [hcast, ← hprod_eq]
    have hsimp : α * starRingEnd ℂ α * α⁻¹ = starRingEnd ℂ α := by
      rw [mul_comm α (starRingEnd ℂ α), mul_assoc, mul_inv_cancel₀ hα0, mul_one]
    rw [hsimp]
    exact hbar

/-- Exact endomorphism field `k = End⁰(E_Ω) = End(E_Ω) ⊗_ℤ ℚ ⊆ ℂ`, constructed canonically
from the period lattice `Ω = E.lattice` with no free fields. -/
noncomputable def endField : IntermediateField ℚ ℂ where
  carrier := {c : ℂ | ∃ N : ℕ, 0 < N ∧ (N : ℂ) * c ∈ E.endRing}
  mul_mem' := by
    rintro x y ⟨N₁, hN₁, hx⟩ ⟨N₂, hN₂, hy⟩
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_⟩
    have h : ((N₁ * N₂ : ℕ) : ℂ) * (x * y) = ((N₁ : ℂ) * x) * ((N₂ : ℂ) * y) := by push_cast; ring
    rw [h]
    exact E.endRing.mul_mem hx hy
  add_mem' := by
    rintro x y ⟨N₁, hN₁, hx⟩ ⟨N₂, hN₂, hy⟩
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_⟩
    have h : ((N₁ * N₂ : ℕ) : ℂ) * (x + y) =
        (N₂ : ℂ) * ((N₁ : ℂ) * x) + (N₁ : ℂ) * ((N₂ : ℂ) * y) := by push_cast; ring
    rw [h]
    exact E.endRing.add_mem
      (E.endRing.mul_mem (natCast_mem E.endRing N₂) hx)
      (E.endRing.mul_mem (natCast_mem E.endRing N₁) hy)
  inv_mem' := by
    rintro x ⟨N, hN, hx⟩
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨1, one_pos, by simp⟩
    · have hNx0 : (N : ℂ) * x ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)) hx0
      rcases E.endRing_inv_clear hx hNx0 with ⟨D, hD, hDinv⟩
      refine ⟨D, hD, ?_⟩
      have h : (D : ℂ) * x⁻¹ = (N : ℂ) * ((D : ℂ) * ((N : ℂ) * x)⁻¹) := by
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
        field_simp [hN0, hx0]
      rw [h]
      exact E.endRing.mul_mem (natCast_mem E.endRing N) hDinv
  algebraMap_mem' q := by
    refine ⟨q.den, q.pos, ?_⟩
    have h : (q.den : ℂ) * (algebraMap ℚ ℂ q) = (q.num : ℂ) := by
      change (q.den : ℂ) * (q : ℂ) = (q.num : ℂ)
      exact_mod_cast Rat.mul_den_eq_num q |>.symm.trans (mul_comm _ _) |>.symm
    rw [h]
    exact intCast_mem E.endRing q.num

lemma endRing_le_endField {α : ℂ} (hα : α ∈ E.endRing) : α ∈ E.endField :=
  ⟨1, one_pos, by simpa using hα⟩

lemma endField_clear_denom {c : ℂ} (hc : c ∈ E.endField) :
    ∃ N : ℕ, 0 < N ∧ (N : ℂ) * c ∈ E.endRing := hc

lemma endField_conj {c : ℂ} (hc : c ∈ E.endField) : starRingEnd ℂ c ∈ E.endField := by
  rcases hc with ⟨N, hN, hNc⟩
  refine ⟨N, hN, ?_⟩
  have h := E.endRing_conj_mem hNc
  simpa using h

/-- `E` has complex multiplication iff `τ = ω₂ / ω₁ ∈ k = End⁰(E_Ω)`. -/
def isCM : Prop := E.tau ∈ E.endField

/-- `b := 2 / [k : ℚ]` (`1` if CM, `2` if non-CM), so `dim MT(E_Ω) = 2 b = 4 / [k : ℚ]`. -/
noncomputable def b : ℕ :=
  letI := Classical.dec E.isCM
  if E.isCM then 1 else 2

/-- `[k : ℚ]` (`2` if CM, `1` if non-CM). -/
noncomputable def kDeg : ℕ :=
  letI := Classical.dec E.isCM
  if E.isCM then 2 else 1

lemma two_mul_b_eq : 2 * E.b = 4 / E.kDeg := by
  unfold b kDeg; split_ifs <;> decide

lemma b_eq_two_div_kDeg : E.b = 2 / E.kDeg := by
  unfold b kDeg; split_ifs <;> decide

/-- If `E` is non-CM (`τ ∉ k`), then `k = ℚ` (`E.endField = ⊥`). -/
lemma nonCM_endField (h : ¬ E.isCM) : E.endField = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rcases hx with ⟨N, hN, hNx⟩
  rcases E.endRing_matrix hNx with ⟨a, b, c, d, h1, h2⟩
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, zero_mul, add_zero] at h1
    have hNx_eq : (N : ℂ) * x = (a : ℂ) := mul_right_cancel₀ E.ω₁_ne_zero h1
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    have hx_eq : x = algebraMap ℚ ℂ ((a : ℚ) / (N : ℚ)) := by
      change x = (((a : ℚ) / (N : ℚ) : ℚ) : ℂ)
      push_cast
      field_simp [hN0]
      linear_combination hNx_eq
    rw [hx_eq]
    exact IntermediateField.algebraMap_mem ⊥ _
  · exfalso
    apply h
    -- `(b : ℂ) * τ = N * x - a ∈ E.endField`, and `b ≠ 0`, so `τ ∈ E.endField`
    have hbtau : (b : ℂ) * E.tau = (N : ℂ) * x - (a : ℂ) := by
      rw [mul_div_assoc', div_eq_iff E.ω₁_ne_zero]
      linear_combination -h1
    have hbne : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have htau_eq : E.tau = (b : ℂ)⁻¹ * ((N : ℂ) * x - (a : ℂ)) := by
      rw [← hbtau, inv_mul_cancel_left₀ hbne]
    rw [isCM, htau_eq]
    have hbinv : (b : ℂ)⁻¹ ∈ E.endField :=
      E.endField.inv_mem (E.endRing_le_endField (intCast_mem E.endRing b))
    have hNmem : (N : ℂ) * x - (a : ℂ) ∈ E.endField :=
      E.endField.sub_mem (E.endRing_le_endField hNx)
        (E.endRing_le_endField (intCast_mem E.endRing a))
    exact E.endField.mul_mem hbinv hNmem

/-- If `E` is CM (`τ ∈ k`), then `k = ℚ(τ)` (every element of `k` is a `ℚ`-linear combination of `1` and `τ`). -/
lemma cm_endField_eq (h : E.isCM) :
    E.endField = IntermediateField.adjoin ℚ ({E.tau} : Set ℂ) := by
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨N, hN, hNx⟩
    rcases E.endRing_matrix hNx with ⟨a, b, _, _, h1, _⟩
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    have hNx_eq : (N : ℂ) * x = (a : ℂ) + (b : ℂ) * E.tau := by
      have hdiv : (N : ℂ) * x * E.ω₁ = ((a : ℂ) + (b : ℂ) * E.tau) * E.ω₁ := by
        calc
          (N : ℂ) * x * E.ω₁ = (a : ℂ) * E.ω₁ + (b : ℂ) * E.ω₂ := h1
          _ = ((a : ℂ) + (b : ℂ) * (E.ω₂ / E.ω₁)) * E.ω₁ := by
            field_simp [E.ω₁_ne_zero]
      exact mul_right_cancel₀ E.ω₁_ne_zero hdiv
    have hx_eq : x = algebraMap ℚ ℂ ((a : ℚ) / N) + algebraMap ℚ ℂ ((b : ℚ) / N) * E.tau := by
      change x = (((a : ℚ) / N : ℚ) : ℂ) + (((b : ℚ) / N : ℚ) : ℂ) * E.tau
      push_cast
      field_simp [hN0]
      linear_combination hNx_eq
    rw [hx_eq]
    exact IntermediateField.add_mem _
      (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton E.tau)))
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact h

/-- Automorphism group `Aut(E_Ω) = End(E_Ω)ˣ = {α ∈ End(E_Ω) : α ≠ 0 ∧ α⁻¹ ∈ End(E_Ω)}`. -/
def autGroup : Set ℂ :=
  {α : ℂ | α ∈ E.endRing ∧ α ≠ 0 ∧ α⁻¹ ∈ E.endRing}

/-- Rational period space `Ω ⊗_ℤ ℚ = ℚ ω₁ + ℚ ω₂ ⊆ ℂ`. -/
noncomputable def latticeQ : Submodule ℚ ℂ :=
  Submodule.span ℚ ({E.ω₁, E.ω₂} : Set ℂ)

/-- `k`-vector space `Ω ⊗_ℤ ℚ` viewed as a `k`-submodule of `ℂ` (`k = E.endField`). -/
noncomputable def latticeK : Submodule E.endField ℂ :=
  Submodule.span E.endField ({E.ω₁, E.ω₂} : Set ℂ)

lemma rat_comb_unique {a₁ b₁ a₂ b₂ : ℚ}
    (h : (a₁ : ℂ) * E.ω₁ + (b₁ : ℂ) * E.ω₂ = (a₂ : ℂ) * E.ω₁ + (b₂ : ℂ) * E.ω₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hdiff : ((a₁ - a₂ : ℚ) : ℂ) * E.ω₁ + ((b₁ - b₂ : ℚ) : ℂ) * E.ω₂ = 0 := by
    push_cast
    linear_combination h
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [sub_self, Rat.cast_zero, zero_mul, add_zero] at hdiff
    have ha : ((a₁ - a₂ : ℚ) : ℂ) = 0 := (mul_eq_zero.mp hdiff).resolve_right E.ω₁_ne_zero
    have ha' : a₁ - a₂ = 0 := by exact_mod_cast ha
    exact ⟨sub_eq_zero.mp ha', rfl⟩
  · exfalso
    have hbne : (b₁ : ℂ) - b₂ ≠ 0 := by
      intro h0
      apply hb
      have h0' : ((b₁ - b₂ : ℚ) : ℂ) = 0 := by push_cast; exact h0
      exact sub_eq_zero.mp (by exact_mod_cast h0')
    have hrat : E.tau = ((-(a₁ - a₂) / (b₁ - b₂) : ℚ) : ℂ) := by
      rw [div_eq_iff E.ω₁_ne_zero]
      push_cast
      have hmul : ((b₁ : ℂ) - b₂) * E.ω₂ = -((a₁ : ℂ) - a₂) * E.ω₁ := by
        linear_combination h
      calc
        E.ω₂ = ((b₁ : ℂ) - b₂)⁻¹ * (((b₁ : ℂ) - b₂) * E.ω₂) := by
          rw [inv_mul_cancel_left₀ hbne]
        _ = ((b₁ : ℂ) - b₂)⁻¹ * (-((a₁ : ℂ) - a₂) * E.ω₁) := by rw [hmul]
        _ = -((a₁ : ℂ) - a₂) / ((b₁ : ℂ) - b₂) * E.ω₁ := by ring
    exact E.ratio_not_rat (-(a₁ - a₂) / (b₁ - b₂)) hrat

/-- The `ℚ`-linearly extended quasiperiod map `η : Ω ⊗_ℤ ℚ → ℂ` sending `a ω₁ + b ω₂ ↦ a η₁ + b η₂`
(never evaluating `ζ` at lattice poles). -/
noncomputable def quasiperiod (E : OrientedLattice) (z : ℂ) : ℂ :=
  letI := Classical.dec
  if h : ∃ a b : ℚ, z = (a : ℂ) * E.ω₁ + (b : ℂ) * E.ω₂ then
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    (a : ℂ) * E.η₁ + (b : ℂ) * E.η₂
  else 0

lemma quasiperiod_comb (a b : ℚ) :
    E.quasiperiod ((a : ℂ) * E.ω₁ + (b : ℂ) * E.ω₂) = (a : ℂ) * E.η₁ + (b : ℂ) * E.η₂ := by
  have hex : ∃ a' b' : ℚ, (a : ℂ) * E.ω₁ + (b : ℂ) * E.ω₂ = (a' : ℂ) * E.ω₁ + (b' : ℂ) * E.ω₂ :=
    ⟨a, b, rfl⟩
  unfold quasiperiod
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  rcases E.rat_comb_unique hspec with ⟨hu1, hu2⟩
  rw [← hu2, ← hu1]

@[simp] lemma quasiperiod_ω₁ : E.quasiperiod E.ω₁ = E.η₁ := by
  have h := E.quasiperiod_comb 1 0; simpa using h

@[simp] lemma quasiperiod_ω₂ : E.quasiperiod E.ω₂ = E.η₂ := by
  have h := E.quasiperiod_comb 0 1; simpa using h

/-- Generating set of `K = Qbar(t₁,…,tₛ, e^{t₁},…,e^{tₛ}, g₂, g₃, p₁,…,pₙ, wp(p₁),…,wp(pₙ), zeta(p₁),…,zeta(pₙ))`. -/
noncomputable def KGenSet {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ) : Set ℂ :=
  Set.range t ∪ Set.range (fun l => Complex.exp (t l)) ∪ ({E.g₂, E.g₃} : Set ℂ) ∪
  Set.range p ∪ Set.range (fun i => E.wp (p i)) ∪ Set.range (fun i => E.zeta (p i))

/-- The field `K` generated over `Qbar` by `t, e^t, g₂, g₃, p, wp(p), zeta(p)`. -/
noncomputable def fieldK {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ) :
    IntermediateField Qbar ℂ :=
  IntermediateField.adjoin Qbar (E.KGenSet t p)

/-- The period-extended field `K(ω₁, ω₂, η₁, η₂)`. -/
noncomputable def fieldKPer {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ) :
    IntermediateField Qbar ℂ :=
  IntermediateField.adjoin Qbar (E.KGenSet t p ∪ ({E.ω₁, E.ω₂, E.η₁, E.η₂} : Set ℂ))

/-- The logarithmic field `K₀ = Qbar(t₁,…,tₛ, p₁,…,pₙ)`. -/
noncomputable def fieldK0 {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ) :
    IntermediateField Qbar ℂ :=
  IntermediateField.adjoin Qbar (Set.range t ∪ Set.range p)

/-- The invariant-generated field `Qbar(g₂, g₃)` (its algebraic closure in `ℂ` is `F`). -/
noncomputable def fieldInv : IntermediateField Qbar ℂ :=
  IntermediateField.adjoin Qbar ({E.g₂, E.g₃} : Set ℂ)

/-- Independent elliptic rank `n' = dim_k im(⟨p₁,…,pₙ⟩_k → ℂ / (Ω ⊗_ℤ ℚ))`. -/
noncomputable def nPrime {n : ℕ} (p : Fin n → ℂ) : ℕ :=
  Module.finrank E.endField
    (Submodule.map (Submodule.mkQ E.latticeK) (Submodule.span E.endField (Set.range p)))

/-- Elliptic period intersection `e = dim_k((Ω ⊗_ℤ ℚ) ∩ ⟨p₁,…,pₙ⟩_k)`. -/
noncomputable def eInt {n : ℕ} (p : Fin n → ℂ) : ℕ :=
  Module.finrank E.endField
    (E.latticeK ⊓ Submodule.span E.endField (Set.range p) : Submodule E.endField ℂ)

end OrientedLattice

/-- Legendre Weierstrass invariant `g₂(λ) = (4/3)(λ² - λ + 1)`. -/
noncomputable def legendreG2 (lam : ℂ) : ℂ := (4 / 3 : ℂ) * (lam ^ 2 - lam + 1)

/-- Legendre Weierstrass invariant `g₃(λ) = (4/27)(2λ - 1)(λ + 1)(λ - 2)`. -/
noncomputable def legendreG3 (lam : ℂ) : ℂ :=
  (4 / 27 : ℂ) * (2 * lam - 1) * (lam + 1) * (lam - 2)

end EllipticSchanuel
