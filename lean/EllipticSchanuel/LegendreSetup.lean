/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.Basic
public import EllipticSchanuel.Defs.UpstreamInputs

/-!
# Legendre Normalization, Toric Projection Matrix Identity, and Non-Vacuity Witness

Proves:
- **C01 (`legendre_disc_and_j_invariance`)**: Legendre discriminant `16 λ² (1 - λ)²`,
  `j`-invariant formula, homothety invariance of `j` and Legendre determinant `η₁ ω₂ - η₂ ω₁`,
  and `trdeg_ℚ F = trdeg_Qbar F` for every `F : IntermediateField Qbar ℂ`.
- **C02 (`toric_mc_projection_identity`)**: `(1 + r) × (1 + r)` block-matrix Maurer–Cartan
  projection identity `M⁻¹ dM = [[t⁻¹ dt, t⁻¹ dw], [0, 0]]`.
- **C16 (`nonvacuity_gaussian_lattice`)**: constructs the genuine Gaussian `PeriodPair`
  `Ω = ℤ · 1 + ℤ · i` as an `OrientedLattice` and proves `i ∈ endRing`, `isCM`, `b = 1`,
  `kDeg = 2`, and `1, i ∈ autGroup`.
-/

@[expose] public section

namespace EllipticSchanuel

/-- **C01 (§2.1 Legendre Normalization & Homothety Invariance):** -/
theorem legendre_disc_and_j_invariance :
    (∀ lam : ℂ,
      legendreG2 lam ^ 3 - 27 * legendreG3 lam ^ 2 = 16 * lam ^ 2 * (1 - lam) ^ 2) ∧
    (∀ lam : ℂ, lam ≠ 0 → lam ≠ 1 →
      legendreG2 lam ^ 3 - 27 * legendreG3 lam ^ 2 ≠ 0 ∧
      1728 * legendreG2 lam ^ 3 / (legendreG2 lam ^ 3 - 27 * legendreG3 lam ^ 2) =
        256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2)) ∧
    (∀ (h g2 g3 : ℂ), h ≠ 0 → g2 ^ 3 - 27 * g3 ^ 2 ≠ 0 →
      1728 * (h ^ (-4 : ℤ) * g2) ^ 3 /
        ((h ^ (-4 : ℤ) * g2) ^ 3 - 27 * (h ^ (-6 : ℤ) * g3) ^ 2) =
        1728 * g2 ^ 3 / (g2 ^ 3 - 27 * g3 ^ 2)) ∧
    (∀ (h ω1 ω2 η1 η2 : ℂ), h ≠ 0 →
      (h⁻¹ * η1) * (h * ω2) - (h⁻¹ * η2) * (h * ω1) = η1 * ω2 - η2 * ω1) ∧
    (∀ (F : IntermediateField Qbar ℂ),
      Algebra.trdeg ℚ F = Algebra.trdeg Qbar F) := by
  have hdisc : ∀ lam : ℂ,
      legendreG2 lam ^ 3 - 27 * legendreG3 lam ^ 2 = 16 * lam ^ 2 * (1 - lam) ^ 2 := by
    intro lam; unfold legendreG2 legendreG3; ring
  refine ⟨hdisc, ?_, ?_, ?_, ?_⟩
  · intro lam h0 h1
    rw [hdisc lam]
    have h1m : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hne : 16 * lam ^ 2 * (1 - lam) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0)) (pow_ne_zero 2 h1m)
    refine ⟨hne, ?_⟩
    unfold legendreG2
    have hden : lam ^ 2 * (1 - lam) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 h1m)
    field_simp [hne, hden]
    ring
  · intro h g2 g3 hh hΔ
    have h4 : (h ^ (-4 : ℤ)) ^ 3 = (h ^ (12 : ℕ))⁻¹ := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have h6 : (h ^ (-6 : ℤ)) ^ 2 = (h ^ (12 : ℕ))⁻¹ := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [mul_pow, mul_pow, h4, h6]
    have h12 : (h ^ (12 : ℕ))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 12 hh)
    have hnum : 1728 * ((h ^ (12 : ℕ))⁻¹ * g2 ^ 3) = (h ^ (12 : ℕ))⁻¹ * (1728 * g2 ^ 3) := by ring
    have hden : (h ^ (12 : ℕ))⁻¹ * g2 ^ 3 - 27 * ((h ^ (12 : ℕ))⁻¹ * g3 ^ 2) =
        (h ^ (12 : ℕ))⁻¹ * (g2 ^ 3 - 27 * g3 ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ h12]
  · intro h ω1 ω2 η1 η2 hh
    field_simp [hh]
  · intro F
    have : Algebra.IsAlgebraic ℚ Qbar :=
      ⟨fun x => by
        have hx : IsIntegral ℚ (algebraMap Qbar ℂ x) := mem_algebraicClosure_iff'.mp x.2
        exact isAlgebraic_iff_isIntegral.mpr (isIntegral_algebraMap_iff.mp hx)⟩
    have htr0 : Algebra.trdeg ℚ Qbar = 0 := trdeg_eq_zero
    have hadd := trdeg_add_eq (R := ℚ) (S := Qbar) (A := F)
    rw [htr0, zero_add] at hadd
    exact hadd.symm

/-- **C02 (§3.3 Block-Matrix Maurer–Cartan Projection Identity):** -/
theorem toric_mc_projection_identity {r : ℕ} (th t dt : ℂ) (w dw : Fin r → ℂ)
    (hth : th ≠ 0) (ht : t ≠ 0) :
    let M : Matrix (Option (Fin r)) (Option (Fin r)) ℂ :=
      Matrix.of fun i j =>
        match i, j with
        | none, none => th⁻¹ * t
        | none, some k => th⁻¹ * w k
        | some _, none => 0
        | some j₁, some j₂ => if j₁ = j₂ then 1 else 0
    let Minv : Matrix (Option (Fin r)) (Option (Fin r)) ℂ :=
      Matrix.of fun i j =>
        match i, j with
        | none, none => th * t⁻¹
        | none, some k => -(t⁻¹ * w k)
        | some _, none => 0
        | some j₁, some j₂ => if j₁ = j₂ then 1 else 0
    let dM : Matrix (Option (Fin r)) (Option (Fin r)) ℂ :=
      Matrix.of fun i j =>
        match i, j with
        | none, none => th⁻¹ * dt
        | none, some k => th⁻¹ * dw k
        | some _, none => 0
        | some _, some _ => 0
    Minv * M = 1 ∧
    (Minv * dM) none none = t⁻¹ * dt ∧
    (∀ k : Fin r, (Minv * dM) none (some k) = t⁻¹ * dw k) ∧
    (∀ j : Fin r, ∀ col : Option (Fin r), (Minv * dM) (some j) col = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    cases i with
    | none =>
      cases j with
      | none =>
        simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply, Matrix.one_apply_eq,
          mul_zero, Finset.sum_const_zero, add_zero]
        field_simp [hth, ht]
      | some k =>
        simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply, Matrix.one_apply_ne,
          ne_eq, reduceCtorEq, not_false_eq_true, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        field_simp [hth, ht]
        ring
    | some j₁ =>
      cases j with
      | none =>
        simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply, Matrix.one_apply_ne,
          ne_eq, reduceCtorEq, not_false_eq_true, zero_mul, mul_zero, Finset.sum_const_zero,
          add_zero]
      | some j₂ =>
        simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply, zero_mul, zero_add,
          Matrix.one_apply, Option.some.injEq]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    field_simp [hth, ht]
  · intro k
    simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    field_simp [hth, ht]
  · intro j col
    cases col <;>
      simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero]

/-- **C16 (Positive Non-Vacuity Witness — Gaussian Lattice `ℤ + ℤ i`):** -/
theorem nonvacuity_gaussian_lattice :
    ∃ E : OrientedLattice,
      E.ω₁ = 1 ∧ E.ω₂ = Complex.I ∧
      Complex.I ∈ E.endRing ∧
      E.isCM ∧ E.b = 1 ∧ E.kDeg = 2 ∧
      (1 : ℂ) ∈ E.autGroup ∧ Complex.I ∈ E.autGroup := by
  have hindep : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hre := congrArg Complex.re hst
    have him := congrArg Complex.im hst
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im, mul_one, mul_zero, sub_zero, add_zero, zero_add] at hre him
    exact ⟨hre, him⟩
  let L0 : PeriodPair := ⟨1, Complex.I, hindep⟩
  let E0 : OrientedLattice := ⟨L0, by simp [L0]⟩
  have hI_mem : Complex.I ∈ E0.endRing := by
    intro w hw
    rw [PeriodPair.mem_lattice] at hw ⊢
    rcases hw with ⟨a, b, rfl⟩
    refine ⟨-b, a, ?_⟩
    show ((-b : ℤ) : ℂ) * (1 : ℂ) + (a : ℂ) * Complex.I =
      Complex.I * ((a : ℂ) * (1 : ℂ) + (b : ℂ) * Complex.I)
    push_cast
    linear_combination -b * Complex.I_sq
  have hnegI_mem : Complex.I⁻¹ ∈ E0.endRing := by
    have hinv : Complex.I⁻¹ = -Complex.I := Complex.inv_I
    rw [hinv]
    exact E0.endRing.neg_mem hI_mem
  have hCM : E0.isCM := by
    change Complex.I / 1 ∈ E0.endField
    rw [div_one]
    exact E0.endRing_le_endField hI_mem
  refine ⟨E0, rfl, rfl, hI_mem, hCM, ?_, ?_, ?_, ?_⟩
  · unfold OrientedLattice.b; simp [hCM]
  · unfold OrientedLattice.kDeg; simp [hCM]
  · exact ⟨E0.endRing.one_mem, one_ne_zero, by simp⟩
  · exact ⟨hI_mem, Complex.I_ne_zero, hnegI_mem⟩

end EllipticSchanuel
