/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.UpstreamInputs
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Pure Legendre Monodromy Algebraic Core (Lemma 3.1)

Proves all algebraic and Zariski-density components of Lemma 3.1:
1. Mod-4 diagonal congruence & mod-2 off-diagonal congruence for `⟨U₀, U₁⟩ ≤ SL₂(ℤ)`,
   proving `-I₂ ∉ ⟨U₀, U₁⟩`.
2. Polynomial Zariski density of `{2 ν k : k ∈ ℤ}` in `ℂ` for every integer `ν ≥ 1`.
3. Elementary unipotent generation of the entire group `SL₂(ℂ)`.
4. Basis span of `sl₂(ℂ)` by `E, F, [E, F]`.
-/

@[expose] public section

namespace EllipticSchanuel

namespace PureMonodromy

/-- The congruence subgroup `{M ∈ SL₂(ℤ) : M₀₀ ≡ M₁₁ ≡ 1 (mod 4), M₀₁ ≡ M₁₀ ≡ 0 (mod 2)}`. -/
private def gamma2Plus : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  carrier := {g |
    (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 % 4 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 % 4 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 % 2 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 % 2 = 0}
  one_mem' := by decide
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ha00, ha11, ha01, ha10⟩
    rcases hb with ⟨hb00, hb11, hb01, hb10⟩
    have hm : ∀ i j, ((a * b : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j =
        (a : Matrix (Fin 2) (Fin 2) ℤ) i 0 * (b : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
        (a : Matrix (Fin 2) (Fin 2) ℤ) i 1 * (b : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
      intro i j
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    obtain ⟨ka01, hka01⟩ := Int.dvd_of_emod_eq_zero ha01
    obtain ⟨ka10, hka10⟩ := Int.dvd_of_emod_eq_zero ha10
    obtain ⟨kb01, hkb01⟩ := Int.dvd_of_emod_eq_zero hb01
    obtain ⟨kb10, hkb10⟩ := Int.dvd_of_emod_eq_zero hb10
    have hmod4 : ∀ x y p q : ℤ, x % 4 = 1 → y % 4 = 1 → (x * y + (2 * p) * (2 * q)) % 4 = 1 := by
      intro x y p q hx hy
      rw [Int.add_emod, Int.mul_emod, hx, hy]
      have h4 : (2 * p) * (2 * q) = 4 * (p * q) := by ring
      rw [h4, Int.mul_emod_right]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hm, hka01, hkb10]; exact hmod4 _ _ _ _ ha00 hb00
    · rw [hm, hka10, hkb01, add_comm]; exact hmod4 _ _ _ _ ha11 hb11
    · rw [hm, hka01, hkb01]
      have : (a : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (2 * kb01) +
          (2 * ka01) * (b : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
          2 * ((a : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * kb01 +
               ka01 * (b : Matrix (Fin 2) (Fin 2) ℤ) 1 1) := by ring
      rw [this]; exact Int.mul_emod_right 2 _
    · rw [hm, hka10, hkb10]
      have : (2 * ka10) * (b : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
          (a : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (2 * kb10) =
          2 * (ka10 * (b : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
               (a : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * kb10) := by ring
      rw [this]; exact Int.mul_emod_right 2 _
  inv_mem' {a} ha := by
    rcases ha with ⟨ha00, ha11, ha01, ha10⟩
    have hinv : (a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 =
        !![(a : Matrix (Fin 2) (Fin 2) ℤ) 1 1, -(a : Matrix (Fin 2) (Fin 2) ℤ) 0 1;
           -(a : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (a : Matrix (Fin 2) (Fin 2) ℤ) 0 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hinv] <;> omega

private lemma u0_mem_gamma2Plus : legendreU0 ∈ gamma2Plus := by
  change _ ∧ _ ∧ _ ∧ _
  decide

private lemma u1_mem_gamma2Plus : legendreU1 ∈ gamma2Plus := by
  change _ ∧ _ ∧ _ ∧ _
  decide

private def uMat (t : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lMat (t : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

private def unipGen : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  Subgroup.closure
    ({u : Matrix.SpecialLinearGroup (Fin 2) ℂ |
        ∃ t : ℂ, (u : Matrix (Fin 2) (Fin 2) ℂ) = !![1, t; 0, 1]} ∪
     {l : Matrix.SpecialLinearGroup (Fin 2) ℂ |
        ∃ t : ℂ, (l : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; t, 1]})

private lemma uMat_mem (t : ℂ) : uMat t ∈ unipGen :=
  Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)

private lemma lMat_mem (t : ℂ) : lMat t ∈ unipGen :=
  Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)

private lemma mem_unipGen_of_c_ne_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hc : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) : g ∈ unipGen := by
  set a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hdet : a * d - b * c = 1 := by
    have h := g.prop
    rw [Matrix.det_fin_two] at h
    exact h
  have hfact : g = uMat ((a - 1) / c) * lMat c * uMat ((d - 1) / c) := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uMat, lMat, Matrix.mul_apply, Fin.sum_univ_two]
    · change a = 1 + (a - 1) / c * c
      field_simp [hc]; ring
    · change b = (1 + (a - 1) / c * c) * ((d - 1) / c) + (a - 1) / c
      field_simp [hc]; linear_combination -hdet
    · rfl
    · change d = c * ((d - 1) / c) + 1
      field_simp [hc]; ring
  rw [hfact]
  exact unipGen.mul_mem (unipGen.mul_mem (uMat_mem _) (lMat_mem _)) (uMat_mem _)

private lemma sl2_mem_unipGen (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : g ∈ unipGen := by
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0
  · exact mem_unipGen_of_c_ne_zero g hc
  · push Not at hc
    set a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    set d := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    have hdet : a * d = 1 := by
      have := g.prop
      simp only [Matrix.det_fin_two, hc, mul_zero, sub_zero] at this
      exact this
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    let w : Matrix.SpecialLinearGroup (Fin 2) ℂ := uMat 1 * lMat (-1) * uMat 1
    have hw_mem : w ∈ unipGen :=
      unipGen.mul_mem (unipGen.mul_mem (uMat_mem 1) (lMat_mem (-1))) (uMat_mem 1)
    have hwg_c : ((w * g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
      have hval : ((w * g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -a := by
        have hw_mat : (w : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
          dsimp only [w]
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [uMat, lMat, Matrix.mul_apply, Fin.sum_univ_two]
        rw [Matrix.SpecialLinearGroup.coe_mul, hw_mat]
        simp [Matrix.mul_apply, Fin.sum_univ_two, hc, a]
      rw [hval]
      exact neg_ne_zero.mpr ha
    have hwg_mem : w * g ∈ unipGen := mem_unipGen_of_c_ne_zero (w * g) hwg_c
    have hg_eq : g = w⁻¹ * (w * g) := by simp
    rw [hg_eq]
    exact unipGen.mul_mem (unipGen.inv_mem hw_mem) hwg_mem

end PureMonodromy

/-- **C03 (Lemma 3.1 Algebraic Core — Pure Legendre Monodromy):** -/
theorem lemma_3_1_pure_legendre_monodromy :
    (∀ g ∈ Subgroup.closure ({legendreU0, legendreU1} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 % 4 = 1 ∧
      (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 % 4 = 1 ∧
      (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 % 2 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 % 2 = 0) ∧
    ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∉
      Subgroup.closure ({legendreU0, legendreU1} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) ∧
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
          c • (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0])) := by
  have hle : Subgroup.closure ({legendreU0, legendreU1} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ≤
      PureMonodromy.gamma2Plus := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact PureMonodromy.u0_mem_gamma2Plus
    · exact PureMonodromy.u1_mem_gamma2Plus
  refine ⟨fun g hg => hle hg, ?_, ?_, PureMonodromy.sl2_mem_unipGen, ?_⟩
  · intro hneg
    have hmem := hle hneg
    have h00 : ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1 := by
      change (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = -1
      simp
    have h1 := hmem.1
    rw [h00] at h1
    norm_num at h1
  · intro ν hν P hP
    by_contra hP0
    have hfin : {z : ℂ | P.IsRoot z}.Finite := P.finite_setOfPred_isRoot hP0
    let f : ℤ → ℂ := fun k => ((2 * (ν : ℤ) * k : ℤ) : ℂ)
    have hinj : Function.Injective f := by
      intro k₁ k₂ hk
      have h1 : (2 * (ν : ℤ) * k₁ : ℤ) = 2 * (ν : ℤ) * k₂ := Int.cast_inj.mp hk
      have h2ν : (2 * (ν : ℤ)) ≠ 0 := by omega
      exact mul_left_cancel₀ h2ν h1
    have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
    have hsub : Set.range f ⊆ {z : ℂ | P.IsRoot z} := by
      rintro z ⟨k, rfl⟩
      exact hP k
    exact hinf (hfin.subset hsub)
  · intro X htr
    have htr' : X 0 0 + X 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    refine ⟨X 0 1, X 1 0, X 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination htr'

end EllipticSchanuel
