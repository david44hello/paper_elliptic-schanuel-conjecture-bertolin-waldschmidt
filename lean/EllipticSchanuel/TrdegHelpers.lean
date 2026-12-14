/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Transcendence Degree and Algebraicity Helpers

Reusable Mathlib-based lemmas for `IntermediateField`, `IsAlgebraic`, and `Algebra.trdeg`:
- Algebraicity closure under field operations, sums, and base-field enlargement.
- `Qbar` algebraically closed in `ℂ`, `E.endRing ⊆ Qbar`, and `E.endField ≤ Qbar`.
- Tower inequality `trdeg K F ≤ trdeg K E + S.card` when `F` is algebraic over `E(S)`.
- Cardinal-safe natural subtraction `((m + k : ℕ) : Cardinal) ≤ trdeg K F → (m : Cardinal) ≤ trdeg K E`.
- `AlgebraicIndependent K x` from `(Fintype.card ι : Cardinal) ≤ trdeg K (adjoin K (range x))`.
-/

@[expose] public section

namespace EllipticSchanuel

section Algebraicity

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Monotonicity of `IntermediateField.adjoin`. -/
lemma adjoin_subset_adjoin {S T : Set L} (h : S ⊆ T) :
    IntermediateField.adjoin K S ≤ IntermediateField.adjoin K T := by
  rw [IntermediateField.adjoin_le_iff]
  exact h.trans (IntermediateField.subset_adjoin K T)

/-- An element of `E` is algebraic over `E`. -/
lemma isAlgebraic_of_mem (E : IntermediateField K L) {x : L} (hx : x ∈ E) :
    IsAlgebraic E x := by
  have h : x = algebraMap E L ⟨x, hx⟩ := rfl
  rw [h]
  exact isAlgebraic_algebraMap (⟨x, hx⟩ : E)

/-- Enlarging the base intermediate field preserves algebraicity. -/
lemma isAlgebraic_of_le {E F : IntermediateField K L} (hEF : E ≤ F) {x : L}
    (hx : IsAlgebraic E x) : IsAlgebraic F x := by
  let : Algebra E F := (IntermediateField.inclusion hEF).toAlgebra
  have : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsAlgebraic.tower_top F hx

/-- Algebraicity over an intermediate field is closed under addition. -/
lemma isAlgebraic_add (E : IntermediateField K L) {x y : L}
    (hx : IsAlgebraic E x) (hy : IsAlgebraic E y) : IsAlgebraic E (x + y) :=
  (hx.isIntegral.add hy.isIntegral).isAlgebraic

/-- Algebraicity over an intermediate field is closed under negation. -/
lemma isAlgebraic_neg (E : IntermediateField K L) {x : L}
    (hx : IsAlgebraic E x) : IsAlgebraic E (-x) :=
  hx.isIntegral.neg.isAlgebraic

/-- Algebraicity over an intermediate field is closed under subtraction. -/
lemma isAlgebraic_sub (E : IntermediateField K L) {x y : L}
    (hx : IsAlgebraic E x) (hy : IsAlgebraic E y) : IsAlgebraic E (x - y) :=
  (hx.isIntegral.sub hy.isIntegral).isAlgebraic

/-- Algebraicity over an intermediate field is closed under multiplication. -/
lemma isAlgebraic_mul (E : IntermediateField K L) {x y : L}
    (hx : IsAlgebraic E x) (hy : IsAlgebraic E y) : IsAlgebraic E (x * y) :=
  (hx.isIntegral.mul hy.isIntegral).isAlgebraic

/-- Algebraicity over an intermediate field is closed under finite sums. -/
lemma isAlgebraic_sum {ι : Type*} (E : IntermediateField K L) (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, IsAlgebraic E (f i)) : IsAlgebraic E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isAlgebraic_of_mem E E.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isAlgebraic_add E (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Algebraicity over a field is closed under inverses. -/
lemma isAlgebraic_inv (E : IntermediateField K L) {x : L} (hx : IsAlgebraic E x) :
    IsAlgebraic E x⁻¹ := by
  by_cases h0 : x = 0
  · subst h0; simpa using isAlgebraic_of_mem E E.zero_mem
  · exact IsAlgebraic.inv hx

/-- Algebraicity over a field is closed under division. -/
lemma isAlgebraic_div (E : IntermediateField K L) {x y : L}
    (hx : IsAlgebraic E x) (hy : IsAlgebraic E y) : IsAlgebraic E (x / y) := by
  rw [div_eq_mul_inv]
  exact isAlgebraic_mul E hx (isAlgebraic_inv E hy)

/-- Transitivity of algebraicity for an element algebraic over `adjoin E S` when every element of `S`
is algebraic over `E`. -/
lemma isAlgebraic_of_adjoin_isAlgebraic (E : IntermediateField K L) {S : Set L}
    (hS : ∀ y ∈ S, IsAlgebraic E y) {x : L}
    (hx : IsAlgebraic (IntermediateField.adjoin E S) x) :
    IsAlgebraic E x := by
  have : Algebra.IsAlgebraic E (IntermediateField.adjoin E S) :=
    IntermediateField.isAlgebraic_adjoin (fun y hy => (hS y hy).isIntegral)
  have : Algebra.IsIntegral E (IntermediateField.adjoin E S) :=
    Algebra.IsAlgebraic.isIntegral
  exact (isIntegral_trans x hx.isIntegral).isAlgebraic

/-- If every element of `S` is algebraic over `E`, then every element of `adjoin E S` is
algebraic over `E`. -/
lemma isAlgebraic_of_mem_adjoin_isAlgebraic (E : IntermediateField K L) {S : Set L}
    (hS : ∀ y ∈ S, IsAlgebraic E y) {x : L}
    (hx : x ∈ IntermediateField.adjoin E S) :
    IsAlgebraic E x :=
  isAlgebraic_of_adjoin_isAlgebraic E hS (isAlgebraic_of_mem _ hx)

/-- If every generator in `T` is algebraic over `E`, then every element of `IntermediateField.adjoin K T`
is algebraic over `E`. -/
lemma isAlgebraic_of_mem_adjoin_base (E : IntermediateField K L) {T : Set L}
    (hT : ∀ y ∈ T, IsAlgebraic E y) {x : L}
    (hx : x ∈ IntermediateField.adjoin K T) :
    IsAlgebraic E x := by
  have hx' : x ∈ IntermediateField.adjoin E T := by
    have hsub : IntermediateField.adjoin K T ≤ (IntermediateField.adjoin E T).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact IntermediateField.subset_adjoin E T hy
    exact hsub hx
  exact isAlgebraic_of_mem_adjoin_isAlgebraic E hT hx'

end Algebraicity

section QbarAndLattice

/-- An element of `ℂ` is algebraic over `Qbar` iff it belongs to `Qbar`. -/
lemma isAlgebraic_Qbar_iff_mem {x : ℂ} : IsAlgebraic Qbar x ↔ x ∈ Qbar := by
  constructor
  · intro hx
    have : Algebra.IsIntegral ℚ Qbar :=
      ⟨fun y => (isIntegral_algHom_iff Qbar.val Subtype.val_injective).mp
        (mem_algebraicClosure_iff'.mp y.2)⟩
    exact mem_algebraicClosure_iff'.mpr (isIntegral_trans x hx.isIntegral)
  · intro hx
    exact isAlgebraic_of_mem Qbar hx

/-- `Qbar` contains `ℚ` as elements of `ℂ`. -/
lemma ratCast_mem_Qbar (q : ℚ) : (q : ℂ) ∈ Qbar :=
  Qbar.algebraMap_mem q

/-- `Qbar` contains `ℤ` as elements of `ℂ`. -/
lemma intCast_mem_Qbar (z : ℤ) : (z : ℂ) ∈ Qbar :=
  intCast_mem Qbar z

/-- `Qbar` contains `ℕ` as elements of `ℂ`. -/
lemma natCast_mem_Qbar (n : ℕ) : (n : ℂ) ∈ Qbar :=
  natCast_mem Qbar n

/-- Every element of `E.endRing` is algebraic over `ℚ` (satisfies a monic quadratic over `ℤ`),
hence belongs to `Qbar`. -/
lemma endRing_subset_Qbar (E : OrientedLattice) {α : ℂ} (hα : α ∈ E.endRing) : α ∈ Qbar := by
  rcases E.endRing_quad hα with ⟨a, b, c, d, _, _, hq⟩
  rw [mem_algebraicClosure_iff']
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ((a + d : ℤ) : ℚ) * Polynomial.X +
    Polynomial.C ((a * d - b * c : ℤ) : ℚ), ?_, ?_⟩
  · have hdeg : (Polynomial.C ((a + d : ℤ) : ℚ) * Polynomial.X -
        Polynomial.C ((a * d - b * c : ℤ) : ℚ)).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
      have h1 : (Polynomial.C ((a + d : ℤ) : ℚ) * Polynomial.X).degree ≤ 1 := by
        calc (Polynomial.C ((a + d : ℤ) : ℚ) * Polynomial.X).degree
            ≤ (Polynomial.C ((a + d : ℤ) : ℚ)).degree + Polynomial.X.degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ = 1 := by norm_num
      have h2 : (Polynomial.C ((a * d - b * c : ℤ) : ℚ)).degree ≤ 1 :=
        Polynomial.degree_C_le.trans (by norm_num)
      calc (Polynomial.C ((a + d : ℤ) : ℚ) * Polynomial.X -
            Polynomial.C ((a * d - b * c : ℤ) : ℚ)).degree
          ≤ max (Polynomial.C ((a + d : ℤ) : ℚ) * Polynomial.X).degree
            (Polynomial.C ((a * d - b * c : ℤ) : ℚ)).degree := Polynomial.degree_sub_le _ _
        _ ≤ 1 := max_le h1 h2
        _ < (2 : WithBot ℕ) := by decide
        _ = (Polynomial.X ^ 2 : Polynomial ℚ).degree := by simp
    have heq : Polynomial.X ^ 2 - Polynomial.C ((a + d : ℤ) : ℚ) * Polynomial.X +
        Polynomial.C ((a * d - b * c : ℤ) : ℚ) =
        Polynomial.X ^ 2 - (Polynomial.C ((a + d : ℤ) : ℚ) * Polynomial.X -
        Polynomial.C ((a * d - b * c : ℤ) : ℚ)) := by ring
    rw [heq]
    exact (Polynomial.monic_X_pow 2).sub_of_left hdeg
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simpa [Rat.cast_intCast] using hq

/-- Every element of `E.endField` lies in `Qbar`. -/
lemma endField_le_Qbar (E : OrientedLattice) : E.endField ≤ Qbar := by
  intro c hc
  rcases hc with ⟨N, hN, hNc⟩
  have h1 : (N : ℂ) * c ∈ Qbar := endRing_subset_Qbar E hNc
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have h2 : c = (N : ℂ)⁻¹ * ((N : ℂ) * c) := by field_simp [hN0]
  rw [h2]
  exact Qbar.mul_mem (Qbar.inv_mem (natCast_mem_Qbar N)) h1

/-- `E.fieldInv ≤ E.fieldK t p`. -/
lemma fieldInv_le_fieldK (E : OrientedLattice) {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ) :
    E.fieldInv ≤ E.fieldK t p := by
  unfold OrientedLattice.fieldInv OrientedLattice.fieldK OrientedLattice.KGenSet
  apply adjoin_subset_adjoin
  intro x hx
  left; left; left; right
  exact hx

/-- `OrientedLattice.fieldK0 t p ≤ E.fieldK t p`. -/
lemma fieldK0_le_fieldK (E : OrientedLattice) {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ) :
    OrientedLattice.fieldK0 t p ≤ E.fieldK t p := by
  unfold OrientedLattice.fieldK0 OrientedLattice.fieldK OrientedLattice.KGenSet
  apply adjoin_subset_adjoin
  intro x hx
  rcases hx with ht | hp
  · left; left; left; left; left; exact ht
  · left; left; right; exact hp

/-- `E.fieldK t p ≤ E.fieldKPer t p`. -/
lemma fieldK_le_fieldKPer (E : OrientedLattice) {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ) :
    E.fieldK t p ≤ E.fieldKPer t p := by
  unfold OrientedLattice.fieldK OrientedLattice.fieldKPer
  exact adjoin_subset_adjoin Set.subset_union_left

/-- `E.fieldInv = ⊥` when `E.g₂ ∈ Qbar` and `E.g₃ ∈ Qbar`. -/
lemma fieldInv_eq_bot (E : OrientedLattice) (hg2 : E.g₂ ∈ Qbar) (hg3 : E.g₃ ∈ Qbar) :
    E.fieldInv = ⊥ := by
  apply le_antisymm _ bot_le
  unfold OrientedLattice.fieldInv
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨⟨E.g₂, hg2⟩, rfl⟩
  · exact ⟨⟨E.g₃, hg3⟩, rfl⟩

/-- Every element of `E.latticeK` belongs to `E.latticeQ`. -/
lemma latticeK_subset_latticeQ (E : OrientedLattice) {z : ℂ} (hz : z ∈ E.latticeK) :
    z ∈ E.latticeQ := by
  unfold OrientedLattice.latticeK at hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · intro x hx
    exact Submodule.subset_span hx
  · exact E.latticeQ.zero_mem
  · intro x y _ _ hx hy
    exact E.latticeQ.add_mem hx hy
  · intro c x _ hx
    have hcm : (c : ℂ) ∈ E.endField := c.2
    rcases hcm with ⟨N, hN, hNc⟩
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    rw [OrientedLattice.latticeQ, Submodule.mem_span_pair] at hx ⊢
    rcases hx with ⟨q₁, q₂, rfl⟩
    rcases E.endRing_matrix hNc with ⟨a, b, c', d, h1, h2⟩
    refine ⟨(q₁ * a + q₂ * c') / N, (q₁ * b + q₂ * d) / N, ?_⟩
    change ((q₁ * a + q₂ * c') / N : ℚ) • E.ω₁ + ((q₁ * b + q₂ * d) / N : ℚ) • E.ω₂ =
      (c : ℂ) * ((q₁ : ℚ) • E.ω₁ + (q₂ : ℚ) • E.ω₂)
    simp only [Rat.smul_def]
    push_cast
    apply mul_left_cancel₀ hN0
    have hmul1 : (N : ℂ) * ((c : ℂ) * E.ω₁) = (a : ℂ) * E.ω₁ + (b : ℂ) * E.ω₂ := by
      rw [← mul_assoc]; exact h1
    have hmul2 : (N : ℂ) * ((c : ℂ) * E.ω₂) = (c' : ℂ) * E.ω₁ + (d : ℂ) * E.ω₂ := by
      rw [← mul_assoc]; exact h2
    field_simp [hN0]
    linear_combination (q₁ : ℂ) * (-hmul1) + (q₂ : ℂ) * (-hmul2)

/-- Every element of `E.latticeQ` belongs to `E.latticeK`. -/
lemma latticeQ_subset_latticeK (E : OrientedLattice) {z : ℂ} (hz : z ∈ E.latticeQ) :
    z ∈ E.latticeK := by
  rw [OrientedLattice.latticeQ, Submodule.mem_span_pair] at hz
  rcases hz with ⟨q₁, q₂, rfl⟩
  rw [Rat.smul_def, Rat.smul_def]
  have h1' : (q₁ : ℂ) * E.ω₁ = (⟨(q₁ : ℂ), E.endField.algebraMap_mem q₁⟩ : E.endField) • E.ω₁ := rfl
  have h2' : (q₂ : ℂ) * E.ω₂ = (⟨(q₂ : ℂ), E.endField.algebraMap_mem q₂⟩ : E.endField) • E.ω₂ := rfl
  rw [h1', h2']
  exact E.latticeK.add_mem
    (E.latticeK.smul_mem _ (Submodule.subset_span (by simp)))
    (E.latticeK.smul_mem _ (Submodule.subset_span (by simp)))

/-- Every element of `E.lattice` belongs to `E.latticeQ`. -/
lemma lattice_subset_latticeQ (E : OrientedLattice) {z : ℂ} (hz : z ∈ E.lattice) :
    z ∈ E.latticeQ := by
  rw [PeriodPair.mem_lattice] at hz
  rcases hz with ⟨m, n, rfl⟩
  rw [OrientedLattice.latticeQ, Submodule.mem_span_pair]
  refine ⟨(m : ℚ), (n : ℚ), ?_⟩
  simp [Rat.smul_def]

/-- `E.quasiperiod` scales by rational numbers on `E.latticeQ`. -/
lemma quasiperiod_rat_mul (E : OrientedLattice) {z : ℂ} (hz : z ∈ E.latticeQ) (q : ℚ) :
    E.quasiperiod ((q : ℂ) * z) = (q : ℂ) * E.quasiperiod z := by
  rw [OrientedLattice.latticeQ, Submodule.mem_span_pair] at hz
  rcases hz with ⟨a, b, rfl⟩
  have h1 : (q : ℂ) * ((a : ℚ) • E.ω₁ + (b : ℚ) • E.ω₂) =
      ((q * a : ℚ) : ℂ) * E.ω₁ + ((q * b : ℚ) : ℂ) * E.ω₂ := by
    simp only [Rat.smul_def]; push_cast; ring
  have h2 : (a : ℚ) • E.ω₁ + (b : ℚ) • E.ω₂ = (a : ℂ) * E.ω₁ + (b : ℂ) * E.ω₂ := by
    simp [Rat.smul_def]
  rw [h1, h2, E.quasiperiod_comb, E.quasiperiod_comb]
  push_cast; ring

end QbarAndLattice

section Trdeg

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Helper: `trdeg K (IntermediateField.adjoin K S) ≤ #S`. -/
lemma trdeg_adjoin_le_cardinalMk (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) :
    Algebra.trdeg K (IntermediateField.adjoin K S) ≤ Cardinal.mk S := by
  let F := IntermediateField.adjoin K S
  let S' : Set F := {x : F | (x : L) ∈ S}
  have hS'_eq : Cardinal.mk S' = Cardinal.mk S := by
    refine Cardinal.mk_congr ⟨fun x => ⟨x.1.1, x.2⟩,
      fun y => ⟨⟨y.1, IntermediateField.subset_adjoin K S y.2⟩, y.2⟩,
      fun x => by ext; rfl, fun y => by ext; rfl⟩
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin K S') F := by
    constructor
    intro x
    have hx : (x : L) ∈ IntermediateField.adjoin K S := x.2
    rw [IntermediateField.mem_adjoin_iff_div] at hx
    obtain ⟨p, hp, q, hq, hpq⟩ := hx
    by_cases hq0 : q = 0
    · have hx0 : x = 0 := Subtype.ext (by rw [hpq, hq0, div_zero]; rfl)
      rw [hx0]
      exact isAlgebraic_zero
    have hlift : ∀ z ∈ Algebra.adjoin K S,
        ∃ z' : F, (z' : L) = z ∧ z' ∈ Algebra.adjoin K S' := by
      intro z hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · intro y hy
        exact ⟨⟨y, IntermediateField.subset_adjoin K S hy⟩, rfl,
          Algebra.subset_adjoin hy⟩
      · intro r
        exact ⟨algebraMap K F r, rfl, Subalgebra.algebraMap_mem _ r⟩
      · rintro y₁ y₂ _ _ ⟨z₁, hz₁, hm₁⟩ ⟨z₂, hz₂, hm₂⟩
        exact ⟨z₁ + z₂, by simp [hz₁, hz₂], add_mem hm₁ hm₂⟩
      · rintro y₁ y₂ _ _ ⟨z₁, hz₁, hm₁⟩ ⟨z₂, hz₂, hm₂⟩
        exact ⟨z₁ * z₂, by simp [hz₁, hz₂], mul_mem hm₁ hm₂⟩
    obtain ⟨p', hp'val, hp'mem⟩ := hlift p hp
    obtain ⟨q', hq'val, hq'mem⟩ := hlift q hq
    refine ⟨Polynomial.C ⟨q', hq'mem⟩ * Polynomial.X - Polynomial.C ⟨p', hp'mem⟩, ?_, ?_⟩
    · intro hzero
      have hcoeff := congrArg (fun P => P.coeff 1) hzero
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hcoeff
      apply hq0
      rw [← hq'val]
      exact congrArg (fun t : Algebra.adjoin K S' => (t.1 : L)) hcoeff
    · simp only [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      apply Subtype.ext
      change (q' : L) * (x : L) - (p' : L) = 0
      rw [hq'val, hp'val, hpq, mul_div_cancel₀ _ hq0, sub_self]
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := K) (A := F) S'
  rwa [hS'_eq] at hle

/-- Monotonicity of `trdeg` for `E ≤ F : IntermediateField K L`. -/
lemma trdeg_le_of_le {E F : IntermediateField K L} (hEF : E ≤ F) :
    Algebra.trdeg K E ≤ Algebra.trdeg K F :=
  trdeg_le_of_injective (IntermediateField.inclusion hEF)
    (IntermediateField.inclusion_injective hEF)

/-- Equality of `trdeg` when `E ≤ F` and every element of `F` is algebraic over `E`. -/
lemma trdeg_eq_of_isAlgebraic_le {E F : IntermediateField K L} (hEF : E ≤ F)
    (halg : ∀ x ∈ F, IsAlgebraic E x) :
    Algebra.trdeg K E = Algebra.trdeg K F := by
  let : Algebra E F := (IntermediateField.inclusion hEF).toAlgebra
  have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul E F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IntermediateField.inclusion_injective hEF)
  have hAlg : Algebra.IsAlgebraic E F := by
    constructor
    intro x
    obtain ⟨P, hP0, hProot⟩ := halg x.1 x.2
    refine ⟨P, hP0, ?_⟩
    apply Subtype.ext
    have hmap : ((Polynomial.aeval x P : F) : L) = Polynomial.aeval (x : L) P := by
      have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom E F L) x P
      simpa using h.symm
    rw [hmap, hProot]
    rfl
  rw [← trdeg_add_eq K E (A := F), trdeg_eq_zero_iff.mpr hAlg, add_zero]

/-- Tower upper bound: if `E ≤ F` and every element of `F` is algebraic over `IntermediateField.adjoin E S`,
then `trdeg K F ≤ trdeg K E + S.card`. -/
lemma trdeg_le_add_of_alg_over_adjoin (E F : IntermediateField K L) (_hEF : E ≤ F)
    (S : Finset L)
    (halg : ∀ x ∈ F, IsAlgebraic (IntermediateField.adjoin E (S : Set L)) x) :
    Algebra.trdeg K F ≤ Algebra.trdeg K E + (S.card : Cardinal) := by
  let ES : IntermediateField E L := IntermediateField.adjoin E (S : Set L)
  let ESk : IntermediateField K L := ES.restrictScalars K
  let G : IntermediateField K L := ESk ⊔ F
  have hFG : F ≤ G := le_sup_right
  have hESk_le_G : ESk ≤ G := le_sup_left
  -- Step 1: `trdeg K F ≤ trdeg K G`
  have h1 : Algebra.trdeg K F ≤ Algebra.trdeg K G := trdeg_le_of_le hFG
  -- Step 2: `trdeg K ESk = trdeg K G` because every element of `G` is algebraic over `ESk`
  have h2 : Algebra.trdeg K ESk = Algebra.trdeg K G := by
    apply trdeg_eq_of_isAlgebraic_le hESk_le_G
    intro x hx
    have hleG : G ≤ (IntermediateField.adjoin ESk (F : Set L)).restrictScalars K := by
      refine sup_le ?_ ?_
      · intro y hy; exact (IntermediateField.adjoin ESk (F : Set L)).algebraMap_mem ⟨y, hy⟩
      · intro y hy; exact IntermediateField.subset_adjoin ESk (F : Set L) hy
    have hx' : x ∈ IntermediateField.adjoin ESk (F : Set L) := hleG hx
    apply isAlgebraic_of_mem_adjoin_isAlgebraic ESk _ hx'
    intro y hy
    obtain ⟨P, hP0, hProot⟩ := halg y hy
    exact ⟨P, hP0, hProot⟩
  -- Step 3: `trdeg K ESk = trdeg K E + trdeg E ES`
  have hE_le_ESk : E ≤ ESk := fun y hy => ES.algebraMap_mem ⟨y, hy⟩
  let : Algebra E ESk := (IntermediateField.inclusion hE_le_ESk).toAlgebra
  have : IsScalarTower K E ESk := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul E ESk :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IntermediateField.inclusion_injective hE_le_ESk)
  have h3 : Algebra.trdeg K ESk = Algebra.trdeg K E + Algebra.trdeg E ES := by
    have hadd := trdeg_add_eq K E (A := ESk)
    have heq : Algebra.trdeg E ESk = Algebra.trdeg E ES := by
      let e : ESk ≃ₐ[E] ES :=
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      exact le_antisymm
        (trdeg_le_of_injective e.toAlgHom e.injective)
        (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
    rw [← hadd, heq]
  -- Step 4: `trdeg E ES ≤ #S = S.card`
  have h4 : Algebra.trdeg E ES ≤ (S.card : Cardinal) := by
    calc Algebra.trdeg E ES ≤ Cardinal.mk (S : Set L) := trdeg_adjoin_le_cardinalMk E (S : Set L)
      _ = (S.card : Cardinal) := by simp
  calc Algebra.trdeg K F ≤ Algebra.trdeg K G := h1
    _ = Algebra.trdeg K ESk := h2.symm
    _ = Algebra.trdeg K E + Algebra.trdeg E ES := h3
    _ ≤ Algebra.trdeg K E + (S.card : Cardinal) := add_le_add_right h4 _

/-- Cardinal-safe natural subtraction lemma: if `m + S.card ≤ trdeg K F` and `F` is algebraic
over `E(S)` (with `E ≤ F`), then `m ≤ trdeg K E`. -/
lemma nat_le_trdeg_of_add_le (E F : IntermediateField K L) (hEF : E ≤ F)
    (S : Finset L)
    (halg : ∀ x ∈ F, IsAlgebraic (IntermediateField.adjoin E (S : Set L)) x)
    {m : ℕ} (hbound : ((m + S.card : ℕ) : Cardinal) ≤ Algebra.trdeg K F) :
    (m : Cardinal) ≤ Algebra.trdeg K E := by
  have hle := hbound.trans (trdeg_le_add_of_alg_over_adjoin E F hEF S halg)
  by_cases hfin : Algebra.trdeg K E < Cardinal.aleph0
  · obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hd] at hle ⊢
    rw [← Nat.cast_add] at hle
    exact_mod_cast (Nat.add_le_add_iff_right.mp (by exact_mod_cast hle))
  · have hinf : Cardinal.aleph0 ≤ Algebra.trdeg K E := le_of_not_gt hfin
    exact (Cardinal.natCast_lt_aleph0 (n := m)).le.trans hinf

/-- Upper bound `trdeg K F ≤ S.card` when every element of `F` is algebraic over `adjoin K S`. -/
lemma trdeg_le_finset_card (F : IntermediateField K L) (S : Finset L)
    (halg : ∀ x ∈ F, IsAlgebraic (IntermediateField.adjoin K (S : Set L)) x) :
    Algebra.trdeg K F ≤ (S.card : Cardinal) := by
  let KS : IntermediateField K L := IntermediateField.adjoin K (S : Set L)
  let G : IntermediateField K L := KS ⊔ F
  have h1 : Algebra.trdeg K F ≤ Algebra.trdeg K G := trdeg_le_of_le le_sup_right
  have h2 : Algebra.trdeg K KS = Algebra.trdeg K G := by
    apply trdeg_eq_of_isAlgebraic_le le_sup_left
    intro x hx
    have hleG : G ≤ (IntermediateField.adjoin KS (F : Set L)).restrictScalars K := by
      refine sup_le ?_ ?_
      · intro y hy; exact (IntermediateField.adjoin KS (F : Set L)).algebraMap_mem ⟨y, hy⟩
      · intro y hy; exact IntermediateField.subset_adjoin KS (F : Set L) hy
    exact isAlgebraic_of_mem_adjoin_isAlgebraic KS halg (hleG hx)
  calc Algebra.trdeg K F ≤ Algebra.trdeg K G := h1
    _ = Algebra.trdeg K KS := h2.symm
    _ ≤ Cardinal.mk (S : Set L) := trdeg_adjoin_le_cardinalMk K (S : Set L)
    _ = (S.card : Cardinal) := by simp

/-- If `Fintype.card ι ≤ trdeg K (IntermediateField.adjoin K (Set.range x))`, then `x : ι → L`
is algebraically independent over `K`. -/
lemma algebraicIndependent_of_card_le_trdeg {ι : Type} [Fintype ι] {K L : Type}
    [Field K] [Field L] [Algebra K L] (x : ι → L)
    (h : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))) :
    AlgebraicIndependent K x := by
  let F := IntermediateField.adjoin K (Set.range x)
  let x' : ι → F := fun i => ⟨x i, IntermediateField.subset_adjoin K (Set.range x) ⟨i, rfl⟩⟩
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x')) F := by
    constructor
    intro y
    have hy : (y : L) ∈ IntermediateField.adjoin K (Set.range x) := y.2
    rw [IntermediateField.mem_adjoin_iff_div] at hy
    obtain ⟨p, hp, q, hq, hpq⟩ := hy
    by_cases hq0 : q = 0
    · have hy0 : y = 0 := Subtype.ext (by rw [hpq, hq0, div_zero]; rfl)
      rw [hy0]
      exact isAlgebraic_zero
    have hlift : ∀ z ∈ Algebra.adjoin K (Set.range x),
        ∃ z' : F, (z' : L) = z ∧ z' ∈ Algebra.adjoin K (Set.range x') := by
      intro z hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        exact ⟨x' i, rfl, Algebra.subset_adjoin ⟨i, rfl⟩⟩
      · intro r
        exact ⟨algebraMap K F r, rfl, Subalgebra.algebraMap_mem _ r⟩
      · rintro _ _ _ _ ⟨z₁, hz₁, hm₁⟩ ⟨z₂, hz₂, hm₂⟩
        exact ⟨z₁ + z₂, by simp [hz₁, hz₂], add_mem hm₁ hm₂⟩
      · rintro _ _ _ _ ⟨z₁, hz₁, hm₁⟩ ⟨z₂, hz₂, hm₂⟩
        exact ⟨z₁ * z₂, by simp [hz₁, hz₂], mul_mem hm₁ hm₂⟩
    obtain ⟨p', hp'val, hp'mem⟩ := hlift p hp
    obtain ⟨q', hq'val, hq'mem⟩ := hlift q hq
    refine ⟨Polynomial.C ⟨q', hq'mem⟩ * Polynomial.X - Polynomial.C ⟨p', hp'mem⟩, ?_, ?_⟩
    · intro hzero
      have hcoeff := congrArg (fun P => P.coeff 1) hzero
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hcoeff
      apply hq0
      rw [← hq'val]
      exact congrArg (fun t : Algebra.adjoin K (Set.range x') => (t.1 : L)) hcoeff
    · simp only [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      apply Subtype.ext
      change (q' : L) * (y : L) - (p' : L) = 0
      rw [hq'val, hp'val, hpq, mul_div_cancel₀ _ hq0, sub_self]
  have hcard : Cardinal.mk ι ≤ Algebra.trdeg K F := by
    simpa [Cardinal.mk_fintype] using h
  have htb : IsTranscendenceBasis K x' :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := K) (A := F) x' hcard
  have hind' : AlgebraicIndependent K x' := htb.1
  have hcomp : F.val.comp (MvPolynomial.aeval x') = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext (fun _ => by simp [x'])
  intro p₁ p₂ hpeq
  apply hind'
  apply Subtype.val_injective
  have h1 : (MvPolynomial.aeval x' p₁ : L) = MvPolynomial.aeval x p₁ :=
    AlgHom.congr_fun hcomp p₁
  have h2 : (MvPolynomial.aeval x' p₂ : L) = MvPolynomial.aeval x p₂ :=
    AlgHom.congr_fun hcomp p₂
  rw [h1, h2]
  exact hpeq

end Trdeg

end EllipticSchanuel
