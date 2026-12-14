/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.Basic
public import EllipticSchanuel.Defs.UpstreamInputs
public import EllipticSchanuel.TrdegHelpers

/-!
# Pole-Free Universal-Extension Quasiperiod Identity (Lemma 4.1 — C09)

Proves `lemma_4_1_pole_free_quasiperiod` unconditionally from `QuasiperiodBridge E`
and Mathlib's `IntermediateField` / `IsAlgebraic` API, extracting the exact second-coordinate
formula `N η(ω*) = η(w*) = ∑ (β̄ᵢ ζ(pᵢ) + γ(βᵢ) pᵢ) + κ̃` with `κ̃` algebraic over
`Qbar(g₂, g₃)(wp(pᵢ) : βᵢ ≠ 0)` and deducing `IsAlgebraic (E.fieldK t p) (E.quasiperiod ω*)`
without ever evaluating `ζ` at a lattice pole.
-/

@[expose] public section

namespace EllipticSchanuel

/-- **C09 (Lemma 4.1 — Pole-Free Universal-Extension Quasiperiod Formula):**
For any genuine `OrientedLattice` `E` with `QuasiperiodBridge E`, any `p : Fin n → ℂ` avoiding
`Ω`, any `c : Fin n → ℂ`, and any `N ≥ 1` such that `βᵢ = N cᵢ ∈ End(E_Ω)` and
`w* = N ω* ∈ Ω` where `ω* = ∑ cᵢ pᵢ`:
using the per-curve function `γ = Q.gamma` (algebraic over `Qbar(g₂, g₃)` and zero on `ℤ`),
there exists `κ̃` algebraic over `Qbar(g₂, g₃)(wp(pᵢ) : βᵢ ≠ 0)` such that
`N · η(ω*) = η(w*) = ∑ (β̄ᵢ ζ(pᵢ) + γ(βᵢ) pᵢ) + κ̃`, and in particular
`IsAlgebraic (E.fieldK t p) (E.quasiperiod ω*)`. -/
theorem lemma_4_1_pole_free_quasiperiod (E : OrientedLattice) (Q : QuasiperiodBridge E)
    {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ) (c : Fin n → ℂ) (N : ℕ)
    (hp : ∀ i, p i ∉ E.lattice)
    (hN : 0 < N)
    (hβ : ∀ i, (N : ℂ) * c i ∈ E.endRing)
    (hw : (N : ℂ) * (∑ i : Fin n, c i * p i) ∈ E.lattice) :
    let ωStar := ∑ i : Fin n, c i * p i
    let wStar := (N : ℂ) * ωStar
    let β : Fin n → ℂ := fun i => (N : ℂ) * c i
    ∃ κTilde : ℂ,
      (∀ i, IsAlgebraic E.fieldInv (Q.gamma (β i))) ∧
      (∀ i, (∃ z : ℤ, β i = z) → Q.gamma (β i) = 0) ∧
      IsAlgebraic (IntermediateField.adjoin E.fieldInv
        {x | ∃ i, β i ≠ 0 ∧ x = E.wp (p i)}) κTilde ∧
      (N : ℂ) * E.quasiperiod ωStar = E.quasiperiod wStar ∧
      E.quasiperiod wStar =
        (∑ i : Fin n, (starRingEnd ℂ (β i) * E.zeta (p i) + Q.gamma (β i) * p i)) + κTilde ∧
      IsAlgebraic (E.fieldK t p) (E.quasiperiod ωStar) := by
  intro ωStar wStar β
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hsum : (∑ i : Fin n, β i * p i) = wStar := by
    simp only [β, wStar, ωStar, Finset.mul_sum, mul_assoc]
  obtain ⟨a, kf, ha_alg, hkf_alg, heq⟩ :=
    Q.quotient_second_coord p β wStar hp hβ hw hsum
  let suppSet : Set ℂ := {x | ∃ i, β i ≠ 0 ∧ x = E.wp (p i)}
  let Fsupp : IntermediateField E.fieldInv ℂ := IntermediateField.adjoin E.fieldInv suppSet
  let κTilde : ℂ :=
    kf - ∑ i : Fin n, starRingEnd ℂ (β i) * (if β i = 0 then 0 else a i)
  -- Helper: `conj (β i) ∈ Qbar ≤ E.fieldInv`
  have hconj_mem_Qbar : ∀ i, starRingEnd ℂ (β i) ∈ Qbar :=
    fun i => endRing_subset_Qbar E (E.endRing_conj_mem (hβ i))
  have hconj_mem_Fsupp : ∀ i, starRingEnd ℂ (β i) ∈ Fsupp := by
    intro i
    have h1 : starRingEnd ℂ (β i) ∈ E.fieldInv :=
      E.fieldInv.algebraMap_mem ⟨starRingEnd ℂ (β i), hconj_mem_Qbar i⟩
    exact Fsupp.algebraMap_mem ⟨starRingEnd ℂ (β i), h1⟩
  -- 1. `κTilde` is algebraic over `Fsupp`
  have hκ_alg : IsAlgebraic Fsupp κTilde := by
    apply isAlgebraic_sub Fsupp hkf_alg
    apply isAlgebraic_sum Fsupp Finset.univ
    intro i _
    by_cases hbi : β i = 0
    · simp only [hbi, ↓reduceIte, mul_zero]
      exact isAlgebraic_of_mem Fsupp Fsupp.zero_mem
    · simp only [hbi, ↓reduceIte]
      apply isAlgebraic_mul Fsupp (isAlgebraic_of_mem Fsupp (hconj_mem_Fsupp i))
      have hle : IntermediateField.adjoin E.fieldInv ({E.wp (p i)} : Set ℂ) ≤ Fsupp := by
        apply adjoin_subset_adjoin
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        exact ⟨i, hbi, hx⟩
      exact isAlgebraic_of_le hle (ha_alg i hbi)
  -- 2. `(N : ℂ) * E.quasiperiod ωStar = E.quasiperiod wStar`
  have hω_mem_Q : ωStar ∈ E.latticeQ := by
    have hwQ : wStar ∈ E.latticeQ := lattice_subset_latticeQ E hw
    have hω_eq : ωStar = ((N : ℚ)⁻¹ : ℚ) • wStar := by
      rw [Rat.smul_def]
      push_cast
      dsimp only [wStar]
      field_simp [hN0]
    rw [hω_eq]
    exact E.latticeQ.smul_mem _ hwQ
  have hN_qp : (N : ℂ) * E.quasiperiod ωStar = E.quasiperiod wStar := by
    have h := quasiperiod_rat_mul E hω_mem_Q (N : ℚ)
    simpa [wStar] using h.symm
  -- 3. Exact identity for `E.quasiperiod wStar`
  have hqp_eq : E.quasiperiod wStar =
      (∑ i : Fin n, (starRingEnd ℂ (β i) * E.zeta (p i) + Q.gamma (β i) * p i)) + κTilde := by
    have hneg := congrArg Neg.neg heq
    simp only [neg_neg] at hneg
    rw [hneg]
    dsimp only [κTilde]
    have hsplit :
        ∑ i : Fin n,
          (starRingEnd ℂ (β i) * (-E.zeta (p i) + if β i = 0 then 0 else a i) -
            Q.gamma (β i) * p i) =
        -(∑ i : Fin n, (starRingEnd ℂ (β i) * E.zeta (p i) + Q.gamma (β i) * p i)) +
          ∑ i : Fin n, starRingEnd ℂ (β i) * (if β i = 0 then 0 else a i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsplit]
    ring
  -- 4. `E.quasiperiod ωStar` is algebraic over `E.fieldK t p`
  have hqp_alg : IsAlgebraic (E.fieldK t p) (E.quasiperiod ωStar) := by
    have hKinv : E.fieldInv ≤ E.fieldK t p := fieldInv_le_fieldK E t p
    have hFsupp_le : Fsupp.restrictScalars Qbar ≤ E.fieldK t p := by
      have h1 : ∀ y ∈ suppSet, y ∈ E.fieldK t p := by
        rintro _ ⟨i, _, rfl⟩
        apply IntermediateField.subset_adjoin Qbar (E.KGenSet t p)
        left; right; exact ⟨i, rfl⟩
      intro y hy
      have : Fsupp.restrictScalars Qbar ≤ E.fieldK t p := by
        intro z hz
        -- `Fsupp` is generated over `E.fieldInv ≤ E.fieldK t p` by `suppSet ⊆ E.fieldK t p`
        have hsub : Fsupp ≤ (IntermediateField.adjoin E.fieldInv (E.fieldK t p : Set ℂ)) :=
          adjoin_subset_adjoin h1
        have hcollapse : (IntermediateField.adjoin E.fieldInv (E.fieldK t p : Set ℂ)).restrictScalars Qbar ≤
            E.fieldK t p := by
          intro u hu
          have hmem : u ∈ IntermediateField.adjoin E.fieldInv (E.fieldK t p : Set ℂ) := hu
          -- `E.fieldK t p` contains `E.fieldInv` and all of `E.fieldK t p`, so `extendScalars hKinv` works
          have hle2 : IntermediateField.adjoin E.fieldInv (E.fieldK t p : Set ℂ) ≤
              IntermediateField.extendScalars hKinv := by
            rw [IntermediateField.adjoin_le_iff]
            intro v hv
            exact hv
          exact hle2 hmem
        exact hcollapse (hsub hz)
      exact this hy
    have hκ_alg_K : IsAlgebraic (E.fieldK t p) κTilde := by
      let : Algebra Fsupp (E.fieldK t p) :=
        (IntermediateField.inclusion hFsupp_le).toAlgebra
      have : IsScalarTower Fsupp (E.fieldK t p) ℂ :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact IsAlgebraic.tower_top (E.fieldK t p) hκ_alg
    have hqp_w_alg : IsAlgebraic (E.fieldK t p) (E.quasiperiod wStar) := by
      rw [hqp_eq]
      apply isAlgebraic_add (E.fieldK t p) _ hκ_alg_K
      apply isAlgebraic_sum (E.fieldK t p) Finset.univ
      intro i _
      apply isAlgebraic_add (E.fieldK t p)
      · apply isAlgebraic_mul (E.fieldK t p)
        · exact isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, hconj_mem_Qbar i⟩)
        · apply isAlgebraic_of_mem
          apply IntermediateField.subset_adjoin Qbar (E.KGenSet t p)
          right; exact ⟨i, rfl⟩
      · apply isAlgebraic_mul (E.fieldK t p)
        · exact isAlgebraic_of_le hKinv (Q.gamma_alg (β i) (hβ i))
        · apply isAlgebraic_of_mem
          apply IntermediateField.subset_adjoin Qbar (E.KGenSet t p)
          left; left; right; exact ⟨i, rfl⟩
    have heq_div : E.quasiperiod ωStar = E.quasiperiod wStar / (N : ℂ) := by
      rw [← hN_qp, mul_div_cancel_left₀ _ hN0]
    rw [heq_div]
    exact isAlgebraic_div (E.fieldK t p) hqp_w_alg
      (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨(N : ℂ), natCast_mem_Qbar N⟩))
  refine ⟨κTilde, fun i => Q.gamma_alg (β i) (hβ i), ?_, hκ_alg, hN_qp, hqp_eq, hqp_alg⟩
  rintro i ⟨z, hz⟩
  rw [hz]
  exact Q.gamma_int_zero z

end EllipticSchanuel
