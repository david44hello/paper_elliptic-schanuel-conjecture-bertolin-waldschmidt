/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.Basic
public import EllipticSchanuel.Defs.UpstreamInputs
public import EllipticSchanuel.TrdegHelpers
public import EllipticSchanuel.PoleFreeQuasiperiod

/-!
# Split Semi-Elliptic and Elliptic Schanuel Conjectures (Theorem 1.2 & Corollary 1.3 — C10, C11)

Proves the direct `(e, b, t₀)` period-intersection elimination without evaluating `ζ` at lattice
poles, deducing:
- `thm_1_2_split_semi_elliptic_schanuel_of_thm11` (Theorem 1.2 / `[BW25, Conj. 2.1]`)
- `cor_1_3_elliptic_schanuel_of_thm11` (Corollary 1.3 / `[BW25, Conj. 2.2]`)
from Theorem 1.1 (`C08`), `ClassicalWeierstrassFacts E`, and Lemma 4.1 (`C09`).
-/

@[expose] public section

namespace EllipticSchanuel

section PeriodIntersectionRanks

/-- `finrank ℚ toricPeriodLine = 1`. -/
lemma finrank_toricPeriodLine : Module.finrank ℚ toricPeriodLine = 1 := by
  unfold toricPeriodLine
  exact finrank_span_singleton theta_ne_zero

/-- `t0 t ≤ 1`. -/
lemma t0_le_one {s : ℕ} (t : Fin s → ℂ) : t0 t ≤ 1 := by
  unfold t0
  have : Module.Finite ℚ toricPeriodLine :=
    Module.Finite.span_of_finite ℚ (Set.finite_singleton theta)
  calc Module.finrank ℚ (toricPeriodLine ⊓ Submodule.span ℚ (Set.range t) : Submodule ℚ ℂ)
      ≤ Module.finrank ℚ toricPeriodLine := Submodule.finrank_mono inf_le_left
    _ = 1 := finrank_toricPeriodLine

/-- `t0 t = 1 ↔ theta ∈ Submodule.span ℚ (Set.range t)`. -/
lemma t0_eq_one_iff {s : ℕ} (t : Fin s → ℂ) :
    t0 t = 1 ↔ theta ∈ Submodule.span ℚ (Set.range t) := by
  have : Module.Finite ℚ toricPeriodLine :=
    Module.Finite.span_of_finite ℚ (Set.finite_singleton theta)
  constructor
  · intro h1
    have heq : (toricPeriodLine ⊓ Submodule.span ℚ (Set.range t) : Submodule ℚ ℂ) = toricPeriodLine := by
      apply Submodule.eq_of_le_of_finrank_eq inf_le_left
      change t0 t = Module.finrank ℚ toricPeriodLine
      rw [h1, finrank_toricPeriodLine]
    have hmem : theta ∈ (toricPeriodLine ⊓ Submodule.span ℚ (Set.range t) : Submodule ℚ ℂ) := by
      rw [heq]
      exact Submodule.subset_span (Set.mem_singleton theta)
    exact hmem.2
  · intro hth
    have hle : toricPeriodLine ≤ Submodule.span ℚ (Set.range t) := by
      unfold toricPeriodLine
      rw [Submodule.span_singleton_le_iff_mem]
      exact hth
    unfold t0
    rw [inf_eq_left.mpr hle, finrank_toricPeriodLine]

/-- `t0 t = 0 ↔ theta ∉ Submodule.span ℚ (Set.range t)`. -/
lemma t0_eq_zero_iff {s : ℕ} (t : Fin s → ℂ) :
    t0 t = 0 ↔ theta ∉ Submodule.span ℚ (Set.range t) := by
  have hle := t0_le_one t
  rw [← t0_eq_one_iff]
  omega

/-- Rank-nullity on the toric span: `sPrime t + t0 t = s` whenever `t` is `ℚ`-linearly independent. -/
lemma sPrime_add_t0_eq {s : ℕ} (t : Fin s → ℂ) (ht : LinearIndependent ℚ t) :
    sPrime t + t0 t = s := by
  let T : Submodule ℚ ℂ := Submodule.span ℚ (Set.range t)
  have : Module.Finite ℚ T := Module.Finite.span_of_finite ℚ (Set.finite_range t)
  let f : T →ₗ[ℚ] ℂ ⧸ toricPeriodLine := (Submodule.mkQ toricPeriodLine).comp T.subtype
  have hrange : LinearMap.range f = Submodule.map (Submodule.mkQ toricPeriodLine) T := by
    ext x
    simp [f, Submodule.mem_map, LinearMap.mem_range]
  have hker : Module.finrank ℚ (LinearMap.ker f) = t0 t := by
    let e : LinearMap.ker f ≃ₗ[ℚ] (toricPeriodLine ⊓ T : Submodule ℚ ℂ) :=
      { toFun := fun ⟨⟨x, hxT⟩, hxf⟩ =>
          ⟨x, ⟨by simpa [f, Submodule.Quotient.mk_eq_zero] using hxf, hxT⟩⟩
        invFun := fun ⟨x, hxL, hxT⟩ =>
          ⟨⟨x, hxT⟩, by simpa [f, Submodule.Quotient.mk_eq_zero] using hxL⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have hfinT : Module.finrank ℚ T = s := by
    rw [finrank_span_eq_card ht, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, hfinT] at hrn
  exact hrn

/-- `finrank E.endField E.latticeK = E.b` (`1` if CM, `2` if non-CM). -/
lemma finrank_latticeK (E : OrientedLattice) :
    Module.finrank E.endField E.latticeK = E.b := by
  by_cases hcm : E.isCM
  · -- CM case: `E.b = 1` and `ω₂ = τ ω₁` with `τ ∈ E.endField`, so `latticeK = span k {ω₁}`
    have hb : E.b = 1 := by unfold OrientedLattice.b; simp [hcm]
    rw [hb]
    have hspan : E.latticeK = Submodule.span E.endField ({E.ω₁} : Set ℂ) := by
      apply le_antisymm
      · unfold OrientedLattice.latticeK
        rw [Submodule.span_le]
        intro x hx
        rcases hx with rfl | rfl
        · exact Submodule.subset_span (Set.mem_singleton E.ω₁)
        · have hω2 : E.ω₂ = (⟨E.tau, hcm⟩ : E.endField) • E.ω₁ := by
            change E.ω₂ = (E.ω₂ / E.ω₁) * E.ω₁
            exact (div_mul_cancel₀ E.ω₂ E.ω₁_ne_zero).symm
          rw [hω2]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton E.ω₁))
      · apply Submodule.span_mono
        simp
    rw [hspan]
    exact finrank_span_singleton E.ω₁_ne_zero
  · -- Non-CM case: `E.b = 2` and `E.endField = ⊥`, so `ω₁, ω₂` are `k`-linearly independent
    have hb : E.b = 2 := by unfold OrientedLattice.b; simp [hcm]
    rw [hb]
    have hind : LinearIndependent E.endField ![E.ω₁, E.ω₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : (g 0 : ℂ) * E.ω₁ + (g 1 : ℂ) * E.ω₂ = 0 := by
        have hg' : g 0 • E.ω₁ + g 1 • E.ω₂ = 0 := by simpa [Fin.sum_univ_two] using hg
        exact hg'
      have hbot : E.endField = ⊥ := E.nonCM_endField hcm
      have hg0 : (g 0 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by rw [← hbot]; exact (g 0).2
      have hg1 : (g 1 : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by rw [← hbot]; exact (g 1).2
      rcases hg0 with ⟨q₀, hq₀⟩
      rcases hg1 with ⟨q₁, hq₁⟩
      have h0' : (q₀ : ℂ) * E.ω₁ + (q₁ : ℂ) * E.ω₂ = (0 : ℚ) * E.ω₁ + (0 : ℚ) * E.ω₂ := by
        have hq0' : (q₀ : ℂ) = (g 0 : ℂ) := hq₀
        have hq1' : (q₁ : ℂ) = (g 1 : ℂ) := hq₁
        rw [hq0', hq1', h0]; simp
      rcases E.rat_comb_unique h0' with ⟨rfl, rfl⟩
      intro i
      fin_cases i
      · apply Subtype.ext; simpa using hq₀.symm
      · apply Subtype.ext; simpa using hq₁.symm
    have hrange : Set.range ![E.ω₁, E.ω₂] = ({E.ω₁, E.ω₂} : Set ℂ) := by
      ext x; simp [or_comm]
    unfold OrientedLattice.latticeK
    rw [← hrange, finrank_span_eq_card hind, Fintype.card_fin]

/-- `E.eInt p ≤ E.b`. -/
lemma eInt_le_b (E : OrientedLattice) {n : ℕ} (p : Fin n → ℂ) : E.eInt p ≤ E.b := by
  unfold OrientedLattice.eInt
  have : Module.Finite E.endField E.latticeK :=
    Module.Finite.span_of_finite E.endField (by simp)
  calc Module.finrank E.endField
        (E.latticeK ⊓ Submodule.span E.endField (Set.range p) : Submodule E.endField ℂ)
      ≤ Module.finrank E.endField E.latticeK := Submodule.finrank_mono inf_le_left
    _ = E.b := finrank_latticeK E

/-- `E.eInt p = E.b ↔ ∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p)`. -/
lemma eInt_eq_b_iff (E : OrientedLattice) {n : ℕ} (p : Fin n → ℂ) :
    E.eInt p = E.b ↔ ∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p) := by
  have : Module.Finite E.endField E.latticeK :=
    Module.Finite.span_of_finite E.endField (by simp)
  constructor
  · intro he w hw
    have heq : (E.latticeK ⊓ Submodule.span E.endField (Set.range p) : Submodule E.endField ℂ) =
        E.latticeK := by
      apply Submodule.eq_of_le_of_finrank_eq inf_le_left
      change E.eInt p = Module.finrank E.endField E.latticeK
      rw [he, finrank_latticeK]
    have hwK : w ∈ E.latticeK := latticeQ_subset_latticeK E (lattice_subset_latticeQ E hw)
    rw [← heq] at hwK
    exact hwK.2
  · intro hall
    have hle : E.latticeK ≤ Submodule.span E.endField (Set.range p) := by
      unfold OrientedLattice.latticeK
      rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact hall E.ω₁ E.L.ω₁_mem_lattice
      · exact hall E.ω₂ E.L.ω₂_mem_lattice
    unfold OrientedLattice.eInt
    rw [inf_eq_left.mpr hle, finrank_latticeK]

/-- Rank-nullity on the elliptic `k`-span: `E.nPrime p + E.eInt p = n`. -/
lemma nPrime_add_eInt_eq (E : OrientedLattice) {n : ℕ} (p : Fin n → ℂ)
    (hp : LinearIndependent E.endField p) :
    E.nPrime p + E.eInt p = n := by
  let P : Submodule E.endField ℂ := Submodule.span E.endField (Set.range p)
  have : Module.Finite E.endField P := Module.Finite.span_of_finite E.endField (Set.finite_range p)
  let f : P →ₗ[E.endField] ℂ ⧸ E.latticeK := (Submodule.mkQ E.latticeK).comp P.subtype
  have hrange : LinearMap.range f = Submodule.map (Submodule.mkQ E.latticeK) P := by
    ext x
    simp [f, Submodule.mem_map, LinearMap.mem_range]
  have hker : Module.finrank E.endField (LinearMap.ker f) = E.eInt p := by
    let e : LinearMap.ker f ≃ₗ[E.endField] (E.latticeK ⊓ P : Submodule E.endField ℂ) :=
      { toFun := fun ⟨⟨x, hxP⟩, hxf⟩ =>
          ⟨x, ⟨by simpa [f, Submodule.Quotient.mk_eq_zero] using hxf, hxP⟩⟩
        invFun := fun ⟨x, hxL, hxP⟩ =>
          ⟨⟨x, hxP⟩, by simpa [f, Submodule.Quotient.mk_eq_zero] using hxL⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have hfinP : Module.finrank E.endField P = n := by
    rw [finrank_span_eq_card hp, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, hfinP] at hrn
  exact hrn

end PeriodIntersectionRanks

section DenominatorClearing

/-- Express any element of `Submodule.span E.endField (Set.range p)` as a `Fin n` linear combination
with coefficients in `E.endField`. -/
lemma exists_fin_comb_of_mem_span (E : OrientedLattice) {n : ℕ} (p : Fin n → ℂ) {x : ℂ}
    (hx : x ∈ Submodule.span E.endField (Set.range p)) :
    ∃ c : Fin n → ℂ, (∀ i, c i ∈ E.endField) ∧ (∑ i : Fin n, c i * p i) = x := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  rcases hx with ⟨c, hc⟩
  refine ⟨fun i => (c i : ℂ), fun i => (c i).2, ?_⟩
  exact hc

/-- Given any `ω* ∈ E.latticeK ⊓ span E.endField (Set.range p)`, clear all denominators to a single
positive integer `N ≥ 1` so `N * c i ∈ E.endRing` and `N * ω* ∈ E.lattice`. -/
lemma exists_clear_denom_of_mem_inf (E : OrientedLattice) {n : ℕ} (p : Fin n → ℂ) {ωStar : ℂ}
    (hωL : ωStar ∈ E.latticeK)
    (hωP : ωStar ∈ Submodule.span E.endField (Set.range p)) :
    ∃ (c : Fin n → ℂ) (N : ℕ),
      0 < N ∧
      (∀ i, c i ∈ E.endField) ∧
      (∀ i, (N : ℂ) * c i ∈ E.endRing) ∧
      (∑ i : Fin n, c i * p i) = ωStar ∧
      (N : ℂ) * ωStar ∈ E.lattice := by
  obtain ⟨c, hc_mem, hcsum⟩ := exists_fin_comb_of_mem_span E p hωP
  -- Clear denominators of each `c i ∈ E.endField`
  have hc_den : ∀ i : Fin n, ∃ Ni : ℕ, 0 < Ni ∧ (Ni : ℂ) * c i ∈ E.endRing :=
    fun i => E.endField_clear_denom (hc_mem i)
  choose Ni hNi_pos hNi_ring using hc_den
  -- Clear denominators of `ωStar ∈ E.latticeQ`
  have hωQ : ωStar ∈ E.latticeQ := latticeK_subset_latticeQ E hωL
  rw [OrientedLattice.latticeQ, Submodule.mem_span_pair] at hωQ
  rcases hωQ with ⟨q₁, q₂, hq⟩
  let N₀ : ℕ := q₁.den * q₂.den
  have hN₀_pos : 0 < N₀ := Nat.mul_pos q₁.pos q₂.pos
  let N : ℕ := N₀ * ∏ i : Fin n, Ni i
  have hN_pos : 0 < N :=
    Nat.mul_pos hN₀_pos (Finset.prod_pos fun i _ => hNi_pos i)
  refine ⟨c, N, hN_pos, hc_mem, ?_, hcsum, ?_⟩
  · intro i
    have hdvd : Ni i ∣ N :=
      dvd_trans (Finset.dvd_prod_of_mem Ni (Finset.mem_univ i)) (dvd_mul_left _ _)
    rcases hdvd with ⟨M, hM⟩
    have hmul : (N : ℂ) * c i = (M : ℂ) * ((Ni i : ℂ) * c i) := by
      rw [hM]; push_cast; ring
    rw [hmul]
    exact E.endRing.mul_mem (natCast_mem E.endRing M) (hNi_ring i)
  · have hN_mul_ω : (N : ℂ) * ωStar =
        (((∏ i : Fin n, Ni i : ℕ) * q₂.den * q₁.num : ℤ) : ℂ) * E.ω₁ +
        (((∏ i : Fin n, Ni i : ℕ) * q₁.den * q₂.num : ℤ) : ℂ) * E.ω₂ := by
      have hωeq : ωStar = (q₁ : ℂ) * E.ω₁ + (q₂ : ℂ) * E.ω₂ := by
        simpa [Rat.smul_def] using hq.symm
      have h1 : (q₁.den : ℂ) * (q₁ : ℂ) = (q₁.num : ℂ) := by
        exact_mod_cast (mul_comm (q₁ : ℚ) q₁.den ▸ Rat.mul_den_eq_num q₁)
      have h2 : (q₂.den : ℂ) * (q₂ : ℂ) = (q₂.num : ℂ) := by
        exact_mod_cast (mul_comm (q₂ : ℚ) q₂.den ▸ Rat.mul_den_eq_num q₂)
      rw [hωeq]
      dsimp only [N, N₀]
      push_cast
      linear_combination
        ((∏ i : Fin n, (Ni i : ℂ)) * (q₂.den : ℂ) * E.ω₁) * h1 +
        ((∏ i : Fin n, (Ni i : ℂ)) * (q₁.den : ℂ) * E.ω₂) * h2
    rw [PeriodPair.mem_lattice]
    exact ⟨_, _, hN_mul_ω.symm⟩

/-- Every `ω* ∈ E.latticeK ⊓ span E.endField (range p)` satisfies `ω* ∈ E.fieldK t p` and
`IsAlgebraic (E.fieldK t p) (E.quasiperiod ω*)` via Lemma 4.1 (`C09`). -/
lemma mem_and_quasiperiod_isAlgebraic_of_mem_inf (E : OrientedLattice) (Q : QuasiperiodBridge E)
    {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ)
    (hp : ∀ i, p i ∉ E.lattice)
    {ωStar : ℂ} (hωL : ωStar ∈ E.latticeK)
    (hωP : ωStar ∈ Submodule.span E.endField (Set.range p)) :
    ωStar ∈ E.fieldK t p ∧ IsAlgebraic (E.fieldK t p) (E.quasiperiod ωStar) := by
  obtain ⟨c, N, hN, hc_mem, hβ, hcsum, hw⟩ := exists_clear_denom_of_mem_inf E p hωL hωP
  have hω_mem : ωStar ∈ E.fieldK t p := by
    rw [← hcsum]
    apply (E.fieldK t p).sum_mem
    intro i _
    apply (E.fieldK t p).mul_mem
    · exact (E.fieldK t p).algebraMap_mem ⟨c i, endField_le_Qbar E (hc_mem i)⟩
    · apply IntermediateField.subset_adjoin Qbar (E.KGenSet t p)
      left; left; right; exact ⟨i, rfl⟩
  have hw' : (N : ℂ) * (∑ i : Fin n, c i * p i) ∈ E.lattice := by rwa [hcsum]
  obtain ⟨_, _, _, _, _, _, hqp⟩ := lemma_4_1_pole_free_quasiperiod E Q t p c N hp hN hβ hw'
  rw [hcsum] at hqp
  exact ⟨hω_mem, hqp⟩

end DenominatorClearing

section FieldKPerExtension

/-- If `E.ω₁, E.ω₂, E.η₁, E.η₂` are all algebraic over `IntermediateField.adjoin (E.fieldK t p) S`,
then every element of `E.fieldKPer t p` is algebraic over `IntermediateField.adjoin (E.fieldK t p) S`. -/
lemma fieldKPer_isAlgebraic_of_gens (E : OrientedLattice) {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ)
    (S : Finset ℂ)
    (hω1 : IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.ω₁)
    (hω2 : IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.ω₂)
    (hη1 : IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.η₁)
    (hη2 : IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.η₂) :
    ∀ x ∈ E.fieldKPer t p,
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) x := by
  let ES := IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)
  intro x hx
  apply isAlgebraic_of_mem_adjoin_base (ES.restrictScalars Qbar) _ hx
  intro y hy
  rcases hy with hK | hper
  · have hyK : y ∈ E.fieldK t p := IntermediateField.subset_adjoin Qbar (E.KGenSet t p) hK
    have hyES : y ∈ ES := ES.algebraMap_mem ⟨y, hyK⟩
    exact isAlgebraic_of_mem (ES.restrictScalars Qbar) hyES
  · rcases hper with rfl | rfl | rfl | rfl
    · exact hω1
    · exact hω2
    · exact hη1
    · exact hη2

/-- Helper: `theta ∈ E.fieldK t p` whenever `theta ∈ Submodule.span ℚ (Set.range t)`. -/
lemma theta_mem_fieldK_of_mem_span (E : OrientedLattice) {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ)
    (hth : theta ∈ Submodule.span ℚ (Set.range t)) :
    theta ∈ E.fieldK t p := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hth
  rcases hth with ⟨c, hc⟩
  rw [← hc]
  apply (E.fieldK t p).sum_mem
  intro l _
  rw [Rat.smul_def]
  apply (E.fieldK t p).mul_mem
  · exact (E.fieldK t p).algebraMap_mem ⟨(c l : ℂ), ratCast_mem_Qbar (c l)⟩
  · apply IntermediateField.subset_adjoin Qbar (E.KGenSet t p)
    left; left; left; left; left; exact ⟨l, rfl⟩

end FieldKPerExtension

section MainTheorems

/-- **C10 core (Theorem 1.2 — Split Semi-Elliptic Schanuel, BW Conj. 2.1)** parametrized directly
on the Theorem 1.1 lower bound `h11`. -/
theorem thm_1_2_split_semi_elliptic_schanuel_of_thm11 (E : OrientedLattice)
    (CW : ClassicalWeierstrassFacts E) (Q : QuasiperiodBridge E)
    {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ)
    (hp : ∀ i, p i ∉ E.lattice)
    (ht_ind : LinearIndependent ℚ t)
    (hp_ind : LinearIndependent E.endField p)
    (h11 : ((sPrime t + 2 * E.b + 2 * E.nPrime p : ℕ) : Cardinal) ≤
      Algebra.trdeg Qbar (E.fieldKPer t p)) :
    ((theta ∈ Submodule.span ℚ (Set.range t) ∧
        (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))) →
      ((s + 2 * n - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p)) ∧
    (¬ (theta ∈ Submodule.span ℚ (Set.range t) ∧
        (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))) →
      ((s + 2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p)) := by
  have hs_rn : sPrime t + t0 t = s := sPrime_add_t0_eq t ht_ind
  have hn_rn : E.nPrime p + E.eInt p = n := nPrime_add_eInt_eq E p hp_ind
  have ht0_le : t0 t ≤ 1 := t0_le_one t
  have he_le : E.eInt p ≤ E.b := eInt_le_b E p
  have hK_le : E.fieldK t p ≤ E.fieldKPer t p := fieldK_le_fieldKPer E t p
  -- Helper: given `S : Finset ℂ` over which `ω₁, ω₂, η₁, η₂` are algebraic and
  -- `m + S.card ≤ sPrime t + 2 * E.b + 2 * E.nPrime p`, conclude `m ≤ trdeg Qbar (E.fieldK t p)`.
  have hdeduce : ∀ (S : Finset ℂ) (m : ℕ),
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.ω₁ →
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.ω₂ →
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.η₁ →
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.η₂ →
      m + S.card ≤ sPrime t + 2 * E.b + 2 * E.nPrime p →
      (m : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p) := by
    intro S m hω1 hω2 hη1 hη2 hnum
    apply nat_le_trdeg_of_add_le (E.fieldK t p) (E.fieldKPer t p) hK_le S
      (fieldKPer_isAlgebraic_of_gens E t p S hω1 hω2 hη1 hη2)
    exact (Nat.cast_le.mpr hnum).trans h11
  -- Helper to lift algebraicity from `E.fieldK t p` to `adjoin (E.fieldK t p) S`
  have hliftK : ∀ (S : Finset ℂ) {x : ℂ}, IsAlgebraic (E.fieldK t p) x →
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) x := by
    intro S x hx
    exact IsAlgebraic.tower_top (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) hx
  have hmemS : ∀ (S : Finset ℂ) {x : ℂ}, x ∈ S →
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) x := by
    intro S x hx
    exact isAlgebraic_of_mem _ (IntermediateField.subset_adjoin (E.fieldK t p) (S : Set ℂ) hx)
  -- Helper: in the CM case, `ω₂ = τ ω₁` and `η₂ = conj τ * η₁ + γ ω₁` are algebraic over `K(ω₁, η₁)`
  have hcm_gens : E.isCM → ∀ (S : Finset ℂ),
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.ω₁ →
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.η₁ →
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.ω₂ ∧
      IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.η₂ := by
    intro hcm S hω1 hη1
    let ES := IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)
    have hτK : E.tau ∈ E.fieldK t p :=
      (E.fieldK t p).algebraMap_mem ⟨E.tau, endField_le_Qbar E hcm⟩
    have hτbarK : starRingEnd ℂ E.tau ∈ E.fieldK t p :=
      (E.fieldK t p).algebraMap_mem ⟨starRingEnd ℂ E.tau, endField_le_Qbar E (E.endField_conj hcm)⟩
    have hω2 : IsAlgebraic ES E.ω₂ := by
      have heq : E.ω₂ = E.tau * E.ω₁ := (div_mul_cancel₀ E.ω₂ E.ω₁_ne_zero).symm
      rw [heq]
      exact isAlgebraic_mul ES (hliftK S (isAlgebraic_of_mem _ hτK)) hω1
    obtain ⟨γ, hγ_alg, hη2_eq⟩ := CW.cm_quasiperiod_rel hcm
    have hγK : IsAlgebraic (E.fieldK t p) γ := isAlgebraic_of_le (fieldInv_le_fieldK E t p) hγ_alg
    have hη2 : IsAlgebraic ES E.η₂ := by
      rw [hη2_eq]
      exact isAlgebraic_add ES
        (isAlgebraic_mul ES (hliftK S (isAlgebraic_of_mem _ hτbarK)) hη1)
        (isAlgebraic_mul ES (hliftK S hγK) hω1)
    exact ⟨hω2, hη2⟩
  -- Split into the two conclusions
  constructor
  · -- Exceptional case: `theta ∈ span ℚ t` AND `Ω ⊆ span k p` (`t0 = 1`, `e = b`)
    rintro ⟨hth, hΩ⟩
    have ht0_1 : t0 t = 1 := (t0_eq_one_iff t).mpr hth
    have he_b : E.eInt p = E.b := (eInt_eq_b_iff E p).mpr hΩ
    -- Both `ω₁, ω₂ ∈ E.latticeK ⊓ span k p`, so `ω₁, ω₂, η₁, η₂` are all algebraic over `K` (`S = ∅`)
    have h1 := mem_and_quasiperiod_isAlgebraic_of_mem_inf E Q t p hp
      (latticeQ_subset_latticeK E (lattice_subset_latticeQ E E.L.ω₁_mem_lattice))
      (hΩ E.ω₁ E.L.ω₁_mem_lattice)
    have h2 := mem_and_quasiperiod_isAlgebraic_of_mem_inf E Q t p hp
      (latticeQ_subset_latticeK E (lattice_subset_latticeQ E E.L.ω₂_mem_lattice))
      (hΩ E.ω₂ E.L.ω₂_mem_lattice)
    rw [E.quasiperiod_ω₁] at h1
    rw [E.quasiperiod_ω₂] at h2
    exact hdeduce ∅ (s + 2 * n - 1)
      (hliftK ∅ (isAlgebraic_of_mem _ h1.1))
      (hliftK ∅ (isAlgebraic_of_mem _ h2.1))
      (hliftK ∅ h1.2)
      (hliftK ∅ h2.2)
      (by simp; omega)
  · -- Non-exceptional case: `¬ (theta ∈ span ℚ t ∧ Ω ⊆ span k p)`
    intro hnotexc
    by_cases he_b : E.eInt p = E.b
    · -- Case 1 (`e = b`, so `t0 = 0`): `S = ∅`
      have hΩ : ∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p) :=
        (eInt_eq_b_iff E p).mp he_b
      have hth_not : theta ∉ Submodule.span ℚ (Set.range t) :=
        fun hth => hnotexc ⟨hth, hΩ⟩
      have ht0_0 : t0 t = 0 := (t0_eq_zero_iff t).mpr hth_not
      have h1 := mem_and_quasiperiod_isAlgebraic_of_mem_inf E Q t p hp
        (latticeQ_subset_latticeK E (lattice_subset_latticeQ E E.L.ω₁_mem_lattice))
        (hΩ E.ω₁ E.L.ω₁_mem_lattice)
      have h2 := mem_and_quasiperiod_isAlgebraic_of_mem_inf E Q t p hp
        (latticeQ_subset_latticeK E (lattice_subset_latticeQ E E.L.ω₂_mem_lattice))
        (hΩ E.ω₂ E.L.ω₂_mem_lattice)
      rw [E.quasiperiod_ω₁] at h1
      rw [E.quasiperiod_ω₂] at h2
      exact hdeduce ∅ (s + 2 * n)
        (hliftK ∅ (isAlgebraic_of_mem _ h1.1))
        (hliftK ∅ (isAlgebraic_of_mem _ h2.1))
        (hliftK ∅ h1.2)
        (hliftK ∅ h2.2)
        (by simp; omega)
    · -- Case 2 (`e < b`): split by CM vs non-CM
      by_cases hcm : E.isCM
      · -- CM (`b = 1`, `e = 0`)
        have hb : E.b = 1 := by unfold OrientedLattice.b; simp [hcm]
        have he0 : E.eInt p = 0 := by omega
        by_cases hth : theta ∈ Submodule.span ℚ (Set.range t)
        · -- Subcase `(b = 1, e = 0, t0 = 1)`: `S = {ω₁}`, Legendre eliminates `η₁`
          have ht0_1 : t0 t = 1 := (t0_eq_one_iff t).mpr hth
          have hthK : theta ∈ E.fieldK t p := theta_mem_fieldK_of_mem_span E t p hth
          let S : Finset ℂ := {E.ω₁}
          let ES := IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)
          have hω1 : IsAlgebraic ES E.ω₁ := hmemS S (by simp [S])
          obtain ⟨γ, hγ_alg, hη2_eq⟩ := CW.cm_quasiperiod_rel hcm
          have hγK : IsAlgebraic (E.fieldK t p) γ :=
            isAlgebraic_of_le (fieldInv_le_fieldK E t p) hγ_alg
          have hτK : E.tau ∈ E.fieldK t p :=
            (E.fieldK t p).algebraMap_mem ⟨E.tau, endField_le_Qbar E hcm⟩
          have hτbarK : starRingEnd ℂ E.tau ∈ E.fieldK t p :=
            (E.fieldK t p).algebraMap_mem ⟨starRingEnd ℂ E.tau, endField_le_Qbar E (E.endField_conj hcm)⟩
          -- From `η₁ ω₂ - η₂ ω₁ = theta`, `ω₂ = τ ω₁`, `η₂ = conj τ η₁ + γ ω₁`:
          -- `η₁ = (theta + γ ω₁²) / ((τ - conj τ) ω₁)`
          have hη1_eq : E.η₁ = (theta + γ * E.ω₁ ^ 2) / ((E.tau - starRingEnd ℂ E.tau) * E.ω₁) := by
            have hleg := CW.legendre_rel
            have hω2 : E.ω₂ = E.tau * E.ω₁ := (div_mul_cancel₀ E.ω₂ E.ω₁_ne_zero).symm
            have hden : (E.tau - starRingEnd ℂ E.tau) * E.ω₁ ≠ 0 :=
              mul_ne_zero E.tau_sub_conj_ne_zero E.ω₁_ne_zero
            rw [eq_div_iff hden]
            linear_combination hleg + E.η₁ * (-hω2) + E.ω₁ * hη2_eq
          have hη1 : IsAlgebraic ES E.η₁ := by
            rw [hη1_eq, sq]
            apply isAlgebraic_div ES
            · exact isAlgebraic_add ES (hliftK S (isAlgebraic_of_mem _ hthK))
                (isAlgebraic_mul ES (hliftK S hγK) (isAlgebraic_mul ES hω1 hω1))
            · exact isAlgebraic_mul ES
                (isAlgebraic_sub ES (hliftK S (isAlgebraic_of_mem _ hτK))
                  (hliftK S (isAlgebraic_of_mem _ hτbarK))) hω1
          obtain ⟨hω2, hη2⟩ := hcm_gens hcm S hω1 hη1
          have hcard : S.card = 1 := by simp [S]
          exact hdeduce S (s + 2 * n) hω1 hω2 hη1 hη2 (by omega)
        · -- Subcase `(b = 1, e = 0, t0 = 0)`: `S = {ω₁, η₁}` (`S.card ≤ 2`)
          have ht0_0 : t0 t = 0 := (t0_eq_zero_iff t).mpr hth
          let S : Finset ℂ := {E.ω₁, E.η₁}
          have hω1 : IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.ω₁ :=
            hmemS S (by simp [S])
          have hη1 : IsAlgebraic (IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)) E.η₁ :=
            hmemS S (by simp [S])
          obtain ⟨hω2, hη2⟩ := hcm_gens hcm S hω1 hη1
          have hcard : S.card ≤ 2 := Finset.card_le_two
          exact hdeduce S (s + 2 * n) hω1 hω2 hη1 hη2 (by omega)
      · -- Non-CM (`b = 2`, `e ∈ {0, 1}`)
        have hb : E.b = 2 := by unfold OrientedLattice.b; simp [hcm]
        have he_cases : E.eInt p = 0 ∨ E.eInt p = 1 := by omega
        rcases he_cases with he0 | he1
        · -- Subcase `(b = 2, e = 0)`
          by_cases hth : theta ∈ Submodule.span ℚ (Set.range t)
          · -- `t0 = 1`: `S = {ω₁, ω₂, η₁}` (`S.card ≤ 3`), Legendre gives `η₂ = (η₁ ω₂ - theta) / ω₁`
            have ht0_1 : t0 t = 1 := (t0_eq_one_iff t).mpr hth
            have hthK : theta ∈ E.fieldK t p := theta_mem_fieldK_of_mem_span E t p hth
            let S : Finset ℂ := {E.ω₁, E.ω₂, E.η₁}
            let ES := IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)
            have hω1 : IsAlgebraic ES E.ω₁ := hmemS S (by simp [S])
            have hω2 : IsAlgebraic ES E.ω₂ := hmemS S (by simp [S])
            have hη1 : IsAlgebraic ES E.η₁ := hmemS S (by simp [S])
            have hη2_eq : E.η₂ = (E.η₁ * E.ω₂ - theta) / E.ω₁ := by
              rw [eq_div_iff E.ω₁_ne_zero]
              linear_combination -CW.legendre_rel
            have hη2 : IsAlgebraic ES E.η₂ := by
              rw [hη2_eq]
              exact isAlgebraic_div ES
                (isAlgebraic_sub ES (isAlgebraic_mul ES hη1 hω2)
                  (hliftK S (isAlgebraic_of_mem _ hthK))) hω1
            have hcard : S.card ≤ 3 := Finset.card_le_three
            exact hdeduce S (s + 2 * n) hω1 hω2 hη1 hη2 (by omega)
          · -- `t0 = 0`: `S = {ω₁, ω₂, η₁, η₂}` (`S.card ≤ 4`)
            have ht0_0 : t0 t = 0 := (t0_eq_zero_iff t).mpr hth
            let S : Finset ℂ := {E.ω₁, E.ω₂, E.η₁, E.η₂}
            have hcard : S.card ≤ 4 := by
              calc S.card ≤ ({E.ω₂, E.η₁, E.η₂} : Finset ℂ).card + 1 := Finset.card_insert_le _ _
                _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
                _ = 4 := rfl
            exact hdeduce S (s + 2 * n)
              (hmemS S (by simp [S])) (hmemS S (by simp [S]))
              (hmemS S (by simp [S])) (hmemS S (by simp [S]))
              (by omega)
        · -- Subcase `(b = 2, e = 1)`: pick a nonzero `ω* = a ω₁ + b₀ ω₂ ∈ E.latticeK ⊓ span k p`
          have hne_bot : (E.latticeK ⊓ Submodule.span E.endField (Set.range p) : Submodule E.endField ℂ) ≠ ⊥ := by
            intro hbot
            have h0 : E.eInt p = 0 := by unfold OrientedLattice.eInt; rw [hbot]; simp
            omega
          obtain ⟨ωStar, hω_mem, hω_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
          have hω_inf := mem_and_quasiperiod_isAlgebraic_of_mem_inf E Q t p hp hω_mem.1 hω_mem.2
          have hωQ : ωStar ∈ E.latticeQ := latticeK_subset_latticeQ E hω_mem.1
          rw [OrientedLattice.latticeQ, Submodule.mem_span_pair] at hωQ
          rcases hωQ with ⟨a, b₀, hab⟩
          have hω_eq : ωStar = (a : ℂ) * E.ω₁ + (b₀ : ℂ) * E.ω₂ := by
            simpa [Rat.smul_def] using hab.symm
          have hη_eq : E.quasiperiod ωStar = (a : ℂ) * E.η₁ + (b₀ : ℂ) * E.η₂ := by
            rw [hω_eq]; exact E.quasiperiod_comb a b₀
          -- Split on `a ≠ 0` vs `b₀ ≠ 0`
          have hab_ne : a ≠ 0 ∨ b₀ ≠ 0 := by
            by_contra hboth
            push Not at hboth
            apply hω_ne
            rw [hω_eq, hboth.1, hboth.2]; simp
          rcases hab_ne with ha0 | hb0
          · -- `a ≠ 0`: eliminate `ω₁` and `η₁` in favor of `ω₂, η₂`
            have haC : (a : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr ha0
            have hω1_eq : E.ω₁ = (ωStar - (b₀ : ℂ) * E.ω₂) / (a : ℂ) := by
              rw [eq_div_iff haC]; linear_combination -hω_eq
            have hη1_eq : E.η₁ = (E.quasiperiod ωStar - (b₀ : ℂ) * E.η₂) / (a : ℂ) := by
              rw [eq_div_iff haC]; linear_combination -hη_eq
            by_cases hth : theta ∈ Submodule.span ℚ (Set.range t)
            · -- `t0 = 1`: `S = {ω₂}`, Legendre gives `ω* η₂ = η(ω*) ω₂ - a theta`
              have ht0_1 : t0 t = 1 := (t0_eq_one_iff t).mpr hth
              have hthK : theta ∈ E.fieldK t p := theta_mem_fieldK_of_mem_span E t p hth
              let S : Finset ℂ := {E.ω₂}
              let ES := IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)
              have hω2 : IsAlgebraic ES E.ω₂ := hmemS S (by simp [S])
              have hη2_eq : E.η₂ = (E.quasiperiod ωStar * E.ω₂ - (a : ℂ) * theta) / ωStar := by
                rw [eq_div_iff hω_ne]
                linear_combination -((a : ℂ) * CW.legendre_rel) + E.η₂ * hω_eq - E.ω₂ * hη_eq
              have hη2 : IsAlgebraic ES E.η₂ := by
                rw [hη2_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_sub ES
                    (isAlgebraic_mul ES (hliftK S hω_inf.2) hω2)
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar a⟩)))
                      (hliftK S (isAlgebraic_of_mem _ hthK))))
                  (hliftK S (isAlgebraic_of_mem _ hω_inf.1))
              have hω1 : IsAlgebraic ES E.ω₁ := by
                rw [hω1_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_sub ES (hliftK S (isAlgebraic_of_mem _ hω_inf.1))
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar b₀⟩))) hω2))
                  (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar a⟩)))
              have hη1 : IsAlgebraic ES E.η₁ := by
                rw [hη1_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_sub ES (hliftK S hω_inf.2)
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar b₀⟩))) hη2))
                  (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar a⟩)))
              have hcard : S.card = 1 := by simp [S]
              exact hdeduce S (s + 2 * n) hω1 hω2 hη1 hη2 (by omega)
            · -- `t0 = 0`: `S = {ω₂, η₂}` (`S.card ≤ 2`)
              have ht0_0 : t0 t = 0 := (t0_eq_zero_iff t).mpr hth
              let S : Finset ℂ := {E.ω₂, E.η₂}
              let ES := IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)
              have hω2 : IsAlgebraic ES E.ω₂ := hmemS S (by simp [S])
              have hη2 : IsAlgebraic ES E.η₂ := hmemS S (by simp [S])
              have hω1 : IsAlgebraic ES E.ω₁ := by
                rw [hω1_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_sub ES (hliftK S (isAlgebraic_of_mem _ hω_inf.1))
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar b₀⟩))) hω2))
                  (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar a⟩)))
              have hη1 : IsAlgebraic ES E.η₁ := by
                rw [hη1_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_sub ES (hliftK S hω_inf.2)
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar b₀⟩))) hη2))
                  (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar a⟩)))
              have hcard : S.card ≤ 2 := Finset.card_le_two
              exact hdeduce S (s + 2 * n) hω1 hω2 hη1 hη2 (by omega)
          · -- `b₀ ≠ 0`: eliminate `ω₂` and `η₂` in favor of `ω₁, η₁`
            have hbC : (b₀ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hb0
            have hω2_eq : E.ω₂ = (ωStar - (a : ℂ) * E.ω₁) / (b₀ : ℂ) := by
              rw [eq_div_iff hbC]; linear_combination -hω_eq
            have hη2_eq : E.η₂ = (E.quasiperiod ωStar - (a : ℂ) * E.η₁) / (b₀ : ℂ) := by
              rw [eq_div_iff hbC]; linear_combination -hη_eq
            by_cases hth : theta ∈ Submodule.span ℚ (Set.range t)
            · -- `t0 = 1`: `S = {ω₁}`, Legendre gives `ω* η₁ = η(ω*) ω₁ + b₀ theta`
              have ht0_1 : t0 t = 1 := (t0_eq_one_iff t).mpr hth
              have hthK : theta ∈ E.fieldK t p := theta_mem_fieldK_of_mem_span E t p hth
              let S : Finset ℂ := {E.ω₁}
              let ES := IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)
              have hω1 : IsAlgebraic ES E.ω₁ := hmemS S (by simp [S])
              have hη1_eq : E.η₁ = (E.quasiperiod ωStar * E.ω₁ + (b₀ : ℂ) * theta) / ωStar := by
                rw [eq_div_iff hω_ne]
                linear_combination ((b₀ : ℂ) * CW.legendre_rel) + E.η₁ * hω_eq - E.ω₁ * hη_eq
              have hη1 : IsAlgebraic ES E.η₁ := by
                rw [hη1_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_add ES
                    (isAlgebraic_mul ES (hliftK S hω_inf.2) hω1)
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar b₀⟩)))
                      (hliftK S (isAlgebraic_of_mem _ hthK))))
                  (hliftK S (isAlgebraic_of_mem _ hω_inf.1))
              have hω2 : IsAlgebraic ES E.ω₂ := by
                rw [hω2_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_sub ES (hliftK S (isAlgebraic_of_mem _ hω_inf.1))
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar a⟩))) hω1))
                  (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar b₀⟩)))
              have hη2 : IsAlgebraic ES E.η₂ := by
                rw [hη2_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_sub ES (hliftK S hω_inf.2)
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar a⟩))) hη1))
                  (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar b₀⟩)))
              have hcard : S.card = 1 := by simp [S]
              exact hdeduce S (s + 2 * n) hω1 hω2 hη1 hη2 (by omega)
            · -- `t0 = 0`: `S = {ω₁, η₁}` (`S.card ≤ 2`)
              have ht0_0 : t0 t = 0 := (t0_eq_zero_iff t).mpr hth
              let S : Finset ℂ := {E.ω₁, E.η₁}
              let ES := IntermediateField.adjoin (E.fieldK t p) (S : Set ℂ)
              have hω1 : IsAlgebraic ES E.ω₁ := hmemS S (by simp [S])
              have hη1 : IsAlgebraic ES E.η₁ := hmemS S (by simp [S])
              have hω2 : IsAlgebraic ES E.ω₂ := by
                rw [hω2_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_sub ES (hliftK S (isAlgebraic_of_mem _ hω_inf.1))
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar a⟩))) hω1))
                  (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar b₀⟩)))
              have hη2 : IsAlgebraic ES E.η₂ := by
                rw [hη2_eq]
                exact isAlgebraic_div ES
                  (isAlgebraic_sub ES (hliftK S hω_inf.2)
                    (isAlgebraic_mul ES
                      (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar a⟩))) hη1))
                  (hliftK S (isAlgebraic_of_mem _ ((E.fieldK t p).algebraMap_mem ⟨_, ratCast_mem_Qbar b₀⟩)))
              have hcard : S.card ≤ 2 := Finset.card_le_two
              exact hdeduce S (s + 2 * n) hω1 hω2 hη1 hη2 (by omega)

/-- **C11 core (Corollary 1.3 — Elliptic Schanuel, BW Conj. 2.2)** parametrized on Theorem 1.1. -/
theorem cor_1_3_elliptic_schanuel_of_thm11 (E : OrientedLattice)
    (CW : ClassicalWeierstrassFacts E) (Q : QuasiperiodBridge E)
    {n : ℕ} (p : Fin n → ℂ)
    (hp : ∀ i, p i ∉ E.lattice)
    (hp_ind : LinearIndependent E.endField p)
    (h11 : ((sPrime (Fin.elim0 : Fin 0 → ℂ) + 2 * E.b + 2 * E.nPrime p : ℕ) : Cardinal) ≤
      Algebra.trdeg Qbar (E.fieldKPer Fin.elim0 p)) :
    ((2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK Fin.elim0 p) := by
  have ht_ind : LinearIndependent ℚ (Fin.elim0 : Fin 0 → ℂ) := linearIndependent_empty_type
  have h12 := thm_1_2_split_semi_elliptic_schanuel_of_thm11 E CW Q Fin.elim0 p hp ht_ind hp_ind h11
  have hnot : ¬ (theta ∈ Submodule.span ℚ (Set.range (Fin.elim0 : Fin 0 → ℂ)) ∧
      (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))) := by
    rintro ⟨hth, _⟩
    have hempty : Set.range (Fin.elim0 : Fin 0 → ℂ) = ∅ := Set.range_eq_empty _
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hth
    exact theta_ne_zero hth
  simpa using h12.2 hnot

end MainTheorems

end EllipticSchanuel
