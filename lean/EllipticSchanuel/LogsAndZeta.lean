/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.Basic
public import EllipticSchanuel.Defs.UpstreamInputs
public import EllipticSchanuel.TrdegHelpers
public import EllipticSchanuel.PoleFreeQuasiperiod
public import EllipticSchanuel.SemiEllipticSchanuel

/-!
# Split Semi-Elliptic Logarithms, Weierstrass `ζ`-Conjecture, and 7-for-7 Completion
(Theorem 1.4 & Corollary 1.5 — C12, C13, C14)

Proves:
- `thm_1_4_part1_semi_elliptic_logs_of_thm11` (Theorem 1.4(1) / `[BW25, Conj. 2.4]`)
- `thm_1_4_part2_zeta_conjecture_of_thm11` (Theorem 1.4(2) / `[BW25, Conj. 2.8]`)
- `cor_1_5_all_seven_bw_conjectures_of_thm11` (Corollary 1.5 / 7-for-7 `[BW25]` completion)
-/

@[expose] public section

namespace EllipticSchanuel

section PolyEvalHelpers

/-- Evaluating `G.eval (Polynomial.C c₀) : Polynomial Qbar` at `x : ℂ` equals evaluating
`G.map (Polynomial.aeval x).toRingHom : Polynomial ℂ` at `(c₀ : ℂ)`. -/
lemma aeval_eval_C_eq_aeval_map (G : Polynomial (Polynomial Qbar)) (x : ℂ) (c₀ : Qbar) :
    Polynomial.aeval x (G.eval (Polynomial.C c₀)) =
      Polynomial.aeval (c₀ : ℂ) (G.map (Polynomial.aeval x).toRingHom) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add, Polynomial.map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.map_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rfl

/-- Lifting `Polynomial.aeval x : Polynomial Qbar →ₐ[Qbar] ℂ` through `F1 = Qbar(x)`:
evaluating `G.map (Polynomial.aeval ⟨x, hx⟩ : Polynomial Qbar →+* F1)` at `y : ℂ` gives the same
value as `G.map (Polynomial.aeval x).toRingHom` at `y`. -/
lemma aeval_map_lift (G : Polynomial (Polynomial Qbar)) (x y : ℂ)
    (hx : x ∈ IntermediateField.adjoin Qbar ({x} : Set ℂ)) :
    let F1 := IntermediateField.adjoin Qbar ({x} : Set ℂ)
    Polynomial.aeval y (G.map (Polynomial.aeval (⟨x, hx⟩ : F1)).toRingHom) =
      Polynomial.aeval y (G.map (Polynomial.aeval x).toRingHom) := by
  intro F1
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    congr 1
    have h := Polynomial.aeval_algHom_apply F1.val (⟨x, hx⟩ : F1) a
    simpa using h.symm

end PolyEvalHelpers

section LogsTheorem

/-- Helper: if `E.g₂, E.g₃, exp (t l), wp (p i) (i < m), zeta (p j) (j ≥ m) ∈ Qbar`, and every
entry of `S_elem i := if i.val < m then E.zeta (p i) else E.wp (p i)` is algebraic over
`IntermediateField.adjoin K0 S`, then every element of `E.fieldK t p` is algebraic over
`IntermediateField.adjoin K0 S`. -/
lemma fieldK_isAlgebraic_of_S_elem (E : OrientedLattice)
    (hg2 : E.g₂ ∈ Qbar) (hg3 : E.g₃ ∈ Qbar)
    {s n m : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ)
    (ht_exp : ∀ l, Complex.exp (t l) ∈ Qbar)
    (hp_wp : ∀ i : Fin n, i.val < m → E.wp (p i) ∈ Qbar)
    (hp_zeta : ∀ j : Fin n, m ≤ j.val → E.zeta (p j) ∈ Qbar)
    (S : Finset ℂ)
    (hS : ∀ i : Fin n,
      IsAlgebraic (IntermediateField.adjoin (OrientedLattice.fieldK0 t p) (S : Set ℂ))
        (if i.val < m then E.zeta (p i) else E.wp (p i))) :
    ∀ x ∈ E.fieldK t p,
      IsAlgebraic (IntermediateField.adjoin (OrientedLattice.fieldK0 t p) (S : Set ℂ)) x := by
  let K0 := OrientedLattice.fieldK0 t p
  let K0S := IntermediateField.adjoin K0 (S : Set ℂ)
  have hQbar_le : ∀ z ∈ Qbar, IsAlgebraic (K0S.restrictScalars Qbar) z := by
    intro z hz
    have hzK0 : z ∈ K0 := K0.algebraMap_mem ⟨z, hz⟩
    exact isAlgebraic_of_mem (K0S.restrictScalars Qbar) (K0S.algebraMap_mem ⟨z, hzK0⟩)
  intro x hx
  apply isAlgebraic_of_mem_adjoin_base (K0S.restrictScalars Qbar) _ hx
  intro y hy
  rcases hy with (((((ht | hexp) | hinv) | hp) | hwp) | hzeta)
  · rcases ht with ⟨l, rfl⟩
    have hl : t l ∈ K0 := IntermediateField.subset_adjoin Qbar _ (Or.inl ⟨l, rfl⟩)
    exact isAlgebraic_of_mem (K0S.restrictScalars Qbar) (K0S.algebraMap_mem ⟨t l, hl⟩)
  · rcases hexp with ⟨l, rfl⟩
    exact hQbar_le _ (ht_exp l)
  · rcases hinv with rfl | rfl
    · exact hQbar_le _ hg2
    · exact hQbar_le _ hg3
  · rcases hp with ⟨i, rfl⟩
    have hi : p i ∈ K0 := IntermediateField.subset_adjoin Qbar _ (Or.inr ⟨i, rfl⟩)
    exact isAlgebraic_of_mem (K0S.restrictScalars Qbar) (K0S.algebraMap_mem ⟨p i, hi⟩)
  · rcases hwp with ⟨i, rfl⟩
    by_cases him : i.val < m
    · exact hQbar_le _ (hp_wp i him)
    · have h := hS i
      simp only [him, ↓reduceIte] at h
      exact h
  · rcases hzeta with ⟨i, rfl⟩
    by_cases him : i.val < m
    · have h := hS i
      simp only [him, ↓reduceIte] at h
      exact h
    · exact hQbar_le _ (hp_zeta i (Nat.le_of_not_lt him))

/-- **C12 core (Theorem 1.4(1) — Split Semi-Elliptic Logarithms, BW Conj. 2.4)** parametrized
on Theorem 1.1 (`h11`). -/
theorem thm_1_4_part1_semi_elliptic_logs_of_thm11 (E : OrientedLattice)
    (hg2 : E.g₂ ∈ Qbar) (hg3 : E.g₃ ∈ Qbar)
    (CW : ClassicalWeierstrassFacts E) (Q : QuasiperiodBridge E)
    (EA : EllipticAlgebraBridge E hg2 hg3)
    {s n m : ℕ} (_hm : m ≤ n) (t : Fin s → ℂ) (p : Fin n → ℂ)
    (ht_ind : LinearIndependent ℚ t)
    (ht_exp : ∀ l, Complex.exp (t l) ∈ Qbar)
    (hp : ∀ i, p i ∉ E.lattice)
    (hp_ind : LinearIndependent E.endField p)
    (hp_wp : ∀ i : Fin n, i.val < m → E.wp (p i) ∈ Qbar)
    (hp_zeta : ∀ j : Fin n, m ≤ j.val → E.zeta (p j) ∈ Qbar)
    (h11 : ((sPrime t + 2 * E.b + 2 * E.nPrime p : ℕ) : Cardinal) ≤
      Algebra.trdeg Qbar (E.fieldKPer t p)) :
    AlgebraicIndependent Qbar (Sum.elim t p) := by
  let K0 := OrientedLattice.fieldK0 t p
  have hK0_eq : IntermediateField.adjoin Qbar (Set.range (Sum.elim t p)) = K0 := by
    unfold K0 OrientedLattice.fieldK0
    rw [Set.Sum.elim_range]
  apply algebraicIndependent_of_card_le_trdeg (Sum.elim t p)
  rw [hK0_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have h12 := thm_1_2_split_semi_elliptic_schanuel_of_thm11 E CW Q t p hp ht_ind hp_ind h11
  let S_elem : Fin n → ℂ := fun i => if i.val < m then E.zeta (p i) else E.wp (p i)
  have hK0_le_K : K0 ≤ E.fieldK t p := fieldK0_le_fieldK E t p
  by_cases hexc : theta ∈ Submodule.span ℚ (Set.range t) ∧
      (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))
  · -- Exceptional case: `trdeg Qbar K ≥ s + 2n - 1`; prove `∃ i₀, S_elem i₀` algebraic over `K0(S \ {i₀})`
    have hK_lb : ((s + 2 * n - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p) :=
      h12.1 hexc
    rcases hexc with ⟨hth, hΩ⟩
    -- Express `ω₁` and `ω₂` in terms of `p` and clear denominators
    obtain ⟨c₁, N₁, hN₁_pos, hc₁_mem, hβ₁_ring, hc₁_sum, hN₁_ω₁⟩ :=
      exists_clear_denom_of_mem_inf E p
        (latticeQ_subset_latticeK E (lattice_subset_latticeQ E E.L.ω₁_mem_lattice))
        (hΩ E.ω₁ E.L.ω₁_mem_lattice)
    obtain ⟨c₂, N₂, hN₂_pos, hc₂_mem, hβ₂_ring, hc₂_sum, hN₂_ω₂⟩ :=
      exists_clear_denom_of_mem_inf E p
        (latticeQ_subset_latticeK E (lattice_subset_latticeQ E E.L.ω₂_mem_lattice))
        (hΩ E.ω₂ E.L.ω₂_mem_lattice)
    let β₁ : Fin n → ℂ := fun i => (N₁ : ℂ) * c₁ i
    let β₂ : Fin n → ℂ := fun i => (N₂ : ℂ) * c₂ i
    -- Prove there is a redundant index `i₀ : Fin n`
    have hred : ∃ i₀ : Fin n,
        IsAlgebraic (IntermediateField.adjoin K0 (((Finset.univ.erase i₀).image S_elem : Finset ℂ) : Set ℂ))
          (S_elem i₀) := by
      -- Helper for Subcase A given any `(c, N, ω)` with `∃ j ≥ m, c j ≠ 0`
      have hSubA : ∀ (c : Fin n → ℂ) (N : ℕ), 0 < N →
          (∀ i, (N : ℂ) * c i ∈ E.endRing) →
          (N : ℂ) * (∑ i : Fin n, c i * p i) ∈ E.lattice →
          (∃ j : Fin n, m ≤ j.val ∧ c j ≠ 0) →
          ∃ i₀ : Fin n,
            IsAlgebraic (IntermediateField.adjoin K0
              (((Finset.univ.erase i₀).image S_elem : Finset ℂ) : Set ℂ)) (S_elem i₀) := by
        intro c N hN hβ hsum ⟨j, hjm, hcj⟩
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
        have hsum' : (∑ i : Fin n, ((N : ℂ) * c i) * p i) ∈ E.lattice := by
          have : (∑ i : Fin n, ((N : ℂ) * c i) * p i) = (N : ℂ) * (∑ i : Fin n, c i * p i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this]; exact hsum
        obtain ⟨j₀, hj₀m, hj₀alg⟩ :=
          EA.subcaseA_wp_alg_dep p (fun i => (N : ℂ) * c i) hp hβ hsum' hp_wp
            ⟨j, hjm, mul_ne_zero hN0 hcj⟩
        refine ⟨j₀, ?_⟩
        have hnotlt : ¬ j₀.val < m := Nat.not_lt.mpr hj₀m
        simp only [S_elem, hnotlt, ↓reduceIte]
        let S' : Finset ℂ := (Finset.univ.erase j₀).image S_elem
        let K0S' := IntermediateField.adjoin K0 (S' : Set ℂ)
        have hle : IntermediateField.adjoin Qbar
            {x | ∃ j : Fin n, m ≤ j.val ∧ j ≠ j₀ ∧ x = E.wp (p j)} ≤
            K0S'.restrictScalars Qbar := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨k, hkm, hkne, rfl⟩
          have hk_mem : E.wp (p k) ∈ S' := by
            rw [Finset.mem_image]
            refine ⟨k, Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩, ?_⟩
            have hknlt : ¬ k.val < m := Nat.not_lt.mpr hkm
            simp [S_elem, hknlt]
          exact IntermediateField.subset_adjoin K0 (S' : Set ℂ) hk_mem
        exact isAlgebraic_of_le hle hj₀alg
      by_cases hA1 : ∃ j : Fin n, m ≤ j.val ∧ c₁ j ≠ 0
      · exact hSubA c₁ N₁ hN₁_pos hβ₁_ring (by rwa [hc₁_sum]) hA1
      · push Not at hA1
        by_cases hA2 : ¬ E.isCM ∧ ∃ j : Fin n, m ≤ j.val ∧ c₂ j ≠ 0
        · exact hSubA c₂ N₂ hN₂_pos hβ₂_ring (by rwa [hc₂_sum]) hA2.2
        · -- Subcase B: all nonzero coefficients lie in `i < m`
          -- Helper: from Lemma 4.1 when `∀ j ≥ m, c j = 0`, extract `E.quasiperiod ω = ∑ conj(c i) ζ(p i) + α` with `α ∈ K0`
          have hSubB_eta : ∀ (c : Fin n → ℂ) (N : ℕ) (ω : ℂ),
              0 < N →
              (∀ i, c i ∈ E.endField) →
              (∀ i, (N : ℂ) * c i ∈ E.endRing) →
              (∑ i : Fin n, c i * p i) = ω →
              (N : ℂ) * ω ∈ E.lattice →
              (∀ j : Fin n, m ≤ j.val → c j = 0) →
              ∃ α : ℂ, α ∈ K0 ∧
                E.quasiperiod ω = (∑ i : Fin n, starRingEnd ℂ (c i) * E.zeta (p i)) + α := by
            intro c N ω hN hc_mem hβ_ring hcsum hNω hzero
            have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
            obtain ⟨κTilde, hγ_alg, _, hκ_alg, hN_qp, hqp_eq, _⟩ :=
              lemma_4_1_pole_free_quasiperiod E Q t p c N hp hN hβ_ring (by rwa [hcsum])
            rw [hcsum] at hN_qp hqp_eq
            have hinv_bot : E.fieldInv = ⊥ := fieldInv_eq_bot E hg2 hg3
            -- Every `Q.gamma (N * c i) ∈ Qbar`
            have hγ_Qbar : ∀ i : Fin n, Q.gamma ((N : ℂ) * c i) ∈ Qbar := by
              intro i
              rw [← isAlgebraic_Qbar_iff_mem]
              have h1 := hγ_alg i
              -- `E.fieldInv = ⊥` so every element of `E.fieldInv` is in `Qbar`
              have hbot_alg : Algebra.IsAlgebraic Qbar E.fieldInv := by
                constructor
                intro ⟨z, hz⟩
                rw [hinv_bot] at hz
                rcases hz with ⟨r, rfl⟩
                exact isAlgebraic_algebraMap r
              have hbot_int : Algebra.IsIntegral Qbar E.fieldInv := Algebra.IsAlgebraic.isIntegral
              exact (isIntegral_trans _ h1.isIntegral).isAlgebraic
            -- Support set `⊆ Qbar`, so `κTilde ∈ Qbar`
            have hκ_Qbar : κTilde ∈ Qbar := by
              rw [← isAlgebraic_Qbar_iff_mem]
              have hsupp_Qbar : ∀ y ∈ ({x | ∃ i, (N : ℂ) * c i ≠ 0 ∧ x = E.wp (p i)} : Set ℂ),
                  IsAlgebraic E.fieldInv y := by
                rintro _ ⟨i, hbi, rfl⟩
                have him : i.val < m := by
                  by_contra hge
                  apply hbi
                  rw [hzero i (Nat.le_of_not_lt hge), mul_zero]
                exact isAlgebraic_of_mem E.fieldInv (E.fieldInv.algebraMap_mem ⟨_, hp_wp i him⟩)
              have hκ_inv : IsAlgebraic E.fieldInv κTilde :=
                isAlgebraic_of_adjoin_isAlgebraic E.fieldInv hsupp_Qbar hκ_alg
              have hbot_alg : Algebra.IsAlgebraic Qbar E.fieldInv := by
                constructor
                intro ⟨z, hz⟩
                rw [hinv_bot] at hz
                rcases hz with ⟨r, rfl⟩
                exact isAlgebraic_algebraMap r
              have hbot_int : Algebra.IsIntegral Qbar E.fieldInv := Algebra.IsAlgebraic.isIntegral
              exact (isIntegral_trans _ hκ_inv.isIntegral).isAlgebraic
            -- Set `α = (N : ℂ)⁻¹ * (∑ i, Q.gamma (N * c i) * p i + κTilde) ∈ K0`
            let α : ℂ := (N : ℂ)⁻¹ * ((∑ i : Fin n, Q.gamma ((N : ℂ) * c i) * p i) + κTilde)
            refine ⟨α, ?_, ?_⟩
            · apply K0.mul_mem
              · exact K0.inv_mem (K0.algebraMap_mem ⟨_, natCast_mem_Qbar N⟩)
              · apply K0.add_mem
                · apply K0.sum_mem
                  intro i _
                  apply K0.mul_mem
                  · exact K0.algebraMap_mem ⟨_, hγ_Qbar i⟩
                  · exact IntermediateField.subset_adjoin Qbar _ (Or.inr ⟨i, rfl⟩)
                · exact K0.algebraMap_mem ⟨_, hκ_Qbar⟩
            · apply mul_left_cancel₀ hN0
              rw [hN_qp, hqp_eq]
              dsimp only [α]
              have hsum_split :
                  ∑ i : Fin n, (starRingEnd ℂ ((N : ℂ) * c i) * E.zeta (p i) + Q.gamma ((N : ℂ) * c i) * p i) =
                  (N : ℂ) * (∑ i : Fin n, starRingEnd ℂ (c i) * E.zeta (p i)) +
                    ∑ i : Fin n, Q.gamma ((N : ℂ) * c i) * p i := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [map_mul, map_natCast, mul_assoc]
              rw [hsum_split]
              field_simp [hN0]
              ring
          -- Note `ω₁, ω₂, theta ∈ K0`
          have hω1_K0 : E.ω₁ ∈ K0 := by
            change E.L.ω₁ ∈ K0
            rw [← hc₁_sum]
            apply K0.sum_mem
            intro i _
            exact K0.mul_mem (K0.algebraMap_mem ⟨_, endField_le_Qbar E (hc₁_mem i)⟩)
              (IntermediateField.subset_adjoin Qbar _ (Or.inr ⟨i, rfl⟩))
          have hω2_K0 : E.ω₂ ∈ K0 := by
            change E.L.ω₂ ∈ K0
            rw [← hc₂_sum]
            apply K0.sum_mem
            intro i _
            exact K0.mul_mem (K0.algebraMap_mem ⟨_, endField_le_Qbar E (hc₂_mem i)⟩)
              (IntermediateField.subset_adjoin Qbar _ (Or.inr ⟨i, rfl⟩))
          have hth_K0 : theta ∈ K0 := by
            rw [Submodule.mem_span_range_iff_exists_fun] at hth
            rcases hth with ⟨q, hq⟩
            rw [← hq]
            apply K0.sum_mem
            intro l _
            rw [Rat.smul_def]
            exact K0.mul_mem (K0.algebraMap_mem ⟨_, ratCast_mem_Qbar (q l)⟩)
              (IntermediateField.subset_adjoin Qbar _ (Or.inl ⟨l, rfl⟩))
          -- Pick `i₀` with `c₁ i₀ ≠ 0` (must exist since `∑ c₁ i p i = ω₁ ≠ 0`)
          have hex_i0 : ∃ i₀ : Fin n, c₁ i₀ ≠ 0 := by
            by_contra hall
            push Not at hall
            apply E.ω₁_ne_zero
            change E.L.ω₁ = 0
            rw [← hc₁_sum]
            simp [hall]
          obtain ⟨i₀, hi₀_ne⟩ := hex_i0
          have hi₀_lt : i₀.val < m := by
            by_contra hge
            exact hi₀_ne (hA1 i₀ (Nat.le_of_not_lt hge))
          obtain ⟨α₁, hα₁_K0, hη1_eq⟩ :=
            hSubB_eta c₁ N₁ E.ω₁ hN₁_pos hc₁_mem hβ₁_ring hc₁_sum hN₁_ω₁ hA1
          rw [E.quasiperiod_ω₁] at hη1_eq
          -- Helper: given a nonzero linear relation `∑ L i * E.zeta (p i) = rhs` with `L i, rhs ∈ K0`,
          -- `∀ j ≥ m, L j = 0`, and `L i₀ ≠ 0`, conclude `S_elem i₀` is algebraic over `K0(S \ {i₀})`
          have hisolate : ∀ (L : Fin n → ℂ) (rhs : ℂ),
              (∀ i, L i ∈ K0) → rhs ∈ K0 →
              (∀ j : Fin n, m ≤ j.val → L j = 0) →
              L i₀ ≠ 0 →
              (∑ i : Fin n, L i * E.zeta (p i)) = rhs →
              IsAlgebraic (IntermediateField.adjoin K0
                (((Finset.univ.erase i₀).image S_elem : Finset ℂ) : Set ℂ)) (S_elem i₀) := by
            intro L rhs hL_K0 hrhs_K0 hL_zero hLi₀_ne hlin
            let S' : Finset ℂ := (Finset.univ.erase i₀).image S_elem
            let K0S' := IntermediateField.adjoin K0 (S' : Set ℂ)
            simp only [S_elem, hi₀_lt, ↓reduceIte]
            have hsum_erase :
                L i₀ * E.zeta (p i₀) + ∑ i ∈ Finset.univ.erase i₀, L i * E.zeta (p i) = rhs := by
              rw [Finset.add_sum_erase Finset.univ (fun i => L i * E.zeta (p i)) (Finset.mem_univ i₀)]
              exact hlin
            have hzeta_eq :
                E.zeta (p i₀) = (rhs - ∑ i ∈ Finset.univ.erase i₀, L i * E.zeta (p i)) / L i₀ := by
              rw [eq_div_iff hLi₀_ne]
              linear_combination hsum_erase
            have hmem_K0S' : E.zeta (p i₀) ∈ K0S' := by
              rw [hzeta_eq]
              apply K0S'.div_mem
              · apply K0S'.sub_mem (K0S'.algebraMap_mem ⟨rhs, hrhs_K0⟩)
                apply K0S'.sum_mem
                intro i hi
                by_cases him : i.val < m
                · apply K0S'.mul_mem (K0S'.algebraMap_mem ⟨L i, hL_K0 i⟩)
                  have hSi : E.zeta (p i) ∈ S' := by
                    rw [Finset.mem_image]
                    exact ⟨i, hi, by simp [S_elem, him]⟩
                  exact IntermediateField.subset_adjoin K0 (S' : Set ℂ) hSi
                · rw [hL_zero i (Nat.le_of_not_lt him), zero_mul]
                  exact K0S'.zero_mem
              · exact K0S'.algebraMap_mem ⟨L i₀, hL_K0 i₀⟩
            exact isAlgebraic_of_mem K0S' hmem_K0S'
          -- Now split CM vs non-CM
          by_cases hcm : E.isCM
          · -- CM case: `L i = ω₁ * (τ - conj τ) * conj (c₁ i)`
            obtain ⟨γ, hγ_alg, hη2_eq⟩ := CW.cm_quasiperiod_rel hcm
            have hγ_Qbar : γ ∈ Qbar := by
              rw [← isAlgebraic_Qbar_iff_mem]
              have hinv_bot : E.fieldInv = ⊥ := fieldInv_eq_bot E hg2 hg3
              have hbot_alg : Algebra.IsAlgebraic Qbar E.fieldInv := by
                constructor
                intro ⟨z, hz⟩
                rw [hinv_bot] at hz
                rcases hz with ⟨r, rfl⟩
                exact isAlgebraic_algebraMap r
              have hbot_int : Algebra.IsIntegral Qbar E.fieldInv := Algebra.IsAlgebraic.isIntegral
              exact (isIntegral_trans _ hγ_alg.isIntegral).isAlgebraic
            let fac : ℂ := E.ω₁ * (E.tau - starRingEnd ℂ E.tau)
            have hfac_K0 : fac ∈ K0 :=
              K0.mul_mem hω1_K0 (K0.sub_mem
                (K0.algebraMap_mem ⟨_, endField_le_Qbar E hcm⟩)
                (K0.algebraMap_mem ⟨_, endField_le_Qbar E (E.endField_conj hcm)⟩))
            have hfac_ne : fac ≠ 0 := mul_ne_zero E.ω₁_ne_zero E.tau_sub_conj_ne_zero
            let L : Fin n → ℂ := fun i => fac * starRingEnd ℂ (c₁ i)
            let rhs : ℂ := theta + γ * E.ω₁ ^ 2 - fac * α₁
            refine ⟨i₀, hisolate L rhs ?_ ?_ ?_ ?_ ?_⟩
            · intro i
              exact K0.mul_mem hfac_K0
                (K0.algebraMap_mem ⟨_, endField_le_Qbar E (E.endField_conj (hc₁_mem i))⟩)
            · exact K0.sub_mem
                (K0.add_mem hth_K0 (K0.mul_mem (K0.algebraMap_mem ⟨_, hγ_Qbar⟩) (K0.pow_mem hω1_K0 2)))
                (K0.mul_mem hfac_K0 hα₁_K0)
            · intro j hjm
              simp [L, hA1 j hjm]
            · apply mul_ne_zero hfac_ne
              intro h0
              apply hi₀_ne
              have := congrArg (starRingEnd ℂ) h0
              simpa using this
            · have hω2_eq : E.ω₂ = E.tau * E.ω₁ := (div_mul_cancel₀ E.ω₂ E.ω₁_ne_zero).symm
              have hleg := CW.legendre_rel
              have hfac_η1 : fac * E.η₁ = theta + γ * E.ω₁ ^ 2 := by
                dsimp only [fac]
                linear_combination hleg + E.η₁ * (-hω2_eq) + E.ω₁ * hη2_eq
              have hsum_eq : ∑ i : Fin n, L i * E.zeta (p i) =
                  fac * (∑ i : Fin n, starRingEnd ℂ (c₁ i) * E.zeta (p i)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by dsimp only [L]; ring
              rw [hsum_eq]
              dsimp only [rhs]
              linear_combination hfac_η1 - fac * hη1_eq
          · -- Non-CM case: `∀ j ≥ m, c₂ j = 0`, `L i = ω₂ * conj (c₁ i) - ω₁ * conj (c₂ i)`
            have hA2' : ∀ j : Fin n, m ≤ j.val → c₂ j = 0 := by
              intro j hjm
              by_contra hne
              exact hA2 ⟨hcm, ⟨j, hjm, hne⟩⟩
            obtain ⟨α₂, hα₂_K0, hη2_eq⟩ :=
              hSubB_eta c₂ N₂ E.ω₂ hN₂_pos hc₂_mem hβ₂_ring hc₂_sum hN₂_ω₂ hA2'
            rw [E.quasiperiod_ω₂] at hη2_eq
            let L : Fin n → ℂ := fun i =>
              E.ω₂ * starRingEnd ℂ (c₁ i) - E.ω₁ * starRingEnd ℂ (c₂ i)
            let rhs : ℂ := theta - E.ω₂ * α₁ + E.ω₁ * α₂
            refine ⟨i₀, hisolate L rhs ?_ ?_ ?_ ?_ ?_⟩
            · intro i
              exact K0.sub_mem
                (K0.mul_mem hω2_K0 (K0.algebraMap_mem ⟨_, endField_le_Qbar E (E.endField_conj (hc₁_mem i))⟩))
                (K0.mul_mem hω1_K0 (K0.algebraMap_mem ⟨_, endField_le_Qbar E (E.endField_conj (hc₂_mem i))⟩))
            · exact K0.add_mem
                (K0.sub_mem hth_K0 (K0.mul_mem hω2_K0 hα₁_K0))
                (K0.mul_mem hω1_K0 hα₂_K0)
            · intro j hjm
              simp [L, hA1 j hjm, hA2' j hjm]
            · -- `L i₀ ≠ 0` since `¬ E.isCM` implies `c₁ i₀, c₂ i₀ ∈ ℚ` with `c₁ i₀ ≠ 0` and `ω₂ / ω₁ ∉ ℚ`
              intro hL0
              have hbot : E.endField = ⊥ := E.nonCM_endField hcm
              have hc1_bot : c₁ i₀ ∈ (⊥ : IntermediateField ℚ ℂ) := by rw [← hbot]; exact hc₁_mem i₀
              have hc2_bot : c₂ i₀ ∈ (⊥ : IntermediateField ℚ ℂ) := by rw [← hbot]; exact hc₂_mem i₀
              rcases hc1_bot with ⟨q₁, hq₁⟩
              rcases hc2_bot with ⟨q₂, hq₂⟩
              have hq₁_eq : c₁ i₀ = (q₁ : ℂ) := hq₁.symm
              have hq₂_eq : c₂ i₀ = (q₂ : ℂ) := hq₂.symm
              have hq1_ne : (q₁ : ℂ) ≠ 0 := by rwa [← hq₁_eq]
              have hL0' : E.ω₂ * (q₁ : ℂ) - E.ω₁ * (q₂ : ℂ) = 0 := by
                dsimp only [L] at hL0
                rw [hq₁_eq, hq₂_eq, map_ratCast, map_ratCast] at hL0
                exact hL0
              have htau_rat : E.tau = ((q₂ / q₁ : ℚ) : ℂ) := by
                rw [div_eq_iff E.ω₁_ne_zero]
                push_cast
                apply mul_right_cancel₀ hq1_ne
                field_simp [hq1_ne]
                linear_combination hL0'
              exact E.ratio_not_rat (q₂ / q₁) htau_rat
            · have hsum_eq : ∑ i : Fin n, L i * E.zeta (p i) =
                  E.ω₂ * (∑ i : Fin n, starRingEnd ℂ (c₁ i) * E.zeta (p i)) -
                  E.ω₁ * (∑ i : Fin n, starRingEnd ℂ (c₂ i) * E.zeta (p i)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by dsimp only [L]; ring
              rw [hsum_eq]
              dsimp only [rhs]
              linear_combination CW.legendre_rel - E.ω₂ * hη1_eq + E.ω₁ * hη2_eq
    -- Finish exceptional case from `hred`
    obtain ⟨i₀, hi₀_alg⟩ := hred
    let S' : Finset ℂ := (Finset.univ.erase i₀).image S_elem
    have hcard : S'.card ≤ n - 1 := by
      calc S'.card ≤ (Finset.univ.erase i₀).card := Finset.card_image_le
        _ = n - 1 := by simp
    have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i₀))
    have hS_alg : ∀ i : Fin n,
        IsAlgebraic (IntermediateField.adjoin K0 (S' : Set ℂ)) (S_elem i) := by
      intro i
      by_cases hi : i = i₀
      · subst hi; exact hi₀_alg
      · apply isAlgebraic_of_mem
        apply IntermediateField.subset_adjoin K0 (S' : Set ℂ)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
    apply nat_le_trdeg_of_add_le K0 (E.fieldK t p) hK0_le_K S'
      (fieldK_isAlgebraic_of_S_elem E hg2 hg3 t p ht_exp hp_wp hp_zeta S' hS_alg)
    have hnum : s + n + S'.card ≤ s + 2 * n - 1 := by omega
    exact (Nat.cast_le.mpr hnum).trans hK_lb
  · -- Non-exceptional case: `trdeg Qbar K ≥ s + 2n`, `S.card ≤ n`
    have hK_lb : ((s + 2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p) :=
      h12.2 hexc
    let S : Finset ℂ := Finset.univ.image S_elem
    have hcard : S.card ≤ n := by
      calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Fintype.card_fin n
    have hS_alg : ∀ i : Fin n,
        IsAlgebraic (IntermediateField.adjoin K0 (S : Set ℂ)) (S_elem i) := by
      intro i
      apply isAlgebraic_of_mem
      apply IntermediateField.subset_adjoin K0 (S : Set ℂ)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    apply nat_le_trdeg_of_add_le K0 (E.fieldK t p) hK0_le_K S
      (fieldK_isAlgebraic_of_S_elem E hg2 hg3 t p ht_exp hp_wp hp_zeta S hS_alg)
    have hnum : s + n + S.card ≤ s + 2 * n := by omega
    exact (Nat.cast_le.mpr hnum).trans hK_lb

end LogsTheorem

section ZetaConjecture

/-- Helper: `LinearIndependent E.endField ![x]` for any `x ≠ 0`. -/
lemma linearIndependent_singleton_fin1 (E : OrientedLattice) {x : ℂ} (hx : x ≠ 0) :
    LinearIndependent E.endField (![x] : Fin 1 → ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  have h0 : (g 0 : ℂ) * x = 0 := by simpa using hg
  apply Subtype.ext
  exact (mul_eq_zero.mp h0).resolve_right hx

/-- Helper: `LinearIndependent E.endField ![p, c * p]` whenever `p ≠ 0` and `c ∉ E.endField`. -/
lemma linearIndependent_pair_of_notMem_endField (E : OrientedLattice) {p c : ℂ}
    (hp0 : p ≠ 0) (hc : c ∉ E.endField) :
    LinearIndependent E.endField (![p, c * p] : Fin 2 → ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : ((g 0 : ℂ) + (g 1 : ℂ) * c) * p = 0 := by
    have h1 : g 0 • p + g 1 • (c * p) = 0 := by
      simpa [Fin.sum_univ_two] using hg
    change (g 0 : ℂ) * p + (g 1 : ℂ) * (c * p) = 0 at h1
    linear_combination h1
  have hlin : (g 0 : ℂ) + (g 1 : ℂ) * c = 0 := (mul_eq_zero.mp h0).resolve_right hp0
  have hg1 : (g 1 : ℂ) = 0 := by
    by_contra h1ne
    apply hc
    have hceq : c = -((g 0 : ℂ) / (g 1 : ℂ)) := by
      field_simp [h1ne]
      linear_combination hlin
    rw [hceq]
    exact E.endField.neg_mem (E.endField.div_mem (g 0).2 (g 1).2)
  have hg0 : (g 0 : ℂ) = 0 := by
    rw [hg1, zero_mul, add_zero] at hlin
    exact hlin
  intro i
  fin_cases i
  · exact Subtype.ext hg0
  · exact Subtype.ext hg1

/-- **C13 core (Theorem 1.4(2) — Weierstrass `ζ`-Conjecture, BW Conj. 2.8)** parametrized
on Theorem 1.1 (`h11_all`). -/
theorem thm_1_4_part2_zeta_conjecture_of_thm11 (E : OrientedLattice)
    (hg2 : E.g₂ ∈ Qbar) (hg3 : E.g₃ ∈ Qbar)
    (CW : ClassicalWeierstrassFacts E) (Q : QuasiperiodBridge E)
    (EA : EllipticAlgebraBridge E hg2 hg3)
    (p α : ℂ) (hp : p ∉ E.lattice) (hzeta : E.zeta p ∈ Qbar)
    (hα_alg : α ∈ Qbar) (hα_ne : α ≠ 0) (hα_aut : α ∉ E.autGroup)
    (h11_all : ∀ {n : ℕ} (q : Fin n → ℂ), (∀ i, q i ∉ E.lattice) →
      ((sPrime (Fin.elim0 : Fin 0 → ℂ) + 2 * E.b + 2 * E.nPrime q : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar (E.fieldKPer Fin.elim0 q)) :
    α * p ∉ E.lattice ∧ E.zeta (α * p) ∉ Qbar := by
  have hp0 : p ≠ 0 := fun h0 => hp (h0 ▸ E.lattice.zero_mem)
  -- Helper 1: contradiction if `E.fieldK Fin.elim0 ![p]` is algebraic over `Qbar(x)` for a single `x`
  have hcontra_n1 : ∀ (x : ℂ),
      IsAlgebraic (IntermediateField.adjoin Qbar ({x} : Set ℂ)) p →
      IsAlgebraic (IntermediateField.adjoin Qbar ({x} : Set ℂ)) (E.wp p) →
      False := by
    intro x hpalg hwpalg
    have hlb : ((2 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK Fin.elim0 ![p]) := by
      have hp1 : ∀ i : Fin 1, (![p] : Fin 1 → ℂ) i ∉ E.lattice := fun i => by fin_cases i; exact hp
      simpa using cor_1_3_elliptic_schanuel_of_thm11 E CW Q ![p] hp1
        (linearIndependent_singleton_fin1 E hp0) (h11_all ![p] hp1)
    let S : Finset ℂ := {x}
    let QS := IntermediateField.adjoin Qbar (S : Set ℂ)
    have htr : Algebra.trdeg Qbar (E.fieldK Fin.elim0 ![p]) ≤ (S.card : Cardinal) := by
      apply trdeg_le_finset_card (E.fieldK Fin.elim0 ![p]) S
      intro y hy
      apply isAlgebraic_of_mem_adjoin_base QS _ hy
      intro z hz
      rcases hz with (((((ht | hexp) | hinv) | hp') | hwp') | hzeta')
      · rcases ht with ⟨l, _⟩; exact Fin.elim0 l
      · rcases hexp with ⟨l, _⟩; exact Fin.elim0 l
      · rcases hinv with rfl | rfl
        · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hg2⟩)
        · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hg3⟩)
      · rcases hp' with ⟨i, rfl⟩
        fin_cases i
        change IsAlgebraic (IntermediateField.adjoin Qbar (S : Set ℂ)) p
        rw [Finset.coe_singleton]
        exact hpalg
      · rcases hwp' with ⟨i, rfl⟩
        fin_cases i
        change IsAlgebraic (IntermediateField.adjoin Qbar (S : Set ℂ)) (E.wp p)
        rw [Finset.coe_singleton]
        exact hwpalg
      · rcases hzeta' with ⟨i, rfl⟩
        fin_cases i; exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hzeta⟩)
    have hle := hlb.trans htr
    have hcard : S.card = 1 := by simp [S]
    rw [hcard] at hle
    have hnat : (2 : ℕ) ≤ 1 := by exact_mod_cast hle
    omega
  -- Helper 2: contradiction from `E.wp p ∈ Qbar`
  have hcontra_wp : E.wp p ∈ Qbar → False := by
    intro hwp
    exact hcontra_n1 p
      (isAlgebraic_of_mem _ (IntermediateField.subset_adjoin Qbar ({p} : Set ℂ) (Set.mem_singleton p)))
      (isAlgebraic_of_mem _ ((IntermediateField.adjoin Qbar ({p} : Set ℂ)).algebraMap_mem ⟨_, hwp⟩))
  -- Step 1: prove `α * p ∉ E.lattice`
  have hαp_notMem : α * p ∉ E.lattice := by
    intro hω
    by_cases hαk : α ∈ E.endField
    · -- `α ∈ k`, so `p = α⁻¹ * (α * p) ∈ Ω ⊗ ℚ`, forcing `E.wp p ∈ Qbar`
      have hpQ : p ∈ E.latticeQ := by
        have hωK : α * p ∈ E.latticeK := latticeQ_subset_latticeK E (lattice_subset_latticeQ E hω)
        have hpK : p ∈ E.latticeK := by
          have hpeq : p = (⟨α⁻¹, E.endField.inv_mem hαk⟩ : E.endField) • (α * p) := by
            change p = α⁻¹ * (α * p)
            rw [← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
          rw [hpeq]
          exact E.latticeK.smul_mem _ hωK
        exact latticeK_subset_latticeQ E hpK
      exact hcontra_wp (EA.torsion_wp_alg p hpQ hp)
    · -- `α ∉ k`: write `α * p = a ω₁ + b ω₂`, divide by `2 * gcd(a, b)` to get half-primitive `p₂`
      rw [PeriodPair.mem_lattice] at hω
      rcases hω with ⟨a, b, hab⟩
      have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have h0 : α * p = 0 := by rw [← hab, hboth.1, hboth.2]; simp
        exact mul_ne_zero hα_ne hp0 h0
      let m₀ : ℕ := Int.gcd a b
      have hm₀_pos : 0 < m₀ := by
        rcases hab_ne with ha0 | hb0
        · exact Int.gcd_pos_of_ne_zero_left b ha0
        · exact Int.gcd_pos_of_ne_zero_right a hb0
      have hm₀C : (m₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm₀_pos)
      have ha_dvd : (m₀ : ℤ) ∣ a := Int.gcd_dvd_left a b
      have hb_dvd : (m₀ : ℤ) ∣ b := Int.gcd_dvd_right a b
      rcases ha_dvd with ⟨a', ha'⟩
      rcases hb_dvd with ⟨b', hb'⟩
      -- `a', b'` are not both even (since `gcd(a, b) = m₀`)
      have hnot_both_even : ¬ ((2 : ℤ) ∣ a' ∧ (2 : ℤ) ∣ b') := by
        rintro ⟨⟨a'', ha''⟩, ⟨b'', hb''⟩⟩
        have h2m_a : ((2 * m₀ : ℕ) : ℤ) ∣ a := ⟨a'', by rw [ha', ha'']; push_cast; ring⟩
        have h2m_b : ((2 * m₀ : ℕ) : ℤ) ∣ b := ⟨b'', by rw [hb', hb'']; push_cast; ring⟩
        have h2m_dvd : (2 * m₀ : ℕ) ∣ m₀ := Int.dvd_gcd h2m_a h2m_b
        have hle : 2 * m₀ ≤ m₀ := Nat.le_of_dvd hm₀_pos h2m_dvd
        omega
      let p₂ : ℂ := ((a' : ℚ) / 2 : ℚ) * E.ω₁ + ((b' : ℚ) / 2 : ℚ) * E.ω₂
      have hp₂_notMem : p₂ ∉ E.lattice := by
        intro hmem
        have hden := (E.L.mul_ω₁_add_mul_ω₂_mem_lattice
          (α := (a' : ℚ) / 2) (β := (b' : ℚ) / 2)).mp hmem
        apply hnot_both_even
        constructor
        · have hmul := Rat.mul_den_eq_num ((a' : ℚ) / 2)
          rw [hden.1, Nat.cast_one, mul_one] at hmul
          refine ⟨((a' : ℚ) / 2).num, ?_⟩
          have hq : (a' : ℚ) = (2 * ((a' : ℚ) / 2).num : ℤ) := by
            push_cast
            linarith
          exact_mod_cast hq
        · have hmul := Rat.mul_den_eq_num ((b' : ℚ) / 2)
          rw [hden.2, Nat.cast_one, mul_one] at hmul
          refine ⟨((b' : ℚ) / 2).num, ?_⟩
          have hq : (b' : ℚ) = (2 * ((b' : ℚ) / 2).num : ℤ) := by
            push_cast
            linarith
          exact_mod_cast hq
      have hp₂_Q : p₂ ∈ E.latticeQ := by
        rw [OrientedLattice.latticeQ, Submodule.mem_span_pair]
        exact ⟨(a' : ℚ) / 2, (b' : ℚ) / 2, by simp [p₂, Rat.smul_def]⟩
      have hwp₂_alg : E.wp p₂ ∈ Qbar := EA.torsion_wp_alg p₂ hp₂_Q hp₂_notMem
      have hp₂_eq : p₂ = (α / (2 * (m₀ : ℂ))) * p := by
        have h2m0 : (2 * (m₀ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hm₀C
        apply mul_left_cancel₀ h2m0
        have hlhs : (2 * (m₀ : ℂ)) * p₂ = (a : ℂ) * E.ω₁ + (b : ℂ) * E.ω₂ := by
          dsimp only [p₂]
          rw [ha', hb']
          push_cast
          ring
        rw [hlhs, hab]
        field_simp [h2m0]
      have hc_not : α / (2 * (m₀ : ℂ)) ∉ E.endField := by
        intro hmem
        apply hαk
        have hα_eq : α = (2 * (m₀ : ℂ)) * (α / (2 * (m₀ : ℂ))) := by
          field_simp [hm₀C]
        rw [hα_eq]
        exact E.endField.mul_mem
          (E.endField.mul_mem (E.endField.algebraMap_mem 2) (E.endField.algebraMap_mem m₀)) hmem
      have hind : LinearIndependent E.endField (![p, p₂] : Fin 2 → ℂ) := by
        rw [hp₂_eq]
        exact linearIndependent_pair_of_notMem_endField E hp0 hc_not
      have hp_pair : ∀ i : Fin 2, (![p, p₂] : Fin 2 → ℂ) i ∉ E.lattice := by
        intro i; fin_cases i <;> assumption
      have hlb : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK Fin.elim0 ![p, p₂]) := by
        simpa using cor_1_3_elliptic_schanuel_of_thm11 E CW Q ![p, p₂] hp_pair hind
          (h11_all ![p, p₂] hp_pair)
      let S : Finset ℂ := {p, E.wp p, E.zeta p₂}
      let QS := IntermediateField.adjoin Qbar (S : Set ℂ)
      have htr : Algebra.trdeg Qbar (E.fieldK Fin.elim0 ![p, p₂]) ≤ (S.card : Cardinal) := by
        apply trdeg_le_finset_card (E.fieldK Fin.elim0 ![p, p₂]) S
        intro y hy
        apply isAlgebraic_of_mem_adjoin_base QS _ hy
        intro z hz
        rcases hz with (((((ht | hexp) | hinv) | hp') | hwp') | hzeta')
        · rcases ht with ⟨l, _⟩; exact Fin.elim0 l
        · rcases hexp with ⟨l, _⟩; exact Fin.elim0 l
        · rcases hinv with rfl | rfl
          · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hg2⟩)
          · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hg3⟩)
        · rcases hp' with ⟨i, rfl⟩
          fin_cases i
          · exact isAlgebraic_of_mem QS (IntermediateField.subset_adjoin Qbar (S : Set ℂ) (by simp [S]))
          · show IsAlgebraic QS p₂
            rw [hp₂_eq]
            have hcoeff : α / (2 * (m₀ : ℂ)) ∈ Qbar :=
              Qbar.div_mem hα_alg (Qbar.mul_mem (natCast_mem_Qbar 2) (natCast_mem_Qbar m₀))
            exact isAlgebraic_mul QS
              (isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hcoeff⟩))
              (isAlgebraic_of_mem QS (IntermediateField.subset_adjoin Qbar (S : Set ℂ) (by simp [S])))
        · rcases hwp' with ⟨i, rfl⟩
          fin_cases i
          · exact isAlgebraic_of_mem QS (IntermediateField.subset_adjoin Qbar (S : Set ℂ) (by simp [S]))
          · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hwp₂_alg⟩)
        · rcases hzeta' with ⟨i, rfl⟩
          fin_cases i
          · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hzeta⟩)
          · exact isAlgebraic_of_mem QS (IntermediateField.subset_adjoin Qbar (S : Set ℂ) (by simp [S]))
      have hle := hlb.trans htr
      have hcard : S.card ≤ 3 := Finset.card_le_three
      have hnat : (4 : ℕ) ≤ S.card := by exact_mod_cast hle
      omega
  -- Step 2: prove `E.zeta (α * p) ∉ Qbar`
  refine ⟨hαp_notMem, ?_⟩
  intro hζα
  by_cases hαk : α ∈ E.endField
  · -- Case II (`α ∈ k \ (Aut(E_Ω) ∪ {0})`): use `EA.xi_alpha_minpoly`
    obtain ⟨β₂, G, hβ₂_Qbar, hG0, hroot, hlc_imp, hnonconst⟩ :=
      EA.xi_alpha_minpoly α p hαk hα_ne hα_aut hp hαp_notMem
    by_cases hlc0 : Polynomial.aeval (E.wp p) G.leadingCoeff = 0
    · exact hcontra_wp (hlc_imp hlc0)
    · by_cases hβ₂0 : β₂ = 0
      · -- Subcase `β₂ = 0`: `Ξ = ζ(αp) - conj α ζ(p) ∈ Qbar`, specialize `G(X, c₀) ≠ 0`
        let Ξ : ℂ := E.zeta (α * p) - starRingEnd ℂ α * E.zeta p - β₂ * p
        have hΞ_Qbar : Ξ ∈ Qbar := by
          dsimp only [Ξ]
          rw [hβ₂0, zero_mul, sub_zero]
          exact Qbar.sub_mem hζα (Qbar.mul_mem (endField_le_Qbar E (E.endField_conj hαk)) hzeta)
        let c₀ : Qbar := ⟨Ξ, hΞ_Qbar⟩
        have hH0 : G.eval (Polynomial.C c₀) ≠ 0 := hnonconst c₀
        have hHroot : Polynomial.aeval (E.wp p) (G.eval (Polynomial.C c₀)) = 0 := by
          rw [aeval_eval_C_eq_aeval_map]
          exact hroot
        have hwp_alg : IsAlgebraic Qbar (E.wp p) := ⟨G.eval (Polynomial.C c₀), hH0, hHroot⟩
        exact hcontra_wp (isAlgebraic_Qbar_iff_mem.mp hwp_alg)
      · -- Subcase `β₂ ≠ 0`: `Ξ` is algebraic over `F1 = Qbar(wp(p))`, hence `p` is algebraic over `F1`
        let F1 := IntermediateField.adjoin Qbar ({E.wp p} : Set ℂ)
        have hwp_mem : E.wp p ∈ F1 :=
          IntermediateField.subset_adjoin Qbar ({E.wp p} : Set ℂ) (Set.mem_singleton (E.wp p))
        let F_Y : Polynomial F1 := G.map (Polynomial.aeval (⟨E.wp p, hwp_mem⟩ : F1)).toRingHom
        have hFY_ne : F_Y ≠ 0 := by
          intro h0
          have hcoeff : (F_Y.coeff G.natDegree : ℂ) = 0 := by
            rw [h0, Polynomial.coeff_zero]; rfl
          have hcm : F_Y.coeff G.natDegree =
              Polynomial.aeval (⟨E.wp p, hwp_mem⟩ : F1) G.leadingCoeff := by
            dsimp only [F_Y, Polynomial.leadingCoeff]
            rw [Polynomial.coeff_map]
            rfl
          rw [hcm] at hcoeff
          have hmap := Polynomial.aeval_algHom_apply F1.val (⟨E.wp p, hwp_mem⟩ : F1) G.leadingCoeff
          exact hlc0 (hmap.trans hcoeff)
        let Ξ : ℂ := E.zeta (α * p) - starRingEnd ℂ α * E.zeta p - β₂ * p
        have hFY_root : Polynomial.aeval Ξ F_Y = 0 := by
          dsimp only [F_Y]
          rw [aeval_map_lift G (E.wp p) Ξ hwp_mem]
          exact hroot
        have hΞ_alg : IsAlgebraic F1 Ξ := ⟨F_Y, hFY_ne, hFY_root⟩
        have hp_eq : p = (E.zeta (α * p) - starRingEnd ℂ α * E.zeta p - Ξ) / β₂ := by
          dsimp only [Ξ]
          field_simp [hβ₂0]
          ring
        have hp_alg : IsAlgebraic F1 p := by
          rw [hp_eq]
          exact isAlgebraic_div F1
            (isAlgebraic_sub F1
              (isAlgebraic_sub F1
                (isAlgebraic_of_mem F1 (F1.algebraMap_mem ⟨_, hζα⟩))
                (isAlgebraic_mul F1
                  (isAlgebraic_of_mem F1 (F1.algebraMap_mem ⟨_, endField_le_Qbar E (E.endField_conj hαk)⟩))
                  (isAlgebraic_of_mem F1 (F1.algebraMap_mem ⟨_, hzeta⟩))))
              hΞ_alg)
            (isAlgebraic_of_mem F1 (F1.algebraMap_mem ⟨_, hβ₂_Qbar⟩))
        exact hcontra_n1 (E.wp p) hp_alg (isAlgebraic_of_mem F1 hwp_mem)
  · -- Case I (`α ∉ k`): `![p, α * p]` are `k`-independent, `trdeg ≤ 3 < 4`
    have hind : LinearIndependent E.endField (![p, α * p] : Fin 2 → ℂ) :=
      linearIndependent_pair_of_notMem_endField E hp0 hαk
    have hp_pair : ∀ i : Fin 2, (![p, α * p] : Fin 2 → ℂ) i ∉ E.lattice := by
      intro i; fin_cases i <;> assumption
    have hlb : ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK Fin.elim0 ![p, α * p]) := by
      simpa using cor_1_3_elliptic_schanuel_of_thm11 E CW Q ![p, α * p] hp_pair hind
        (h11_all ![p, α * p] hp_pair)
    let S : Finset ℂ := {p, E.wp p, E.wp (α * p)}
    let QS := IntermediateField.adjoin Qbar (S : Set ℂ)
    have htr : Algebra.trdeg Qbar (E.fieldK Fin.elim0 ![p, α * p]) ≤ (S.card : Cardinal) := by
      apply trdeg_le_finset_card (E.fieldK Fin.elim0 ![p, α * p]) S
      intro y hy
      apply isAlgebraic_of_mem_adjoin_base QS _ hy
      intro z hz
      rcases hz with (((((ht | hexp) | hinv) | hp') | hwp') | hzeta')
      · rcases ht with ⟨l, _⟩; exact Fin.elim0 l
      · rcases hexp with ⟨l, _⟩; exact Fin.elim0 l
      · rcases hinv with rfl | rfl
        · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hg2⟩)
        · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hg3⟩)
      · rcases hp' with ⟨i, rfl⟩
        fin_cases i
        · exact isAlgebraic_of_mem QS (IntermediateField.subset_adjoin Qbar (S : Set ℂ) (by simp [S]))
        · exact isAlgebraic_mul QS
            (isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hα_alg⟩))
            (isAlgebraic_of_mem QS (IntermediateField.subset_adjoin Qbar (S : Set ℂ) (by simp [S])))
      · rcases hwp' with ⟨i, rfl⟩
        fin_cases i
        · exact isAlgebraic_of_mem QS (IntermediateField.subset_adjoin Qbar (S : Set ℂ) (by simp [S]))
        · exact isAlgebraic_of_mem QS (IntermediateField.subset_adjoin Qbar (S : Set ℂ) (by simp [S]))
      · rcases hzeta' with ⟨i, rfl⟩
        fin_cases i
        · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hzeta⟩)
        · exact isAlgebraic_of_mem QS (QS.algebraMap_mem ⟨_, hζα⟩)
    have hle := hlb.trans htr
    have hcard : S.card ≤ 3 := Finset.card_le_three
    have hnat : (4 : ℕ) ≤ S.card := by exact_mod_cast hle
    omega

end ZetaConjecture

section AllSeven

/-- **C14 core (Corollary 1.5 — Complete Seven-for-Seven Resolution of `[BW25]`)** parametrized
on Theorem 1.1 (`h11_thm`). -/
theorem cor_1_5_all_seven_bw_conjectures_of_thm11 (E : OrientedLattice) (P : FullSevenPremises E)
    (h11_thm : ∀ {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ),
      (∀ i, p i ∉ E.lattice) →
      ((sPrime t + 4 / E.kDeg + 2 * E.nPrime p : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar (E.fieldKPer t p) ∧
      ((sPrime t + 2 * E.b + 2 * E.nPrime p : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar (E.fieldKPer t p)) :
    -- Conjectures 4.1 & 4.3
    (∀ {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ), (∀ i, p i ∉ E.lattice) →
      ((sPrime t + 4 / E.kDeg + 2 * E.nPrime p : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar (E.fieldKPer t p)) ∧
    -- Conjecture 2.1
    (∀ {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ), (∀ i, p i ∉ E.lattice) →
      LinearIndependent ℚ t → LinearIndependent E.endField p →
      ((theta ∈ Submodule.span ℚ (Set.range t) ∧
          (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))) →
        ((s + 2 * n - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p)) ∧
      (¬ (theta ∈ Submodule.span ℚ (Set.range t) ∧
          (∀ w ∈ E.lattice, w ∈ Submodule.span E.endField (Set.range p))) →
        ((s + 2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK t p))) ∧
    -- Conjecture 2.2
    (∀ {n : ℕ} (p : Fin n → ℂ), (∀ i, p i ∉ E.lattice) → LinearIndependent E.endField p →
      ((2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldK Fin.elim0 p)) ∧
    -- Conjecture 2.3 (Split Semi-Elliptic LW, with pole avoidance)
    SplitSemiEllipticLW E ∧
    -- Conjecture 2.4
    (E.g₂ ∈ Qbar → E.g₃ ∈ Qbar → ∀ {s n m : ℕ}, m ≤ n →
      ∀ (t : Fin s → ℂ) (p : Fin n → ℂ),
        LinearIndependent ℚ t → (∀ l, Complex.exp (t l) ∈ Qbar) →
        (∀ i, p i ∉ E.lattice) → LinearIndependent E.endField p →
        (∀ i : Fin n, i.val < m → E.wp (p i) ∈ Qbar) →
        (∀ j : Fin n, m ≤ j.val → E.zeta (p j) ∈ Qbar) →
        AlgebraicIndependent Qbar (Sum.elim t p)) ∧
    -- Conjecture 2.8
    (E.g₂ ∈ Qbar → E.g₃ ∈ Qbar → ∀ (p α : ℂ),
      p ∉ E.lattice → E.zeta p ∈ Qbar → α ∈ Qbar → α ≠ 0 → α ∉ E.autGroup →
      α * p ∉ E.lattice ∧ E.zeta (α * p) ∉ Qbar) := by
  refine ⟨fun t p hp => (h11_thm t p hp).1, ?_, ?_, P.splitSemiEllipticLW, ?_, ?_⟩
  · intro s n t p hp ht hp_ind
    exact thm_1_2_split_semi_elliptic_schanuel_of_thm11 E P.classicalWeierstrass P.quasiperiodBridge
      t p hp ht hp_ind (h11_thm t p hp).2
  · intro n p hp hp_ind
    exact cor_1_3_elliptic_schanuel_of_thm11 E P.classicalWeierstrass P.quasiperiodBridge
      p hp hp_ind (h11_thm Fin.elim0 p hp).2
  · intro hg2 hg3 s n m hm t p ht hexp hp hp_ind hwp hzeta
    exact thm_1_4_part1_semi_elliptic_logs_of_thm11 E hg2 hg3 P.classicalWeierstrass
      P.quasiperiodBridge (P.ellipticAlgebra hg2 hg3) hm t p ht hexp hp hp_ind hwp hzeta
      (h11_thm t p hp).2
  · intro hg2 hg3 p α hp hzeta hα_alg hα_ne hα_aut
    exact thm_1_4_part2_zeta_conjecture_of_thm11 E hg2 hg3 P.classicalWeierstrass
      P.quasiperiodBridge (P.ellipticAlgebra hg2 hg3) p α hp hzeta hα_alg hα_ne hα_aut
      (fun q hq => (h11_thm Fin.elim0 q hq).2)

end AllSeven

end EllipticSchanuel
