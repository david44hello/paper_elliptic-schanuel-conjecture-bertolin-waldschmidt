/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.Basic
public import EllipticSchanuel.Defs.AmbientGroup
public import EllipticSchanuel.Defs.UpstreamInputs
public import EllipticSchanuel.GraphCommutators
public import EllipticSchanuel.LangNeronMonodromy
public import EllipticSchanuel.PerfectSeparation

/-!
# Theorem 1.1 (Arbitrary-Lattice Split Semi-Elliptic Schanuel, BW Conjs. 4.1 & 4.3)
and §5 Modular Schanuel Consistency Cross-Check

Assembles the full proof of Theorem 1.1:
1. Independent-rank case (`s' = s, n' = n`):
   - Case A (`j(Ω) ∈ Qbar`): via `FixedJBridge`.
   - Case B (`j(Ω) ∉ Qbar`): forces non-CM (`b = 2, kDeg = 1`), then chains
     `lemma_3_3_independent_sections_monodromy` (`C05`) →
     `perfect_derived_separation` (`C06`) →
     `lemma_3_2_graph_commutators` (`C04`) →
     `exact_full_differential_rank` (`C07`) →
     exact full rank `4 + 2n + s` and `trdeg ≥ 4 + 2n + s`!
2. Arbitrary `(t : Fin s → ℂ, p : Fin n → ℂ)`: extracts maximal independent subtuples
   `(t' : Fin (sPrime t) → ℂ, p' : Fin (E.nPrime p) → ℂ)` via `exists_linearIndependent`,
   and applies subfield monotonicity `Algebra.trdeg_le_of_injective`!
3. §5 consistency cross-check (`C15`): `m = 0, r = 1` gives `≥ 5` (non-CM) and `≥ 3` (CM).
-/

@[expose] public section

namespace EllipticSchanuel

namespace MainTheorem11

/-- Extract a maximal `R`-linearly independent subtuple (indexed by `Fin (finrank R (span range f))`)
from a finite family `f : Fin k → V` over a field `R`. -/
private lemma exists_max_indep_subtuple {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    {k : ℕ} (f : Fin k → V) :
    ∃ (idx : Fin (Module.finrank R (Submodule.span R (Set.range f))) → Fin k),
      Submodule.span R (Set.range (f ∘ idx)) = Submodule.span R (Set.range f) := by
  let S : Submodule R V := Submodule.span R (Set.range f)
  have : FiniteDimensional R S := FiniteDimensional.span_of_finite R (Set.finite_range f)
  obtain ⟨t, ht_sub, ht_span, ht_ind⟩ := exists_linearIndependent R (Set.range f)
  have ht_fin : t.Finite := (Set.finite_range f).subset ht_sub
  let : Fintype t := ht_fin.fintype
  have hS_eq : Submodule.span R (Set.range (Subtype.val : t → V)) = S := by
    simpa [Subtype.range_coe] using ht_span
  have hcard : Fintype.card t = Module.finrank R S := by
    let b : Module.Basis t R S := (Module.Basis.span ht_ind).map
      (LinearEquiv.ofEq _ _ hS_eq)
    rw [Module.finrank_eq_card_basis b]
  let e' : Fin (Module.finrank R S) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose : ∀ j : Fin (Module.finrank R S), ∃ i : Fin k, f i = (e' j : V) := by
    intro j
    exact ht_sub (e' j).2
  let idx : Fin (Module.finrank R S) → Fin k := fun j => Classical.choose (hchoose j)
  refine ⟨idx, ?_⟩
  have hrange : Set.range (f ∘ idx) = t := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      have hj : f (idx j) = (e' j : V) := Classical.choose_spec (hchoose j)
      rw [Function.comp_apply, hj]
      exact (e' j).2
    · intro hx
      refine ⟨e'.symm ⟨x, hx⟩, ?_⟩
      have hj : f (idx (e'.symm ⟨x, hx⟩)) = (e' (e'.symm ⟨x, hx⟩) : V) :=
        Classical.choose_spec (hchoose (e'.symm ⟨x, hx⟩))
      simpa [Function.comp_apply] using hj
  rw [hrange, ht_span]

/-- Varying-modulus differential-subspace rank computation for any supplied `VaryingJBridge E t p`. -/
lemma varying_bridge_rank (E : OrientedLattice) (H : Theorem11Premises E)
    (hj : E.jInv ∉ Qbar) {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ)
    (vb : VaryingJBridge E t p) :
    Module.finrank ℂ vb.Ax = 4 / E.kDeg + 2 * n + s := by
  have hnotCM : ¬ E.isCM := fun hcm => hj (H.classicalWeierstrass.cm_j_alg hcm)
  have hkDeg : E.kDeg = 1 := by unfold OrientedLattice.kDeg; simp [hnotCM]
  have h4div : 4 / E.kDeg = 4 := by rw [hkDeg]
  -- Step 1 (Lemma 3.3): full elliptic-translation monodromy `L_mon = SL₂(ℚ) ⋉ (ℚ²)ⁿ`
  have hLfull : ∀ g : EllipticTransGroup n, g ∈ vb.L_mon :=
    lemma_3_3_independent_sections_monodromy vb.L_mon vb.L_mon_surj_SL2
      vb.L_mon_trans_subspace vb.lnBridge
  -- Step 2: characteristic-0 Lie surjection `l → p ⊕ 0`
  have hl_surj := vb.full_L_implies_l_surj_p hLfull
  -- Step 3 (Perfect-derived separation): `p ⊕ 0 ⊆ span [l, l]`
  have hperf := (perfect_derived_separation vb.lAlg vb.l_le_monodromyAmbient hl_surj).2
  -- Step 4 (Lemma 3.2): `[l, l] ⊆ Ax`, hence `p ⊕ 0 ≤ Ax`
  have hcomm_Ax := (lemma_3_2_graph_commutators (N := 1)).2
    vb.D vb.jAlg vb.lAlg vb.Ax vb.D_le_Ax vb.l_le_j vb.j_comm_le_D
  have hker_le_Ax : (perfectIdeal ℂ n s : Submodule ℂ (AmbientLie ℂ n s)) ≤ vb.Ax := by
    intro ξ hξ
    have hspan := hperf ξ hξ
    have hle : Submodule.span ℂ {z | ∃ x ∈ vb.lAlg, ∃ y ∈ vb.lAlg, z = ⁅x, y⁆} ≤ vb.Ax := by
      rw [Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact hcomm_Ax x hx y hy
    exact hle hspan
  -- Step 5 (Exact full differential rank): `finrank ℂ Ax = 4 + 2n + s`
  have hrank := (exact_full_differential_rank vb.Ax hker_le_Ax vb.oai_projected_rank).2.2
  rw [hrank, h4div]

/-- Independent-rank core of Theorem 1.1 (Case A + Case B). -/
lemma thm_1_1_indep (E : OrientedLattice) (H : Theorem11Premises E)
    {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ)
    (hp : ∀ i, p i ∉ E.lattice) (hs : sPrime t = s) (hn : E.nPrime p = n) :
    (E.jInv ∉ Qbar → ∀ J : VaryingJBridge E t p,
      Module.finrank ℂ J.Ax = 4 / E.kDeg + 2 * n + s) ∧
    ((s + 4 / E.kDeg + 2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldKPer t p) := by
  refine ⟨fun hj J => varying_bridge_rank E H hj t p J, ?_⟩
  by_cases hj : E.jInv ∈ Qbar
  · rcases H.fixedJ hj t p hp hs hn with ⟨fb⟩
    have h2b : 2 * E.b = 4 / E.kDeg := E.two_mul_b_eq
    simpa [h2b] using fb.trdeg_bound
  · rcases H.varyingJ hj t p hp hs hn with ⟨vb⟩
    have hrank := varying_bridge_rank E H hj t p vb
    have heq : s + 4 / E.kDeg + 2 * n = Module.finrank ℂ vb.Ax := by omega
    rw [heq]
    exact vb.dim_Ax_le_trdeg

end MainTheorem11

/-- **C08 (Theorem 1.1 — Arbitrary-Lattice Split Semi-Elliptic Schanuel, BW Conjs. 4.1 & 4.3):** -/
theorem thm_1_1_elliptico_toric (E : OrientedLattice) (H : Theorem11Premises E) :
    (∀ {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ),
      (∀ i, p i ∉ E.lattice) →
      ((sPrime t + 4 / E.kDeg + 2 * E.nPrime p : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar (E.fieldKPer t p) ∧
      ((sPrime t + 2 * E.b + 2 * E.nPrime p : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar (E.fieldKPer t p)) ∧
    (∀ {s n : ℕ} (t : Fin s → ℂ) (p : Fin n → ℂ),
      (∀ i, p i ∉ E.lattice) →
      sPrime t = s → E.nPrime p = n →
      (E.jInv ∉ Qbar → ∀ J : VaryingJBridge E t p,
        Module.finrank ℂ J.Ax = 4 / E.kDeg + 2 * n + s) ∧
      ((s + 4 / E.kDeg + 2 * n : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar (E.fieldKPer t p)) := by
  refine ⟨?_, fun t p hp hs hn => MainTheorem11.thm_1_1_indep E H t p hp hs hn⟩
  intro s n t p hp
  -- Extract maximal `ℚ`-independent subtuple `t'` modulo `2πi ℚ`
  let qt : Fin s → ℂ ⧸ toricPeriodLine := fun l => toricPeriodLine.mkQ (t l)
  have hqt_span : Submodule.span ℚ (Set.range qt) =
      Submodule.map (Submodule.mkQ toricPeriodLine) (Submodule.span ℚ (Set.range t)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hsPrime_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range qt)) = sPrime t := by
    rw [hqt_span]; rfl
  obtain ⟨idxT, hidxT⟩ := MainTheorem11.exists_max_indep_subtuple (R := ℚ) qt
  let t' : Fin (sPrime t) → ℂ := fun j => t (idxT (Fin.cast hsPrime_eq.symm j))
  have ht'_sPrime : sPrime t' = sPrime t := by
    have hmap : Submodule.map (Submodule.mkQ toricPeriodLine) (Submodule.span ℚ (Set.range t')) =
        Submodule.map (Submodule.mkQ toricPeriodLine) (Submodule.span ℚ (Set.range t)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      have hrg : Set.range (toricPeriodLine.mkQ ∘ t') = Set.range (qt ∘ idxT) := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨Fin.cast hsPrime_eq.symm j, rfl⟩
        · rintro ⟨j, rfl⟩
          refine ⟨Fin.cast hsPrime_eq j, ?_⟩
          have hcast : Fin.cast hsPrime_eq.symm (Fin.cast hsPrime_eq j) = j := Fin.ext rfl
          change toricPeriodLine.mkQ (t (idxT (Fin.cast hsPrime_eq.symm (Fin.cast hsPrime_eq j)))) =
            qt (idxT j)
          rw [hcast]
      rw [hrg, hidxT, hqt_span]
    exact congrArg (fun M : Submodule ℚ (ℂ ⧸ toricPeriodLine) => Module.finrank ℚ M) hmap
  -- Extract maximal `k`-independent subtuple `p'` modulo `Ω ⊗ ℚ`
  let qp : Fin n → ℂ ⧸ E.latticeK := fun i => E.latticeK.mkQ (p i)
  have hqp_span : Submodule.span E.endField (Set.range qp) =
      Submodule.map (Submodule.mkQ E.latticeK) (Submodule.span E.endField (Set.range p)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have hnPrime_eq : Module.finrank E.endField (Submodule.span E.endField (Set.range qp)) = E.nPrime p := by
    rw [hqp_span]; rfl
  obtain ⟨idxP, hidxP⟩ := MainTheorem11.exists_max_indep_subtuple (R := E.endField) qp
  let p' : Fin (E.nPrime p) → ℂ := fun j => p (idxP (Fin.cast hnPrime_eq.symm j))
  have hp'_avoid : ∀ j, p' j ∉ E.lattice := fun j => hp _
  have hp'_nPrime : E.nPrime p' = E.nPrime p := by
    have hmap : Submodule.map (Submodule.mkQ E.latticeK) (Submodule.span E.endField (Set.range p')) =
        Submodule.map (Submodule.mkQ E.latticeK) (Submodule.span E.endField (Set.range p)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      have hrg : Set.range (E.latticeK.mkQ ∘ p') = Set.range (qp ∘ idxP) := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨Fin.cast hnPrime_eq.symm j, rfl⟩
        · rintro ⟨j, rfl⟩
          refine ⟨Fin.cast hnPrime_eq j, ?_⟩
          have hcast : Fin.cast hnPrime_eq.symm (Fin.cast hnPrime_eq j) = j := Fin.ext rfl
          change E.latticeK.mkQ (p (idxP (Fin.cast hnPrime_eq.symm (Fin.cast hnPrime_eq j)))) =
            qp (idxP j)
          rw [hcast]
      rw [hrg, hidxP, hqp_span]
    exact congrArg (fun M : Submodule E.endField (ℂ ⧸ E.latticeK) => Module.finrank E.endField M) hmap
  -- Subfield monotonicity `K'(ω₁, ω₂, η₁, η₂) ≤ K(ω₁, ω₂, η₁, η₂)`
  have hsub : E.fieldKPer t' p' ≤ E.fieldKPer t p := by
    unfold OrientedLattice.fieldKPer
    apply IntermediateField.adjoin.mono
    intro z hz
    rcases hz with hzK | hzPer
    · left
      unfold OrientedLattice.KGenSet at hzK ⊢
      rcases hzK with (((((⟨j, rfl⟩ | ⟨j, rfl⟩) | hg) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hg)))
      · exact Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))
      · exact Or.inl (Or.inr ⟨_, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr hzPer
  have hmono : Algebra.trdeg Qbar (E.fieldKPer t' p') ≤ Algebra.trdeg Qbar (E.fieldKPer t p) :=
    trdeg_le_of_injective (IntermediateField.inclusion hsub)
      (IntermediateField.inclusion_injective hsub)
  have hind := (MainTheorem11.thm_1_1_indep E H t' p' hp'_avoid ht'_sPrime hp'_nPrime).2
  have hbound : ((sPrime t + 4 / E.kDeg + 2 * E.nPrime p : ℕ) : Cardinal) ≤
      Algebra.trdeg Qbar (E.fieldKPer t p) := le_trans hind hmono
  refine ⟨hbound, ?_⟩
  rw [E.two_mul_b_eq]
  exact hbound

/-- **C15 (§5 Consistency Cross-Check with `[Goe26A]` & `[Nes96]`):** -/
theorem consistency_check_modular_schanuel (E : OrientedLattice) (H : Theorem11Premises E)
    (t0_val : ℂ) (ht0 : t0_val ∉ toricPeriodLine) :
    (¬ E.isCM → ((5 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldKPer ![t0_val] Fin.elim0)) ∧
    (E.isCM → ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (E.fieldKPer ![t0_val] Fin.elim0)) := by
  have hs1 : sPrime ![t0_val] = 1 := by
    unfold sPrime
    have hq_ne : toricPeriodLine.mkQ t0_val ≠ 0 := by
      intro h0
      exact ht0 ((Submodule.Quotient.mk_eq_zero toricPeriodLine).mp h0)
    have hspan : Submodule.map (Submodule.mkQ toricPeriodLine)
        (Submodule.span ℚ (Set.range ![t0_val])) =
        Submodule.span ℚ ({toricPeriodLine.mkQ t0_val} : Set (ℂ ⧸ toricPeriodLine)) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp
    rw [hspan]
    exact finrank_span_singleton hq_ne
  have hn0 : E.nPrime (Fin.elim0 : Fin 0 → ℂ) = 0 := by
    unfold OrientedLattice.nPrime
    have hbot : Submodule.map (Submodule.mkQ E.latticeK)
        (Submodule.span E.endField (Set.range (Fin.elim0 : Fin 0 → ℂ))) = ⊥ := by
      simp
    rw [hbot, finrank_bot]
  have hmain := ((thm_1_1_elliptico_toric E H).1 ![t0_val] Fin.elim0 (fun i => i.elim0)).2
  rw [hs1, hn0] at hmain
  constructor
  · intro hnotCM
    have hb : E.b = 2 := by unfold OrientedLattice.b; simp [hnotCM]
    rw [hb] at hmain
    simpa using hmain
  · intro hCM
    have hb : E.b = 1 := by unfold OrientedLattice.b; simp [hCM]
    rw [hb] at hmain
    simpa using hmain

end EllipticSchanuel
