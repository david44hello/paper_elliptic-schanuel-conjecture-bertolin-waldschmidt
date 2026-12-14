/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import EllipticSchanuel.Defs.UpstreamInputs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Full Elliptic-Translation Monodromy via Lang–Néron and 2-Adic Kummer Divisibility (Lemma 3.3)

Proves Lemma 3.3: for any subgroup `L ≤ SL₂(ℚ) ⋉ (ℚ²)ᵐ` surjecting onto `SL₂(ℚ)` whose
translation kernel `U` is a `ℚ`-vector subspace of `(ℚ²)ᵐ`, equipped with a
`LangNeronBridge m L`, we have `L = SL₂(ℚ) ⋉ (ℚ²)ᵐ`:
1. `SL₂(ℚ)`-invariance of `U` forces `U = V₀ ⊕ V₀` (multiplicity-space decomposition via
   elementary matrices `E₁, F₁, W ∈ SL₂(ℚ)`), so any proper `U ⊊ (ℚ²)ᵐ` is annihilated by
   a nonzero integral row `d ∈ ℤᵐ \ {0}`.
2. Elementary `H¹(SL₂(ℚ), ℚ²) = 0` via the central element `-I₂ ∈ SL₂(ℚ)` produces
   `v ∈ ℚ²` with `a · v + ∑ dᵢ bᵢ = v`, and clearing denominators gives `N ≥ 1` and
   integral `w ∈ ℤ²` satisfying `a · w + N ∑ dᵢ bᵢ = w`.
3. Pure Mathlib theorem: in any finitely generated abelian group `MW` (`AddGroup.FG MW`),
   any element `Q` divisible by `2^n` for all `n : ℕ` is torsion — contradicting generic
   `ℤ`-linear independence of the sections modulo torsion.
-/

@[expose] public section

namespace EllipticSchanuel

namespace LangNeronMonodromy

/-- In any finitely generated abelian group `MW`, an element divisible by `2^n` for every `n : ℕ`
is torsion (`∃ M > 0, M • Q = 0`). -/
lemma torsion_of_forall_two_pow_dvd {MW : Type*} [AddCommGroup MW] [AddGroup.FG MW]
    (Q : MW) (hdiv : ∀ n : ℕ, ∃ Qn : MW, (2 ^ n) • Qn = Q) :
    ∃ M : ℕ, 0 < M ∧ M • Q = 0 := by
  have : Module.Finite ℤ MW := by
    rw [Module.Finite.iff_addGroup_fg]
    infer_instance
  let T : Submodule ℤ MW := Submodule.torsion ℤ MW
  let F := MW ⧸ T
  have : Module.Finite ℤ F := Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  have : Module.IsTorsionFree ℤ F := inferInstance
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ F
  have hq0 : T.mkQ Q = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext j
    simp only [Finsupp.zero_apply]
    set z : ℤ := b.repr (T.mkQ Q) j
    by_contra hz0
    rcases hdiv (z.natAbs + 1) with ⟨Qn, hQn⟩
    have hpow : ((2 ^ (z.natAbs + 1) : ℕ) : ℤ) * (b.repr (T.mkQ Qn) j) = z := by
      have h1 : b.repr (T.mkQ ((2 ^ (z.natAbs + 1)) • Qn)) j = z := by
        rw [hQn]
      have h2 : T.mkQ ((2 ^ (z.natAbs + 1)) • Qn) = ((2 ^ (z.natAbs + 1) : ℕ) : ℤ) • T.mkQ Qn := by
        rw [map_nsmul, natCast_zsmul]
      rw [h2, map_zsmul] at h1
      simpa [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using h1
    have hdvd : (2 ^ (z.natAbs + 1) : ℕ) ∣ z.natAbs := by
      have hnat : ((2 ^ (z.natAbs + 1) : ℕ) * (b.repr (T.mkQ Qn) j).natAbs) = z.natAbs := by
        have h := congrArg Int.natAbs hpow
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
      exact ⟨(b.repr (T.mkQ Qn) j).natAbs, hnat.symm⟩
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
    have hle : 2 ^ (z.natAbs + 1) ≤ z.natAbs := Nat.le_of_dvd hpos hdvd
    have hlt : z.natAbs < 2 ^ (z.natAbs + 1) :=
      lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    omega
  have hQmem : Q ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hq0
  rcases hQmem with ⟨⟨a, ha⟩, haQ⟩
  change a • Q = 0 at haQ
  have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
  by_cases hpos : 0 ≤ a
  · have hcast : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hpos
    rw [← natCast_zsmul, hcast, haQ]
  · have hcast : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hpos)
    rw [← natCast_zsmul, hcast, neg_smul, haQ, neg_zero]

private def slE1 : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
private def slF1 : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
private def slW  : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- Any proper `SL₂(ℚ)`-invariant `ℚ`-subspace `U ⊊ (ℚ²)ᵐ` is annihilated by a nonzero
integral row `d ∈ ℤᵐ \ {0}`. -/
lemma exists_annihilating_row {m : ℕ} (U : Submodule ℚ (Fin m → Fin 2 → ℚ))
    (hinv : ∀ (a : Matrix.SpecialLinearGroup (Fin 2) ℚ) (u : Fin m → Fin 2 → ℚ),
      u ∈ U → (fun i => (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)) ∈ U)
    (hproper : U ≠ ⊤) :
    ∃ d : Fin m → ℤ, (∃ i₀ : Fin m, d i₀ ≠ 0) ∧
      ∀ u ∈ U, ∑ i : Fin m, (d i : ℚ) • u i = 0 := by
  let emb0 : (Fin m → ℚ) →ₗ[ℚ] (Fin m → Fin 2 → ℚ) :=
    { toFun := fun c i => ![c i, 0]
      map_add' := fun c₁ c₂ => by funext i k; fin_cases k <;> simp
      map_smul' := fun r c => by funext i k; fin_cases k <;> simp }
  let V0 : Submodule ℚ (Fin m → ℚ) := U.comap emb0
  have hV0_ne_top : V0 ≠ ⊤ := by
    intro htop
    apply hproper
    rw [eq_top_iff]
    intro u _
    have h0 : (fun i => u i 0) ∈ V0 := by rw [htop]; trivial
    have h1 : (fun i => u i 1) ∈ V0 := by rw [htop]; trivial
    have hu0 : emb0 (fun i => u i 0) ∈ U := h0
    have hu1 : emb0 (fun i => u i 1) ∈ U := h1
    have hWu1 : (fun i => (slW : Matrix (Fin 2) (Fin 2) ℚ).mulVec (emb0 (fun j => u j 1) i)) ∈ U :=
      hinv slW _ hu1
    have hsum : emb0 (fun i => u i 0) +
        (fun i => (slW : Matrix (Fin 2) (Fin 2) ℚ).mulVec (emb0 (fun j => u j 1) i)) = u := by
      funext i k
      fin_cases k <;> simp [emb0, slW]
    rw [← hsum]
    exact U.add_mem hu0 hWu1
  have hlt : V0 < ⊤ := lt_top_iff_ne_top.mpr hV0_ne_top
  obtain ⟨φ, hφ_ne, hφ_ker⟩ : ∃ φ : (Fin m → ℚ) →ₗ[ℚ] ℚ, φ ≠ 0 ∧ V0 ≤ LinearMap.ker φ := by
    obtain ⟨x, hx⟩ : ∃ x : Fin m → ℚ, x ∉ V0 := by
      by_contra hall
      push Not at hall
      apply hV0_ne_top
      exact eq_top_iff.mpr fun y _ => hall y
    have hqx : V0.mkQ x ≠ 0 := by
      intro h0
      exact hx ((Submodule.Quotient.mk_eq_zero V0).mp h0)
    let bQ := Module.Free.chooseBasis ℚ ((Fin m → ℚ) ⧸ V0)
    have hrepr : bQ.repr (V0.mkQ x) ≠ 0 := by
      intro h0
      exact hqx (bQ.repr.injective (by rw [h0, map_zero]))
    obtain ⟨k, hk⟩ : ∃ k, bQ.repr (V0.mkQ x) k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hrepr (Finsupp.ext hall)
    let ψk : ((Fin m → ℚ) ⧸ V0) →ₗ[ℚ] ℚ := (Finsupp.lapply k).comp bQ.repr.toLinearMap
    refine ⟨ψk.comp V0.mkQ, ?_, ?_⟩
    · intro hzero
      have := LinearMap.congr_fun hzero x
      exact hk this
    · intro y hy
      simp [LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero V0).mpr hy]
  let q : Fin m → ℚ := fun i => φ (Pi.single i 1)
  have hφ_apply : ∀ c : Fin m → ℚ, φ c = ∑ i : Fin m, q i * c i := by
    intro c
    have hc : c = ∑ i : Fin m, c i • Pi.single i (1 : ℚ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hq_ne : ∃ i₀ : Fin m, q i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ_ne
    exact LinearMap.ext fun c => by rw [hφ_apply]; simp [hall]
  let D : ℕ := ∏ i : Fin m, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  let d : Fin m → ℤ := fun i => ((D / (q i).den : ℕ) : ℤ) * (q i).num
  have hd_cast : ∀ i : Fin m, (d i : ℚ) = (D : ℚ) * q i := by
    intro i
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : (D / (q i).den) * (q i).den = D := Nat.div_mul_cancel hdvd
    have hmul_q : ((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul
    have hnum : ((q i).num : ℚ) = q i * ((q i).den : ℚ) := (Rat.mul_den_eq_num (q i)).symm
    dsimp only [d]
    push_cast
    rw [hnum]
    calc
      ((D / (q i).den : ℕ) : ℚ) * (q i * ((q i).den : ℚ))
          = (((D / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ)) * q i := by ring
      _ = (D : ℚ) * q i := by rw [hmul_q]
  refine ⟨d, ?_, ?_⟩
  · rcases hq_ne with ⟨i₀, hi₀⟩
    refine ⟨i₀, ?_⟩
    intro h0
    have h1 : (D : ℚ) * q i₀ = 0 := by rw [← hd_cast i₀, h0]; simp
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD_pos)
    exact hi₀ ((mul_eq_zero.mp h1).resolve_left hD0)
  · intro u hu
    -- Show both coordinate rows `(fun i => u i 0)` and `(fun i => u i 1)` lie in `V0`
    have hu1_V0 : (fun i => u i 1) ∈ V0 := by
      have hE := U.sub_mem (hinv slE1 u hu) hu
      have heq : emb0 (fun i => u i 1) =
          (fun i => (slE1 : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)) - u := by
        funext i k
        fin_cases k <;> simp [emb0, slE1, dotProduct, Fin.sum_univ_two]
      change emb0 (fun i => u i 1) ∈ U
      rw [heq]
      exact hE
    have hu0_V0 : (fun i => u i 0) ∈ V0 := by
      have hF := U.sub_mem (hinv slF1 u hu) hu
      have hWF := hinv slW⁻¹ _ hF
      have heq : emb0 (fun i => u i 0) =
          fun i => ((slW⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec
            (((fun j => (slF1 : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u j)) - u) i) := by
        have hWinv : ((slW⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
            !![0, 1; -1, 0] := by
          rw [Matrix.SpecialLinearGroup.coe_inv]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [slW, Matrix.adjugate_fin_two]
        funext i k
        rw [hWinv]
        fin_cases k <;>
          simp [emb0, slF1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change emb0 (fun i => u i 0) ∈ U
      rw [heq]
      exact hWF
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsum_eq : ∑ i : Fin m, (d i : ℚ) * u i k = (D : ℚ) * φ (fun i => u i k) := by
      rw [hφ_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd_cast i, mul_assoc]
    rw [hsum_eq]
    fin_cases k
    · have hker0 : φ (fun i => u i 0) = 0 := LinearMap.mem_ker.mp (hφ_ker hu0_V0)
      change (D : ℚ) * φ (fun i => u i 0) = 0
      rw [hker0, mul_zero]
    · have hker1 : φ (fun i => u i 1) = 0 := LinearMap.mem_ker.mp (hφ_ker hu1_V0)
      change (D : ℚ) * φ (fun i => u i 1) = 0
      rw [hker1, mul_zero]

end LangNeronMonodromy

/-- **C05 (Lemma 3.3 — Independent Sections Force Full Translation Monodromy):** -/
theorem lemma_3_3_independent_sections_monodromy {m : ℕ}
    (L : Subgroup (EllipticTransGroup m))
    (hsurj : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℚ,
      ∃ b, (⟨g, b⟩ : EllipticTransGroup m) ∈ L)
    (hsub : ∀ u₁ u₂ : Fin m → Fin 2 → ℚ, ∀ c : ℚ,
      (⟨1, u₁⟩ : EllipticTransGroup m) ∈ L →
      (⟨1, u₂⟩ : EllipticTransGroup m) ∈ L →
      (⟨1, fun i => u₁ i + u₂ i⟩ : EllipticTransGroup m) ∈ L ∧
      (⟨1, fun i => c • u₁ i⟩ : EllipticTransGroup m) ∈ L)
    (bridge : LangNeronBridge m L) :
    ∀ g : EllipticTransGroup m, g ∈ L := by
  -- Build the translation kernel `U : Submodule ℚ (Fin m → Fin 2 → ℚ)`
  let U : Submodule ℚ (Fin m → Fin 2 → ℚ) :=
    { carrier := {u | (⟨1, u⟩ : EllipticTransGroup m) ∈ L}
      add_mem' := fun {u₁ u₂} h₁ h₂ => (hsub u₁ u₂ 1 h₁ h₂).1
      zero_mem' := L.one_mem
      smul_mem' := fun c {u} hu => (hsub u u c hu hu).2 }
  have hU_inv : ∀ (a : Matrix.SpecialLinearGroup (Fin 2) ℚ) (u : Fin m → Fin 2 → ℚ),
      u ∈ U → (fun i => (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)) ∈ U := by
    intro a u hu
    rcases hsurj a with ⟨b₀, hb₀⟩
    have hconj : (⟨a, b₀⟩ : EllipticTransGroup m) * ⟨1, u⟩ * (⟨a, b₀⟩ : EllipticTransGroup m)⁻¹ ∈ L :=
      L.mul_mem (L.mul_mem hb₀ hu) (L.inv_mem hb₀)
    have hcalc : (⟨a, b₀⟩ : EllipticTransGroup m) * ⟨1, u⟩ * (⟨a, b₀⟩ : EllipticTransGroup m)⁻¹ =
        ⟨1, fun i => (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)⟩ := by
      ext : 1
      · change a * 1 * a⁻¹ = 1; simp
      · funext i
        change (b₀ i + (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)) +
          ((a * 1 : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec
            (-((a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec (b₀ i)) =
          (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (u i)
        simp only [mul_one, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
        have hmul : (a : Matrix (Fin 2) (Fin 2) ℚ) *
            ((a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
          rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, a.prop, one_smul]
        rw [hmul, Matrix.one_mulVec]
        abel
    rw [hcalc] at hconj
    exact hconj
  have hU_top : U = ⊤ := by
    by_contra hproper
    obtain ⟨d, ⟨i₀, hi₀⟩, hd_ann⟩ := LangNeronMonodromy.exists_annihilating_row U hU_inv hproper
    -- Define the 1-cocycle `φ : SL₂(ℚ) → ℚ²` via `ψ_d(a, b) = ∑ dᵢ bᵢ`
    let ψ : EllipticTransGroup m → Fin 2 → ℚ := fun g => ∑ i : Fin m, (d i : ℚ) • g.b i
    have hψ_well : ∀ (a : Matrix.SpecialLinearGroup (Fin 2) ℚ) (b₁ b₂ : Fin m → Fin 2 → ℚ),
        (⟨a, b₁⟩ : EllipticTransGroup m) ∈ L → (⟨a, b₂⟩ : EllipticTransGroup m) ∈ L →
        ψ ⟨a, b₁⟩ = ψ ⟨a, b₂⟩ := by
      intro a b₁ b₂ h₁ h₂
      have hdiff_mem : (⟨a, b₁⟩ : EllipticTransGroup m) * (⟨a, b₂⟩ : EllipticTransGroup m)⁻¹ ∈ L :=
        L.mul_mem h₁ (L.inv_mem h₂)
      have hdiff_eq : (⟨a, b₁⟩ : EllipticTransGroup m) * (⟨a, b₂⟩ : EllipticTransGroup m)⁻¹ =
          ⟨1, fun i => b₁ i - b₂ i⟩ := by
        ext : 1
        · change a * a⁻¹ = 1; simp
        · funext i
          change b₁ i + (a : Matrix (Fin 2) (Fin 2) ℚ).mulVec
            (-((a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec (b₂ i)) =
            b₁ i - b₂ i
          simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
          have hmul : (a : Matrix (Fin 2) (Fin 2) ℚ) *
              ((a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
            rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, a.prop, one_smul]
          rw [hmul, Matrix.one_mulVec, sub_eq_add_neg]
      rw [hdiff_eq] at hdiff_mem
      have hann := hd_ann (fun i => b₁ i - b₂ i) hdiff_mem
      have hsub_eq : ψ ⟨a, b₁⟩ - ψ ⟨a, b₂⟩ = ∑ i : Fin m, (d i : ℚ) • (b₁ i - b₂ i) := by
        dsimp only [ψ]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_sub]
      rw [hann] at hsub_eq
      exact sub_eq_zero.mp hsub_eq
    have hψ_mul : ∀ g h : EllipticTransGroup m,
        ψ (g * h) = ψ g + (g.a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (ψ h) := by
      intro g h
      dsimp only [ψ]
      rw [Matrix.mulVec_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [EllipticTransGroup.mul_b, smul_add, Matrix.mulVec_smul]
    -- Elementary `H¹(SL₂(ℚ), ℚ²) = 0` via central `-1 ∈ SL₂(ℚ)`
    let negI : Matrix.SpecialLinearGroup (Fin 2) ℚ := -1
    rcases hsurj negI with ⟨bNeg, hbNeg⟩
    let v : Fin 2 → ℚ := (2 : ℚ)⁻¹ • ψ ⟨negI, bNeg⟩
    have hfixed_rat : ∀ g ∈ L,
        (g.a : Matrix (Fin 2) (Fin 2) ℚ).mulVec v + ψ g = v := by
      intro g hg
      have hcomm : g.a * negI = negI * g.a := by simp [negI]
      have h1 : g * ⟨negI, bNeg⟩ ∈ L := L.mul_mem hg hbNeg
      have h2 : ⟨negI, bNeg⟩ * g ∈ L := L.mul_mem hbNeg hg
      have hEq : ψ (g * ⟨negI, bNeg⟩) = ψ (⟨negI, bNeg⟩ * g) := by
        have h1' : (⟨g.a * negI, (g * ⟨negI, bNeg⟩).b⟩ : EllipticTransGroup m) ∈ L := h1
        have h2' : (⟨g.a * negI, (⟨negI, bNeg⟩ * g).b⟩ : EllipticTransGroup m) ∈ L := by
          have heq2 : (⟨g.a * negI, (⟨negI, bNeg⟩ * g).b⟩ : EllipticTransGroup m) =
              ⟨negI, bNeg⟩ * g := by
            ext : 1
            · exact hcomm
            · rfl
          rw [heq2]; exact h2
        exact hψ_well (g.a * negI) _ _ h1' h2'
      rw [hψ_mul g ⟨negI, bNeg⟩, hψ_mul ⟨negI, bNeg⟩ g] at hEq
      have hneg_vec : (negI : Matrix (Fin 2) (Fin 2) ℚ).mulVec (ψ g) = -ψ g := by
        funext k
        fin_cases k <;> simp [negI, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hneg_vec] at hEq
      funext k
      have hk := congrFun hEq k
      simp only [Pi.add_apply, Pi.neg_apply] at hk
      simp only [Pi.add_apply, v, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      linarith
    -- Clear denominators of `v : Fin 2 → ℚ` to get `N > 0` and integral `w : Fin 2 → ℤ`
    let N : ℕ := (v 0).den * (v 1).den
    have hN_pos : 0 < N := Nat.mul_pos (v 0).pos (v 1).pos
    let w : Fin 2 → ℤ := ![(v 0).num * ((v 1).den : ℤ), (v 1).num * ((v 0).den : ℤ)]
    have hw_cast : ∀ k : Fin 2, (w k : ℚ) = (N : ℚ) * v k := by
      intro k
      fin_cases k
      · change (((v 0).num * ((v 1).den : ℤ) : ℤ) : ℚ) = ((v 0).den * (v 1).den : ℕ) * v 0
        have h0 : ((v 0).num : ℚ) = v 0 * ((v 0).den : ℚ) := (Rat.mul_den_eq_num (v 0)).symm
        push_cast
        rw [h0]; ring
      · change (((v 1).num * ((v 0).den : ℤ) : ℤ) : ℚ) = ((v 0).den * (v 1).den : ℕ) * v 1
        have h1 : ((v 1).num : ℚ) = v 1 * ((v 1).den : ℚ) := (Rat.mul_den_eq_num (v 1)).symm
        push_cast
        rw [h1]; ring
    have hfixed_int : ∀ g ∈ L,
        (g.a : Matrix (Fin 2) (Fin 2) ℚ).mulVec (fun k => (w k : ℚ)) +
        (N : ℚ) • (∑ i : Fin m, (d i : ℚ) • g.b i) = (fun k => (w k : ℚ)) := by
      intro g hg
      have hvec : (fun k => (w k : ℚ)) = (N : ℚ) • v := by
        funext k; exact hw_cast k
      rw [hvec, Matrix.mulVec_smul, ← smul_add, hfixed_rat g hg]
    -- Apply Riemann existence 2^n-divisibility + Lang–Néron `AddGroup.FG` ⇒ torsion ⇒ contradiction!
    have hdiv := bridge.riemann_existence_2div d N w hN_pos hfixed_int
    obtain ⟨M, hM_pos, hMQ⟩ := LangNeronMonodromy.torsion_of_forall_two_pow_dvd
      ((N : ℤ) • (∑ i : Fin m, d i • bridge.sections i)) hdiv
    have hMN : (M * N) • (∑ i : Fin m, d i • bridge.sections i) = 0 := by
      have hNsmul : ((N : ℤ) • (∑ i : Fin m, d i • bridge.sections i) : bridge.MW) =
          N • (∑ i : Fin m, d i • bridge.sections i) := natCast_zsmul (∑ i : Fin m, d i • bridge.sections i) N
      rw [mul_smul, ← hNsmul, hMQ]
    have hd0 := bridge.sections_indep_mod_tors d ⟨M * N, Nat.mul_pos hM_pos hN_pos, hMN⟩ i₀
    exact hi₀ hd0
  -- Conclude `∀ g, g ∈ L` from `hsurj` and `U = ⊤`
  intro g
  rcases hsurj g.a with ⟨b₀, hb₀⟩
  have hu : (⟨1, fun i => g.b i - b₀ i⟩ : EllipticTransGroup m) ∈ L := by
    change (fun i => g.b i - b₀ i) ∈ U
    rw [hU_top]; trivial
  have hmul : (⟨1, fun i => g.b i - b₀ i⟩ : EllipticTransGroup m) * ⟨g.a, b₀⟩ = g := by
    ext : 1
    · simp
    · funext i
      simp [EllipticTransGroup.mul_b]
  rw [← hmul]
  exact L.mul_mem hu hb₀

end EllipticSchanuel
