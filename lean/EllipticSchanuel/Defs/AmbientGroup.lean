/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Ambient Split Semi-Elliptic Group and Lie Algebra (`M_amb` and `Lie(M_amb)`)

Defines the concrete ambient algebraic group
  `M_amb = GL_2 ⋉ ((R^2)^m ⊕ R(1)^r)`,
its toric quotient `π_tor : M_amb → G_m ⋉ G_a^r`, its Lie algebra
`m_amb = gl_2 ⋉ ((K^2)^m ⊕ K^r)`, the differential `dπ_tor : m_amb → K ⋉ K^r`,
the perfect elliptic-translation ideal `p ⊕ 0 = (sl_2 ⋉ (K^2)^m) ⊕ 0`, and the
traceless monodromy ambient `p ⊕ K^r`.
-/

@[expose] public section

namespace EllipticSchanuel

/-- The ambient split semi-elliptic group `M_amb(R) = GL_2(R) ⋉ ((R^2)^m ⊕ R(1)^r)`
with group law `(a, b_ab, b_tor) · (a', b'_ab, b'_tor) = (aa', b_ab + a^⊕m b'_ab, b_tor + det(a) b'_tor)`. -/
@[ext]
structure AmbientGroup (R : Type*) [CommRing R] (m r : ℕ) where
  a : Matrix.GeneralLinearGroup (Fin 2) R
  bAb : Fin m → Fin 2 → R
  bTor : Fin r → R

namespace AmbientGroup

variable {R : Type*} [CommRing R] {m r : ℕ}

instance : One (AmbientGroup R m r) where
  one := ⟨1, 0, 0⟩

instance : Mul (AmbientGroup R m r) where
  mul g h :=
    { a := g.a * h.a
      bAb := fun i => g.bAb i + (g.a : Matrix (Fin 2) (Fin 2) R).mulVec (h.bAb i)
      bTor := fun j => g.bTor j + (g.a.det : R) * h.bTor j }

instance : Inv (AmbientGroup R m r) where
  inv g :=
    { a := g.a⁻¹
      bAb := fun i => -((g.a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).mulVec (g.bAb i)
      bTor := fun j => -((g.a⁻¹.det : R) * g.bTor j) }

@[simp] lemma one_a : (1 : AmbientGroup R m r).a = 1 := rfl
@[simp] lemma one_bAb : (1 : AmbientGroup R m r).bAb = 0 := rfl
@[simp] lemma one_bTor : (1 : AmbientGroup R m r).bTor = 0 := rfl

@[simp] lemma mul_a (g h : AmbientGroup R m r) : (g * h).a = g.a * h.a := rfl
@[simp] lemma mul_bAb (g h : AmbientGroup R m r) (i : Fin m) :
    (g * h).bAb i = g.bAb i + (g.a : Matrix (Fin 2) (Fin 2) R).mulVec (h.bAb i) := rfl
@[simp] lemma mul_bTor (g h : AmbientGroup R m r) (j : Fin r) :
    (g * h).bTor j = g.bTor j + (g.a.det : R) * h.bTor j := rfl

@[simp] lemma inv_a (g : AmbientGroup R m r) : g⁻¹.a = g.a⁻¹ := rfl
@[simp] lemma inv_bAb (g : AmbientGroup R m r) (i : Fin m) :
    g⁻¹.bAb i = -((g.a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).mulVec (g.bAb i) := rfl
@[simp] lemma inv_bTor (g : AmbientGroup R m r) (j : Fin r) :
    g⁻¹.bTor j = -((g.a⁻¹.det : R) * g.bTor j) := rfl

instance : Group (AmbientGroup R m r) where
  mul_assoc g h k := by
    ext : 1
    · exact mul_assoc g.a h.a k.a
    · funext i
      simp only [mul_bAb, mul_a, Units.val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
    · funext j
      simp only [mul_bTor, mul_a, map_mul, Units.val_mul, mul_add, mul_assoc, add_assoc]
  one_mul g := by
    ext : 1
    · exact one_mul g.a
    · funext i
      simp [mul_bAb]
    · funext j
      simp [mul_bTor]
  mul_one g := by
    ext : 1
    · exact mul_one g.a
    · funext i
      simp [mul_bAb]
    · funext j
      simp [mul_bTor]
  inv_mul_cancel g := by
    ext : 1
    · exact inv_mul_cancel g.a
    · funext i
      simp only [mul_bAb, inv_bAb, inv_a, one_bAb, Pi.zero_apply, neg_add_cancel]
    · funext j
      simp only [mul_bTor, inv_bTor, inv_a, one_bTor, Pi.zero_apply, neg_add_cancel]

end AmbientGroup

/-- The toric quotient group `G_m ⋉ G_a^r` over a commutative ring `R`. -/
@[ext]
structure ToricGroup (R : Type*) [CommRing R] (r : ℕ) where
  d : Rˣ
  v : Fin r → R

namespace ToricGroup

variable {R : Type*} [CommRing R] {r : ℕ}

instance : One (ToricGroup R r) where
  one := ⟨1, 0⟩

instance : Mul (ToricGroup R r) where
  mul x y := ⟨x.d * y.d, fun j => x.v j + (x.d : R) * y.v j⟩

instance : Inv (ToricGroup R r) where
  inv x := ⟨x.d⁻¹, fun j => -((x.d⁻¹ : Rˣ) : R) * x.v j⟩

instance : Group (ToricGroup R r) where
  mul_assoc x y z := by
    ext : 1
    · exact mul_assoc x.d y.d z.d
    · funext j
      show (x.v j + (x.d : R) * y.v j) + ((x.d * y.d : Rˣ) : R) * z.v j =
        x.v j + (x.d : R) * (y.v j + (y.d : R) * z.v j)
      simp only [Units.val_mul]
      ring
  one_mul x := by
    ext : 1
    · exact one_mul x.d
    · funext j
      show (0 : R) + ((1 : Rˣ) : R) * x.v j = x.v j
      simp
  mul_one x := by
    ext : 1
    · exact mul_one x.d
    · funext j
      show x.v j + (x.d : R) * 0 = x.v j
      simp
  inv_mul_cancel x := by
    ext : 1
    · exact inv_mul_cancel x.d
    · funext j
      show (-((x.d⁻¹ : Rˣ) : R) * x.v j) + ((x.d⁻¹ : Rˣ) : R) * x.v j = 0
      ring

end ToricGroup

/-- The algebraic group projection `π_tor : M_amb → G_m ⋉ G_a^r`, `(a, b_ab, b_tor) ↦ (det a, b_tor)`. -/
def piTor {R : Type*} [CommRing R] (m r : ℕ) : AmbientGroup R m r →* ToricGroup R r where
  toFun g := ⟨g.a.det, g.bTor⟩
  map_one' := by
    ext : 1
    · exact map_one _
    · rfl
  map_mul' g h := by
    ext : 1
    · exact map_mul _ g.a h.a
    · rfl

/-- The Lie algebra `Lie(M_amb) = gl_2(K) ⋉ ((K^2)^m ⊕ K^r)` with bracket
  `[(X, u, v), (X', u', v')] = ([X, X'], X u' - X' u, tr(X) v' - tr(X') v)`. -/
@[ext]
structure AmbientLie (K : Type*) [Field K] (m r : ℕ) where
  X : Matrix (Fin 2) (Fin 2) K
  u : Fin m → Fin 2 → K
  v : Fin r → K

namespace AmbientLie

variable {K : Type*} [Field K] {m r : ℕ}

instance : Zero (AmbientLie K m r) := ⟨⟨0, 0, 0⟩⟩
instance : Add (AmbientLie K m r) := ⟨fun a b => ⟨a.X + b.X, a.u + b.u, a.v + b.v⟩⟩
instance : Neg (AmbientLie K m r) := ⟨fun a => ⟨-a.X, -a.u, -a.v⟩⟩
instance : Sub (AmbientLie K m r) := ⟨fun a b => ⟨a.X - b.X, a.u - b.u, a.v - b.v⟩⟩
instance : SMul K (AmbientLie K m r) := ⟨fun c a => ⟨c • a.X, c • a.u, c • a.v⟩⟩

@[simp] lemma zero_X : (0 : AmbientLie K m r).X = 0 := rfl
@[simp] lemma zero_u : (0 : AmbientLie K m r).u = 0 := rfl
@[simp] lemma zero_v : (0 : AmbientLie K m r).v = 0 := rfl
@[simp] lemma add_X (a b : AmbientLie K m r) : (a + b).X = a.X + b.X := rfl
@[simp] lemma add_u (a b : AmbientLie K m r) : (a + b).u = a.u + b.u := rfl
@[simp] lemma add_v (a b : AmbientLie K m r) : (a + b).v = a.v + b.v := rfl
@[simp] lemma neg_X (a : AmbientLie K m r) : (-a).X = -a.X := rfl
@[simp] lemma neg_u (a : AmbientLie K m r) : (-a).u = -a.u := rfl
@[simp] lemma neg_v (a : AmbientLie K m r) : (-a).v = -a.v := rfl
@[simp] lemma sub_X (a b : AmbientLie K m r) : (a - b).X = a.X - b.X := rfl
@[simp] lemma sub_u (a b : AmbientLie K m r) : (a - b).u = a.u - b.u := rfl
@[simp] lemma sub_v (a b : AmbientLie K m r) : (a - b).v = a.v - b.v := rfl
@[simp] lemma smul_X (c : K) (a : AmbientLie K m r) : (c • a).X = c • a.X := rfl
@[simp] lemma smul_u (c : K) (a : AmbientLie K m r) : (c • a).u = c • a.u := rfl
@[simp] lemma smul_v (c : K) (a : AmbientLie K m r) : (c • a).v = c • a.v := rfl

instance : AddCommGroup (AmbientLie K m r) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module K (AmbientLie K m r) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance : Bracket (AmbientLie K m r) (AmbientLie K m r) where
  bracket a b :=
    { X := a.X * b.X - b.X * a.X
      u := fun i => a.X.mulVec (b.u i) - b.X.mulVec (a.u i)
      v := fun j => a.X.trace * b.v j - b.X.trace * a.v j }

@[simp] lemma bracket_X (a b : AmbientLie K m r) :
    ⁅a, b⁆.X = a.X * b.X - b.X * a.X := rfl
@[simp] lemma bracket_u (a b : AmbientLie K m r) (i : Fin m) :
    ⁅a, b⁆.u i = a.X.mulVec (b.u i) - b.X.mulVec (a.u i) := rfl
@[simp] lemma bracket_v (a b : AmbientLie K m r) (j : Fin r) :
    ⁅a, b⁆.v j = a.X.trace * b.v j - b.X.trace * a.v j := rfl

private lemma trace_comm (A B : Matrix (Fin 2) (Fin 2) K) :
    (A * B - B * A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

instance : LieRing (AmbientLie K m r) where
  add_lie a b c := by
    ext : 1
    · simp only [bracket_X, add_X, add_mul, mul_add]; abel
    · funext i
      simp only [bracket_u, add_u, add_X, Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec_add]
      abel
    · funext j
      simp only [bracket_v, add_v, add_X, Pi.add_apply, Matrix.trace_add]
      ring
  lie_add a b c := by
    ext : 1
    · simp only [bracket_X, add_X, add_mul, mul_add]; abel
    · funext i
      simp only [bracket_u, add_u, add_X, Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec_add]
      abel
    · funext j
      simp only [bracket_v, add_v, add_X, Pi.add_apply, Matrix.trace_add]
      ring
  lie_self a := by
    ext : 1
    · simp [bracket_X]
    · funext i; simp [bracket_u]
    · funext j; simp [bracket_v]
  leibniz_lie a b c := by
    ext : 1
    · simp only [bracket_X, add_X, mul_sub, sub_mul, mul_assoc]
      abel
    · funext i
      simp only [bracket_u, bracket_X, add_u, Pi.add_apply, Matrix.mulVec_sub,
        Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      abel
    · funext j
      simp only [bracket_v, bracket_X, add_v, Pi.add_apply, trace_comm, zero_mul, zero_sub]
      ring

instance : LieAlgebra K (AmbientLie K m r) where
  lie_smul c a b := by
    ext : 1
    · simp only [bracket_X, smul_X, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    · funext i
      simp only [bracket_u, smul_u, smul_X, Pi.smul_apply, Matrix.mulVec_smul,
        Matrix.smul_mulVec, smul_sub]
    · funext j
      simp only [bracket_v, smul_v, smul_X, Pi.smul_apply, Matrix.trace_smul, smul_eq_mul]
      ring

end AmbientLie

/-- The Lie algebra `Lie(G_m ⋉ G_a^r) = K ⋉ K^r` with bracket `[(t, v), (t', v')] = (0, t v' - t' v)`. -/
@[ext]
structure ToricLie (K : Type*) [Field K] (r : ℕ) where
  t : K
  v : Fin r → K

namespace ToricLie

variable {K : Type*} [Field K] {r : ℕ}

instance : Zero (ToricLie K r) := ⟨⟨0, 0⟩⟩
instance : Add (ToricLie K r) := ⟨fun a b => ⟨a.t + b.t, a.v + b.v⟩⟩
instance : Neg (ToricLie K r) := ⟨fun a => ⟨-a.t, -a.v⟩⟩
instance : Sub (ToricLie K r) := ⟨fun a b => ⟨a.t - b.t, a.v - b.v⟩⟩
instance : SMul K (ToricLie K r) := ⟨fun c a => ⟨c • a.t, c • a.v⟩⟩

@[simp] lemma zero_t : (0 : ToricLie K r).t = 0 := rfl
@[simp] lemma zero_v : (0 : ToricLie K r).v = 0 := rfl
@[simp] lemma add_t (a b : ToricLie K r) : (a + b).t = a.t + b.t := rfl
@[simp] lemma add_v (a b : ToricLie K r) : (a + b).v = a.v + b.v := rfl
@[simp] lemma neg_t (a : ToricLie K r) : (-a).t = -a.t := rfl
@[simp] lemma neg_v (a : ToricLie K r) : (-a).v = -a.v := rfl
@[simp] lemma sub_t (a b : ToricLie K r) : (a - b).t = a.t - b.t := rfl
@[simp] lemma sub_v (a b : ToricLie K r) : (a - b).v = a.v - b.v := rfl
@[simp] lemma smul_t (c : K) (a : ToricLie K r) : (c • a).t = c • a.t := rfl
@[simp] lemma smul_v (c : K) (a : ToricLie K r) : (c • a).v = c • a.v := rfl

instance : AddCommGroup (ToricLie K r) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module K (ToricLie K r) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance : Bracket (ToricLie K r) (ToricLie K r) where
  bracket a b := ⟨0, fun j => a.t * b.v j - b.t * a.v j⟩

@[simp] lemma bracket_t (a b : ToricLie K r) : ⁅a, b⁆.t = 0 := rfl
@[simp] lemma bracket_v (a b : ToricLie K r) (j : Fin r) :
    ⁅a, b⁆.v j = a.t * b.v j - b.t * a.v j := rfl

instance : LieRing (ToricLie K r) where
  add_lie a b c := by
    ext : 1
    · simp
    · funext j; simp only [bracket_v, add_t, add_v, Pi.add_apply]; ring
  lie_add a b c := by
    ext : 1
    · simp
    · funext j; simp only [bracket_v, add_t, add_v, Pi.add_apply]; ring
  lie_self a := by
    ext : 1
    · simp
    · funext j; simp
  leibniz_lie a b c := by
    ext : 1
    · simp
    · funext j; simp only [bracket_v, bracket_t, add_v, Pi.add_apply, zero_mul, zero_sub]; ring

instance : LieAlgebra K (ToricLie K r) where
  lie_smul c a b := by
    ext : 1
    · simp
    · funext j; simp only [bracket_v, smul_t, smul_v, Pi.smul_apply, smul_eq_mul]; ring

end ToricLie

/-- The differential `dπ_tor : Lie(M_amb) → Lie(G_m ⋉ G_a^r)`, `(X, u, v) ↦ (tr X, v)`. -/
def dPiTor {K : Type*} [Field K] (m r : ℕ) : AmbientLie K m r →ₗ⁅K⁆ ToricLie K r where
  toFun ξ := ⟨ξ.X.trace, ξ.v⟩
  map_add' a b := by ext <;> simp [Matrix.trace_add]
  map_smul' c a := by ext <;> simp [Matrix.trace_smul]
  map_lie' {a b} := by
    ext : 1
    · show (a.X * b.X - b.X * a.X).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · funext j; rfl

/-- The perfect elliptic-translation ideal `p ⊕ 0 = (sl_2 ⋉ (K^2)^m) ⊕ 0 ⊆ Lie(M_amb)`. -/
def perfectIdeal (K : Type*) [Field K] (m r : ℕ) : LieIdeal K (AmbientLie K m r) where
  carrier := { ξ | ξ.X.trace = 0 ∧ ξ.v = 0 }
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · show (a.X + b.X).trace = 0
      rw [Matrix.trace_add, ha.1, hb.1, add_zero]
    · ext j; simp [ha.2, hb.2]
  zero_mem' := ⟨by simp, rfl⟩
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_⟩
    · show (c • a.X).trace = 0
      rw [Matrix.trace_smul, ha.1, smul_zero]
    · ext j; simp [ha.2]
  lie_mem {a b} hb := by
    refine ⟨?_, ?_⟩
    · show (a.X * b.X - b.X * a.X).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · funext j
      show a.X.trace * b.v j - b.X.trace * a.v j = 0
      simp [hb.1, hb.2]

/-- The traceless monodromy ambient subalgebra `p ⊕ K^r = { (X, u, v) | tr X = 0 } ⊆ Lie(M_amb)`
in which the geometric monodromy Lie algebra `l = Lie(L_full)` lives. -/
def monodromyAmbient (K : Type*) [Field K] (m r : ℕ) : LieSubalgebra K (AmbientLie K m r) where
  carrier := { ξ | ξ.X.trace = 0 }
  add_mem' {a b} ha hb := by
    show (a.X + b.X).trace = 0
    rw [Matrix.trace_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    show (c • a.X).trace = 0
    rw [Matrix.trace_smul, ha, smul_zero]
  lie_mem' {a b} _ _ := by
    show (a.X * b.X - b.X * a.X).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The abelian projection `pr_ab : p ⊕ K^r → p ⊕ 0` killing the central toric summand `K^r`. -/
def prAb {K : Type*} [Field K] (m r : ℕ) : AmbientLie K m r →ₗ[K] AmbientLie K m r where
  toFun ξ := ⟨ξ.X, ξ.u, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

end EllipticSchanuel
