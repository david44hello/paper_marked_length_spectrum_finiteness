-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedFibres.DeterminantTheorem
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A simultaneous crossing in every dimension

For curvature minus one and the identity conjugacy the model equations
are J(t) = sinh(t) I and V(t) = cosh(t) I. All crossing times are zero.
-/

@[expose] public section

noncomputable section
namespace MarkedFibres
open Filter Set Real
open scoped Topology

open scoped RealInnerProductSpace Matrix
open Energy Inertia
namespace ConstantCurvature
variable {n : ℕ}

def e (i : Fin n) := column (1 : Mat n) i

theorem basis (i j : Fin n) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  have he (k : Fin n) : e k = EuclideanSpace.basisFun (Fin n) ℝ k := by
    ext l
    rw [EuclideanSpace.basisFun_apply]
    change (1 : Mat n) l k = EuclideanSpace.single k (1:ℝ) l
    simp [Matrix.one_apply, PiLp.single_apply, eq_comm]
  rw [he, he, EuclideanSpace.basisFun_inner, ← he]
  exact Matrix.one_apply

def jacobi (n : ℕ) : Family (Vec n) n 1 where
  time := fun _ => 0
  J i t := sinh t • e i
  V i t := cosh t • e i
  K _ := LinearMap.id
  dJ i t := (Real.hasDerivAt_sinh t).smul_const (e i)
  dV i t := (Real.hasDerivAt_cosh t).smul_const (e i)
  curvature _ v := by simp
  symmetric i j t := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm]
  vanish i := by simp

def pos (i : Fin n) (p : ℝ × ℝ) : Vec n := sinh (p.2-p.1) • e i
def velocity (n : ℕ) (p : ℝ × ℝ) : Vec n →ₗ[ℝ] Vec n := cosh (p.2-p.1) • LinearMap.id
def q (n : ℕ) (p : ℝ × ℝ) : Form (Vec n) :=
  (sinh (p.2-p.1)*cosh (p.2-p.1)) • (innerSL ℝ (E := Vec n))

theorem pos_diff (i : Fin n) (p : ℝ × ℝ) : DifferentiableAt ℝ (pos i) p := by
  unfold pos
  fun_prop

theorem start_rate (i : Fin n) : fderiv ℝ (pos i) (0,0) (0,1) = e i := by
  have ht : HasDerivAt (fun t => pos i (0,t)) (e i) 0 := by
    simpa [pos] using (Real.hasDerivAt_sinh (0:ℝ)).smul_const (e i)
  have hd := (pos_diff i (0,0)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (0,t)) 0
    ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' _))
  exact hd.unique ht

@[simp] theorem on_root (s : ℝ) : q n (s,s) = 0 := by
  ext x y
  change (sinh (s-s) * cosh (s-s)) * ⟪x,y⟫ = 0
  simp

def first (n : ℕ) : First (fun s => q n (s,s)) where
  P := ⊥
  c := 1
  positive := one_pos
  coercive y hy := by simp [show y = 0 from hy]
  index := Eventually.of_forall fun s => ⟨⊤, by simp, by simp⟩
  symmetric _ _ _ := by simp
  variation := ⟨0, Eventually.of_forall fun _ _ _ => by simp⟩

def moving (n : ℕ) : (jacobi n).Moving 1 (fun _ => 1) where
  root _ s := s
  roots _ := rfl
  ordered _ := monotone_const
  deriv _ := hasDerivAt_id' _
  source := pos
  dsource i := fderiv ℝ (pos i) (0,0)
  source_diff i := (pos_diff _ _).hasFDerivAt
  start i s := by simp [pos]
  velocity i := start_rate _
  X := pos
  C := velocity n
  value i t := by simp [pos, jacobi]
  rate i t := by simp [jacobi, velocity, e]
  diff_X i _ := pos_diff _ _
  diff_C i t := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ => cosh (p.2-p.1) • e i) (0,t)
    fun_prop
  wronskian i j s t := by
    change ⟪sinh (t-s) • e i, cosh t • e j⟫ - ⟪cosh (t-s) • e i, sinh t • e j⟫ =
      ⟪sinh (0-s) • e i,e j⟫
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [show 0-s = (t-s)-t by ring, sinh_sub (t-s) t]
    ring
  Q := q n
  pairing p i v := by
    change (sinh (p.2-p.1)*cosh (p.2-p.1))*⟪e i,v⟫ =
      ⟪sinh (p.2-p.1) • e i,cosh (p.2-p.1) • v⟫
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  first i := ⟨i,rfl,⟨first n⟩⟩

def matrix (n : ℕ) (t : ℝ) : Mat n := cosh t • (1 : Mat n)

theorem velocity_matrix (n : ℕ) (t : ℝ) :
    frame (jacobi n).V t = matrix n t * 1 := by
  rw [mul_one]
  ext i j
  rfl

/-- Witness to the moving-field hypotheses with an n-fold zero. -/
def simultaneous (n : ℕ) : Focal.AtDirection 1 (matrix n) (fun _ => 0) (fun _ => 1) where
  F := jacobi n
  W := 1
  time := rfl
  moving := moving n
  basis i j _ := basis i j
  columns := velocity_matrix n

theorem sharp (n : ℕ) (t : ℝ) :
    Focal.bound (d := n) (fun _ => 1) (fun _ => 0) 1 t = |(matrix n t).det| := by
  simp [Focal.bound, matrix, abs_of_pos (cosh_pos t)]

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def rest (μ : Measure X) : Focal.Orbit μ (fun _ => 0) (fun _ => 1) where
  move _ := Homeomorph.refl X
  zero _ := rfl
  add _ _ _ := rfl
  preserve _ := MeasurePreserving.id μ
  cont := continuous_const
  L := 0
  lip _ _ _ := by simp
  derivative := Eventually.of_forall fun _ => by
    simpa only [sub_self] using hasDerivAt_const (0:ℝ) (0:ℝ)

/-- The integral hypotheses hold simultaneously over any probability
space with the stationary flow. This is a test of the Jacobi data,
independent of the manifold realization problem. -/
def model (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) : Focal.Data μ n 1 where
  C _ := matrix n
  τ _ _ := 0
  D _ _ := 1
  m _ := 1
  regular := Eventually.of_forall fun _ => ⟨simultaneous n⟩
  attained := Eventually.of_forall fun _ => ⟨0, by simp [matrix]⟩
  orbit _ := rest μ
  speeds _ := integrable_const _
  errors _ := integrable_const _
  pair_cost := integrable_const _
  minimum_int := integrable_const _
  log_int := integrable_const _
  coeff_int := integrable_const _
  log_coeff := integrable_const _

end ConstantCurvature

end MarkedFibres
