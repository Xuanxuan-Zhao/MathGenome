import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPolynomialInterval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

noncomputable section
namespace JointTopology.Homotopy.Interval
open Finsupp
variable (A : CDGA)

@[simp] theorem coeffD_single (n : ℕ) (a : A) :
    coeffD A (single n a) = single n (A.d a) := by simp [coeffD]
@[simp] theorem deriv_single (n : ℕ) (a : A) :
    deriv A (single n a) = (n : ℚ) • single (n-1) a := by simp [deriv]
@[simp] theorem integral_single (n : ℕ) (a : A) :
    integral A (single n a) = ((n : ℚ)+1)⁻¹ • single (n+1) a := by simp [integral]
@[simp] theorem atOne_single (n : ℕ) (a : A) :
    atOne A (single n a) = a := by simp [atOne]

theorem square (p : Poly A) : coeffD A (coeffD A p) = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single n a => simp [A.square]

theorem comm_deriv (p : Poly A) : deriv A (coeffD A p) = coeffD A (deriv A p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single n a => simp

theorem comm_integral (p : Poly A) : integral A (coeffD A p) = coeffD A (integral A p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single n a => simp

theorem eval_d (p : Poly A) : atOne A (coeffD A p) = A.d (atOne A p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single n a => simp

theorem zero_d (p : Poly A) : coeffD A p 0 = A.d (p 0) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single n a => cases n <;> simp

theorem initial (p : Poly A) : integral A p 0 = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single n a => simp

theorem deriv_integral (p : Poly A) : deriv A (integral A p) = p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single n a => simp [smul_smul, mul_inv_cancel₀ (show (n : ℚ)+1 ≠ 0 by positivity)]

theorem integral_deriv (p : Poly A) : integral A (deriv A p) = p - single 0 (p 0) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq, single_add]; abel
  | single n a => cases n with
    | zero => simp
    | succ n => simp [smul_smul, inv_mul_cancel₀ (show (n : ℚ)+1 ≠ 0 by positivity)]

section
variable {A} {i : ℕ} {p : Poly A}

theorem Homogeneous.scale (hp : Homogeneous A i p) (r : ℚ) :
    Homogeneous A i (r • p) := by
  induction hp with
  | zero => rw [smul_zero]; exact .zero
  | add _ _ h k => rw [smul_add]; exact .add h k
  | mono n a ha => rw [smul_single]; exact .mono _ _ ((A.grade i).smul_mem r ha)

theorem Homogeneous.diff (hp : Homogeneous A i p) :
    Homogeneous A (i+1) (coeffD A p) := by
  induction hp with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact .add h k
  | mono n a ha => rw [coeffD_single]; exact .mono _ _ (A.degree ha)

theorem Homogeneous.dt (hp : Homogeneous A i p) :
    Homogeneous A i (deriv A p) := by
  induction hp with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact .add h k
  | mono n a ha => rw [deriv_single]; exact .scale (.mono _ _ ha) _

theorem Homogeneous.prim (hp : Homogeneous A i p) :
    Homogeneous A i (integral A p) := by
  induction hp with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact .add h k
  | mono n a ha => rw [integral_single]; exact .scale (.mono _ _ ha) _

theorem Homogeneous.ends (hp : Homogeneous A i p) :
    p 0 ∈ A.grade i ∧ atOne A p ∈ A.grade i := by
  induction hp with
  | zero => simp
  | add _ _ h k =>
    rw [Finsupp.add_apply, map_add]
    exact ⟨add_mem h.1 k.1, add_mem h.2 k.2⟩
  | mono n a ha => cases n <;> simp [ha]
end

theorem complexLaws : ComplexLaws A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [D, square, comm_deriv]
  · intro i x hx
    refine ⟨hx.1.diff, hx.1.dt.add ?_⟩
    change Homogeneous A i (-(coeffD A x.2))
    cases i with
    | zero =>
      rw [show x.2 = 0 from hx.2, map_zero, neg_zero]
      exact .zero
    | succ i =>
      have h : Homogeneous A i x.2 := hx.2
      simpa using h.diff.scale (-1)
  · intro x
    simp [evZero, D, zero_d]
  · intro x
    simp [evOne, D, eval_d]
  · exact fun _ _ hx => hx.1.ends

theorem contraction (x : Form A) :
    D A (K A x) + K A (D A x) = x - constForm A (evZero A x) := by
  apply Prod.ext <;> simp [D, K, constForm, evZero, integral_deriv, deriv_integral,
    comm_integral]

theorem kernelContraction : KernelContraction A := by
  have hk : ∀ x, evZero A (K A x) = 0 := by simp [evZero, K, initial]
  refine ⟨contraction A, ?_, ?_, hk, ?_⟩
  · intro i x hx
    have h : Homogeneous A i x.2 := hx.2
    refine ⟨h.prim, ?_⟩
    cases i with
    | zero => rfl
    | succ i => exact Homogeneous.zero
  · intro x hx
    simp [K, show x.2 = 0 from hx.2]
  · intro x hx
    rw [(complexLaws A).2.2.1 x, contraction, hx, map_zero, map_zero, sub_zero]
    exact ⟨rfl, rfl⟩

theorem endpointHomotopy : EndpointHomotopy A := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h := congrArg (evOne A) (contraction A x)
    rw [map_add, (complexLaws A).2.2.2.1, map_sub] at h
    have hc (a : A) : evOne A (constForm A a) = a := by simp [evOne, constForm]
    rw [hc] at h
    exact h
  · intro i x hx
    exact ((kernelContraction A).2.1 i x hx).1.ends.2
  · intro x hx
    simp [H, (kernelContraction A).2.2.1 x hx]

end JointTopology.Homotopy.Interval
