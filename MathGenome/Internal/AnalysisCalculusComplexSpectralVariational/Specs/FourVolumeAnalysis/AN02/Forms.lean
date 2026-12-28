import MathGenome.Internal.MultivariableAnalysis.D04.C13.PullbackCalculus
import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.Forms
open _root_.D04

abbrev Alt (n k : ℕ) := E n [⋀^Fin k]→L[ℝ] ℝ

def automaticContinuity : Prop :=
  ∀ {n k : ℕ} (ω : Covector (E n) k), Continuous (fun v => ω v)

private theorem cont {n k : ℕ} (ω : Covector (E n) k) : Continuous (fun v => ω v) := by
  rw [covector_expansion (standardBasis n) ω]
  simp only [sum_apply, smul_apply, smul_eq_mul, dx_apply]
  apply continuous_finsetSum
  intro I _
  apply continuous_const.mul
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((standardBasis n).coord (indexTuple I i)).continuous_of_finiteDimensional.comp
    (continuous_apply j)

def equivType := (n k : ℕ) → Covector (E n) k ≃ₗ[ℝ] Alt n k

def equivValue : equivType := fun _ _ =>
  { toFun := fun ω => { ω with cont := cont ω }
    invFun := fun ω => ω.toAlternatingMap
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def evaluation : Prop :=
  ∀ {n k : ℕ} (ω : Covector (E n) k) (v : Fin k → E n), equivValue n k ω v = ω v

def volumeWedge : Prop :=
  ∀ n : ℕ, volumeForm n = wedgeList n (fun i => (standardBasis n).coord i)

def volumeDet : Prop :=
  ∀ n : ℕ, (equivValue n n (volumeForm n)).toAlternatingMap = (standardBasis n).det

def coefficientType := {n : ℕ} → Alt n n → ℝ

def coefficientValue : coefficientType := fun {n} ω => ω (standardBasis n)

def topCoefficient : Prop :=
  ∀ {n : ℕ} (ω : Covector (E n) n),
    coefficientValue (equivValue n n ω) = ω (standardBasis n)

def expansion : Prop :=
  ∀ {n : ℕ} (ω : Alt n n), ω = coefficientValue ω • equivValue n n (volumeForm n)

def pullType := {m n k : ℕ} → (E m → E n) → (E n → Alt n k) → E m → Alt m k

def pullValue : pullType := fun f ω x => (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

def pullbackEquiv : Prop :=
  ∀ {m n k : ℕ} (f : E m → E n) (ω : FormField n k) (x : E m),
    equivValue m k (pullback f ω x) = pullValue f (fun y => equivValue n k (ω y)) x

def pullEvaluation : Prop :=
  ∀ {m n k : ℕ} (f : E m → E n) (ω : E n → Alt n k) (x : E m) (v : Fin k → E m),
    pullValue f ω x v = ω (f x) (fun i => fderiv ℝ f x (v i))

end Specs.FourVolumeAnalysis.AN02.Forms
