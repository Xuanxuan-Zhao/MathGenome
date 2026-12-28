import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Forms

noncomputable section
namespace FourVolumeAnalysis.AN02.Forms
open D04
open Specs.FourVolumeAnalysis.AN02.Forms (Alt)

variable {m n k : ℕ}

/-- Bundle a Euclidean covector with its automatic continuity in the vector slots. -/
def equiv (n k : ℕ) : Covector (E n) k ≃ₗ[ℝ] Alt n k :=
  Specs.FourVolumeAnalysis.AN02.Forms.equivValue n k

@[simp] theorem evaluation (ω : Covector (E n) k) (v : Fin k → E n) :
    equiv n k ω v = ω v := rfl

theorem automaticContinuity (ω : Covector (E n) k) : Continuous (fun v => ω v) :=
  (equiv n k ω).cont

theorem volumeWedge (n : ℕ) :
    volumeForm n = wedgeList n (fun i => (standardBasis n).coord i) := rfl

theorem volumeDet (n : ℕ) :
    (equiv n n (volumeForm n)).toAlternatingMap = (standardBasis n).det := by
  change volumeForm n = _
  apply AlternatingMap.ext
  intro v
  rw [volumeForm_apply, Module.Basis.det_apply]
  rfl

/-- Signed coefficient in the ordered Euclidean coordinates. -/
def coefficient (ω : Alt n n) : ℝ := ω (standardBasis n)

@[simp] theorem topCoefficient (ω : Covector (E n) n) :
    coefficient (equiv n n ω) = ω (standardBasis n) := rfl

theorem expansion (ω : Alt n n) :
    ω = coefficient ω • equiv n n (volumeForm n) := by
  apply (equiv n n).symm.injective
  change ω.toAlternatingMap =
    coefficient ω • (equiv n n (volumeForm n)).toAlternatingMap
  rw [volumeDet]
  exact ω.toAlternatingMap.eq_smul_basis_det (standardBasis n)

/-- Pointwise pullback of an ambient field, using the full derivative. -/
def pull (f : E m → E n) (ω : E n → Alt n k) (x : E m) : Alt m k :=
  (ω (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem pullbackEquiv (f : E m → E n) (ω : FormField n k) (x : E m) :
    equiv m k (pullback f ω x) = pull f (fun y => equiv n k (ω y)) x := by
  ext v
  rfl

@[simp] theorem pullEvaluation (f : E m → E n) (ω : E n → Alt n k) (x : E m)
    (v : Fin k → E m) :
    pull f ω x v = ω (f x) (fun i => fderiv ℝ f x (v i)) := rfl

end FourVolumeAnalysis.AN02.Forms
