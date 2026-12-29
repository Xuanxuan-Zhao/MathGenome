import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.KummerSeries

open Complex Filter Set
namespace JointExpansions.AN14.Specs

def gaussF_shift : Prop :=
  ∀ a b c : ℂ, allowed c → ∀ z ∈ gaussDomain,
    HasDerivAt (gaussF a b c) (a*b/c * gaussF (a+1) (b+1) (c+1) z) z

def kummerM_shift : Prop :=
  ∀ a b : ℂ, allowed b → ∀ z : ℂ,
    HasDerivAt (kummerM a b) (a/b * kummerM (a+1) (b+1) z) z

def kummerM_transform : Prop :=
  ∀ a b : ℂ, allowed b → ∀ z : ℂ, kummerM a b z = exp z * kummerM (b-a) b (-z)

def gaussF_confluence : Prop :=
  ∀ a c : ℂ, 0 < a.re → a.re < c.re → ∀ S : Set ℂ, IsCompact S →
    TendstoUniformlyOn (fun (R : ℝ) z => gaussF a R c (z/R)) (kummerM a c) atTop S

end JointExpansions.AN14.Specs
