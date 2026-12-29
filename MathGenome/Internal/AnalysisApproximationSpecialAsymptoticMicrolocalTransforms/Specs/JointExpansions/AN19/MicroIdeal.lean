import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus

open TopologicalSpace
namespace JointExpansions.AN19.MicroIdeal.Expected
open BundleCalculus

def product : Prop :=
  ∀ {n p q r : ℕ} {A : SmoothAtlas n} {D : FrameBundle A r} {B : FrameBundle A q}
    {R : FrameBundle A p} {m l : ℝ} {K : BundleKernel B R} {L : BundleKernel D B}
    {M : BundleKernel D R}, Proper m K → Proper l L → Product K L M →
    bundleMicrosupport M ⊆ bundleMicrosupport K ∩ bundleMicrosupport L

def smoothing : Prop :=
  ∀ {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
    {m : ℝ} {K : BundleKernel B R}, IsBundlePsi m K → bundleMicrosupport K = ∅ → Smooth K

def localProduct : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m l : ℝ} {K L M : Kernel U},
    IsProperPsi m K → IsProperPsi l L → ProperCalculus.ProductKernel K L M →
    kernelMicrosupport M ⊆ kernelMicrosupport K ∩ kernelMicrosupport L

def localSmoothing : Prop :=
  ∀ {n : ℕ} {U V : Opens (E n)} {m : ℝ} {K : Kernel U} {L : Kernel V},
    IsPsi m K → KernelRestriction K L →
    (∀ z ∈ kernelMicrosupport K, z.1 ∉ V) → IsSmoothingKernel L

def symbolSmoothing : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : Sym n}, IsSymbol U m a →
    (∀ z : E n × E n, z.1 ∈ U → z.2 ≠ 0 → Conic.RapidAt U a z) → Smoothing U a

def symbolProduct : Prop :=
  ∀ {n : ℕ} {U G} {m l : ℝ} {a b c : Sym n},
    IsSymbol U m a → IsSymbol U l b → IsSymbol U (m+l) c →
    (∀ N : ℕ, 1 ≤ N → IsSymbol U (m+l-N) (c - CompactComposition.expansion a b N)) →
    RapidOnCone U G a ∨ RapidOnCone U G b → RapidOnCone U G c

end JointExpansions.AN19.MicroIdeal.Expected
