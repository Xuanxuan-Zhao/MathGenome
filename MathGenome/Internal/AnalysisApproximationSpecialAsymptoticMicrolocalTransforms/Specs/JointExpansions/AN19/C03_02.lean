import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MicroIdeal

namespace JointExpansions.AN19.MicrolocalInverse
open BundleCalculus
variable {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q}

/-- E is KL minus the identity, tested in arbitrary input and output frames. -/
def Error (K : BundleKernel R D) (L : BundleKernel D R) (E : BundleKernel D D) : Prop :=
  ∃ M, Product K L M ∧ ∀ i j u v,
    bundleKernelAction E i j u v = bundleKernelAction M i j u v -
      ∑ a, testPairing (fun x => components D i j u x a) (v a)

/-- Both orders of multiplication, with arbitrary compatible bundles. -/
def SmoothingProducts (G : Set (PuncturedCotangent A)) (E : BundleKernel D D) : Prop :=
  ∀ {r : ℕ} {F : FrameBundle A r} {l : ℝ},
    (∀ T : BundleKernel D F, Proper l T → bundleMicrosupport T ⊆ G →
      ∃ M, Product T E M ∧ Smooth M) ∧
    (∀ T : BundleKernel F D, Proper l T → bundleMicrosupport T ⊆ G →
      ∃ M, Product E T M ∧ Smooth M)

def ClassicalInverse (G : Set (PuncturedCotangent A)) (m : ℝ)
    (P : BundleKernel D R) (B : BundleKernel R D) : Prop :=
  IsClassicalBundlePsi m P → IsClassicalBundlePsi (-m) B ∧
    ∃ p b, Principal m P p ∧ Principal (-m) B b ∧
      ∀ i z, z ∈ coneChart A G i → b i z * p i z = 1 ∧ p i z * b i z = 1

def Expected.twoSided : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q} {m : ℝ}
    {P : BundleKernel D R} {z : PuncturedCotangent A},
    Proper m P → BundleEllipticAt m P z →
    ∃ G, BundleOpenCone A G ∧ z ∈ G ∧
      ∃ B : BundleKernel R D, Proper (-m) B ∧ ClassicalInverse G m P B ∧
        ∃ E F, Error B P E ∧ Error P B F ∧
          (∀ w ∈ G, BundleRapidAt E w ∧ BundleRapidAt F w) ∧
          SmoothingProducts G E ∧ SmoothingProducts G F

end JointExpansions.AN19.MicrolocalInverse
