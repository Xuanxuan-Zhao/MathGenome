import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Forms

namespace Specs.FourVolumeAnalysis.AN17.Forms
open _root_.D04 Set
open scoped ContDiff

def testForms_exact : Prop :=
  ∀ {k : ℕ} (I : Fin (k+1) → Set ℝ),
    (∀ i, IsOpen (I i)) → (∀ i, Convex ℝ (I i)) →
    ∀ (w v : fieldValue (k+1) (k+1)), smoothValue w → smoothValue v →
    HasCompactSupport w → HasCompactSupport v →
    tsupport w ⊆ {x | ∀ i, x i ∈ I i} → tsupport v ⊆ {x | ∀ i, x i ∈ I i} →
    integralValue univ w = 1 → integralValue univ v = 1 →
    ∃ α : fieldValue (k+1) k, smoothValue α ∧ HasCompactSupport α ∧
      tsupport α ⊆ {x | ∀ i, x i ∈ I i} ∧ exteriorValue α = w - v

def homotopy_integral_eq : Prop :=
  ∀ {k : ℕ} (U : Set (E (k+1))) (G : ℝ × E (k+1) → E (k+1))
    (w : fieldValue (k+1) (k+1)), IsOpen U → Bornology.IsBounded U →
    (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ closure U, ContDiffAt ℝ ∞ G z) →
    smoothValue w → (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, G (t,x) ∉ tsupport w) →
    integralValue U (pullbackValue (fun x => G (0,x)) w) =
      integralValue U (pullbackValue (fun x => G (1,x)) w)

end Specs.FourVolumeAnalysis.AN17.Forms
