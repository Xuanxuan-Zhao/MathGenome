import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ResolventRange
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Convex
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.ConvexAnalysis.ProximalCharacterization

open VariationalNotes.ConvexAnalysis.Specs
namespace Specs.FourVolumeAnalysis.AN09
universe u

def hilbertSubdifferentialType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    (H → WithTop ℝ) → Set (H × H)

def hilbertSubdifferential {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → WithTop ℝ) : Set (H × H) :=
  {p | InnerProductSpace.toDual ℝ H p.2 ∈ subdifferential f p.1}

def hilbertSubdifferential_valueType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ) (x : H), f x < ⊤ →
    graphValue (hilbertSubdifferential f) x =
      {a | ∀ y, f x + (inner ℝ a (y - x) : WithTop ℝ) ≤ f y}

def hilbertSubdifferential_emptyType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ) (x : H), f x = ⊤ →
    graphValue (hilbertSubdifferential f) x = ∅

def hilbertSubdifferential_monotoneType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ), MonotoneRelation (hilbertSubdifferential f)

def hilbertSubdifferential_maximalType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ), Proper f → IsConvex f → IsLowerSemicontinuous f →
    MaximalMonotone (hilbertSubdifferential f) ∧ MAccretive (hilbertSubdifferential f)

def hilbertSubdifferential_resolventType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ), Proper f → IsConvex f → IsLowerSemicontinuous f →
    ∀ h : ℝ, 0 < h → ∀ z : H,
      resolvent (hilbertSubdifferential f) h z = proximalMap f h z ∧
      ∀ p : H, IsProximalMinimizer f h z p ↔ p = resolvent (hilbertSubdifferential f) h z

end Specs.FourVolumeAnalysis.AN09
