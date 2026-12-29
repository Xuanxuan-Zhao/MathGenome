import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

noncomputable section
open Set Metric FourVolumes.AN05
namespace FourVolumes.EQ02.ComplexBounds

abbrev Point (n d : ℕ) := (ℝ × Cn n) × Cn d

variable {n d : ℕ}

def Slices (U : Set (Point n d)) (f : ℝ → Cn n → Cn d → Cn n) : Prop :=
  ∀ t : ℝ, HolomorphicMapOn
    (fun z : Cn (n+d) => f t (fun i => z (i.castAdd d)) (fun j => z (j.natAdd n)))
    {z | ((t, fun i => z (i.castAdd d)), fun j => z (j.natAdd n)) ∈ U}

def stateD (f : ℝ → Cn n → Cn d → Cn n) (z : Point n d) :=
  fderiv ℂ (fun x => f z.1.1 x z.2) z.1.2

def boundsSpec : Prop :=
  ∀ {n d : ℕ} (U : Set (Point n d)) (f : ℝ → Cn n → Cn d → Cn n),
    IsOpen U → ContinuousOn (fun z => f z.1.1 z.1.2 z.2) U → Slices U f →
    (∀ z ∈ U, HasFDerivAt (fun x => f z.1.1 x z.2) (stateD f z) z.1.2) ∧
    ContinuousOn (stateD f) U ∧
    (∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ z ∈ K, ‖stateD f z‖ ≤ M) ∧
    (∀ (K : Set (Point n d)) (r M : ℝ), 0 < r →
      (∀ z ∈ K, ∀ x ∈ ball z.1.2 r, ((z.1.1,x),z.2) ∈ U ∧ ‖f z.1.1 x z.2‖ ≤ M) →
      ∀ z ∈ K, ‖stateD f z‖ ≤ (M + M) / r) ∧
    LocalStateLipschitz U f

end FourVolumes.EQ02.ComplexBounds
