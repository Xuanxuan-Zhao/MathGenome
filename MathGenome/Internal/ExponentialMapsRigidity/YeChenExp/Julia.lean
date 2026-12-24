import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Exp
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch11.SphericalCompleteness

open D12Complex
open Function

namespace YeChenExp

/-- The family of plane iterates embedded in the target sphere. -/
def iterateFamily (c : ℂ) : Set (ℂ → Sphere) :=
  Set.range fun n : ℕ => sphereFinite ∘ (f c)^[n]

/-- Points having a disk neighborhood on which the iterates are spherically normal. -/
def Fatou (c : ℂ) : Set ℂ :=
  {z | ∃ (w : ℂ) (r : ℝ), z ∈ disk w r ∧
    SphericalCompleteness.SphericallyNormal (disk w r) (iterateFamily c)}

/-- The Julia set of the plane exponential map. -/
def J (c : ℂ) : Set ℂ := (Fatou c)ᶜ

/-- The connected component of the Fatou locus through a Fatou point. -/
def fatouComponent (c z : ℂ) : Set ℂ := connectedComponentIn (Fatou c) z

end YeChenExp
