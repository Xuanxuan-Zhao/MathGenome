import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch11.SphericalCompleteness

open D12Complex
open Function

namespace Specs.YeChenExp.Julia

abbrev iterateFamily_type := ℂ → Set (ℂ → Base.Sphere)

/-- The positive iterates and the zeroth iterate, viewed as sphere-valued maps
on the dynamical plane. -/
def iterateFamily : iterateFamily_type := fun c =>
  Set.range fun n : ℕ => sphereFinite ∘ (Exp.f c)^[n]

abbrev Fatou_type := ℂ → Set ℂ

/-- A Fatou point lies in an open disk of spherical normality for the iterates.
Spherical normality requires subsequential chordal convergence on every
compact subset to a scalar meromorphic map or to the constant infinity map. -/
def Fatou : Fatou_type := fun c =>
  {z | ∃ (w : ℂ) (r : ℝ), z ∈ Base.disk w r ∧
    SphericalCompleteness.SphericallyNormal (Base.disk w r) (iterateFamily c)}

abbrev J_type := ℂ → Set ℂ

/-- The Julia set is the complement of the Fatou locus in the plane. -/
def J : J_type := fun c => (Fatou c)ᶜ

abbrev fatouComponent_type := ℂ → ℂ → Set ℂ

/-- For a Fatou point, the connected component of the Fatou locus through that
point. -/
def fatouComponent : fatouComponent_type := fun c z => connectedComponentIn (Fatou c) z

end Specs.YeChenExp.Julia
