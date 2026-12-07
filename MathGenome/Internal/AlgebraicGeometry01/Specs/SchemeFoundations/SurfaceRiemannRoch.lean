import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceAdjunction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceDivisorsAsDifferencesOfCurves

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.SurfaceRiemannRoch

open _root_.SchemeFoundations.DivisorSpecs (CartierDiv associatedModule)
open _root_.SchemeFoundations.LineBundleSpecs (unit)
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open RelativeDifferentialSheaf (relativeDifferentialForms)
open SmoothProjectiveDuality (HSheaf)
open SurfaceDivisorIntersection (SurfaceChow divisorClass intersectionPairingValue)

/-- The Euler characteristic from the actual cohomology with its base-field action. -/
noncomputable def eulerCharacteristic {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (M : X.Modules) : ℤ :=
  ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (Module.finrank k (HSheaf p M q) : ℤ)

/-- The doubled integral form of surface Riemann–Roch using the Chow intersection
pairing. The geometric hypotheses supply the Chow realization. -/
def RiemannRochStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ hd : topologicalKrullDim X = 2,
      ∃ hX : IsNoetherian X, letI := hX
      Nonempty (SurfaceChow p hd) ∧
        ∀ (A : SurfaceChow p hd) (D K : CartierDiv X),
          Nonempty (associatedModule K ≅ relativeDifferentialForms p 2) →
          2 * (eulerCharacteristic p (associatedModule D) - eulerCharacteristic p (unit X)) =
            intersectionPairingValue A (divisorClass D) (divisorClass (D - K))

end Specs.SchemeFoundations.SurfaceRiemannRoch
