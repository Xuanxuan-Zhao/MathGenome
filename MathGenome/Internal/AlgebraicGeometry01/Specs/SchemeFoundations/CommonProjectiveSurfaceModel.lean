import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveMorphisms
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothSurfaceComponents
import Mathlib.AlgebraicGeometry.Birational.Birational

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.CommonProjectiveSurfaceModel

open ClassicalProjectiveMorphisms (ClassicallyProjective)
open SmoothSurfaceComponents (PointSequence)

/-- Every irreducible component of the scheme has dimension two. -/
def IsPureSurface (X : Scheme.{u}) : Prop :=
  ∀ C : irreducibleComponents X, topologicalKrullDim ↥C.1 = 2

/-- The map is the composite of an actual finite tower of closed-point blowups
after identifying its source with the final scheme of the tower. -/
def IsPointBlowupComposite {W X : Scheme.{u}} (p : W ⟶ X) : Prop :=
  ∃ (Z : Scheme.{u}) (tower : PointSequence X Z) (e : W ≅ Z),
    e.hom ≫ tower.map = p

/-- On a dense open of the common model the two projections identify the
same dense opens via the supplied partial isomorphism. -/
def InducesPartialIso {W X Y : Scheme.{u}} (p : W ⟶ X) (q : W ⟶ Y)
    (α : X.PartialIso Y) : Prop :=
  ∃ (T : W.Opens) (a : T.toScheme ⟶ α.source.toScheme),
    Dense (T : Set W) ∧ IsOpenImmersion a ∧ IsDominant a ∧
    T.ι ≫ p = a ≫ α.source.ι ∧
    T.ι ≫ q = a ≫ α.iso.hom ≫ α.target.ι

/-- A specified birational identification of smooth projective surfaces over
an algebraically closed field has a common smooth projective model obtained
from each surface by a finite sequence of closed-point blowups. -/
def CommonModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    (x : X ⟶ Spec (.of k)) (y : Y ⟶ Spec (.of k)),
    Smooth x → Smooth y → ClassicallyProjective x → ClassicallyProjective y →
    IsPureSurface X → IsPureSurface Y →
    ∀ (α : X.PartialIso Y), α.IsOver x y →
    ∃ (W : Scheme.{u}) (w : W ⟶ Spec (.of k)) (p : W ⟶ X) (q : W ⟶ Y),
      Smooth w ∧ ClassicallyProjective w ∧ IsPureSurface W ∧
      p ≫ x = w ∧ q ≫ y = w ∧
      IsPointBlowupComposite p ∧ IsPointBlowupComposite q ∧ InducesPartialIso p q α

end Specs.SchemeFoundations.CommonProjectiveSurfaceModel
