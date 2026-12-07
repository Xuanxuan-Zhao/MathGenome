import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeSpectrum
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Specs.SchemeFoundations.SteinFactorization

open AssociatedAffineSheaves QuasiCoherentAffineTest RelativeSpectrum
noncomputable section

/-- The algebra is the actual direct image of the structure sheaf, with its structural unit. -/
abbrev directImageAlgebra {X S : Scheme.{u}} (f : X ⟶ S) : AlgebraSheaf S :=
  testAlgebra (Over.mk f)

/-- The relative spectrum and its map from the source, normalized on each affine chart by
the canonical map of a scheme to the spectrum of its global sections. -/
def IsCanonical {X S : Scheme.{u}} (f : X ⟶ S) {P : Over S} (p : Over.mk f ⟶ P) : Prop :=
  ∃ h : IsQCAlgebra (directImageAlgebra f),
    ∃ e : relativeSpectrum S ⟨directImageAlgebra f, h⟩ ≅ P,
      ∃ G : Gluing (directImageAlgebra f) (relativeSpectrum S ⟨directImageAlgebra f, h⟩),
        ∀ U : S.affineOpens,
          (f ⁻¹ᵁ U.1).ι ≫ p.left = (f ⁻¹ᵁ U.1).toSpecΓ ≫ G.ι.app U ≫ e.hom.left

/-- The canonical finite factor of a proper morphism and its comparison with the canonical
factor after flat base change. The base change is allowed to have a non-Noetherian source. -/
def steinFactorizationType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S],
    ∃ (P : Over S) (p : Over.mk f ⟶ P),
      IsCanonical f p ∧ IsFinite P.hom ∧ IsProper p.left ∧
      GeometricallyConnected p.left ∧ IsIso (structureMap p.left) ∧
      ∀ {T : Scheme.{u}} (g : T ⟶ S) [Flat g],
        ∃ (Q : Over T) (q : Over.mk (pullback.snd f g) ⟶ Q) (k : Q.left ⟶ P.left),
          IsCanonical (pullback.snd f g) q ∧
          IsPullback k Q.hom P.hom g ∧
          q.left ≫ k = pullback.fst f g ≫ p.left

end

end Specs.SchemeFoundations.SteinFactorization
