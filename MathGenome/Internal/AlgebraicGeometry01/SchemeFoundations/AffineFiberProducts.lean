import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineFiberProducts
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Adjunction.Limits

/-! The canonical tensor-product square is a pullback of schemes. -/

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeFoundations.AffineFiberProducts

open Specs.SchemeFoundations.AffineFiberProducts

/-- Applying the spectrum functor to the ring pushout gives the required pullback. -/
theorem affine_fiber_product {R A B : CommRingCat.{u}} (f : R ⟶ A) (g : R ⟶ B) :
    IsPullback (fst f g) (snd f g) (Spec.map f) (Spec.map g) := by
  let : Algebra R A := f.hom.toAlgebra
  let : Algebra R B := g.hom.toAlgebra
  exact (CommRingCat.isPushout_tensorProduct R A B).op.flip.map Scheme.Spec

/-- Composition with the projections gives the natural bijection for all test schemes. -/
theorem affine_fiber_product_hom_equiv : homEquivType.{u} := by
  intro R A B f g
  have pb := affine_fiber_product f g
  let E (T : Scheme.{u}) : (T ⟶ tensorSpectrum f g) ≃ CompatiblePair f g T :=
    { toFun := fun h => ⟨(h ≫ fst f g, h ≫ snd f g), by simp only [Category.assoc, pb.w]⟩
      invFun := fun p => pb.lift p.1.1 p.1.2 p.2
      left_inv := fun h => pb.hom_ext (pb.lift_fst _ _ _) (pb.lift_snd _ _ _)
      right_inv := fun p => Subtype.ext (Prod.ext (pb.lift_fst _ _ _) (pb.lift_snd _ _ _)) }
  refine ⟨E, fun _ _ => rfl, ?_⟩
  intro S T k h
  apply Subtype.ext
  exact Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

end SchemeFoundations.AffineFiberProducts
