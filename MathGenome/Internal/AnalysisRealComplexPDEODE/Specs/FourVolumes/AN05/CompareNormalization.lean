import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeakFunctions

open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05
variable {X Y Z : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y} {C : ComplexSpace Z}

/-- The triangle commutes on points and sections. The restriction identifies
the two equal inverse-image opens using the pointwise triangle. -/
def NormalizationTriangle (f : HolomorphicMorphism B A) (g : HolomorphicMorphism C A)
    (h : HolomorphicMorphism B C) : Prop :=
  ∃ w : ∀ y, g.map (h.map y) = f.map y,
    ∀ (U : Opens X) (s : Scalars A.ring U),
      h.pull.hom.app (op ((Opens.map g.map).obj U)) (g.pull.hom.app (op U) s) =
        B.ring.obj.map (homOfLE (show (Opens.map h.map).obj ((Opens.map g.map).obj U) ≤
          (Opens.map f.map).obj U from fun y hy => by
            change f.map y ∈ U
            rw [← w y]
            exact hy)).op (f.pull.hom.app (op U) s)

/-- Unique isomorphism over X, with the isomorphism condition on both
the underlying spaces and the structure sheaves. -/
def Expected.compareNormalization : Prop :=
  ∀ {X Y Z : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y} {C : ComplexSpace Z}
    (f : HolomorphicMorphism B A) (g : HolomorphicMorphism C A),
    IsNormalization f → IsNormalization g →
    ∃! h : HolomorphicMorphism B C, NormalizationTriangle f g h ∧
      IsHomeomorph h.map ∧ ∀ U : Opens Z, Function.Bijective (h.pull.hom.app (op U))

end FourVolumes.AN05
