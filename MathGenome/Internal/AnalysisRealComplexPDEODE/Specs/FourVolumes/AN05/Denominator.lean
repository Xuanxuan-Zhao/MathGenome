import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeakFunctions

open CategoryTheory TopologicalSpace
universe u
namespace FourVolumes.AN05.Expected

/-- One holomorphic section works at all nearby stalks. Weak germs are
quantified through arbitrary section representatives. Equality after shrinking
is tested on the regular locus, where the representatives are defined. -/
def denominator : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A → ∀ x : X,
    ∃ (U : Opens X) (_ : x ∈ U) (h : Scalars A.ring U),
      ∀ y : X, ∀ hy : y ∈ U,
        IsRegular (TopCat.Presheaf.germ A.ring.obj U y hy h : LocalAnalyticRing A y) ∧
        ∀ (V : Opens X), y ∈ V → ∀ f : weakSections A V,
          ∃ (W : Opens X) (_ : y ∈ W) (i : W ≤ U) (j : W ≤ V) (g : Scalars A.ring W),
            A.ring.obj.map (homOfLE (show regPart A W ≤ W from inf_le_left)).op g =
              A.ring.obj.map (homOfLE (show regPart A W ≤ U from inf_le_left.trans i)).op h *
                (weakRestriction A (homOfLE j) f).val

end FourVolumes.AN05.Expected
