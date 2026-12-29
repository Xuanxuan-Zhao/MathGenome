import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeakFunctions

open CategoryTheory TopologicalSpace TopCat.Presheaf
universe u
namespace FourVolumes.AN05

/-- The stalk map induced by restriction to the regular part. -/
def IsWeakRestriction {X : TopCat.{u}} (A : ComplexSpace X) (x : X)
    (i : LocalAnalyticRing A x →+* weakStalk A x) : Prop :=
  ∀ (U : Opens X) (hx : x ∈ U) (s : Scalars A.ring U),
    ∃ f : weakSections A U,
      f.val = A.ring.obj.map (homOfLE (show regPart A U ≤ U from inf_le_left)).op s ∧
      i (germ A.ring.obj U x hx s) = germ (weakSheaf A).obj U x hx f

/-- Proposition 7.7 and the stalk criterion used in Lemma 7.8. -/
def Expected.integralWeak : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A → ∀ x : X,
    ∃ (i : LocalAnalyticRing A x →+* weakStalk A x)
      (j : weakStalk A x →+* meromorphicStalk A x),
      IsWeakRestriction A x i ∧ Function.Injective i ∧ Function.Injective j ∧
      j.comp i = algebraMap (LocalAnalyticRing A x) (meromorphicStalk A x) ∧
      (∀ z : meromorphicStalk A x, z ∈ Set.range j ↔ IsIntegral (LocalAnalyticRing A x) z) ∧
      (Function.Surjective i ↔ NormalAt A x)

end FourVolumes.AN05
