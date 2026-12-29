import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphClosure
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NORMAL_LOCUS

open TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05
open GraphModel

/-- Local existence in Theorem 7.9. The graph projects to the open U.
Properness, surjectivity and the regular isomorphism hold already over U.
Restricting both sides to V makes the entire source normal. -/
def Expected.localNormalization : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A → ∀ x : X,
    (_root_.IsDomain (LocalAnalyticRing A x) ∨
      ∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
        (S : OriginGerm n), IrreducibleGerm S ∧
          RepresentsGerm S {z | z + e.coord ⟨x,hx⟩ ∈ Set.range e.coord}) →
    ∃ (U : Opens X) (hx : x ∈ U) (r : ℕ) (f : Fin r → weakSections A U)
      (Y : Set (U × Cn r)) (B : ComplexSpace (TopCat.of Y)) (ν : HolomorphicMorphism B A),
      Generates A U x hx f ∧ Y = closure (RegularGraph A U f) ∧
      SpaceReduced B ∧ (∀ y : Y, ν.map y = y.val.1.val) ∧
      FiniteOver U Y ∧ (∀ z : U, ∃ w, (z,w) ∈ Y) ∧
      (∃! w, (⟨x,hx⟩,w) ∈ Y) ∧
      Dense {y : Y | RegularPoint A y.val.1.val} ∧
      IsHomeomorph (fun y : {y : Y // RegularPoint A y.val.1.val} =>
        (⟨y.val.val.1.val,y.val.val.1.property,y.property⟩ : regPart A U)) ∧
      (∀ W : Opens X, W ≤ regPart A U → Function.Bijective (ν.pull.hom.app (op W))) ∧
      ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ ∀ y : Y, ν.map y ∈ V → NormalAt B y

end FourVolumes.AN05
