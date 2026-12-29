import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NORMALIZATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NormalCone

noncomputable section
open TopologicalSpace Opposite Set
namespace FourVolumes.AN05
namespace PlaneCurve

def cusp : Set (Cn 2) := {z | z 1 ^ 2 = z 0 ^ 3}
def node : Set (Cn 2) := {z | z 0 * z 1 = 0}
def param (t : ℂ) : Cn 2 := ![t^2,t^3]
def axes (b : Bool) (t : ℂ) : Cn 2 := if b then ![t,0] else ![0,t]

/-- The base has the given embedded coordinates and reduced structure. Each sheet
upstairs has parameter t as a smooth coordinate. Comparison is over the base
on points and on sections. -/
def exampleType (S : Set (Cn 2)) (ι : Type) [TopologicalSpace ι]
    (p : ι → ℂ → Cn 2) : Prop :=
  ∃ (A : ComplexSpace (TopCat.of S)) (B : ComplexSpace (TopCat.of (ι × ℂ)))
    (ν : HolomorphicMorphism B A),
    (∀ x : S, ∃ e : AnalyticChart A.toLocalComplexSheaf 2,
      x ∈ e.domain ∧ ∀ y, e.coord y = y.val.val) ∧
    (∀ x : ι × ℂ, ∃ e : AnalyticChart B.toLocalComplexSheaf 1,
      x ∈ e.domain ∧ e.count = 0 ∧ ∀ y, e.coord y = fun _ => y.val.2) ∧
    (∀ x : ι × ℂ, (ν.map x).val = p x.1 x.2) ∧
    (∀ x : S, RegularPoint A x ↔ x.val ≠ 0) ∧
    (∀ x : S, x.val = 0 → ¬ NormalAt A x) ∧
    IsNormalization ν ∧
    ∀ {Z : TopCat.{0}} {C : ComplexSpace Z} (g : HolomorphicMorphism C A),
      IsNormalization g → ∃! h : HolomorphicMorphism B C, NormalizationTriangle ν g h ∧
        IsHomeomorph h.map ∧ ∀ U : Opens Z, Function.Bijective (h.pull.hom.app (op U))

end PlaneCurve
open PlaneCurve
def Expected.normalizationExamples : Prop :=
  exampleType cusp Unit (fun _ => param) ∧ exampleType node Bool axes ∧
  Expected.coneRegularity ∧ Expected.coneNormal
end FourVolumes.AN05
