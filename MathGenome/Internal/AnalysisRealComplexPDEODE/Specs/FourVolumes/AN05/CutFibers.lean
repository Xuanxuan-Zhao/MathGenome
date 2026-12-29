import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Stein
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RankPieces
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SectionTopology

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology Set
namespace FourVolumes.AN05

variable {X : TopCat.{0}} (A : ComplexSpace X) {U : Opens X}

/-- Residue at a point of the open domain, using the same chart choice as globalValue. -/
def sectionValue (s : Scalars A.ring U) (x : U) : ℂ :=
  let h := (A.cover x.val).choose_spec
  let e := h.choose
  let y : e.domain := ⟨x.val,h.choose_spec⟩
  germValue (e.coord y) ((e.onto y
    (TopCat.Presheaf.germ A.ring.obj U x.val x.property s)).choose)

/-- The underlying level set in ambient coordinates, restricted to the chart and U. -/
def chartLevel {m k : ℕ} (H : Fin m → Scalars A.ring U) (v : Cn m)
    (e : AnalyticChart A.toLocalComplexSheaf k) : Set (Cn k) :=
  e.coord '' {y | ∃ h : y.val ∈ U, ∀ i, sectionValue A (H i) ⟨y.val,h⟩ = v i}

/-- Constancy is excluded on every representative, however small. -/
def CutsFibers {m : ℕ} (H : Fin m → Scalars A.ring U) (a : Scalars A.ring U)
    (b : GlobalHolomorphic A) : Prop :=
  ∀ (v : Cn m) (k : ℕ) (e : AnalyticChart A.toLocalComplexSheaf k)
    (x : e.domain) (hx : x.val ∈ U), (∀ i, sectionValue A (H i) ⟨x.val,hx⟩ = v i) →
    ∀ F S : AnalyticSetGerm (e.coord x), RepresentsGerm F (chartLevel A H v e) →
      GermBranch F S → ∀ d, GermDimension S d → 0 < d →
      ∀ Z, RepresentsGerm S Z → ∀ c : ℂ, ∃ (y : e.domain) (hy : y.val ∈ U),
        e.coord y ∈ Z ∧ sectionValue A a ⟨y.val,hy⟩ + globalValue A b y.val ≠ c

def Expected.cutFibers : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) {n : ℕ}, IsStein A → DimensionLE A n →
    ∀ (U : Opens X) {m : ℕ} (H : Fin m → Scalars A.ring U) (a : Scalars A.ring U),
      @Dense (GlobalHolomorphic A) (SectionTopology.canonical A (SheafOfModules.unit A.ring) ⊤)
        (CutsFibers A H a)

end FourVolumes.AN05
