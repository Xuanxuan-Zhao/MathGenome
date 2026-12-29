import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D01_GRAPH
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NormalSymbol

noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped ContDiff Topology
namespace FourVolumes.AN05.D01_GRAPH
variable {n q : ℕ} {Ω : Opens (Cn n)} {φ r : Cn n → ℝ}

abbrev Triple (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ) :=
  WeightedL2 Ω φ (q+1) × WeightedL2 Ω φ q × WeightedL2 Ω φ (q+2)

def jointGraph (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ) :
    AddSubmonoid (Triple Ω φ q) where
  carrier := {x | (x.1,x.2.1) ∈ (hilbertDelBarAdjoint Ω φ q).graph ∧
                   (x.1,x.2.2) ∈ (maximalDelBar Ω φ (q+1)).graph}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨ha,hb⟩ ⟨hc,hd⟩
    exact ⟨Submodule.add_mem _ ha hc, Submodule.add_mem _ hb hd⟩

/-- Ambient smooth representatives suffice for the construction by extension. -/
def smoothGraph (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ) :
    AddSubmonoid (Triple Ω φ q) where
  carrier := {x | x ∈ jointGraph Ω φ q ∧
    ∃ u : Cn n → AntiFiber n (q+1), (∀ I, ContDiff ℝ ∞ (fun z => u z I)) ∧
      ∃ h : MemLp u 2 (weightedMeasure Ω φ), h.toLp u = x.1}
  zero_mem' := by
    refine ⟨(jointGraph Ω φ q).zero_mem, 0, fun I => ?_, MemLp.zero, rfl⟩
    exact contDiff_const
  add_mem' := by
    rintro x y ⟨hx,u,hu,hm,he⟩ ⟨hy,v,hv,hn,hf⟩
    refine ⟨(jointGraph Ω φ q).add_mem hx hy, u+v, fun I => (hu I).add (hv I),
      hm.add hn, ?_⟩
    rw [MemLp.toLp_add hm hn, he, hf]
    rfl

def approximable (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ) :
    AddSubmonoid (WeightedL2 Ω φ (q+1)) where
  carrier := {v | ∃ a b, (v,a,b) ∈ jointGraph Ω φ q ∧
    (v,a,b) ∈ (smoothGraph Ω φ q).topologicalClosure}
  zero_mem' := ⟨0,0,(jointGraph Ω φ q).zero_mem,
    (smoothGraph Ω φ q).topologicalClosure.zero_mem⟩
  add_mem' := by
    rintro x y ⟨a,b,h,k⟩ ⟨c,d,l,m⟩
    exact ⟨a+c,b+d,(jointGraph Ω φ q).add_mem h l,
      (smoothGraph Ω φ q).topologicalClosure.add_mem k m⟩

def LocalApprox (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ)
    (v : WeightedL2 Ω φ (q+1)) (p : Cn n) : Prop :=
  ∃ U : Set (Cn n), IsOpen U ∧ p ∈ U ∧
    ∀ χ : Cn n → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ U →
      ∃ u ∈ approximable Ω φ q, ∀ᵐ z ∂weightedMeasure Ω φ, u z = χ z • v z

open NormalSymbol

def graphOutput (a : Cn n → AntiFiber n q) (b : Cn n → AntiFiber n (q+2)) (z : Cn n) :
    Output n := (expand (a z), expand (b z))


def Expected.density_of_local : Prop :=
  (∀ {n q : ℕ} (Ω : Opens (Cn n)) (r φ : Cn n → ℝ),
    q + 1 ≤ n → SmoothBoundedDomain (n := n) Ω → IsDefiningFunction ∞ Ω r →
    UpToClosure 2 Ω φ → ∀ x ∈ jointGraph Ω φ q,
    ∀ p ∈ closure (Ω : Set (Cn n)), LocalApprox Ω φ q x.1 p) →
  Expected.graphDensity

def Expected.graph_interior : Prop :=
  ∀ {n q : ℕ} {Ω : Opens (Cn n)} {φ : Cn n → ℝ},
    SmoothBoundedDomain (n := n) Ω → UpToClosure 2 Ω φ →
    ∀ (u : WeightedL2 Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint Ω φ q).domain)
      (hs : u ∈ (maximalDelBar Ω φ (q+1)).domain),
    Interior Ω φ u (graphOutput (hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩)
      (maximalDelBar Ω φ (q+1) ⟨u,hs⟩))

def Expected.interior_restrict : Prop :=
  ∀ {n q : ℕ} {Ω : Opens (Cn n)} {φ : Cn n → ℝ}
    {u v : Cn n → AntiFiber n (q+1)} {w : Cn n → Output n},
    Interior Ω φ u w → ∀ {W : Set (Cn n)}, W ⊆ Ω → EqOn u v W → Interior W φ v w

end FourVolumes.AN05.D01_GRAPH
