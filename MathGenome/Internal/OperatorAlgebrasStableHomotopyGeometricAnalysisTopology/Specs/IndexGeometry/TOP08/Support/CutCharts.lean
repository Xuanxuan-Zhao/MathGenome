import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RegularNeighborhood
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Refine

noncomputable section
open SmoothManifolds.ModelData Set
namespace IndexGeometry.TOP08.CutCharts
open RegularNeighborhood

abbrev GraphType := {m : ℕ} → {M : Model m} → {c : ℝ} →
  ModelChart m .halfSpace ↥(cut M c) → Prop

def Graph {m : ℕ} {M : Model m} {c : ℝ}
    (a : ModelChart m .halfSpace ↥(cut M c)) : Prop :=
  ∃ (P : Set (E m × Euclidean m)) (G : Set ((E m × Euclidean m) →ᵃ[ℝ] ℝ)),
    Refinement.Poly P ∧ G.Finite ∧ InjOn Prod.fst P ∧ InjOn Prod.snd P ∧
    {z ∈ P | ∀ g ∈ G, 0 < g z} =
      (fun x : ↥(cut M c) => (x.val, (a x).val)) '' a.source

def AtlasStatement : Prop :=
  ∀ {m : ℕ}, 3 ≤ m → ∀ (M : Model m) {c : ℝ}, 0 < c → c < 1 →
    ∃ A : TopologicalManifold m .halfSpace ↥(cut M c), ∀ a ∈ A.atlas,
      Graph a ∧ ∀ x ∈ a.source,
        (a x).val ∉ interior (modelSet m .halfSpace) ↔ x.val ∈ level M c

end IndexGeometry.TOP08.CutCharts
