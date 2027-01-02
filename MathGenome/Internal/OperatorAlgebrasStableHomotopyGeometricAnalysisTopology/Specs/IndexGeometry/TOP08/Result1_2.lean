import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary

noncomputable section
open CategoryTheory SmoothManifolds.ModelData
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open IndexGeometry.TOP08.Structures

namespace IndexGeometry.TOP08.Links

open Classical in
def vertex {V : Type} (K : Complex V) (v : V) (hv : {v} ∈ K.faces) :
    ↥(realization K) :=
  ⟨fun i => if i = v then 1 else 0, Set.mem_iUnion₂.mpr ⟨{v}, hv, by
    simp [faceSet]
    intro i
    split <;> norm_num⟩⟩

end IndexGeometry.TOP08.Links

namespace Specs.IndexGeometry.TOP08.Links
open _root_.IndexGeometry.TOP08.Links

def localHomology : Prop :=
  ∀ {V : Type} (K : Complex V), K.faces.Finite →
    ∀ (v : V) (hv : {v} ∈ K.faces) (i : ℤ),
      Nonempty (relativeHomology ℤ ℤ
        ⟨TopCat.of ↥(realization K), {vertex K v hv}ᶜ⟩ i ≅
        reducedHomology ℤ ℤ (TopCat.of ↥(realization (link K v hv))) (i - 1))

def closedPL : Prop :=
  ∀ {V : Type} (K : Complex V), K.faces.Finite → ∀ n, SphericalLinks K n →
    CompactSpace ↥(realization K) ∧
    ∃ M : TopologicalManifold n .euclidean ↥(realization K),
      PLAtlas M.atlas ∧ PLTriangulation (patches M.atlas) K (Homeomorph.refl _)

/-- The converse only needs the single compatible interior chart at v. -/
def linkSphere : Prop :=
  ∀ {V : Type} (K : Complex V), K.faces.Finite →
    ∀ (v : V) (hv : {v} ∈ K.faces) (n : ℕ)
      (c : ModelChart n .euclidean ↥(realization K)),
      vertex K v hv ∈ c.source →
      PLOn c.source Subtype.val (fun x => (c x).val) →
      PLOn c.source (fun x => (c x).val) Subtype.val →
      Nonempty (PLHomeomorphism (link K v hv) (sphereBoundary n))

end Specs.IndexGeometry.TOP08.Links
