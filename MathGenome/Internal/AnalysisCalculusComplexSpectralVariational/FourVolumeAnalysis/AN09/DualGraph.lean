import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.DualGraph
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.BanachAdjoint

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09

theorem adjointDomain : DualGraphSpec.adjointDomain := by
  intro 𝕜 X Y _ _ _ _ _ A hA g
  rw [banachAdjoint_domain A hA]
  rfl

theorem adjointExtension : DualGraphSpec.adjointExtension := by
  intro 𝕜 X Y _ _ _ _ _ A hA g f
  constructor
  · rintro rfl
    exact banachAdjoint_apply A hA g
  · exact banachAdjoint_unique_extension A hA g f

theorem adjointAnnihilator : DualGraphSpec.adjointAnnihilator := by
  intro 𝕜 X Y _ _ _ _ _ A hA
  exact banachAdjoint_graph_annihilator A hA

theorem adjointKernel : DualGraphSpec.adjointKernel := by
  intro 𝕜 X Y _ _ _ _ _ A hA
  ext g
  change (∀ y ∈ A.toFun.range, g y = 0) ↔ g ∈ (banachAdjoint A).ker
  rw [mem_banachAdjoint_kernel_iff A hA]
  constructor
  · exact fun h x => h _ (LinearMap.mem_range_self A.toFun x)
  · rintro h _ ⟨x, rfl⟩
    exact h x

theorem adjointClosed : DualGraphSpec.adjointClosed := by
  intro 𝕜 X Y _ _ _ _ _ A hA
  exact banachAdjoint_closed A hA

/-- The equation f(x) = g(y) cuts out a closed set in the product.
Thus the pair (-f,g) annihilates the graph iff it annihilates its closure. -/
theorem adjointClosure : DualGraphSpec.adjointClosure := by
  intro 𝕜 X Y _ _ _ _ _ A hA hc
  have hd : Dense (A.closure.domain : Set X) := hA.mono A.le_closure.1
  apply LinearPMap.eq_of_eq_graph
  rw [banachAdjoint_graph A.closure hd, banachAdjoint_graph A hA]
  ext p
  let S := {z : X × Y | p.2 z.1 = p.1 z.2}
  have closed : IsClosed S := isClosed_eq
    (p.2.continuous.comp continuous_fst) (p.1.continuous.comp continuous_snd)
  have iff_sub (B : Operator 𝕜 X Y) :
      p ∈ BanachAdjointSpec.extensionRelation B ↔ (B.graph : Set (X × Y)) ⊆ S := by
    constructor
    · intro hp z hz
      obtain ⟨x, rfl⟩ := B.mem_graph_iff'.mp hz
      exact hp x
    · exact fun h x => h (B.mem_graph x)
  rw [iff_sub, iff_sub, ← hc.graph_closure_eq_closure_graph]
  exact closed.closure_subset_iff

end FourVolumeAnalysis.AN09
