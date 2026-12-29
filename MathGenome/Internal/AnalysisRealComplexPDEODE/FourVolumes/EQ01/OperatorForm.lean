import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.OperatorForm
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Triple

noncomputable section
namespace FourVolumes.EQ01.OperatorForm
open Forms Triple

abbrev partGraph := @Spec.partGraph
abbrev part := @Spec.part
abbrev shiftedForm := @Spec.shiftedForm
abbrev SymmetricCoercive := @Spec.SymmetricCoercive

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V)

theorem pivot_injective : Function.Injective (j i) := by
  intro x y h
  apply ext_inner_left 𝕜
  intro z
  refine i.property.2.induction_on z
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  exact fun v => DFunLike.congr_fun h v

theorem graph_part : (part i a).graph = partGraph i a := by
  apply Submodule.toLinearPMap_graph_eq
  rintro p ⟨v, hv, he⟩ hp
  have hv0 : v = 0 := i.property.1 (hv.trans (hp.trans (map_zero i.val).symm))
  apply pivot_injective i
  rw [← he, hv0, map_zero, map_zero]

theorem mem_part_graph (x h : H) :
    (x, h) ∈ (part i a).graph ↔ ∃ v, i.val v = x ∧ a v = j i h := by
  rw [graph_part]
  rfl

theorem mem_part_graph_image (v : V) (h : H) :
    (i.val v, h) ∈ (part i a).graph ↔ a v = j i h := by
  rw [mem_part_graph]
  exact ⟨fun ⟨w, hw, he⟩ => i.property.1 hw ▸ he, fun he => ⟨v, rfl, he⟩⟩

theorem mem_part_domain (v : V) :
    i.val v ∈ (part i a).domain ↔ a v ∈ Set.range (j i) := by
  rw [LinearPMap.mem_domain_iff]
  simp only [mem_part_graph_image, Set.mem_range, eq_comm]

@[simp] theorem shiftedForm_apply (ω : ℝ) (v w : V) :
    shiftedForm i a ω v w = a v w + (ω : 𝕜) * paperInner 𝕜 (i.val v) (i.val w) := rfl

end FourVolumes.EQ01.OperatorForm
