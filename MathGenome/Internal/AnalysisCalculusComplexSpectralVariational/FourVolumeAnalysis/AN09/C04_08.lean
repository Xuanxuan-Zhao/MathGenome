import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Symmetric
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.FriedrichsExtension

open ExpandedFA.Unbounded ExpandedFA.Unbounded.FriedrichsExtension UniformSpace
namespace FourVolumeAnalysis.AN09

set_option backward.isDefEq.respectTransparency false

private theorem shifted_graph {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Operator ℂ H H) (m : ℝ) (u f : H) :
    (u, f) ∈ (realShift T (1 - m)).graph ↔ (u, f - u) ∈ (realShift T (-m)).graph := by
  have e (x : T.domain) :
      realShift T (1 - m) x = realShift T (-m) x + (x : H) := by
    simp only [realShift_apply, RCLike.ofReal_sub, RCLike.ofReal_one, RCLike.ofReal_neg,
      sub_smul, one_smul, neg_smul]
    abel
  rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x, hx, hf⟩
    change (x : H) = u at hx
    exact ⟨x, hx, eq_sub_iff_add_eq.mpr (by rw [← hx, ← e]; exact hf)⟩
  · rintro ⟨x, hx, hf⟩
    exact ⟨x, hx, by rw [e, hx]; exact eq_sub_iff_add_eq.mp hf⟩

theorem friedrichs : FriedrichsSpec.friedrichs := by
  intro H _ _ _ S m hs lower
  have h : SemiboundedSymmetric S m := by
    refine ⟨hs.1, ?_, lower⟩
    intro x y
    have hg : ((x : H), S x) ∈ S.adjoint.graph :=
      LinearPMap.le_graph_of_le hs.2 (S.mem_graph x)
    exact ((adjoint_graph_iff S hs.1 _ _).mp hg y).symm
  obtain ⟨F, T, ⟨ha, he, hd, ht, hl⟩, _⟩ := friedrichs_extension S m h
  let Q := operatorForm S m h
  have hg : FriedrichsSpec.represents F.embedding (realShift T (1 - m)) := by
    intro u f
    rw [shifted_graph, F.closedForm.associated_unique ha F.closedForm.associated,
      F.graph_iff]
    simp only [inner_sub_right, sub_left_inj]
  refine ⟨h, ?_, F.embedding, F.injective, ?_, F.contractive, F.on_core,
    T, he, ⟨hd, ht⟩, hl, hg, ?_⟩
  · intro x y
    rw [Completion.inner_coe, ClosedNonnegativeForms.NonnegativeForm.energy_inner,
      operatorForm_apply, realShift_apply, inner_add_right, inner_smul_right]
    push_cast
    ring
  · apply Dense.mono _ h.dense
    intro x hx
    let y : Q.EnergySpace := (⟨x, hx⟩ : S.domain)
    exact ⟨(y : Completion Q.EnergySpace), F.on_core y⟩
  · intro B hb
    apply LinearPMap.eq_of_eq_graph
    ext ⟨u, f⟩
    exact (hb u f).trans (hg u f).symm

end FourVolumeAnalysis.AN09
