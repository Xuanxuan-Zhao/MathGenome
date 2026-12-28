import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DOpenEmbed
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_3
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.MapClasses
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

namespace JointTopology.GeneralPosition
open SmoothManifolds JetAtlas DoubleData ProperDoubleData Topology Filter Set
universe u

/-- A proper map induces the correct subspace topology on an embedded
source if its fibers through the image are singletons in the closure. -/
private theorem embeddingOnImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → X} {f : X → Y} (hφ : IsEmbedding φ) (hf : IsProperMap f)
    (unique : ∀ p ∈ closure (range φ), ∀ q ∈ closure (range φ), f p = f q → p = q) :
    IsEmbedding (f ∘ φ) := by
  refine IsEmbedding.mk' _ (fun x y e => hφ.injective
    (unique _ (subset_closure (mem_range_self x)) _ (subset_closure (mem_range_self y)) e)) ?_
  intro x
  apply le_antisymm _ (tendsto_iff_comap.mp (hf.continuous.comp hφ.continuous).continuousAt)
  intro s hs
  rw [hφ.isInducing.nhds_eq_comap] at hs
  obtain ⟨t,ht,hts⟩ := mem_comap.mp hs
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp ht
  have closed := hf.isClosedMap _ (isClosed_closure.inter ho.isClosed_compl :
    IsClosed (closure (range φ) ∩ Vᶜ))
  refine mem_comap.mpr ⟨_, closed.isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨p,⟨hp,hpV⟩,he⟩
    exact hpV ((unique p hp _ (subset_closure (mem_range_self x)) he).symm ▸ hx)
  · intro y hy
    apply hts
    apply hV
    exact Classical.byContradiction fun hn => hy ⟨φ y,⟨subset_closure (mem_range_self y),hn⟩,rfl⟩

private theorem inCharts {m d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} {φ : M → M} (hφ : IsSmoothEmbedding S S φ)
    {f : M → ℝ × Euclidean d}
    (charts : ∀ x, ∃ (c : Chart S) (F : Euclidean m → ℝ × Euclidean d),
      x ∈ c.val.source ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (c.val x).val ∧
      (∀ᶠ y in 𝓝 x, F (c.val y).val = f y) ∧
      Function.Injective (fderiv ℝ F (c.val x).val)) (x : M) :
    ∃ (c : Chart S) (F : Euclidean m → ℝ × Euclidean d),
      x ∈ c.val.source ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (c.val x).val ∧
      (∀ᶠ y in 𝓝 x, F (c.val y).val = (f ∘ φ) y) ∧
      Function.Injective (fderiv ℝ F (c.val x).val) := by
  obtain ⟨c,F,hc,hF,eF,iF⟩ := charts (φ x)
  obtain ⟨b,hb,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hu,G,hg,eg⟩ := (hφ.1 x).2 b hb c.val c.property hx hc
  have hG := hg.contDiffAt (ho.mem_nhds hu)
  have dG := hG.differentiableAt (by simp)
  have der : FiniteRegularityData.chartDerivative b c.val φ x = fderiv ℝ G (b x).val :=
    FiniteRegularity.coordinateDerivative_eq b _ x hx _ ⟨G,dG.hasFDerivAt,eg⟩
  have iG := (MapClasses.chart_invariants S S φ
    (manifoldContDiff_of_le ⊤ 1 _ _ φ le_top hφ.1) x b c.val hb c.property hx hc).2.1.mp
      (hφ.2.2.1 x)
  rw [der] at iG
  have eq : G (b x).val = (c.val (φ x)).val := eg.eq_of_nhds
  rw [← eq] at hF iF
  refine ⟨⟨b,hb⟩,F ∘ G,hx,hF.comp _ hG,?_,?_⟩
  · filter_upwards [eg, (hφ.1 x).1.eventually eF] with y ey hy
    exact (congrArg F ey).trans hy
  · change Function.Injective (fderiv ℝ (F ∘ G) (b x).val)
    rw [fderiv_comp _ (hF.differentiableAt (by simp)) dG]
    exact iF.comp iG

theorem openEmbedding_conditional (erase : Contracts.eraseDiscreteType.{u}) :
    openEmbeddingType.{u} := by
  classical
  intro m a M _ _ S hS hm hn
  obtain ⟨f,hp,charts,_,_,hd,_⟩ := properImmersion S hS (by omega)
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨c,F,hx,hs,he,_⟩ := charts x
    have cc : ContinuousAt (fun y => (c.val y).val) x :=
      continuous_subtype_val.continuousAt.comp (c.val.continuousAt hx)
    exact (hs.continuousAt.comp (f := fun y => (c.val y).val) cc).congr he
  -- Keep one representative per multiple fiber. In a double fiber the
  -- complement consists of exactly the other point.
  let Q := {p | p ∈ preimages f ∧ p = Function.invFun f (f p)}
  let P := preimages f \ Q
  have hU : P ∪ Q = preimages f := sdiff_union_of_subset (fun _ h => h.1)
  obtain ⟨φ,hφ,_,avoid,_⟩ := erase S hS hm hn P Q disjoint_sdiff_left
    (hU.symm ▸ hd.1) (hU.symm ▸ hd.2.1)
  have emb : IsEmbedding φ := by
    obtain ⟨e,he⟩ := hφ.2.2.2
    have eq : Subtype.val ∘ e = φ := funext he
    exact (congrArg IsEmbedding eq).mp (IsEmbedding.subtypeVal.comp e.isEmbedding)
  have kept (p : M) (hp' : p ∈ closure (range φ)) (hd' : p ∈ preimages f) : p ∈ Q := by
    by_contra h
    obtain ⟨V,ho,hv,dis⟩ := avoid p ⟨hd',h⟩
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hp' V ho hv
    exact disjoint_left.mp dis hz hz'
  refine ⟨f ∘ φ,embeddingOnImage emb (isProperMap_iff_isCompact_preimage.mpr
    ⟨hc,fun {K} hK => hp K hK⟩) ?_,inCharts hφ charts⟩
  intro p hpc q hqc he
  by_contra hne
  have ep := (kept p hpc ⟨q,hne,he⟩).2
  have eq := (kept q hqc ⟨p,Ne.symm hne,he.symm⟩).2
  exact hne (ep.trans ((congrArg (Function.invFun f) he).trans eq.symm))

end JointTopology.GeneralPosition

section
universe manual_level0
theorem _root_.«JointTopology».«GeneralPosition».«openEmbedding» : _root_.«JointTopology».«GeneralPosition».«openEmbeddingType».{manual_level0} :=
  @_root_.«JointTopology».«GeneralPosition».«openEmbedding_conditional».{manual_level0} (@_root_.«JointTopology».«Contracts».«eraseDiscrete».{manual_level0})
end
