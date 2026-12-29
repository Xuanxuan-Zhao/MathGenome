import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SquareProductSupport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.SquareProductSupport
open ProperAction
open private times pair_ext pair_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

variable {n : ℕ} {U : Opens (E n)}

private def weight (b : KernelTest U) : KernelTest U →L[ℂ] KernelTest U :=
  TestFunction.limitCLM ℂ (fun φ =>
    ⟨fun z => φ z * b z, φ.contDiff.mul b.contDiff,
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left,
      tsupport_mul_subset_left.trans φ.tsupport_subset⟩)
    (fun K hK => (TestFunction.ofSupportedInCLM ℂ (K := K) hK).comp
      (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) b.contDiff))
    (fun _ _ _ => rfl)

private theorem bounded {L : Kernel U} (a b : TestSpace U)
    (h : ∀ u v, kernelAction L u v = kernelAction L (times b u) (times a v)) :
    kernelSupport L ⊆ tsupport a ×ˢ tsupport b := by
  let t := kernelTensor a b
  have e : L = L.comp (weight t) := by
    apply Adjoint.kernel_ext
    intro u v
    rw [h]
    change L _ = L (weight t (kernelTensor v u))
    congr 1
    apply TestFunction.ext
    intro z
    change v z.1 * a z.1 * (u z.2 * b z.2) = v z.1 * u z.2 * (a z.1 * b z.2)
    ring
  intro z hz
  by_contra hn
  apply hz.2
  refine ⟨(kernelDomain U : Set _) ∩ (tsupport t)ᶜ,
    ⟨(kernelDomain U).isOpen.inter (isClosed_tsupport _).isOpen_compl,
      Set.inter_subset_left,?_⟩,hz.1,fun ht => hn (tensor_support b a ht)⟩
  intro φ hφ
  have zero : weight t φ = 0 := by
    apply TestFunction.ext
    intro w
    change φ w * t w = 0
    by_cases hw : w ∈ tsupport φ
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (hφ hw).2)
    · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hw) _
  rw [e,ContinuousLinearMap.comp_apply,zero,map_zero]

private theorem shift (a u v : TestSpace U) :
    testPairing (times a u) v = testPairing u (times a v) := by
  apply integral_congr_ae
  filter_upwards with x
  change u x * a x * v x = u x * (v x * a x)
  ring

theorem compact_products : Expected.compact_products := by
  intro n U Qstar Q hstar hQ C hU hc
  obtain ⟨a,ha⟩ := compact_cutoff hc hU
  obtain ⟨b,_,_,hb⟩ := insert_cutoff hstar.2 a
  obtain ⟨c,_,_,hc'⟩ := insert_cutoff hQ.2 a
  refine ⟨tsupport a ∪ (tsupport b ∪ tsupport c),
    Set.union_subset a.tsupport_subset (Set.union_subset b.tsupport_subset c.tsupport_subset),
    IsCompact.union a.hasCompactSupport (IsCompact.union b.hasCompactSupport c.hasCompactSupport),?_⟩
  intro m K X Y _ hK hX hY
  have cutIn (u v : TestSpace U) : kernelAction K u v = kernelAction K (times a u) v := by
    unfold kernelAction
    rw [← sub_eq_zero,← map_sub]
    apply vanish
    intro z hz
    filter_upwards [continuous_snd.continuousAt.eventually (ha _ (hK hz).2)] with w hw
    change v w.1 * u w.2 - v w.1 * (u w.2 * a w.2) = 0
    simp [hw]
  have cutOut (u v : TestSpace U) : kernelAction K u v = kernelAction K u (times a v) := by
    unfold kernelAction
    rw [← sub_eq_zero,← map_sub]
    apply vanish
    intro z hz
    filter_upwards [continuous_fst.continuousAt.eventually (ha _ (hK hz).1)] with w hw
    change v w.1 * u w.2 - v w.1 * a w.1 * u w.2 = 0
    simp [hw]
  constructor
  · obtain ⟨_,T,ht,ex⟩ := hX
    refine Set.Subset.trans (bounded (L := X) b a ?_)
      (Set.prod_mono (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)
    intro u v
    have h₁ : T u = T (times a u) := by
      apply pair_ext
      intro w
      rw [pair_apply,pair_apply,← ht.1,← ht.1,cutIn u]
    have h₂ : T u = times a (T u) := by
      apply pair_ext
      intro w
      rw [pair_apply,pair_apply,shift,← ht.1,← ht.1,cutOut u w]
    rw [ex,ex,← h₁,h₂]
    exact (hb v (T u)).2
  · obtain ⟨_,T,ht,ey⟩ := hY
    refine Set.Subset.trans (bounded (L := Y) a c ?_)
      (Set.prod_mono Set.subset_union_left (Set.subset_union_right.trans Set.subset_union_right))
    intro u v
    have he : times a (T u) = times a (T (times c u)) := by
      apply pair_ext
      intro w
      rw [pair_apply,pair_apply,shift,shift,← ht.1,← ht.1]
      exact (hc' u w).1
    rw [ey,ey,cutOut (T u) v,cutIn (T u),he,← cutIn]

end JointExpansions.AN19.SquareProductSupport
