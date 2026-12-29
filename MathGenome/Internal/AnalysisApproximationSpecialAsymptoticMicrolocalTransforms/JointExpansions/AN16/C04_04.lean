import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C04_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.TiltMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MollifiedProjections
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open JointExpansions.AN19 MeasureTheory Set Filter Metric
open JointAnalysis.AN11 (compactExtension compactExtension_spec regularize)
open scoped Pointwise Topology
namespace JointExpansions.AN16.C04_04
open ProjectionFamily MollifiedProjections
variable {n : ℕ}

private lemma continuousR (hn : 2 ≤ n) {f : E n → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (ω : Direction n) :
    Continuous (R f ω) := by
  obtain ⟨t,U,cover,H⟩ := (C05_01.uniformData hn (hc.toSchwartzMap hf)).1
  obtain ⟨c,ht,hu⟩ := cover ω
  obtain ⟨_,_,hp,hs,_⟩ := H c ht
  let e := stereographic (norm_eq_of_mem_sphere c)
  have hw : angularParam c (e ω) = ω :=
    e.left_inv (fun (he : ω = c) => hp (by subst ω; exact subset_closure hu))
  have hx : e ω ∈ angularParam c ⁻¹' closure (U c) := by
    rw [mem_preimage, hw]
    exact subset_closure hu
  rw [← hw]
  apply continuous_iff_continuousAt.mpr
  intro s
  exact (hs _ hx s).continuousAt.comp
    (show ContinuousAt (fun y : ℝ => (e ω,y)) s by fun_prop)

private lemma smoothSupport (hn : 2 ≤ n) {f : E n → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    {F : Dist n} {b : IsCompact (relativeSupport F)} (hF : Represents f F b)
    {B : Direction n → Dist 1} (hb : Data F b B) (ω : Direction n)
    {I : Set ℝ} (hi : IsClosed I) (hs : relativeSupport (B ω) ⊆ line '' I) :
    tsupport (R f ω) ⊆ I := by
  obtain ⟨G,a,hG,hreg⟩ := ProjectionFamily.regular f hf hc
  have he : G = F := by
    apply DFunLike.ext
    intro φ
    exact ((compactExtension_spec G a).1 φ).symm.trans ((hG _).trans
      ((hF (P102.U4.testToSmooth ℂ φ)).symm.trans ((compactExtension_spec F b).1 φ)))
  subst G
  obtain ⟨k,_⟩ := hb ω
  have hr := continuousR hn hf hc ω
  have hz : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Iᶜ → R f ω s = 0 := by
    apply hi.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hr.locallyIntegrable.locallyIntegrableOn _)
    intro g hg _ hgs
    let p : E 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let u : Smooth 1 := ⟨fun x => (g (p x) : ℂ),
      (Complex.ofRealCLM.contDiff.comp (hg.comp p.contDiff)).contDiffOn,
      fun _ hx => (hx trivial).elim⟩
    refine Eq.trans ?_ ((hreg B hb ω k u).symm.trans ?_)
    · apply integral_congr_ae
      filter_upwards [] with s
      rw [Complex.real_smul, mul_comm]
      rfl
    obtain ⟨χ,hχ⟩ := P102.U4.exists_supportCutoff (B ω) k
    refine ((compactExtension_spec _ k).2.2 χ hχ u).trans ?_
    refine (P102.U4.supportLocality 1 ℂ ⊤ (B ω) _ 0 (p ⁻¹' (tsupport g)ᶜ)
      ((isClosed_tsupport g).isOpen_compl.preimage p.continuous) ?_ ?_).trans (map_zero _)
    · intro x hx
      obtain ⟨s,hsi,rfl⟩ := hs hx
      exact fun ht => hgs ht hsi
    · intro x hx
      change (g (p x) : ℂ) * χ x = 0
      rw [image_eq_zero_of_notMem_tsupport (show p x ∉ tsupport g from hx)]
      simp
  have heq : EqOn (R f ω) 0 Iᶜ :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hi.isOpen_compl.measurableSet).mpr hz)
      hi.isOpen_compl hr.continuousOn continuous_const.continuousOn
  refine closure_minimal ?_ hi
  intro x hx
  by_contra h
  exact hx (heq h)

theorem radonSupport : Expected.radonSupport := by
  intro n hn K hk T h D hd
  constructor
  · intro ht ω
    obtain ⟨_,hs,_⟩ := hd ω
    rw [← ConvexSeparation.projectionImage hk]
    intro s hD
    obtain ⟨x,hx,rfl⟩ := hs hD
    exact ⟨_,⟨x,ht hx,rfl⟩,rfl⟩
  intro H
  obtain ⟨ρ,_,_,_,hlim,hm⟩ := mollify T h
  have hzero (ε : ℝ) (he : 0 < ε) :
      ∀ x, x ∉ K + closedBall (0 : E n) ε → regularize T ρ ε x = 0 := by
    obtain ⟨_,_,hf,_,hc,S,F,a,b,_,hF,hs⟩ := hm ε he
    obtain ⟨Q,hq,_⟩ := ProjectionFamily.family S a
    obtain ⟨B,hb,_⟩ := ProjectionFamily.family F b
    have hk' : IsSupportSet (K + closedBall 0 ε) :=
      ⟨hk.1.add (nonempty_closedBall.mpr he.le), hk.2.1.add (isCompact_closedBall _ _),
        hk.2.2.add (convex_closedBall _ _)⟩
    apply TiltMoments.support hn hk' _ hf hc
    intro ω
    exact smoothSupport hn hf hc hF hb ω isClosed_Icc ((hs D Q B hd hq hb ω).2.2 K hk (H ω))
  intro x hx
  by_contra hnK
  refine P102.U4.notMem_relativeSupport_of_vanishes T hk.2.1.isClosed.isOpen_compl
    (subset_univ _) ?_ hnK hx
  intro φ hφ
  obtain ⟨δ,hδ,hs⟩ := hk.2.1.exists_cthickening_subset_open
    (isClosed_tsupport φ).isOpen_compl (fun y hy hz => hφ hz hy)
  refine tendsto_nhds_unique_of_eventuallyEq (hlim φ) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with ε he hε
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  by_cases hy : y ∈ tsupport φ
  · apply mul_eq_zero_of_left
    apply hzero ε he
    rintro ⟨z,hz,w,hw,rfl⟩
    apply hs (mem_cthickening_of_dist_le (z+w) z δ K hz _) hy
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hw).trans (le_of_lt hε)
  · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)

end JointExpansions.AN16.C04_04
