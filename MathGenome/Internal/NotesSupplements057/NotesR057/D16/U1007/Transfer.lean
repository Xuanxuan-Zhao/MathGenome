import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1007.Transfer
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1007.Restriction

open MeasureTheory
open ExpandedFA.IntegralOperators.MercerExpansion.Spec
open ExpandedFA.IntegralOperators.ContinuousTraceDiagonal
universe u

namespace NotesR057.D16.U1007

/-- R057-D16-1007. Use the original continuous kernel in each section integral. -/
private lemma realOperator_ae {Q : Type u} [MetricSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [IsFiniteMeasure μ]
    (k : C(Q × Q, ℝ)) (f : Lp ℝ 2 μ) :
    (operator μ k f : Q → ℝ) =ᵐ[μ] fun x => ∫ y, k (x,y) * f y ∂μ := by
  have hk : MemLp k 2 (μ.prod μ) := k.memLp (μ.prod μ) ℝ
  have he : hk.toLp k = kernelLp μ k := by
    apply Lp.ext
    exact hk.coeFn_toLp.trans
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (μ.prod μ) k).symm
  have h := ExpandedFA.PartV.L2Kernel.kernel_representative_formula μ μ k f hk (Lp.memLp f)
  rw [he, Lp.toLp_coeFn] at h
  exact h

/-- R057-D16-1007. Restriction preserves the real kernel operator and its trace. -/
theorem realSupportTransfer : Spec.RealSupportTransfer.{u} := by
  intro Q _ _ _ _ μ _
  obtain ⟨hpos, U, hU⟩ := realSupportRestriction Q μ
  refine ⟨hpos, U, hU, ?_⟩
  intro k
  letI : CompactSpace μ.support := isCompact_iff_compactSpace.mp μ.isClosed_support.isCompact
  let ν : Measure μ.support := μ.comap Subtype.val
  let kS : C(μ.support × μ.support, ℝ) :=
    k.comp ⟨fun p => (p.1.val, p.2.val),
      continuous_subtype_val.prodMap continuous_subtype_val⟩
  let A := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hp := support_measurePreserving μ
  have hi := MeasurableEmbedding.subtype_coe μ.isClosed_support.measurableSet
  have intertwine : A.comp (operator μ k) = (operator ν kS).comp A := by
    ext1 f
    apply Lp.ext
    have hm := hp.quasiMeasurePreserving.ae_eq_comp (realOperator_ae μ k f)
    filter_upwards [hU (operator μ k f), hm, realOperator_ae ν kS (U f)] with s hs hsec ht
    change U (operator μ k f) s = operator ν kS (U f) s
    simp only [Function.comp_apply] at hsec
    rw [hs, hsec, ht]
    refine (hp.integral_comp hi (fun y => k (s.val,y) * f y)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [hU f] with t h
    exact congrArg (fun a => k (s.val,t.val) * a) h.symm
  exact ⟨intertwine, (hp.integral_comp hi (fun x => k (x,x))).symm,
    fun h => trace_of_unitary_intertwining U _ _ h intertwine⟩

end NotesR057.D16.U1007
