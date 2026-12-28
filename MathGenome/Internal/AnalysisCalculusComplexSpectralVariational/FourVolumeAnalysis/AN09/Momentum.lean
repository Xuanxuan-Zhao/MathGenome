import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Momentum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IntervalAC
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.IntervalDerivativeExtensions

noncomputable section
open Set MeasureTheory ExpandedFA.Unbounded ExpandedFA.Unbounded.IntervalDerivative
open ExpandedFA.Sobolev ExpandedFA.Sobolev.OneDimensional
open HilbertAdjointSpec SymmetryAndDeficienciesSpec
namespace FourVolumeAnalysis.AN09.Momentum

private lemma phaseClosed (z : ℂ) (hz : ‖z‖ = 1) : (phaseOperator z).IsClosed := by
  rw [← phase_adjoint_equality z hz]
  exact LinearPMap.adjoint_isClosed (phase_dense z)

private lemma endpoint (u : H1) (z : ℂ)
    (h : (baseLp u, (-Complex.I) • derivativeLp u) ∈ (phaseOperator z).graph) :
    traceMap u 1 = z * traceMap u 0 := by
  obtain ⟨hu, _⟩ := (mem_graph_iff _ _).mp h
  obtain ⟨v, hv, he⟩ := (phase_domain z _).mp hu
  have : v = u := baseMap_injective hv
  subst v
  exact (boundaryCondition_iff z u).mp he

private lemma closedMinimal : minimal.IsClosed := by
  have he : (minimal.graph : Set (L2 × L2)) =
      ((phaseOperator 1).graph : Set (L2 × L2)) ∩ ((phaseOperator (-1)).graph : Set (L2 × L2)) := by
    ext ⟨v,w⟩
    constructor
    · exact fun h => ⟨LinearPMap.le_graph_of_le (phase_extension 1) h,
        LinearPMap.le_graph_of_le (phase_extension (-1)) h⟩
    rintro ⟨hp, hm⟩
    obtain ⟨u,rfl,rfl⟩ := pair_of_graph (T := phaseOperator 1) LinearPMap.domRestrict_le hp
    have ha := endpoint u 1 hp
    have hb := endpoint u (-1) hm
    obtain ⟨f,hf⟩ := representative_existence ℂ interval ordConnected_Ioo 2 u
    apply minimal_graph_mem
    apply (Trace.interval_zeroSpace_iff_endpoints (by norm_num) zero_lt_one u f hf).mpr
    rw [← (trace_rep u f hf).1, ← (trace_rep u f hf).2]
    constructor
    · linear_combination (hb - ha) / 2
    · linear_combination (ha + hb) / 2
  change IsClosed (minimal.graph : Set (L2 × L2))
  rw [he]
  exact IsClosed.inter (phaseClosed 1 (by simp)) (phaseClosed (-1) (by simp))

theorem properties : MomentumSpec.properties := by
  refine ⟨closedMinimal, dense_domain, ⟨dense_domain, ?_⟩, adjoint_equality, graphs⟩
  rw [adjoint_equality]
  apply LinearPMap.le_of_le_graph
  rw [graphs.1, graphs.2]
  exact minimalGraph_le

private abbrev μ := volume.restrict (Ioo (0 : ℝ) 1)
private def E (a : ℂ) (t : ℝ) := Complex.exp (a * t)

private lemma diffE (a : ℂ) (t : ℝ) : HasDerivAt (E a) (a * E a t) t := by
  simpa [E, mul_comm] using! ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a).cexp

private lemma smoothE (a : ℂ) : ContDiff ℝ 1 (E a) := by
  unfold E
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private lemma memE (a : ℂ) : MemLp (E a) 2 μ := by
  have h := (smoothE a).continuous
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) h.continuousOn
  apply MemLp.of_bound h.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hC t (Ioo_subset_Icc_self ht)

private lemma smulRep {x : L2} {f : ℝ → ℂ} (a : ℂ) (hx : lineFunction x =ᵐ[μ] f) :
    lineFunction (a • x) =ᵐ[μ] fun t => a * f t := by
  apply represents_lineFunction_ae
  filter_upwards [Lp.coeFn_smul a x, represents_of_lineFunction_ae x hx] with z hz he
  rw [hz, Pi.smul_apply, he, smul_eq_mul]

private lemma lineExt {x y : L2} {f : ℝ → ℂ} (hx : lineFunction x =ᵐ[μ] f)
    (hy : lineFunction y =ᵐ[μ] f) : x = y :=
  Lp.ext ((represents_of_lineFunction_ae x hx).trans (represents_of_lineFunction_ae y hy).symm)

private lemma eigen (a : ℂ) (x : L2) :
    x ∈ deficiencySpaceValue minimal (-Complex.I * a) ↔
      ∃ u : H1, baseLp u = x ∧ derivativeLp u = a • x := by
  unfold deficiencySpaceValue
  rw [adjoint_equality]
  constructor
  · intro hx
    obtain ⟨y,hxy,hy⟩ := LinearPMap.mem_ker_iff.mp hx
    subst x
    change (-Complex.I * a) • (y : L2) - maximal y = 0 at hy
    obtain ⟨u,hu⟩ := (show (y : L2) ∈ baseMap.range by rw [← domains.2]; exact y.property)
    change baseLp u = (y : L2) at hu
    refine ⟨u,hu,?_⟩
    have h : maximal y = (-Complex.I) • derivativeLp u := by
      have hd : baseLp u ∈ maximal.domain := hu.symm ▸ y.property
      have he : y = (⟨baseLp u,hd⟩ : maximal.domain) := Subtype.ext hu.symm
      exact (congrArg maximal he).trans (maximal_apply u hd)
    rw [h, mul_smul] at hy
    exact (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) (sub_eq_zero.mp hy)).symm
  · rintro ⟨u,rfl,hu⟩
    have hd : baseLp u ∈ maximal.domain := by rw [domains.2]; exact ⟨u,rfl⟩
    apply LinearPMap.mem_ker_iff.mpr
    refine ⟨⟨baseLp u,hd⟩,rfl,?_⟩
    change (-Complex.I * a) • baseLp u - maximal ⟨baseLp u,hd⟩ = 0
    rw [maximal_apply, hu, mul_smul, sub_self]

private lemma solve (a : ℂ) (f : ℝ → ℂ) (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hd : ∀ᵐ t ∂μ, HasDerivAt f (a * f t) t) :
    ∃ c : ℂ, f =ᵐ[μ] fun t => c * E a t := by
  have hac : AbsolutelyContinuousOnInterval (fun t => E (-a) t * f t) 0 1 :=
    (smoothE (-a)).contDiffOn.absolutelyContinuousOnInterval.smul hf
  have hz : ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) 1 →
      HasDerivAt (fun t => E (-a) t * f t) 0 t := by
    have he := interval_closure_ae_eq (I := interval) ordConnected_Ioo
    rw [closure_interval] at he
    filter_upwards [he, (ae_restrict_iff' measurableSet_Ioo).mp hd] with t heq ht hti
    have hti' : t ∈ (interval : Set ℝ) := by
      rw [← show (t ∈ Icc (0 : ℝ) 1) = (t ∈ (interval : Set ℝ)) from heq]
      simpa only [uIcc_of_le zero_le_one] using hti
    have h := (diffE (-a) t).mul (ht hti')
    rw [show -a * E (-a) t * f t + E (-a) t * (a * f t) = 0 by ring] at h
    exact h
  obtain ⟨c,hc⟩ := hac.const_of_ae_hasDerivAt_zero hz
  refine ⟨c, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h := hc t (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht)
  change E (-a) t * f t = c at h
  rw [← h, mul_comm (E (-a) t), mul_assoc]
  simp [E, ← Complex.exp_add]

private lemma line (a : ℂ) :
    ∃ p : L2, lineFunction p =ᵐ[μ] E a ∧
      deficiencySpaceValue minimal (-Complex.I * a) = Submodule.span ℂ {p} := by
  have hm := (memE a).comp_measurePreserving (coordinate_measurePreserving interval)
  let p : L2 := hm.toLp _
  have hp : lineFunction p =ᵐ[μ] E a := represents_lineFunction_ae p hm.coeFn_toLp
  refine ⟨p,hp,le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨u,rfl,hu⟩ := (eigen a x).mp hx
    obtain ⟨f,hf,hac,_,hd⟩ := IntervalAC.forward u
    rw [hu] at hd
    have hd' : ∀ᵐ t ∂μ, HasDerivAt f (a * f t) t := by
      filter_upwards [hd, smulRep a hf] with t ht he
      rw [← show lineFunction (a • baseLp u) t = a * f t from he]
      exact ht
    obtain ⟨c,hc⟩ := solve a f hac hd'
    exact Submodule.mem_span_singleton.mpr ⟨c,lineExt (smulRep c hp) (hf.trans hc)⟩
  · apply Submodule.span_le.mpr
    rintro x (rfl : x = p)
    have he : deriv (E a) = fun t => a * E a t := funext fun t => (diffE a t).deriv
    have hd : MemLp (deriv (E a)) 2 μ := by
      rw [he]
      exact (memE a).const_smul a
    obtain ⟨u,hu,hder⟩ := IntervalAC.converse p (E a) hp
      (smoothE a).contDiffOn.absolutelyContinuousOnInterval hd
    rw [he] at hder
    exact (eigen a _).mpr ⟨u,hu,lineExt hder.symm (smulRep a hp)⟩

theorem lines : MomentumSpec.lines := by
  obtain ⟨p,hp,ep⟩ := line (-1)
  obtain ⟨m,hm,em⟩ := line 1
  rw [neg_mul_neg, mul_one] at ep
  rw [mul_one] at em
  unfold E at hp hm
  exact ⟨p,m,by simpa only [neg_one_mul, one_mul] using hp,by simpa only [neg_one_mul, one_mul] using hm,ep,em⟩

end FourVolumeAnalysis.AN09.Momentum
