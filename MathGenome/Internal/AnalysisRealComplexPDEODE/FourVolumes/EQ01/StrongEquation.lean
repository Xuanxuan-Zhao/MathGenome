import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.StrongEquation
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.OperatorForm
import MathGenome.Internal.LinearPDE.P201.Heat.ImprovedEnergy

noncomputable section
namespace FourVolumes.EQ01.StrongEquation
open MeasureTheory Forms Triple OperatorForm
open ExpandedFA.Evolution HilbertTripleSpec HilbertTripleTraceSpec
open P201.Heat MildEnergyAgreement ImprovedEnergy
universe v w
variable {V : Type v} {H : Type w}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : Triple.HilbertTriple ℝ V H) (a : Form ℝ V V) (ha : SymmetricCoercive a)

def data : CoerciveForm V H := ⟨i.val, i.property.1, i.property.2, a, ha.1, ha.2⟩

theorem pivot_eq (h : H) : pivotValue (triple (data i a ha)) h = j i h := by
  ext v
  rw [show pivotValue _ h v = _ from pivotInjection_apply (triple (data i a ha)) h v,
    real_inner_comm]
  rfl

theorem graph_eq : (data i a ha).operator.graph = (part i a).graph := by
  ext ⟨x,h⟩
  rw [CoerciveForm.mem_graph, mem_part_graph]
  exact exists_congr fun v => and_congr_right fun _ =>
    ⟨fun e => ContinuousLinearMap.ext e, fun e w => DFunLike.congr_fun e w⟩

/- The resolvent parametrizes the graph continuously, with inverse addition. -/
include ha in
theorem graph_param :
    ∃ L : H →L[ℝ] (part i a).graph, ∀ x y : H, (x,y) ∈ (part i a).graph →
      (L (x+y)).val = (x,y) := by
  obtain ⟨_, _, _, K, _, hK, _⟩ := (data i a ha).representation
  let R := i.val.comp K
  let L := R.prod (ContinuousLinearMap.id ℝ H - R)
  have hL (h : H) : L h ∈ (part i a).graph := by
    rw [← graph_eq i a ha]
    exact (hK (R h) h).mpr rfl
  refine ⟨L.codRestrict _ hL, fun x y h => ?_⟩
  rw [← graph_eq i a ha] at h
  have hx : R (x+y) = x := (hK x (x+y)).mp (by rw [add_sub_cancel_left]; exact h)
  change (R (x+y), x+y - R (x+y)) = (x,y)
  rw [hx, add_sub_cancel_left]

include ha in
theorem graph_closed : IsClosed ((part i a).graph : Set (H × H)) := by
  obtain ⟨L, hL⟩ := graph_param i a ha
  have he : ((part i a).graph : Set (H × H)) =
      {p : H × H | (L (p.1 + p.2)).val = p} := by
    ext p
    exact ⟨hL p.1 p.2, fun h => (show (L (p.1 + p.2)).val = p from h) ▸
      (L (p.1 + p.2)).property⟩
  rw [he]
  exact isClosed_eq (continuous_subtype_val.comp
    (L.continuous.comp (continuous_fst.add continuous_snd))) continuous_id

theorem strongEquation : Spec.strongEquationType.{v,w} := by
  intro V H _ _ _ _ _ _ i a ha T x f hf p hp
  obtain ⟨hd, he, r, ⟨hc, hr⟩, h0⟩ := hp
  let d := data i a ha
  let F := hf.toLp f
  let c : TraceCurve H T.val := ⟨_, hc.domRestrict⟩
  have rep : Represents (triple d) T.val p.ofLp.1 c := by
    filter_upwards [hr, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ))
      (b := T.val))] with t ht hi
    rw [extendCurve, dite_eq_left (Set.Ioo_subset_Icc_self hi)]
    exact ht
  have hder : tripleDerivativeValue (triple d) T.val p.ofLp.1 p.ofLp.2 := by
    change derivativeValue T.val (fun t => pivotValue (triple (data i a ha))
      (i.val (p.ofLp.1 t))) p.ofLp.2
    simp only [pivot_eq]
    exact ⟨hd.1, hd.2.1, fun φ hφ => neg_eq_iff_eq_neg.mp (hd.2.2 φ hφ)⟩
  let z : EnergySolution d T.val T.property.le (d.j x) F :=
    { value := p.ofLp.1
      derivative := p.ofLp.2
      curve := c
      represents := rep
      has_derivative := hder
      equation := by
        filter_upwards [he, hf.coeFn_toLp] with t ht hft
        change p.ofLp.2 t = pivotValue (triple (data i a ha)) (hf.toLp f t) - d.a (p.ofLp.1 t)
        rw [hft]
        apply eq_sub_of_add_eq
        exact ht.trans (pivot_eq i a ha _).symm
      initial := h0 }
  obtain ⟨α, hα, hb⟩ := ha.2
  obtain ⟨_, _, improve⟩ := improved_energy.{v,w} ‖d.a‖ α (norm_nonneg d.a) hα
  obtain ⟨s, _⟩ := improve d le_rfl hb T.val T.property x F z
  let u := fun t => i.val (p.ofLp.1 t)
  have hu : MemLp u 2 (Time.timeMeasure T) := i.val.comp_memLp p.ofLp.1
  have hs : derivativeValue T.val u s.velocity :=
    (hasTimeDerivative_congr T.val _ u _ _ z.represents Filter.EventuallyEq.rfl).mp s.has_derivative
  have hv : Time.HasTimeDeriv T u s.velocity :=
    ⟨hs.1, hs.2.1, fun φ hφ => neg_eq_iff_eq_neg.mpr (hs.2.2 φ hφ)⟩
  obtain ⟨L, hL⟩ := graph_param i a ha
  let q := fun t => L (u t + s.operatorValue t)
  have hq : MemLp q 2 (Time.timeMeasure T) := L.comp_memLp' (hu.add (Lp.memLp s.operatorValue))
  refine ⟨⟨hu, s.velocity, Lp.memLp _, hv⟩, s.velocity, q, Lp.memLp _, hq, hv, ?_⟩
  filter_upwards [s.graph, s.equation, s.derivative_eq, z.represents, hf.coeFn_toLp]
    with t hg heq hdt hrt hft
  have hm : (u t, s.operatorValue t) ∈ (part i a).graph := by
    rw [← graph_eq i a ha]
    rw [hrt] at hg
    exact hg
  change (L (u t + s.operatorValue t)).val.1 = _ ∧ _ ∧
    _ + (L (u t + s.operatorValue t)).val.2 = _
  rw [hL _ _ hm]
  exact ⟨rfl, hdt.trans (pivot_eq i a ha _), heq.trans hft⟩

end FourVolumes.EQ01.StrongEquation
