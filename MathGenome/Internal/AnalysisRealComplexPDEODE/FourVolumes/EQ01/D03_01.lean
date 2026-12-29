import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C05_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpatialTrace
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HeatEdgeExample

noncomputable section
namespace FourVolumes.EQ01.D03_01
open Set P201Specs P201Specs.Heat.WeakDirichlet
open ExpandedFA.Evolution.HilbertTripleSpec
open MeasureTheory hiding Lp
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

theorem realHeat : Spec.realHeat := by
  intro m Ω hΩ T hT g
  obtain ⟨_, _, _, _, _, _, solve⟩ := C05_05.forcedHeat m Ω hΩ T hT
  obtain ⟨z, hz, _⟩ := solve 0 g
  exact ⟨z, hz⟩

private lemma recombine {n : ℕ} (Ω : Domain n) (g : Lp ℂ Ω 2) :
    Spec.combine (Ω := Ω) (Complex.reCLM.compLp g) (Complex.imCLM.compLp g) = g := by
  let a := Complex.reCLM.compLp g
  let b := Complex.imCLM.compLp g
  apply MeasureTheory.Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_add (Complex.ofRealCLM.compLp a)
      (Complex.I • Complex.ofRealCLM.compLp b),
    MeasureTheory.Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp b),
    Complex.ofRealCLM.coeFn_compLp a, Complex.ofRealCLM.coeFn_compLp b,
    Complex.reCLM.coeFn_compLp g, Complex.imCLM.coeFn_compLp g] with x hx hs ha hb hr hi
  unfold Spec.combine
  unfold a b at *
  rw [hx, Pi.add_apply, hs, Pi.smul_apply, ha, hb, hr, hi]
  simp [smul_eq_mul, mul_comm Complex.I]

theorem complexHeat : Spec.complexHeat := by
  intro m Ω hΩ T hT g
  obtain ⟨a, _⟩ := realHeat m Ω hΩ T hT (Complex.reCLM.compLp g)
  obtain ⟨b, _⟩ := realHeat m Ω hΩ T hT (Complex.imCLM.compLp g)
  let E := Complex.ofRealCLM.compLpL 2 (domainMeasure Ω)
  let r : C(Icc 0 T, Lp ℂ Ω 2) :=
    ⟨fun t => E (a.curve t) + Complex.I • E (b.curve t), by fun_prop⟩
  let F := P201.SobolevScalars.mapH10 Complex.ofRealCLM Ω
  let u := F.compLp a.value + Complex.I • F.compLp b.value
  refine ⟨a, b, u, r, fun _ => rfl, ?_, ?_, ?_⟩
  · change Spec.combine (Ω := Ω) (a.curve _) (b.curve _) = g
    rw [a.initial, b.initial]
    exact recombine Ω g
  · have ht : ∀ᵐ t ∂timeMeasureValue T, t ∈ Ioo 0 T :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [ht, a.represents, b.represents,
      MeasureTheory.Lp.coeFn_add (F.compLp a.value) (Complex.I • F.compLp b.value),
      MeasureTheory.Lp.coeFn_smul Complex.I (F.compLp b.value),
      F.coeFn_compLp a.value, F.coeFn_compLp b.value] with t ht ha hb h1 h2 h3 h4
    have hc := Ioo_subset_Icc_self ht
    simp only [ExpandedFA.Evolution.HilbertTripleTraceSpec.extendCurve, dif_pos hc] at ha hb ⊢
    unfold u
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, map_add, map_smul]
    change Spec.combine (Ω := Ω) (a.curve ⟨t,hc⟩) (b.curve ⟨t,hc⟩) = _
    rw [ha, hb]
    rfl
  · filter_upwards [a.equation, b.equation,
      MeasureTheory.Lp.coeFn_zero (Hminus1 ℝ Ω) 2 (timeMeasureValue T)] with t ha hb hz
    rw [hz] at ha hb
    intro v w
    have av := ha v
    have aw := ha w
    have bv := hb v
    have bw := hb w
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply] at av aw bv bw
    rw [eq_neg_of_add_eq_zero_left av, eq_neg_of_add_eq_zero_left aw,
      eq_neg_of_add_eq_zero_left bv, eq_neg_of_add_eq_zero_left bw]
    push_cast
    ring

theorem edge : Spec.edge := by
  intro X Y _ _ _ Ω T hT u g h hu hg hh bottom side x hx
  have bot : EqOn (fun y => u (y,0)) g Ω := fun y hy => bottom y hy
  have cb : ContinuousOn (fun y => u (y,0)) (closure Ω) :=
    hu.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy => ⟨hy, le_rfl, hT.le⟩)
  have cs : ContinuousOn (fun t => u (x,t)) (Icc 0 T) :=
    hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx.1, ht⟩)
  have ch : ContinuousOn (fun t => h (x,t)) (Icc 0 T) :=
    hh.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx, ht⟩)
  have lat : EqOn (fun t => u (x,t)) (fun t => h (x,t)) (Ioo 0 T) :=
    fun t ht => side x hx t ht
  exact (bot.of_subset_closure cb hg subset_closure Subset.rfl hx.1).symm.trans
    (lat.of_subset_closure cs ch Ioo_subset_Icc_self (closure_Ioo hT.ne).symm.subset
      ⟨le_rfl, hT.le⟩)

private lemma compatibility {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (tr : V →L[ℝ] B) : Spec.Compatible tr := by
  intro T hT u g h hu hg hh he
  have hc : ContinuousOn (fun t => tr (u t)) (Icc 0 T) := tr.continuous.comp_continuousOn hu
  have eq := Measure.eqOn_Ioo_of_ae_eq volume he (hc.mono Ioo_subset_Icc_self)
    (hh.mono Ioo_subset_Icc_self)
  rw [← hg]
  exact eq.of_subset_closure hc hh Ioo_subset_Icc_self (closure_Ioo hT.ne).symm.subset
    ⟨le_rfl, hT.le⟩

theorem sobolevEdge : Spec.sobolevEdge := by
  intro m Ω h
  obtain ⟨tr, _, smooth, _, _, ker⟩ := SpatialTrace.realTrace.2.2.1 m Ω h
  obtain ⟨tc, L, ex⟩ := SpatialTrace.complexTrace m Ω h
  exact ⟨⟨tr, smooth, ker, compatibility tr⟩, ⟨tc, L, ex, compatibility tc⟩⟩

theorem intervalExample : Spec.intervalExample :=
  ⟨HeatEdgeExample.basis, HeatEdgeExample.uniform, HeatEdgeExample.solution,
    HeatEdgeExample.corners⟩

end FourVolumes.EQ01.D03_01
