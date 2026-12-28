import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_RELAXATION
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.AffineRecovery
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_QC_SUFFICIENT
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_CELL_ENVELOPE
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.AffineRecovery
open Filter MeasureTheory VariationalNotes.Sobolev
open VariationalNotes.Sobolev.QuasiconvexTest
open scoped Topology
namespace FourVolumeAnalysis.AN17
namespace Relaxation
open private growth_integral from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.StrongIntegral

private lemma affineMap {m n : ℕ} (p : Exponent) (A : Gradient m n) (c : State m) :
    ∃ b : W1p (unitCube n) m p,
      value (unitCube n) m p b =ᵐ[domainMeasure (unitCube n)]
        (fun x => AffineComparison.linearPart A x + c) ∧
      gradient (unitCube n) m p b =ᵐ[domainMeasure (unitCube n)] (fun _ => A) := by
  obtain ⟨b,hb,hd⟩ := smooth_sobolev_class _ (unitCube_bounded n) p
    (fun x => matrixMap A x + c) ((matrixMap A).contDiff.add contDiff_const)
  refine ⟨b,hb,hd.trans (Eventually.of_forall fun x => ?_)⟩
  change MinorDivergence.classicalGradient (fun y => matrixMap A y + c) x = A
  refine Eq.trans ?_ (classicalGradient_matrixMap A x)
  apply PiLp.ext
  intro ij
  simp only [MinorDivergence.classicalGradient, WithLp.ofLp_toLp, PiLp.add_apply,
    fderiv_add_const]

private lemma energyBounds {m n : ℕ} {p : Exponent} {α C : ℝ}
    {f : Gradient m n → ℝ} [NeZero m] [NeZero n]
    (hf : CellSpecs.growth f p.real α C)
    (Y : VariationalNotes.Sobolev.GradientLp (unitCube n) m p) :
    Integrable (fun x => f (Y x)) (domainMeasure (unitCube n)) ∧
    ∀ A, -C ≤ f A ∧ f A ≤ C * (1 + ‖A‖ ^ p.real) := by
  let : IsFiniteMeasure (domainMeasure (unitCube n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (unitCube_bounded n).measure_lt_top⟩
  have hl (A) : -C ≤ f A := by
    linarith [(hf.2.2.2 A).1, mul_nonneg hf.2.1.le (Real.rpow_nonneg (norm_nonneg A) p.real)]
  refine ⟨?_, fun A => ⟨hl A, (hf.2.2.2 A).2⟩⟩
  apply (growth_integral hf.1 |C| (μ := domainMeasure (unitCube n)) (m := m) (d := n) Y).1.mono
    (hf.2.2.1.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y))
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (le_abs_self _)
  · exact le_trans (neg_le_neg ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C)
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))))) (hl _)
  · exact (hf.2.2.2 _).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

private lemma extendedLower {a : ℝ} {u : ℕ → ℝ}
    (h : ∀ r < a, ∀ᶠ j in atTop, r < u j) :
    (a : EReal) ≤ liminf (fun j => (u j : EReal)) atTop := by
  by_contra! hn
  obtain ⟨r,hr,ha⟩ := EReal.exists_between_coe_real hn
  exact hr.not_ge (le_liminf_of_le (by isBoundedDefault)
    ((h r (EReal.coe_lt_coe_iff.mp ha)).mono fun j hj => EReal.coe_le_coe_iff.mpr hj.le))

end Relaxation
open Relaxation

set_option maxHeartbeats 800000 in
theorem relaxation_conditional (recover : AffineRecoverySpecs.affineRecovery) :
    RelaxationSpecs.relaxation := by
  intro m n _ _ p α C f hf Q μ D F R A
  refine ⟨affineMap p A, ?_⟩
  intro b hb K seq lsc
  let q := CellSpecs.value f
  obtain ⟨hc,hg,hqc,hqf,_⟩ := cellEnvelope hf
  have hq : CellSpecs.growth q p.real α C := ⟨hf.1,hf.2.1,hc,hg⟩
  have fi (u : W1p Q m p) := (energyBounds hf (D u)).1
  have qi (u : W1p Q m p) := (energyBounds hq (D u)).1
  have leF (u : W1p Q m p) : R u ≤ F u :=
    integral_mono (qi u) (fi u) fun x => hqf (D u x)
  have bound := (energyBounds hq (D b)).2
  have lower (u : W1p Q m p) (v : ℕ → W1p Q m p) (hw : WeaklyConverges v u) :
      ∀ r < R u, ∀ᶠ j in atTop, r < R (v j) := by
    have h : R u ≤ liminf (fun j => R (v j)) atTop :=
      quasiconvex_sufficient Q (unitCube_bounded n) p hf.1 q hc hqc C bound v u
        ((weakTendsto_iff v u).mpr hw)
    intro r hr
    refine eventually_lt_of_lt_liminf (hr.trans_le h) ?_
    apply isBoundedUnder_of_eventually_ge (a := ∫ _ : Domain n, -C ∂μ)
    let : IsFiniteMeasure μ :=
      ⟨by unfold μ domainMeasure; rw [Measure.restrict_apply_univ]; exact (unitCube_bounded n).measure_lt_top⟩
    exact Eventually.of_forall fun j =>
      integral_mono (integrable_const _) (qi (v j)) fun x => (bound _).1
  have recov (u) (hu : u ∈ K) :
      ∃ v, seq v u ∧ Tendsto (fun j => F (v j)) atTop (𝓝 (R u)) := by
    obtain ⟨v,hv,hw,_,_,_,ht⟩ := recover hf A b u hb hu
    refine ⟨v,⟨hv,hw⟩,tendsto_order.mpr ⟨?_,ht⟩⟩
    intro r hr
    exact (lower u v hw r hr).mono fun j hj => hj.trans_le (leF _)
  refine ⟨fun u _ => ⟨fi u, qi u, leF u⟩, fun u _ v hv =>
    extendedLower (lower u v hv.2), ?_, ?_⟩
  · intro G hG hminor u hu
    obtain ⟨v,hv,ht⟩ := recov u hu
    exact (hG u hu v hv).trans ((liminf_le_liminf
      (Eventually.of_forall fun j => hminor (v j) (hv.1 j))).trans
      (EReal.tendsto_coe.mpr ht).liminf_eq.le)
  · intro u hu
    refine ⟨⟨?_,?_⟩, recov u hu⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact extendedLower fun r hr =>
        (lower u v hv.2 r hr).mono fun j hj => hj.trans_le (leF _)
    · intro t ht
      obtain ⟨v,hv,hl⟩ := recov u hu
      exact ht ⟨v,hv,(EReal.tendsto_coe.mpr hl).liminf_eq⟩

end FourVolumeAnalysis.AN17

theorem _root_.«FourVolumeAnalysis».«AN17».«relaxation» : _root_.«FourVolumeAnalysis».«AN17».«RelaxationSpecs».«relaxation» :=
  @_root_.«FourVolumeAnalysis».«AN17».«relaxation_conditional» (@_root_.«FourVolumeAnalysis».«AN17».«affineRecovery»)
