import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.RealAutonomous
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.OperatorForm
import MathGenome.Internal.LinearPDE.P201.Heat.ParabolicForms

noncomputable section
namespace FourVolumes.EQ01.RealAutonomous
open Forms Triple MeasureTheory
open ExpandedFA.Evolution.HilbertTripleSpec ExpandedFA.Evolution.HilbertTripleTraceSpec
open ExpandedFA.Evolution.ParabolicGalerkinSpec
universe u v
variable {V : Type u} {H : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (T : {t : ℝ // 0 < t})

private def triple : ExpandedFA.Evolution.HilbertTriple V H := ⟨i.val, i.property.1, i.property.2⟩

private theorem deriv_iff (z : EnergyPair ℝ V T) :
    z ∈ energySpace i T ↔ tripleDerivativeValue (triple i) T.val z.ofLp.1 z.ofLp.2 := by
  have he : intoDualValue (triple i) = J i := by
    ext x y
    exact (ExpandedFA.Evolution.intoDual_apply (triple i) x y).trans (real_inner_comm _ _)
  unfold tripleDerivativeValue
  rw [he]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun φ hφ => neg_eq_iff_eq_neg.mp (h.2.2 φ hφ)⟩
  · intro h
    exact ⟨h.1, h.2.1, fun φ hφ => neg_eq_iff_eq_neg.mpr (h.2.2 φ hφ)⟩

private def curve (r : ℝ → H) (hr : ContinuousOn r (Set.Icc 0 T.val)) :
    TraceCurve H T.val := ⟨_, continuousOn_iff_continuous_restrict.mp hr⟩

private theorem represents_curve (z : EnergyPair ℝ V T) (r : ℝ → H)
    (hr : IsRepresentative i T z.ofLp.1 r) :
    Represents (triple i) T.val z.ofLp.1 (curve T r hr.1) := by
  have hm : ∀ᵐ t ∂Time.timeMeasure T, t ∈ Set.Ioo 0 T.val :=
    ae_restrict_mem measurableSet_Ioo
  change ∀ᵐ t ∂Time.timeMeasure T, extendCurve _ t = i.val (z.ofLp.1 t)
  filter_upwards [hm, hr.2] with t ht he
  rw [extendCurve, dif_pos (Set.Ioo_subset_Icc_self ht)]
  exact he

theorem timeTrace : Spec.timeTraceType.{u,v} := by
  intro V H _ _ _ _ _ _ i T
  obtain ⟨tr, rep, uniq, bound, _⟩ :=
    P201.Common.TimeTrace.time_trace (triple i) T.val T.property
  let convertPair : ↥(energySpace i T) → energySpaceValue (triple i) T.val :=
    fun z => ⟨z.val.ofLp, (deriv_iff i T _).mp z.property⟩
  refine ⟨fun z => tr (convertPair z), ?_, ?_, ?_⟩
  · intro z
    exact ⟨_, ⟨ExpandedFA.Evolution.extendCurve_continuousOn _, rep (convertPair z)⟩,
      ExpandedFA.Evolution.extendCurve_apply _⟩
  · intro z r hr t
    exact DFunLike.congr_fun (uniq (convertPair z) _ (represents_curve i T z.val r hr)) t
  · obtain ⟨K, hK, hb⟩ := bound
    exact ⟨K, hK, fun p q => hb (convertPair p) (convertPair q)⟩

private def constantForm (a : Coupling V V) : BilinearForms V := fun _ =>
  { toFun := fun x => (a x).toLinearMap
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

private theorem bounded (a : Coupling V V) (t : ℝ) :
    BoundedAt (constantForm a) ‖a‖ t := a.le_opNorm₂

private theorem operator_eq (a : Coupling V V) (t : ℝ) :
    formOperator (constantForm a) ‖a‖ t = a := by
  unfold formOperator
  rw [dif_pos (bounded a t)]
  ext
  rfl

theorem solvability : Spec.solvabilityType.{u,v} := by
  intro V H _ _ _ _ _ _ i T a ω α hα hc x f hf
  let A : Coupling V V := a
  obtain ⟨K, _, solve⟩ := P201.Heat.ParabolicForms.parabolic_forms.{u,v}.1
    T.val ‖A‖ α (max ω 0) T.property hα (le_max_right _ _)
  have ha : P201Specs.Heat.ParabolicForms.FormAssumptions (triple i) T.val
      (constantForm A) ‖A‖ α (max ω 0) := by
    refine ⟨?_, Filter.Eventually.of_forall fun t => ⟨bounded A t, ?_⟩⟩
    · intro y
      simp only [operator_eq]
      exact aestronglyMeasurable_const
    · intro y
      exact sub_le_iff_le_add.mpr ((hc y).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left ω 0)
          (sq_nonneg ‖i.val y‖)) _))
  let F : timeLpValue (StrongDual ℝ V) 2 T.val := hf.toLp f
  have hF : ∀ᵐ t ∂Time.timeMeasure T, F t = f t := hf.coeFn_toLp
  obtain ⟨z, _, _, unique⟩ := solve (triple i) (constantForm A) ha F x
  let p : EnergyPair ℝ V T := WithLp.toLp 2 (z.value, z.derivative)
  refine ⟨p, ⟨(deriv_iff i T p).mpr z.has_derivative, ?_, ?_⟩, ?_⟩
  · have he : ∀ᵐ t ∂Time.timeMeasure T,
        z.derivative t = F t - formOperator (constantForm A) ‖A‖ t (z.value t) := z.equation
    filter_upwards [he, hF] with t ht hft
    rw [operator_eq, hft] at ht
    exact eq_sub_iff_add_eq.mp ht
  · refine ⟨extendCurve z.curve, ⟨ExpandedFA.Evolution.extendCurve_continuousOn _,
      z.represents⟩, ?_⟩
    exact (ExpandedFA.Evolution.extendCurve_apply z.curve
      ⟨0, le_rfl, T.property.le⟩).trans z.initial
  · rintro q ⟨hd, he, r, hr, h0⟩
    have hw : ∀ᵐ t ∂Time.timeMeasure T,
        q.ofLp.2 t = F t - formOperator (constantForm A) ‖A‖ t (q.ofLp.1 t) := by
      filter_upwards [he, hF] with t ht hft
      rw [operator_eq, hft]
      exact eq_sub_iff_add_eq.mpr ht
    let w : WeakSolution (triple i) T.val T.property.le (constantForm A) ‖A‖ F x :=
      ⟨q.ofLp.1, q.ofLp.2, curve T r hr.1, represents_curve i T q r hr,
        (deriv_iff i T q).mp hd, hw, h0⟩
    exact congrArg (fun s : WeakSolution (triple i) T.val T.property.le
      (constantForm A) ‖A‖ F x => WithLp.toLp 2 (s.value, s.derivative)) (unique w)

end FourVolumes.EQ01.RealAutonomous
