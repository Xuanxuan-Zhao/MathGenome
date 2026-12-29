import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BallFluxSimultaneous
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace A056.BallFlux
variable {n : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n}
private abbrev PairMap (n : ℕ) := C(E n, E n × ℝ)

private lemma integral_cont {α : Type} [MeasurableSpace α] {m : Measure α}
    [IsFiniteMeasure m] {z : α → E n} {K : Set (E n)} (hc : IsCompact K)
    (hz : ∀ᵐ a ∂m, z a ∈ K) (F : PairMap n → α → ℝ)
    (hm : ∀ f, AEStronglyMeasurable (F f) m)
    (hb : ∀ f, ∀ᵐ a ∂m, ‖F f a‖ ≤ ‖f (z a)‖)
    (ht : ∀ a, Continuous (fun f => F f a)) :
    Continuous (fun f => ∫ a, F f a ∂m) := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn f.continuous.continuousOn
  refine continuousAt_of_dominated (F := F) (Eventually.of_forall hm) ?_
    (integrable_const (C+1)) (Eventually.of_forall fun a => (ht a).continuousAt)
  have H : MapsTo f K (ball 0 (C+1)) := fun y hy =>
    mem_ball_zero_iff.mpr ((hC y hy).trans_lt (lt_add_one _))
  filter_upwards [ContinuousMap.eventually_mapsTo hc isOpen_ball H] with g hg
  filter_upwards [hz,hb g] with a ha h
  exact h.trans (mem_ball_zero_iff.mp (hg ha)).le

private lemma unit_bound (u v : E n) (hv : ‖v‖ = 1) : ‖⟪u,v⟫‖ ≤ ‖u‖ := by
  simpa [hv] using norm_inner_le_norm (𝕜 := ℝ) u v

private lemma sphere_unit {x y : E n} {r : ℝ} (hr : 0 < r) (hy : y ∈ sphere x r) :
    ‖r⁻¹ • (y-x)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm,
    mem_sphere.mp hy, inv_mul_cancel₀ hr.ne']

private def equation (s : Set (E n)) (μ : Measure Ω) (ν : Ω → E n)
    (x : E n) (r : ℝ) (f : PairMap n) : Prop :=
  (∫ y in Subtype.val ⁻¹' ball x r, ⟪(f y.val).1, ν y⟫ ∂μ) =
    (∫ y in s ∩ ball x r, (f y).2 ∂euclideanVolume n) -
    ∫ y in s ∩ sphere x r, ⟪(f y).1, r⁻¹ • (y - x)⟫ ∂H (↑(n-1) : ℝ)

private lemma closed_equation (hp : IsOutwardPolar s μ ν) {x : E n} {r : ℝ}
    (hr : 0 < r) (hb : μ (Subtype.val ⁻¹' ball x r) < ∞) (ha : area s x r < ∞) :
    IsClosed {f | equation s μ ν x r f} := by
  have hc := isCompact_closedBall x r
  have hv : euclideanVolume n (s ∩ ball x r) < ∞ :=
    (measure_mono (inter_subset_right.trans ball_subset_closedBall)).trans_lt hc.measure_lt_top
  let σ : Measure (E n) := H (↑(n-1) : ℝ)
  have := isFiniteMeasure_restrict.mpr hb.ne
  have := isFiniteMeasure_restrict.mpr hv.ne
  have : IsFiniteMeasure (σ.restrict (s ∩ sphere x r)) := isFiniteMeasure_restrict.mpr ha.ne
  have hs : ∀ᵐ y ∂σ.restrict (s ∩ sphere x r), y ∈ sphere x r :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (ae_restrict_mem isClosed_sphere.measurableSet)
  unfold equation
  apply isClosed_eq
  · apply integral_cont (z := Subtype.val) hc
    · exact ae_restrict_of_forall_mem (measurableSet_ball.preimage measurable_subtype_coe)
        fun _ hy => ball_subset_closedBall hy
    · intro f
      exact ((f.continuous.fst.comp continuous_subtype_val).aemeasurable.inner
        hp.1.restrict).aestronglyMeasurable
    · intro f
      filter_upwards [ae_restrict_of_ae hp.2.1] with y hy
      exact (unit_bound _ _ hy).trans (norm_fst_le _)
    · intro a
      exact (continuous_eval_const a.val).fst.inner continuous_const
  · apply Continuous.sub
    · apply integral_cont (z := id) hc
      · exact ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
          (ae_restrict_of_forall_mem measurableSet_ball fun _ hy => ball_subset_closedBall hy)
      · exact fun f => f.continuous.snd.aestronglyMeasurable
      · exact fun f => Eventually.of_forall fun y => norm_snd_le (f y)
      · exact fun a => (continuous_eval_const a).snd
    · apply integral_cont (z := id) hc
      · exact hs.mono fun _ hy => sphere_subset_closedBall hy
      · intro f
        have h : Continuous (fun y : E n => r⁻¹ • (y - x)) := by fun_prop
        exact (f.continuous.fst.inner h).aestronglyMeasurable
      · intro f
        exact hs.mono fun y hy => (unit_bound _ _ (sphere_unit hr hy)).trans (norm_fst_le _)
      · exact fun a => (continuous_eval_const a).fst.inner continuous_const

private lemma perimeter_bound (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) {x : E n} {r : ℝ}
    (hr : r ∈ radii Ω x) (hb : μ (Subtype.val ⁻¹' ball x r) < ∞)
    (ha : area s x r < ∞) (hall : ∀ X, IsBVTest Ω X → flux s μ ν x r X) :
    perimeter (s ∩ ball x r) univ ≤ μ (Subtype.val ⁻¹' ball x r) + area s x r := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open ho hr.2
  rw [cthickening_closedBall hδ.le hr.1.le] at hsub
  let b : ContDiffBump x := ⟨r,δ+r,hr.1,lt_add_of_pos_left _ hδ⟩
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun h1 => ?_
  let Y : E n → E n := (b : E n → ℝ) • X
  have hY : IsBVTest Ω Y := by
    refine ⟨b.contDiff.smul hX.1, b.hasCompactSupport.smul_right, (tsupport_smul_subset_left (b : E n → ℝ) X).trans ?_⟩
    rw [b.tsupport_eq]
    exact hsub
  have hnorm (y : E n) : ‖Y y‖ ≤ 1 := by
    change ‖b y • X y‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (h1 y)
  have heq : (∫ y in univ, characteristic (s ∩ ball x r) y * divergence X y ∂euclideanVolume n) =
      ∫ y in s ∩ ball x r, divergence Y y ∂euclideanVolume n := by
    unfold characteristic
    simp only [Measure.restrict_univ, ← indicator_mul_left, one_mul]
    rw [integral_indicator₀
      (hs.2.1.inter measurableSet_ball.nullMeasurableSet)]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (inter_subset_right (s := s))
      (le_refl (euclideanVolume n))) (ae_restrict_mem (measurableSet_ball (x := x) (ε := r)))] with y hy
    have h : Y =ᶠ[𝓝 y] X := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball hy] with z hz
      change b z • X z = X z
      rw [hz, Pi.one_apply, one_smul]
    simp only [divergence, h.fderiv_eq]
  have hμ := norm_setIntegral_le_of_norm_le_const_ae (f := fun y : Ω => ⟪Y y.val,ν y⟫)
    hb ((ae_restrict_of_ae hp.2.1).mono fun y hy => (unit_bound _ _ hy).trans (hnorm _))
  have hσ := norm_setIntegral_le_of_norm_le_const (f := fun y => ⟪Y y,r⁻¹ • (y-x)⟫)
    (μ := H (↑(n-1) : ℝ)) (s := s ∩ sphere x r) ha
    (fun y hy => (unit_bound _ _ (sphere_unit hr.1 hy.2)).trans (hnorm _))
  rw [heq, ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hb.ne,ha.ne⟩),
    ENNReal.toReal_add hb.ne ha.ne, ← eq_sub_iff_add_eq.mp (hall Y hY)]
  rw [one_mul] at hμ hσ
  exact add_le_add ((le_abs_self _).trans hμ) ((le_abs_self _).trans hσ)

theorem simultaneous : simultaneousSpec := by
  intro n _ Ω s ho hs μ ν hp x _ h
  let J : {X // IsBVTest Ω X} → PairMap n := fun X =>
    ⟨fun y => (X.val y, divergence X.val y),
     X.property.1.continuous.prodMk (BV.divCont X.property.1)⟩
  obtain ⟨T,ht,hd⟩ := TopologicalSpace.exists_countable_dense (range J)
  have good : ∀ᵐ r : ℝ, ∀ f ∈ T, r ∈ radii Ω x → equation s μ ν x r f.val := by
    refine (ae_ball_iff ht).mpr fun f _ => ?_
    obtain ⟨X,hX⟩ := f.property
    rw [← hX]
    exact h X.val X.property
  filter_upwards [good] with r hg
  intro hr ha
  have hloc : IsLocallyFiniteMeasure μ := by
    obtain ⟨D,hD,e,_⟩ := hp.2.2
    rw [e]
    exact ((bvVariation_theorem ho hD.1).2.1 D hD).1.2.1
  have hc : IsCompact ((Subtype.val : Ω → E n) ⁻¹' closedBall x r) :=
    IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _)
      (fun y hy => ⟨⟨y,hr.2 hy⟩,rfl⟩)
  have hb : μ (Subtype.val ⁻¹' ball x r) < ∞ :=
    (measure_mono (preimage_mono ball_subset_closedBall)).trans_lt hc.measure_lt_top
  have hc' : IsClosed {f : range J | equation s μ ν x r f.val} :=
    (closed_equation hp hr.1 hb ha).preimage continuous_subtype_val
  have hall : ∀ X, IsBVTest Ω X → flux s μ ν x r X := by
    intro X hX
    let f : range J := ⟨J ⟨X,hX⟩, ⟨⟨X,hX⟩,rfl⟩⟩
    exact closure_minimal (fun g hg' => hg g hg' hr) hc' (hd f)
  exact ⟨perimeter_bound ho hs hp hr hb ha hall,hall⟩

end A056.BallFlux
