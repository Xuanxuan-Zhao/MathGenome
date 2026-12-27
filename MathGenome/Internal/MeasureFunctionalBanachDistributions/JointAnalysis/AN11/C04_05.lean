import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SobolevFirstWhole
import MathGenome.Internal.FourierSobolev.P102.Sobolev.HolderConcentration
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4 P102.Sobolev
open P102.Sobolev.EndpointNoncompactness
open scoped ENNReal NNReal Topology
namespace JointAnalysis.AN11.Embedding

theorem domainSubcritical : JointAnalysis.AN11.Expected.DomainSubcritical := by
  intro m hd e Ω hΩ p q hp hpd hq hqs
  have hb := e.lipschitzWith.isBounded_image hΩ.2.1
  have he : e '' (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient m)) =
      (Ω : Set (Space (m+1))) := e.toEquiv.image_preimage _
  rw [he] at hb
  let μ := volume.restrict (Ω : Set (Space (m+1)))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let s := criticalExponent (m+1) p
  have hle : (q : ℝ≥0∞) ≤ (s : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hqs
  let B := μ univ ^ (1/(q : ℝ≥0∞).toReal - 1/(s : ℝ≥0∞).toReal)
  have hB : B ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top μ univ)
    simp only [ENNReal.coe_toReal]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le
      (by exact_mod_cast zero_lt_one.trans_le hq) (by exact_mod_cast hqs))
  obtain ⟨C, hC⟩ := subcritical_lipschitz m hd e Ω hΩ p hp hpd
  refine ⟨C * B.toNNReal, fun 𝕜 _ _ u => ?_⟩
  obtain ⟨hm, hu⟩ := (hC 𝕜).1 u
  have hs : MemLp (sobolevUnderlying u) s μ := hm
  refine ⟨hs.mono_exponent hle, ?_⟩
  calc
    _ ≤ eLpNorm (sobolevUnderlying u) s μ * B :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle hs.aestronglyMeasurable
    _ ≤ ((C : ℝ≥0∞) * ENNReal.ofReal ‖u‖) * B := mul_le_mul_left hu _
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hB, mul_right_comm]

private abbrev X := Space 1
variable {𝕜 : Type} [RCLike 𝕜] {Ω : Opens X} {S : Set X}

private def oscillation (𝕜 : Type) [RCLike 𝕜] (Ω : Opens X) (S : Set X)
    (b : X → X → ℝ) : Set (Sobolev 𝕜 Ω 1 1) :=
  {u | ∀ᵐ x ∂volume.restrict S, ∀ᵐ y ∂volume.restrict S,
    ‖sobolevUnderlying u x - sobolevUnderlying u y‖ ≤ b x y}

private lemma closedOsc (hS : S ⊆ Ω) (b : X → X → ℝ) :
    IsClosed (oscillation 𝕜 Ω S b) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u v hu hv
  have ht : Tendsto (fun n => sobolevUnderlying (u n)) atTop (𝓝 (sobolevUnderlying v)) :=
    ((sobolevUnderlyingCLM (𝕜 := 𝕜) Ω 1 1).continuous.tendsto v).comp hv
  obtain ⟨σ, _, hσ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have ha := ae_restrict_of_ae_restrict_of_subset hS hσ
  unfold oscillation at *
  simp only [mem_ofPred_eq] at *
  filter_upwards [ha, ae_all_iff.mpr hu] with x hx h
  filter_upwards [ha, ae_all_iff.mpr h] with y hy hxy
  exact le_of_tendsto (hx.sub hy).norm (Eventually.of_forall fun n => hxy (σ n))

private lemma pointwise {f g : X → ℝ} (ho : IsOpen S)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ x ∂volume.restrict S, f x ≤ g x) :
    ∀ x ∈ S, f x ≤ g x := by
  have he : (fun x => max (f x) (g x)) =ᵐ[volume.restrict S] g :=
    h.mono fun _ hx => max_eq_right hx
  exact fun _ hx => max_eq_right_iff.mp
    (Measure.eqOn_open_of_ae_eq he ho (hf.max hg).continuousOn hg.continuousOn hx)

private lemma perturb {u v : Sobolev 𝕜 Ω 1 1} {c : 𝕜} {f : X → 𝕜}
    (hf : Continuous f) (hv : IntegerEmbeddings.RepresentsOn v f)
    (ho : IsOpen S) (hS : S ⊆ Ω) {b : X → X → ℝ}
    (hb : ∀ x, Continuous (b x)) (hb' : ∀ y, Continuous (fun x => b x y))
    (h : u ∈ oscillation 𝕜 Ω S b) (h' : u + c • v ∈ oscillation 𝕜 Ω S b) :
    ∀ x ∈ S, ∀ y ∈ S, ‖c • (f x - f y)‖ ≤ b x y + b x y := by
  have he : ∀ᵐ x ∂volume.restrict S,
      sobolevUnderlying (u + c • v) x = sobolevUnderlying u x + c • f x := by
    apply ae_restrict_of_ae_restrict_of_subset hS
    filter_upwards [Lp.coeFn_add (sobolevUnderlying u) (c • sobolevUnderlying v),
      Lp.coeFn_smul c (sobolevUnderlying v), hv] with x hx hy hz
    change (sobolevUnderlying u + c • sobolevUnderlying v : DomainLp 𝕜 Ω 1) x = _
    simp only [hx, Pi.add_apply, hy, Pi.smul_apply, hz]
  have hy : ∀ᵐ x ∂volume.restrict S, ∀ y ∈ S, ‖c • (f x - f y)‖ ≤ b x y + b x y := by
    filter_upwards [he, h, h'] with x hx hu hw
    apply pointwise ho ((continuous_const.sub hf).const_smul c).norm ((hb x).add (hb x))
    filter_upwards [he, hu, hw] with y hy hu' hw'
    rw [hx, hy, add_sub_add_comm] at hw'
    change ‖c • (f x - f y)‖ ≤ b x y + b x y
    rw [smul_sub]
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add hw' ?_)
    rw [add_sub_cancel_right]
    exact hu'
  intro x hx y hy'
  exact pointwise ho ((hf.sub continuous_const).const_smul c).norm ((hb' y).add (hb' y))
    (hy.mono fun _ hxy => hxy y hy') x hx

open HolderConcentration
local instance : Fact (1 ≤ ((1 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma noInterior
    (D : ConcentrationFamily 𝕜 Ω 1)
    (ho : IsOpen S) (hS : S ⊆ Ω) (hz : D.center ∈ S)
    (b : X → X → ℝ) (hb : ∀ x, Continuous (b x))
    (hb' : ∀ y, Continuous (fun x => b x y)) (hzero : b D.center D.center = 0) :
    ¬ (interior (oscillation 𝕜 Ω S b)).Nonempty := by
  rintro ⟨u, hu⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  let t := ε / (D.bound + 1)
  have hD := D.bound_nonneg
  have ht : 0 < t := by unfold t; positivity
  have hsmall : t * D.bound < ε := by
    have he : t * (D.bound + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have hn : ∀ᶠ y in 𝓝[≠] D.center, b D.center y + b D.center y < t := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact ((hb D.center).add (hb D.center)).continuousAt.eventually
      (gt_mem_nhds (by simp [hzero, ht]))
  have hmem : ∀ᶠ y in 𝓝[≠] D.center, y ∈ S :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)
  have hnevent : ∀ᶠ y in 𝓝[≠] D.center, y ≠ D.center := self_mem_nhdsWithin
  obtain ⟨y, hy, hyS, hne⟩ := (hn.and (hmem.and hnevent)).exists
  have hdist : 0 < ‖y - D.center‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min D.radius_pos hdist)
  obtain ⟨hrD, hry⟩ := lt_min_iff.mp hr'
  let c : 𝕜 := t
  have hc : ‖c‖ = t := (RCLike.norm_ofReal t).trans (abs_of_pos ht)
  have hpert : u + c • D.U r ∈ oscillation 𝕜 Ω S b := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hc]
    exact (mul_le_mul_of_nonneg_left (D.bounded_norm r hr hrD) ht.le).trans_lt hsmall
  have hv : IntegerEmbeddings.RepresentsOn (D.U r) (rescale D.bump D.center 0 r) := by
    simpa only [Nat.cast_one, NNReal.coe_one, div_one, sub_self] using D.representative r hr hrD
  have H := perturb (rescale_smooth D.smooth D.center 0 r).continuous hv ho hS hb hb'
    (interior_subset hu) hpert D.center hz y hyS
  rw [rescale_center, D.value_zero, Real.rpow_zero, one_smul,
    rescale_eq_zero_of_lt_dist (D.support.trans Metric.ball_subset_closedBall)
      D.center 0 hr hry, sub_zero, norm_smul, hc, norm_one, mul_one] at H
  exact hy.not_ge H

/-- Baire category gives one counterexample for all exponents and radii.
On small balls a countable family of bounds suffices. -/
theorem lineObstruction : JointAnalysis.AN11.Expected.LineObstruction := by
  intro 𝕜 _ Ω hΩ
  obtain ⟨D⟩ := concentration_family 1 (by omega) 𝕜 Ω hΩ 1 le_rfl
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ha (n) : 0 < a n := by unfold a; positivity
  let V (n : ℕ) := (Ω : Set X) ∩ Metric.ball D.center (a n)
  have ho (n) : IsOpen (V n) := Ω.isOpen.inter Metric.isOpen_ball
  have hs (n) : V n ⊆ Ω := inter_subset_left
  let b (i : ℕ × ℕ) (x y : X) := (i.2 : ℝ) * ‖x - y‖ ^ a i.1
  let A (i : ℕ × ℕ) := oscillation 𝕜 Ω (V i.1) (b i)
  have : CompleteSpace (Sobolev 𝕜 Ω 1 1) := JointAnalysis.AN11.sobolev_complete Ω 1 1
  have : IsCompletelyPseudoMetrizableSpace (Sobolev 𝕜 Ω 1 1) :=
    PseudoMetricSpace.toIsCompletelyPseudoMetrizableSpace
  have : BaireSpace (Sobolev 𝕜 Ω 1 1) := BaireSpace.of_completelyPseudoMetrizable
  have hnot : (⋃ i, A i) ≠ univ := by
    intro he
    obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed
      (f := A) (fun i => closedOsc (hs i.1) (b i)) he
    apply noInterior D (ho i.1) (hs i.1)
      ⟨D.center_mem, Metric.mem_ball_self (ha i.1)⟩ (b i) _ _ _ hi
    · exact fun x => continuous_const.mul ((continuous_const.sub continuous_id').norm.rpow_const
        (fun _ => Or.inr (ha i.1).le))
    · exact fun y => continuous_const.mul ((continuous_id'.sub continuous_const).norm.rpow_const
        (fun _ => Or.inr (ha i.1).le))
    · simp [b, Real.zero_rpow (ha i.1).ne']
  rw [ne_eq, Set.eq_univ_iff_forall] at hnot
  obtain ⟨u, hu⟩ := not_forall.mp hnot
  refine ⟨u, D.center, D.center_mem, ?_⟩
  intro f hf r β C hr hβ
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (lt_min hr hβ) (by norm_num : (0:ℝ) < 1/2))
  have hn' : a n < min (min r β) (1/2) := hn
  obtain ⟨⟨hnr, hnβ⟩, hn2⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).mp hn'
  obtain ⟨k, hk⟩ := exists_nat_gt C
  apply hu
  refine mem_iUnion.mpr ⟨(n,k), ?_⟩
  have he := ae_restrict_of_ae_restrict_of_subset (hs n) hf
  have hm := ae_restrict_mem (μ := volume) (ho n).measurableSet
  have sub : V n ⊆ (Ω : Set X) ∩ Metric.ball D.center r :=
    inter_subset_inter_right _ (Metric.ball_subset_ball hnr.le)
  change ∀ᵐ x ∂volume.restrict (V n), ∀ᵐ y ∂volume.restrict (V n),
    ‖sobolevUnderlying u x - sobolevUnderlying u y‖ ≤ (k : ℝ) * ‖x - y‖ ^ a n
  filter_upwards [he, hm] with x hx hxV
  filter_upwards [he, hm] with y hy hyV
  rw [hx, hy]
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow (ha n).ne']
  have hd : ‖x - y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x y D.center, Metric.mem_ball.mp hxV.2,
      Metric.mem_ball.mp hyV.2]
  exact (h x (sub hxV) y (sub hyV)).trans
    (mul_le_mul hk.le (Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr hxy)
      hd hnβ.le) (by positivity) (by positivity))

end JointAnalysis.AN11.Embedding

namespace JointAnalysis.AN11

theorem firstEmbeddings : JointAnalysis.AN11.Expected.FirstEmbeddings :=
  ⟨whole_subcritical, Embedding.domainSubcritical, IntegerEmbeddings.critical,
    whole_morrey, IntegerEmbeddings.finite, IntegerEmbeddings.infinity,
    whole_line_ac, IntegerEmbeddings.dimensionOne, Embedding.lineObstruction⟩

end JointAnalysis.AN11
