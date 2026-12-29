import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatChartEmbedding
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatRelaxation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TangentialPush
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DyadicChartApprox
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
namespace A056.FlatChartEmbedding
open DyadicChartApprox TangentialPush
open scoped A056.Flat
open private A056.Critical.jac_cont from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CriticalImage
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {m N : ℕ} {a : E m} {d : ℝ} {B : ℝ≥0} {F : E m → E N}

lemma compact_cube (a : E m) (d : ℝ) : IsCompact (cube a d) := by
  let b : Fin m → ℝ := fun i => a i + d
  have e : cube a d = WithLp.toLp 2 '' Icc a.ofLp b := by
    ext x
    constructor
    · intro h
      exact ⟨x.ofLp, ⟨fun i => (h i).1, fun i => (h i).2⟩, rfl⟩
    · rintro ⟨y,hy,rfl⟩ i
      exact ⟨hy.1 i,hy.2 i⟩
  rw [e]
  exact isCompact_Icc.image (PiLp.continuous_toLp _ _)

lemma separated (hd : 0 < d) (j : ℕ) (p q : Index m j) (i : Fin m)
    (hi : p i < q i) : AEDisjoint volume (cell a d j p) (cell a d j q) := by
  let c := corner a d j q i
  have h : volume {x : E m | x i = c} = 0 := by
    rw [← (PiLp.volume_preserving_toLp (Fin m)).measure_preimage
      (measurableSet_eq_fun (by fun_prop) measurable_const).nullMeasurableSet]
    exact Measure.pi_hyperplane (fun _ : Fin m => (volume : Measure ℝ)) i c
  apply measure_mono_null _ h
  intro x hx
  have hp := (hx.1 i).2
  have hq := (hx.2 i).1
  have hl : corner a d j p i + width d j ≤ corner a d j q i := by
    have hb : ((p i).val : ℝ) + 1 ≤ (q i).val := by exact_mod_cast hi
    have hw : 0 < width d j := by unfold width; positivity
    simp only [corner, WithLp.ofLp_toLp]
    linarith [mul_le_mul_of_nonneg_right hb hw.le]
  exact le_antisymm (hp.trans hl) hq

abbrev std (m : ℕ) := EuclideanSpace.basisFun (Fin m) ℝ

lemma step_eval (hd : 0 < d) {j : ℕ} (cover : cube a d = ⋃ p, cell a d j p)
    (b : Index m j → ℤ) (w : E m → ℝ) (hw : IntegrableOn w (cube a d))
    (he : ∀ p, ∀ᵐ x ∂volume.restrict (cell a d j p), w x = b p)
    (α : AmbientTest m m) :
    stepCurrent a d j b α = ∫ x in cube a d, w x * α x (std m) := by
  have hdj : Pairwise (Function.onFun (AEDisjoint volume) (cell a d j)) := by
    intro p q hp
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    rcases lt_or_gt_of_ne hi with h|h
    · exact separated hd j p q i h
    · exact (separated hd j q p i h).symm
  have hc : Continuous (fun x => α x (std m)) :=
    (frameVector (std m)).continuous.comp α.continuous
  have hint : IntegrableOn (fun x => w x * α x (std m)) (cube a d) :=
    hw.mul_continuousOn hc.continuousOn (compact_cube a d)
  rw [cover] at hint ⊢
  rw [integral_iUnion_ae (s := cell a d j) (fun p => (compact_cube _ _).measurableSet.nullMeasurableSet)
    hdj hint, tsum_fintype, stepCurrent, sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  haveI : IsFiniteMeasure (volume.restrict (cell a d j p)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compact_cube _ _).measure_lt_top⟩
  have e : (AffineIsometry.id : E m →ᵃⁱ[ℝ] E m) '' cell a d j p = cell a d j p :=
    image_id _
  rw [smul_apply, zsmul_eq_mul, polytopeCurrent, e,
    H_eq_euclideanVolume, constantCurrent_apply, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he p] with x hx
  rw [hx]
  rfl

lemma support_step {T : AmbientCurrent m m} {w : E m → ℝ}
    (h : ∀ α : AmbientTest m m, T α = ∫ x in cube a d, w x * α x (std m)) :
    currentSupport T ⊆ cube a d := by
  intro x hx
  by_contra hn
  apply hx.2 ⟨_,(compact_cube a d).isClosed.isOpen_compl⟩ hn
  intro α hα
  rw [h]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have e : α y = 0 := by
    by_contra ne
    exact hα (subset_tsupport α ne) hy
  rw [e]
  exact mul_zero _

lemma push_eval {T : PolyhedralChain m m} {w : E m → ℝ}
    (hw : IntegrableOn w (cube a d))
    (hz : ∀ᵐ x ∂volume.restrict (cube a d), ∃ z : ℤ, w x = z)
    (h : ∀ α : AmbientTest m m, T.val α = ∫ x in cube a d, w x * α x (std m))
    (hl : LipschitzWith B F) {S : AmbientCurrent N m} (hs : IsPushLimit T.val F S)
    (α : AmbientTest N m) :
    S α = ∫ x in cube a d, w x * pull α F x := by
  let p : Piece m m := ⟨cube a d,compact_cube _ _,id,⟨1,LipschitzWith.id⟩,
    ⟨1,by intros; simp⟩,w,hw,hz⟩
  obtain ⟨G,hG⟩ := NormalPush.regularize hl
  obtain ⟨χ,hχ,hc,h1⟩ := PolyhedralPush.bump (compact_cube a d)
  obtain ⟨D,hD,hi,_⟩ := exists_compact_between (PolyhedralPush.normal T).1
    isOpen_univ (subset_univ _)
  have ha : IsPushApproximation T.val F G (fun _ => χ) :=
    ⟨⟨D,⟨hD,hi⟩,hG.conv D hD,B,B.coe_nonneg,fun j _ _ =>
      ⟨(hG.smooth j).contDiffAt,norm_fderiv_le_of_lipschitz ℝ (hG.lip j)⟩⟩,
      fun j => ⟨hχ,hc,fun x hx => h1 x (support_step h hx),
        fun _ _ => (hG.smooth j).contDiffAt⟩⟩
  apply tendsto_nhds_unique ((hs α).2 _ _ ha)
  refine ((p.converges hG.lip hG.conv α).2.2).congr' (Eventually.of_forall ?_)
  intro j
  change _ = T.val (cutoffPullback (G j) χ α)
  rw [h]
  apply setIntegral_congr_fun (compact_cube _ _).measurableSet
  intro x hx
  have ee := cutoffPullback_apply (χ := χ) (ha.2 j) α x
  rw [(h1 x hx).eq_of_nhds, one_smul] at ee
  exact congrArg (fun b : Covector m m => w x * b (std m)) ee.symm

lemma weighted_limit {μ : Measure (E m)} {w : E m → ℝ} {v g : ℕ → E m → ℝ}
    {f : E m → ℝ} {C : ℝ} (hw : Integrable w μ) (hv : ∀ i, Integrable (v i) μ)
    (ht : Tendsto (fun i => ∫ x, |v i x - w x| ∂μ) atTop (𝓝 0))
    (hg : ∀ j, Measurable (g j)) (hb : ∀ j x, ‖g j x‖ ≤ C)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun j => g j x) atTop (𝓝 (f x))) :
    Integrable (fun x => w x * f x) μ ∧
    Tendsto (fun j => ∫ x, v j x * g j x ∂μ) atTop (𝓝 (∫ x, w x * f x ∂μ)) := by
  have hm j := (hg j).aestronglyMeasurable (μ := μ)
  have hbound j := ae_of_all μ (hb j)
  have hlim := aestronglyMeasurable_of_tendsto_ae atTop hm hc
  refine ⟨hw.mul_bdd (c := C) hlim (hc.mono fun x hx =>
    le_of_tendsto hx.norm (Eventually.of_forall fun j => hb j x)), ?_⟩
  have h : Tendsto (fun j => ∫ x, w x * g j x ∂μ) atTop (𝓝 (∫ x, w x * f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ * C)
    · exact fun j => (hw.mul_bdd (hm j) (hbound j)).aestronglyMeasurable
    · exact hw.norm.mul_const C
    · intro j
      exact ae_of_all _ fun x => (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hb j x) (norm_nonneg _))
    · exact hc.mono fun x hx => hx.const_mul _
  apply h.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ (show
    Tendsto (fun i => (∫ x, |v i x - w x| ∂μ) * C) atTop (𝓝 0) by
      simpa using ht.mul_const C)
  intro j
  rw [dist_comm]
  simpa only [Real.norm_eq_abs] using MinorContinuity.pairing_dist (hv j) hw
    ((hv j).mul_bdd (hm j) (hbound j)) (hw.mul_bdd (hm j) (hbound j)) (hbound j)

def jac (F : E m → E N) (x : E m) := columnJacobian (fderiv ℝ F x)

lemma jac_bound (m N : ℕ) (B : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : E m → E N, LipschitzWith B G → ∀ x, ‖jac G x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E m →L[ℝ] E N) (B : ℝ)).exists_bound_of_continuousOn
    A056.Critical.jac_cont.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun G hG x => (hC _ ?_).trans (le_max_left _ _)⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact norm_fderiv_le_of_lipschitz ℝ hG

lemma pull_le (α : AmbientTest N m) (G : E m → E N) (x : E m) :
    ‖pull α G x‖ ≤ jac G x * ‖α (G x)‖ :=
  ((blade (fderiv ℝ G x)).le_opNorm (α (G x))).trans
    (mul_le_mul_of_nonneg_right (frame_norm_le _) (norm_nonneg _))

lemma pull_meas (α : AmbientTest N m) (hF : LipschitzWith B F) :
    Measurable (pull α F) := by
  have hc : Continuous (fun p : (E m →L[ℝ] E N) × E N => blade p.1 (α p.2)) :=
    (blade_cont.comp continuous_fst).clm_apply (α.continuous.comp continuous_snd)
  exact hc.measurable.comp ((measurable_fderiv ℝ F).prodMk hF.continuous.measurable)

lemma mass_bound {P : PolyhedralChain N m} {w : E m → ℝ}
    (hw : IntegrableOn w (cube a d)) (hl : LipschitzWith B F)
    (he : ∀ α : AmbientTest N m, P.val α = ∫ x in cube a d, w x * pull α F x) :
    polyhedralMass P ≤ ENNReal.ofReal (∫ x in cube a d, |w x| * jac F x) := by
  obtain ⟨C,_,hC⟩ := jac_bound m N B
  have hm : Measurable (jac F) := A056.Critical.jac_cont.measurable.comp (measurable_fderiv ℝ F)
  have hi := hw.abs.mul_bdd hm.aestronglyMeasurable (ae_of_all _ (hC F hl))
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun hα => ?_
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine ((norm_integral_le_integral_norm _).trans ?_)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
  apply ae_of_all
  intro x
  change ‖w x * pull α F x‖ ≤ |w x| * jac F x
  rw [norm_mul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (pull_le _ _ _).trans
  rw [← comass_eq_norm]
  exact mul_le_of_le_one_right (columnJacobian_nonneg _) (hα _)

lemma mass_coarse {P : PolyhedralChain N m} {w : E m → ℝ} {C : ℝ}
    (hw : IntegrableOn w (cube a d)) (hl : LipschitzWith B F)
    (hb : ∀ x, ‖jac F x‖ ≤ C)
    (he : ∀ α : AmbientTest N m, P.val α = ∫ x in cube a d, w x * pull α F x) :
    polyhedralMass P ≤ ENNReal.ofReal ((∫ x in cube a d, |w x|) * C) := by
  apply (mass_bound hw hl he).trans
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg _ (hw.abs.mul_const C)
  · exact ae_of_all _ fun x => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hb x)) (abs_nonneg _)
  · exact ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (columnJacobian_nonneg _)

lemma flat_distance (P Q : PolyhedralChain N m) :
    dist (Flat.embed P) (Flat.embed Q) = (polyhedralFlat (P-Q)).toReal := by
  unfold Flat.embed
  rw [UniformSpace.Completion.dist_eq,dist_eq_norm]
  rfl

lemma fixed_cauchy (hdpos : 0 < d) {G : ℕ → E m → E N} (hu : TendstoUniformlyOn G F atTop (cube a d))
    (P : ℕ → PolyhedralChain N m) {C : ℝ} (hc : 0 < C) {D : ℝ≥0∞} (hd : D < ⊤)
    (hb : ∀ j k, polyhedralFlat (P j - P k) ≤
      ENNReal.ofReal (C * ⨆ x : cube a d, dist (G j x) (G k x)) * D) :
    CauchySeq (fun j => Flat.embed (P j)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht : Tendsto (fun t : ℝ => C * t * D.toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (a := (0 : ℝ)) (s := Ioi (0 : ℝ)) tendsto_id).const_mul C).mul_const D.toReal
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,hδ,he⟩ := (hpos.and (ht.eventually (gt_mem_nhds hε))).exists
  obtain ⟨n,hn⟩ := Metric.uniformCauchySeqOn_iff.mp hu.uniformCauchySeqOn δ hδ
  refine ⟨n,fun j hj k hk => ?_⟩
  rw [flat_distance]
  have hsup : (⨆ x : cube a d, dist (G j x) (G k x)) ≤ δ := by
    have : Nonempty (cube a d) := ⟨⟨a,fun i => ⟨le_rfl,le_add_of_nonneg_right hdpos.le⟩⟩⟩
    exact ciSup_le fun x => (hn j hj k hk x x.property).le
  apply lt_of_le_of_lt (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd.ne)
    (show polyhedralFlat (P j - P k) ≤ ENNReal.ofReal (C * δ) * D from
      (hb j k).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hsup hc.le)) (bot_le)))) 
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hc.le (le_of_lt hδ))]
  exact he

lemma diagonal {X : Type} [MetricSpace X] (P : ℕ → ℕ → X) (h : ∀ i, CauchySeq (P i))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ i j, dist (P j j) (P i j) ≤ r j + r i) :
    CauchySeq (fun j => P j j) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨i,hi⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds (show 0 < ε/6 by positivity)))
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp (h i) (ε/6) (by positivity)
  refine ⟨max i n,fun j hj k hk => ?_⟩
  have ha := dist_triangle (P j j) (P i j) (P k k)
  have hc := dist_triangle (P i j) (P i k) (P k k)
  rw [dist_comm (P i k) (P k k)] at hc
  linarith [hb i j,hb i k,hn j (by omega) k (by omega),hi i le_rfl,
    hi j (by omega),hi k (by omega)]

variable {G : ℕ → E m → E N} {K : Set (E N)}
  {w : E m → ℝ} {v : ℕ → E m → ℝ}

lemma diagonal_bound (hl : LipschitzWith B F) {P Q : PolyhedralChain N m}
    {s t : E m → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖jac F x‖ ≤ C)
    (hw : IntegrableOn w (cube a d)) (hs : IntegrableOn s (cube a d))
    (ht : IntegrableOn t (cube a d))
    (hp : ∀ α : AmbientTest N m, P.val α = ∫ x in cube a d, s x * pull α F x)
    (hq : ∀ α : AmbientTest N m, Q.val α = ∫ x in cube a d, t x * pull α F x) :
    dist (Flat.embed P) (Flat.embed Q) ≤
      (∫ x in cube a d, |s x - w x|) * C + (∫ x in cube a d, |t x - w x|) * C := by
  rw [flat_distance]
  have h : polyhedralMass (P-Q) ≤ ENNReal.ofReal ((∫ x in cube a d, |s x - t x|) * C) := by
    apply mass_coarse (hs.sub ht) hl hb
    intro α
    have hmul : ∀ᵐ x ∂volume.restrict (cube a d), ‖pull α F x‖ ≤ C * SmoothHomotopySpec.testNorm α :=
      ae_of_all _ fun x => (pull_le _ _ _).trans (mul_le_mul
        ((le_abs_self _).trans (hb x))
        ((TestFunction.toBoundedContinuousFunctionCLM ℝ α).norm_coe_le_norm _)
        (norm_nonneg _) hC)
    change P.val α - Q.val α = ∫ x in cube a d, (s x - t x) * pull α F x
    rw [hp,hq,← integral_sub (hs.mul_bdd (pull_meas α hl).aestronglyMeasurable hmul)
      (ht.mul_bdd (pull_meas α hl).aestronglyMeasurable hmul)]
    simp only [sub_mul]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((IntegerFlatMetric.flat_le_mass _).trans h)).trans ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) hC),
    ← add_mul]
  erw [← integral_add (hs.sub hw).abs (ht.sub hw).abs]
  apply mul_le_mul_of_nonneg_right _ hC
  refine integral_mono (hs.sub ht).abs ((hs.sub hw).abs.add (ht.sub hw).abs) ?_
  intro x
  simp only [Pi.sub_apply]
  simpa only [Real.dist_eq,dist_comm (w x) (t x)] using
    (show dist (s x) (t x) ≤ dist (s x) (w x) + dist (t x) (w x) by
      rw [dist_comm (t x)]; exact dist_triangle _ _ _)

lemma evaluation_limit (hG : Interpolates a d K F B G)
    (hw : IntegrableOn w (cube a d)) (hv : ∀ i, IntegrableOn (v i) (cube a d))
    (ht : Tendsto (fun i => ∫ x in cube a d, |v i x - w x|) atTop (𝓝 0))
    (α : AmbientTest N m) :
    IntegrableOn (fun x => w x * pull α F x) (cube a d) ∧
    Tendsto (fun j => ∫ x in cube a d, v j x * pull α (G j) x) atTop
      (𝓝 (∫ x in cube a d, w x * pull α F x)) := by
  obtain ⟨C,hC,hb⟩ := jac_bound m N B
  refine weighted_limit (g := fun j => pull α (G j)) (f := pull α F)
    (C := C * SmoothHomotopySpec.testNorm α) hw hv ht
    (fun j => pull_meas α (hG.1 j).1) ?_ ?_
  · intro j x
    exact (pull_le _ _ _).trans (mul_le_mul
      ((le_abs_self _).trans (hb _ (hG.1 j).1 x))
      ((TestFunction.toBoundedContinuousFunctionCLM ℝ α).norm_coe_le_norm _)
      (norm_nonneg _) hC)
  · filter_upwards [hG.2.2,ae_restrict_mem (compact_cube a d).measurableSet] with x hx hxc
    have hc : Continuous (fun p : (E m →L[ℝ] E N) × E N => blade p.1 (α p.2)) :=
      (blade_cont.comp continuous_fst).clm_apply (α.continuous.comp continuous_snd)
    exact hc.continuousAt.tendsto.comp (hx.2.2.prodMk_nhds (hG.2.1.tendsto_at hxc))

lemma limit_mass (hG : Interpolates a d K F B G)
    (hw : IntegrableOn w (cube a d)) (hv : ∀ i, IntegrableOn (v i) (cube a d))
    (ht : Tendsto (fun i => ∫ x in cube a d, |v i x - w x|) atTop (𝓝 0))
    {P : ℕ → PolyhedralChain N m} {A : Flat.Chain N m}
    (he : ∀ j, ∀ α : AmbientTest N m, (P j).val α =
      ∫ x in cube a d, v j x * pull α (G j) x)
    (ha : Tendsto (fun j => Flat.embed (P j)) atTop (𝓝 A)) :
    Flat.mass A ≤ ∫⁻ x in cube a d, ENNReal.ofReal |w x| * columnJacobianAtENNReal F x := by
  obtain ⟨C,_,hb⟩ := jac_bound m N B
  have ht' : Tendsto (fun i => ∫ x in cube a d, abs (|v i x| - |w x|)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun i =>
      integral_mono (((hv i).abs.sub hw.abs).abs) (((hv i).sub hw).abs)
        (fun x => abs_abs_sub_abs_le _ _)) ht
  obtain ⟨hi,hl⟩ := weighted_limit (g := fun j => jac (G j)) (f := jac F)
    (w := fun x => |w x|) (v := fun i x => |v i x|) hw.abs (fun i => (hv i).abs) ht'
    (fun j => A056.Critical.jac_cont.measurable.comp (measurable_fderiv ℝ _))
    (fun j => hb _ (hG.1 j).1) (hG.2.2.mono fun x hx =>
      A056.Critical.jac_cont.continuousAt.tendsto.comp hx.2.2)
  refine iInf_le_of_le P (iInf_le_of_le ha ?_)
  refine (liminf_le_liminf (Eventually.of_forall fun j =>
    mass_bound (hv j) (hG.1 j).1 (he j))).trans ?_
  rw [(ENNReal.tendsto_ofReal hl).liminf_eq, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (columnJacobian_nonneg _))]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hG.2.2] with x hx
  rw [ENNReal.ofReal_mul (abs_nonneg _),columnJacobianAtENNReal,columnJacobianAt,
    ite_eq_left hx.1]
  rfl

theorem embedding_conditional
    (hmsh : DyadicChartApprox.Spec.mesh)
    (hint : DyadicChartApprox.Spec.interpolation)
    (hrnd : DyadicChartApprox.Spec.rounding)
    (hflat : DyadicChartApprox.Spec.flat) : Spec.embedding := by
  refine ⟨Flat.metricLaws, ?_⟩
  intro m N hm a d hd K hk L F hl hf u hu
  obtain ⟨B,hB⟩ := hint m hm L
  obtain ⟨G,hG⟩ := hB a d hd K hk F hl hf
  obtain ⟨v,hv,ht⟩ := hrnd hm a d hd u hu
  obtain ⟨_,_,mesh⟩ := hmsh m hm
  obtain ⟨C,hC,hc⟩ := hflat m hm B
  choose T hT using fun i => hc (N := N) a d hd i (averageInt a d u i)
  have he (i : ℕ) (α : AmbientTest m m) :
      (T i).val α = ∫ x in cube a d, (v i x : ℝ) * α x (std m) := by
    rw [(hT i).1]
    exact step_eval hd (mesh a d hd i).2.1 _ _ (hv i).1
      (fun p => ((hv i).2 p).mono fun x hx => congrArg Int.cast hx) α
  have ex (i j : ℕ) : ∃ Q : PolyhedralChain N m, IsPushLimit (T i).val (G j) Q.val ∧
      Q.val ∈ polyhedralIn K m := by
    obtain ⟨p,hp,_⟩ := PolyhedralPush.push (hG.1 j).1 (hG.1 j).2.1
    refine ⟨p m (T i),(hp m (T i)).1,((PolyhedralOperations.support_any _).2.2 K).2 ?_⟩
    apply (hp m (T i)).2.2.1.trans
    rintro _ ⟨x,hx,rfl⟩
    exact (hG.1 j).2.2.1 (support_step (he i) hx)
  choose P hP using ex
  have ev (i j : ℕ) (α : AmbientTest N m) :
      (P i j).val α = ∫ x in cube a d, (v i x : ℝ) * pull α (G j) x :=
    push_eval (T := T i) (hv i).1 (ae_of_all _ fun x => ⟨v i x,rfl⟩)
      (he i) (hG.1 j).1 (hP i j).1 α
  have hfix (i : ℕ) : CauchySeq (fun j => Flat.embed (P i j)) := by
    have hn := (PolyhedralPush.normal (T i)).2
    exact fixed_cauchy hd hG.2.1 (P i) hC (ENNReal.add_lt_top.mpr ⟨hn.1,hn.2⟩)
      fun j k => (hT i).2 j k _ _ (hG.1 j).1 (hG.1 k).1 (hG.1 j).2.1 (hG.1 k).2.1
        (fun t => ((hG.1 j).2.2.2 t).1) (fun t => ((hG.1 k).2.2.2 t).1)
        _ _ (hP i j).1 (hP i k).1
  obtain ⟨D,hD,hb⟩ := jac_bound m N B
  have hdiag : CauchySeq (fun j => Flat.embed (P j j)) := by
    have hr := ht.mul_const D
    rw [zero_mul] at hr
    exact diagonal (fun i j => Flat.embed (P i j)) hfix hr fun i j =>
      diagonal_bound (hG.1 j).1 hD (hb _ (hG.1 j).1) hu (hv j).1 (hv i).1 (ev j j) (ev i j)
  obtain ⟨A,ha⟩ := cauchySeq_tendsto_of_complete hdiag
  refine ⟨B,G,fun j => P j j,A,hG,fun j => ⟨(hP j j).2,?_⟩,hdiag,ha,?_,?_,?_⟩
  · rw [← (hT j).1]
    exact (hP j j).1
  · apply mem_closure_of_tendsto ha
    exact Eventually.of_forall fun j =>
      AddSubgroup.subset_closure ⟨P j j,(hP j j).2,rfl⟩
  · exact limit_mass (v := fun i x => v i x) hG hu (fun i => (hv i).1) ht
      (P := fun j => P j j) (fun j => ev j j) ha
  · intro α
    obtain ⟨hi,hlim⟩ := evaluation_limit (v := fun i x => v i x) hG hu
      (fun i => (hv i).1) ht α
    refine ⟨hi,fun R hR hQ => tendsto_nhds_unique (hR.continuousAt.tendsto.comp ha) ?_⟩
    exact hlim.congr' (Eventually.of_forall fun j => ((hQ _).trans (ev j j α)).symm)

end A056.FlatChartEmbedding

theorem _root_.«A056».«FlatChartEmbedding».«embedding» : _root_.«A056».«FlatChartEmbedding».«Spec».«embedding» :=
  @_root_.«A056».«FlatChartEmbedding».«embedding_conditional» (@_root_.«A056».«DyadicChartApprox».«mesh») (@_root_.«A056».«DyadicChartApprox».«interpolation») (@_root_.«A056».«DyadicChartApprox».«rounding») (@_root_.«A056».«DyadicChartApprox».«flat»)
