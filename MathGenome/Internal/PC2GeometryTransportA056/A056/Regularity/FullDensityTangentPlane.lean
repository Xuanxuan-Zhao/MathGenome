import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FullDensityTangentPlane
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.StationaryTangentExtraction
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_DENSITY_TRANSFER
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.StationaryPlane
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RadialHomogeneity
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace A056
open TangentExtraction
namespace FlatTangent
variable {N m : ℕ} {U : Set (E N)} {a : E N} {r : ℝ} {θ : ℝ≥0∞}

lemma scaledWeight (V : Varifold U m) (hr : 0 < r)
    (B : Varifold (η a r '' U) m) (hb : B.val = V.rescale a r hr) :
    B.ambientWeight = blowUp m V.ambientWeight a r := by
  rw [Varifold.ambientWeight, Varifold.weight,
    Measure.map_map measurable_subtype_coe measurable_fst, hb]
  exact V.rescale_weight a r hr

lemma lowerScale (V : Varifold U m) (hr : 0 < r)
    (B : Varifold (η a r '' U) m) (hb : B.val = V.rescale a r hr) (x : E N) :
    V.lowerTheta x ≤ B.lowerTheta (η a r x) := by
  unfold Varifold.lowerTheta
  refine (Rescaling.mul_right_zero hr).liminf_le_liminf_comp
    (u := densityRatio m V.ambientWeight x) |>.trans (liminf_le_liminf ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have he : η a r ⁻¹' ball (η a r x) t = ball x (r*t) := by
    ext y
    simp only [mem_preimage,mem_ball,dist_eq_norm,η,← smul_sub,sub_sub_sub_cancel_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr]
  have hc : Continuous (η a r) := by unfold η; fun_prop
  rw [Function.comp_apply,V.densityRatio_massRatio _ _ (mul_pos hr ht),
    B.densityRatio_massRatio _ _ ht, Varifold.massRatio, Varifold.massRatio,
    Varifold.ballMass, Varifold.ballMass,scaledWeight V hr B hb,blowUp,
    Measure.smul_apply, Measure.map_apply hc.measurable measurableSet_ball,he,smul_eq_mul,
    ENNReal.ofReal_mul hr.le,mul_pow,div_eq_mul_inv _ (_ * _),
    ENNReal.mul_inv (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'))
      (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)), div_eq_mul_inv _ (_ ^ m)]
  simp only [mul_assoc,mul_left_comm,mul_comm,le_refl]

def bad (V : Varifold U m) (b : ℝ) := {x | V.lowerTheta x < ENNReal.ofReal b}

-- The discarded fraction multiplies a bounded normalized ball mass.
lemma exceptional (V : Varifold U m) (ht : θ < ∞) (hd : V.HasTheta a θ)
    {s : ℕ → ℝ} (hp : ∀ i, 0 < s i) (hs : Tendsto s atTop (𝓝 0))
    (B : ∀ i, Varifold (η a (s i) '' U) m)
    (he : ∀ i, (B i).val = V.rescale a (s i) (hp i)) (b : ℝ)
    (h : Tendsto (fun t => V.ambientWeight (bad V b ∩ ball a t) / V.ballMass a t)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun i => (B i).ambientWeight (bad (B i) b ∩ ball 0 R)) atTop (𝓝 0) := by
  have hh : Tendsto (fun i => s i * R) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hs.mul_const R,
      Eventually.of_forall fun i => mul_pos (hp i) hR⟩
  unfold Varifold.HasTheta hasDensity at hd
  have hl := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.mul_const (hd.comp hh) (Or.inr (ω_lt_top m).ne))
    (Or.inr (ENNReal.pow_ne_top (n := m) (ENNReal.ofReal_ne_top (r := R))))
  have lim := ENNReal.Tendsto.mul (h.comp hh)
    (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top ht.ne (ω_lt_top m).ne)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) hl (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(hd.comp hh).eventually (gt_mem_nhds ht)] with i hi
  have hm : MeasurableSet (bad (B i) b) :=
    measurableSet_lt (B i).measurable_lowerTheta measurable_const
  have hc : Continuous (η a (s i)) := by unfold η; fun_prop
  simp only [Function.comp_apply] at hi ⊢
  rw [scaledWeight V (hp i) _ (he i),blowUp,Measure.smul_apply,
    Measure.map_apply hc.measurable (hm.inter measurableSet_ball),smul_eq_mul,
    preimage_inter,preball (hp i),normMass V a (hp i) hR]
  have sub : η a (s i) ⁻¹' bad (B i) b ∩ ball a (s i * R) ⊆ bad V b ∩ ball a (s i * R) :=
    fun x hx => ⟨(lowerScale V (hp i) _ (he i) x).trans_lt hx.1,hx.2⟩
  refine (mul_le_mul_of_nonneg_left (measure_mono sub) zero_le).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  have le : V.ambientWeight (bad V b ∩ ball a (s i * R)) ≤ V.ballMass a (s i * R) :=
    measure_mono inter_subset_right
  by_cases hz : V.ballMass a (s i * R) = 0
  · exact (le.trans_eq hz).trans zero_le
  have hf : V.ballMass a (s i * R) ≠ ∞ := by
    intro e
    rw [densityRatio, ← Varifold.ballMass, e, ENNReal.top_div_of_ne_top
      (ENNReal.mul_ne_top (ω_lt_top m).ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))] at hi
    exact lt_irrefl _ hi
  rw [ENNReal.div_mul_cancel hz hf]

open private bundleCompact from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
variable {D : ℕ → Set (E N)} (B : ∀ i, Varifold (D i) m) (C : Varifold (Whole N) m)

lemma port (hd : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ D i)
    (hv : VaguelyConverges atTop (fun i => (B i).val.map (liftB (D i) m)) C.val) :
    (∀ O : Set (E N), IsOpen O →
      C.ambientWeight O ≤ liminf (fun i => (B i).ambientWeight O) atTop) ∧
    (∀ K : Set (E N), IsCompact K →
      limsup (fun i => (B i).ambientWeight K) atTop ≤ C.ambientWeight K) := by
  have : CompactSpace (G N m) := plane_compact N m
  let w := fun i => (B i).val.map (liftB (D i) m)
  let p := (Subtype.val : Whole N → E N)
  have ha : ∀ K : Set (Whole N), IsCompact K → ∀ᶠ i in atTop, K ⊆ p ⁻¹' D i :=
    fun K hk => (hd _ (hk.image continuous_subtype_val)).mono fun _ hi _ hx =>
      hi (mem_image_of_mem _ hx)
  have hf (i) (K : Set (Whole N)) (hk : IsCompact K) (hs : K ⊆ p ⁻¹' D i) :
      w i (Prod.fst ⁻¹' K) < ∞ := by
    have : IsLocallyFiniteMeasure (B i).val := (B i).property.2.2.2.1
    unfold w
    rw [Measure.map_apply contLift.measurable (hk.measurableSet.preimage measurable_fst)]
    have hc := compactPre (hk.image continuous_subtype_val) (show p '' K ⊆ D i by
      rintro _ ⟨x,hx,rfl⟩; exact hs hx)
    refine lt_of_le_of_lt (measure_mono ?_) (bundleCompact (m := m) hc).measure_lt_top
    intro z hz
    exact ⟨(liftB (D i) m z).1,hz,rfl⟩
  obtain ⟨_,ho,hk,_⟩ := WeightPortmanteau.expanding w C _ ha hf hv
  have eq (i) (S : Set (E N)) (h : MeasurableSet S) :
      (B i).ambientWeight S = (w i).map Prod.fst (p ⁻¹' S) := by
    unfold Varifold.ambientWeight Varifold.weight w
    rw [Measure.map_apply measurable_subtype_coe h,
      Measure.map_apply measurable_fst (h.preimage measurable_subtype_coe),
      Measure.map_apply measurable_fst (h.preimage measurable_subtype_coe),
      Measure.map_apply contLift.measurable ((h.preimage measurable_subtype_coe).preimage measurable_fst)]
    rfl
  constructor
  · intro O h
    simp_rw [fun i => eq i O h.measurableSet]
    rw [Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe h.measurableSet]
    exact ho _ (h.preimage continuous_subtype_val)
  intro K h
  simp_rw [fun i => eq i K h.measurableSet]
  rw [Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe h.measurableSet]
  exact hk _ (compactPre h (subset_univ _))

open private bound bound_cont lower_of_bound from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_DENSITY_TRANSFER
open Varifold

-- On expanding domains the variation tends to zero. Use A = 1 in the
-- localized estimate, so every support neighborhood retains good centers.
lemma lowerSupport (hm : 1 ≤ m)
    (hd : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ D i)
    (hv : VaguelyConverges atTop (fun i => (B i).val.map (liftB (D i) m)) C.val)
    (τ : ∀ i, LocalVectorMeasure (D i) (E N)) (ht : ∀ i, (B i).HasFirstVariation (τ i))
    (hz : ∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (τ i).variation (Subtype.val ⁻¹' ball (0 : E N) R)) atTop (𝓝 0))
    (b : ℝ) (hb : 0 < b)
    (he : ∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (B i).ambientWeight (bad (B i) b ∩ ball 0 R)) atTop (𝓝 0))
    (x : Whole N) (hx : x ∈ C.M) : ENNReal.ofReal b ≤ C.lowerTheta x.val := by
  obtain ⟨ho,hk⟩ := port B C hd hv
  obtain ⟨L,hL⟩ := localizedGoodCenters N
  let R := dist x.val 0 + 1
  have hr : 0 < R := by unfold R; positivity
  have hr' : 0 < R + 1 := by positivity
  have hc (s : ℝ) : IsCompact (closure (ball (0 : E N) s)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hs : ∀ y ∈ closure (ball (0 : E N) R), ball y 1 ⊆ ball 0 (R+1) := by
    intro y hy z hyz
    have hy' := mem_closedBall.mp (closure_ball_subset_closedBall hy)
    exact mem_ball.mpr ((dist_triangle z y 0).trans_lt (by linarith [mem_ball.mp hyz]))
  apply lower_of_bound C x b 1 1 one_pos
  intro t ht'
  apply le_of_tendsto ((bound_cont m b 1).continuousWithinAt (x := t) (s := Iio t)).tendsto
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht'.1)]
    with s hst hsp
  change s < t at hst
  obtain ⟨u,hsu,hut⟩ := exists_between hst
  refine le_trans ?_ ((hk _ (isCompact_closedBall x.val u)).trans
    (measure_mono (closedBall_subset_ball hut)))
  let O := ball x.val (u-s) ∩ ball 0 R
  have hO : IsOpen O := isOpen_ball.inter isOpen_ball
  have hp : 0 < C.ambientWeight O := by
    rw [ambientWeight,Measure.map_apply measurable_subtype_coe hO.measurableSet]
    apply (Measure.mem_support_iff_forall x).mp hx
    exact (hO.preimage continuous_subtype_val).mem_nhds
      ⟨mem_ball_self (sub_pos.mpr hsu),mem_ball.mpr (by unfold R; linarith)⟩
  have hl := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) (hz _ hr') (Or.inr (by simp))
  rw [mul_zero] at hl
  have lim := hl.add (he R hr)
  rw [zero_add] at lim
  obtain ⟨c,hc0,hcp⟩ := exists_between hp
  refine le_limsup_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [lim.eventually (gt_mem_nhds hc0),
    eventually_lt_of_lt_liminf (hcp.trans_le (ho O hO)), hd _ (hc (R+1))] with i hi hi' hiD
  obtain ⟨S,_,_,hS,hgood⟩ := hL (B i) hm _ ⟨τ i,ht i,rfl⟩
    _ _ isOpen_ball (hc R)
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith : R < R+1)))
    isOpen_ball (hc (R+1)) hiD 1 1 b one_pos le_rfl hs one_pos hb
  rw [ENNReal.ofReal_one,div_one] at hS
  have hn : ¬ O ⊆ S ∪ (bad (B i) b ∩ ball 0 R) := by
    intro h
    exact (not_lt_of_ge ((measure_mono h).trans ((measure_union_le _ _).trans
      (add_le_add hS le_rfl)))) (lt_trans hi hi')
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
  have hg := hgood y ⟨hy.2,fun h => hy' (.inl h)⟩
    (le_of_not_gt fun h => hy' (.inr ⟨h,hy.2⟩)) s ⟨hsp,hst.trans ht'.2⟩
  refine hg.trans (measure_mono ?_)
  intro z hz'
  have hyx : dist y x.val < u-s := hy.1
  exact mem_closedBall.mpr ((dist_triangle z y x.val).trans (by linarith [mem_ball.mp hz']))

lemma ratioMono (hm : 1 ≤ m) (hv : C.Stationary) (x : E N) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) : C.massRatio x s ≤ C.massRatio x r := by
  let lam : LocalVectorMeasure (Whole N) (E N) :=
    ⟨fun _ => 0, fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩
  have hl : C.HasNegativeFirstVariation lam := by
    intro X W _
    simp [hv X,lam]
  have hr := hs.trans_le hsr
  have had (t : ℝ) (ht : 0 < t) : C.admissibleRadius x t :=
    ⟨hm,mem_univ _,ht,subset_univ _⟩
  have hf (t : ℝ) (ht : 0 < t) : C.massRatio x t ≠ ∞ :=
    ENNReal.div_ne_top (C.ballMass_finite x (had t ht))
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht).ne')
  apply (ENNReal.toReal_le_toReal (hf s hs) (hf r hr)).mp
  have h := radial_exponential C x (r+1) (had _ (by linarith)) lam hl 0
    (by intro t _; simp [lam,LocalVectorMeasure.variation])
  simpa using h (show s ∈ Ioo 0 (r+1) from ⟨hs,by linarith⟩)
    ⟨hr,by linarith⟩ hsr

-- Compare at large R with the origin ball of radius R + dist x 0.
lemma ratioUpper (hm : 1 ≤ m) (hv : C.Stationary) (ht : θ < ∞)
    (h0 : ∀ R : ℝ, 0 < R → C.ballMass 0 R = θ * ω m * ENNReal.ofReal R ^ m)
    (x : E N) (s : ℝ) (hs : 0 < s) : C.massRatio x s ≤ θ * ω m := by
  have hl : Tendsto (fun R : ℝ => 1 + dist x 0 / R) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds (x := dist x 0) |>.div_atTop tendsto_id)
  have lim := ENNReal.Tendsto.const_mul (a := θ * ω m)
    (((ENNReal.continuous_pow m).tendsto _).comp (ENNReal.tendsto_ofReal hl))
    (Or.inr (ENNReal.mul_ne_top ht.ne (ω_lt_top m).ne))
  rw [ENNReal.ofReal_one,one_pow,mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop s] with R hR
  have hr := hs.trans_le hR
  refine (ratioMono C hm hv x hs hR).trans (ENNReal.div_le_of_le_mul ?_)
  have h : ball x R ⊆ ball 0 (R + dist x 0) := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt (by linarith [mem_ball.mp hy]))
  refine (measure_mono (μ := C.ambientWeight) h).trans ?_
  change C.ballMass 0 _ ≤ θ * ω m * ENNReal.ofReal (1 + dist x 0 / R) ^ m *
    ENNReal.ofReal R ^ m
  rw [h0 _ (by positivity), show R + dist x 0 = (1 + dist x 0 / R)*R by
    rw [add_mul,one_mul,div_mul_cancel₀ _ hr.ne'],ENNReal.ofReal_mul (by positivity),
    mul_pow,← mul_assoc (θ * ω m)]

lemma ratioLower (hm : 1 ≤ m) (hv : C.Stationary) (x : E N)
    (hx : θ ≤ C.lowerTheta x) (s : ℝ) (hs : 0 < s) : θ * ω m ≤ C.massRatio x s := by
  apply (ENNReal.le_div_iff_mul_le (.inl (ω_pos m).ne') (.inl (ω_lt_top m).ne)).mp
  refine hx.trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with t ht hts
  rw [C.densityRatio_massRatio _ _ ht]
  exact ENNReal.div_le_div_right (ratioMono C hm hv x ht (le_of_lt hts)) _

lemma liftOrigin (hθ : 0 < θ)
    (h0 : ∀ R : ℝ, 0 < R → C.ballMass 0 R = θ * ω m * ENNReal.ofReal R ^ m) :
    ∃ P : G N m, (⟨0,mem_univ _⟩, P) ∈ C.val.support := by
  have : CompactSpace (G N m) := plane_compact N m
  have hc : IsClosed (Prod.fst '' C.val.support) :=
    isClosedMap_fst_of_compactSpace _ Measure.isClosed_support
  let z : Whole N := ⟨0,mem_univ _⟩
  have hz : z ∈ closure (Prod.fst '' C.val.support) := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    have hp : 0 < C.val (base (Whole N) m ⁻¹' ball 0 ε) := by
      rw [← ball_eq,h0 ε he]
      exact ENNReal.mul_pos (mul_ne_zero hθ.ne' (ω_pos m).ne') (pow_ne_zero _ (ENNReal.ofReal_pos.mpr he).ne')
    obtain ⟨w,hw,hws⟩ := Measure.nonempty_inter_support_of_pos hp
    exact ⟨w.1,⟨w,hws,rfl⟩,dist_comm w.1 z ▸ (show dist w.1 z < ε from hw)⟩
  rw [hc.closure_eq] at hz
  obtain ⟨⟨y,P⟩,hp,hy⟩ := hz
  change y = z at hy
  subst y
  exact ⟨P,hp⟩

-- Normalization on the plane fixes the scalar from stationary constancy.
lemma planeUnit (P : G N m) :
    unitPlaneVarifold (Whole N) 0 P (base (Whole N) m ⁻¹' ball 0 1) = ω m := by
  have hm : MeasurableSet (base (Whole N) m ⁻¹' ball 0 1) :=
    measurableSet_ball.preimage (measurable_subtype_coe.comp measurable_fst)
  rw [unitPlaneVarifold,Measure.map_apply (show Measurable (fun x : Whole N => (x,P)) from measurable_id.prodMk measurable_const) hm,
    isOpen_univ.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply]
  change ((H (X := E N) m).restrict {x | x - 0 ∈ planeSubspace P})
    (Subtype.val '' ((Subtype.val : Whole N → E N) ⁻¹' ball 0 1)) = _
  rw [image_preimage_eq_of_subset (by simp [Whole]),Measure.restrict_apply measurableSet_ball]
  obtain ⟨B⟩ := plane_frame P
  let e : E m ≃ₗᵢ[ℝ] planeSubspace P := B.repr.symm
  let L := (planeSubspace P).subtypeₗᵢ.comp e.toLinearIsometry
  have eq : ball (0 : E N) 1 ∩ {x | x - 0 ∈ planeSubspace P} =
      L.toAffineIsometry '' ball 0 1 := by
    ext x
    simp only [mem_inter_iff,mem_ball,dist_zero_right,mem_ofPred_eq,sub_zero,mem_image]
    constructor
    · rintro ⟨hx,hp⟩
      let z : planeSubspace P := ⟨x,hp⟩
      refine ⟨e.symm z,by rw [e.symm.norm_map]; exact hx,?_⟩
      change (e (e.symm z)).val = x
      rw [e.apply_symm_apply]
    rintro ⟨y,hy,rfl⟩
    exact ⟨(L.norm_map y).trans_lt hy,(e y).property⟩
  rw [eq,H_affineIsometry_image,(lebesgueVolume_unitBalls _).1]

lemma flat (hm : 1 ≤ m) (hv : C.Stationary) (hp : 0 < θ) (ht : θ < ∞)
    (h0 : ∀ R : ℝ, 0 < R → C.ballMass 0 R = θ * ω m * ENNReal.ofReal R ^ m)
    (hl : ∀ x ∈ C.M, θ ≤ C.lowerTheta x.val) :
    ∃ P : G N m, C.val = θ • unitPlaneVarifold univ 0 P := by
  obtain ⟨P,hP⟩ := liftOrigin C hp h0
  have hs : C.M ⊆ {x | x.val - 0 ∈ planeSubspace P} := by
    intro x hx
    have eq (s : ℝ) (hs : 0 < s) : C.massRatio x.val s = θ * ω m :=
      le_antisymm (ratioUpper C hm hv ht h0 _ _ hs) (ratioLower C hm hv _ (hl x hx) _ hs)
    have h := radial_support C x.val hm hv
      (fun r s hr hs => (eq r hr).trans (eq s hs).symm) _ hP
    change x.val - 0 ∈ planeSubspace P
    exact neg_sub 0 x.val ▸ (planeSubspace P).neg_mem (show 0 - x.val ∈ planeSubspace P from h)
  obtain ⟨c,_,hc⟩ := stationaryPlane C 0 P (.inl rfl) hv hs
  have he := h0 1 one_pos
  rw [TangentExtraction.ball_eq,hc,Measure.smul_apply,planeUnit,smul_eq_mul,ENNReal.ofReal_one,one_pow,mul_one] at he
  rw [(ENNReal.mul_left_inj (ω_pos m).ne' (ω_lt_top m).ne).mp he] at hc
  exact ⟨P,hc⟩

end FlatTangent
open FlatTangent

theorem fullDensityTangentPlane : fullDensityTangentPlaneSpec := by
  intro N m U V hm a ha θ hp ht hd ν hν hratio hap r hr hlim C hc
  obtain ⟨hex,B,τ,hB,hτ,φ,W,hφ,hw,hstat,h0⟩ :=
    stationaryTangentExtraction V hm a ha θ hp ht hd ν hν hratio r hr hlim
  have hb := fun i => (hB i).1
  have hv : VaguelyConverges atTop (fun i => (B i).val.map
      (liftB (η a (r i) '' U) m)) C.val := by
    intro f
    simp_rw [hb]
    exact hc f
  have eq : W = C := by
    have : LocallyCompactSpace (Whole N) := isOpen_univ.locallyCompactSpace
    have : CompactSpace (G N m) := plane_compact N m
    have : W.val.Regular := W.property.2.2.2.2.1
    have : C.val.Regular := C.property.2.2.2.2.1
    apply Subtype.ext
    exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
      tendsto_nhds_unique (hw f) ((hv f).comp hφ.tendsto_atTop)
  subst W
  refine flat C hm hstat hp ht h0 ?_
  intro x hx
  by_contra! hh
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hh
  have hf := ENNReal.ofReal_toReal (hb₂.trans ht).ne
  have hpos := ENNReal.toReal_pos (lt_of_le_of_lt zero_le hb₁).ne' (hb₂.trans ht).ne
  have hexcep := exceptional V ht hd hr hlim B hb b.toReal
    (hap _ hpos (hf.trans_lt hb₂))
  have hl := lowerSupport B C hm hex hv τ (fun i => (hB i).2) hτ _ hpos hexcep x hx
  exact hb₁.not_ge (hf.symm.le.trans hl)

end A056
