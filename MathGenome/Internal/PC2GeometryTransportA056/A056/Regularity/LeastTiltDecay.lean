import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.LeastTiltDecay
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_ONE_STEP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GoodTiltGraph

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_ONE_STEP
noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal
namespace A056.Varifold
namespace Decay
variable {N m : ℕ} {U W : Set (E N)}

lemma minimum (V : Varifold U m) (P : G N m) (x : E N) (r : ℝ) :
    ∃ Q, V.tilt Q x r = V.leastTilt x r := by
  let μ := V.val.restrict {z : GrassmannBundle U m | z.1.val ∈ ball x r}
  let f := fun Q : G N m => fun z : GrassmannBundle U m =>
    ENNReal.ofReal (projectionGapSq z.2 Q)
  have hs : LowerSemicontinuous (fun Q => ∫⁻ z, f Q z ∂μ) := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro Q
    refine le_trans ?_ (lintegral_liminf_le (μ := μ) (f := f) (u := 𝓝 Q)
      fun R => ((continuous_projectionGapSq R).measurable.comp measurable_snd).ennreal_ofReal)
    apply lintegral_mono
    intro z
    have hc : Continuous (fun R => f R z) := by
      apply ENNReal.continuous_ofReal.comp (f := fun R : G N m => projectionGapSq z.2 R)
      unfold projectionGapSq
      fun_prop
    exact (hc.tendsto Q).liminf_eq.ge
  let := plane_compact N m
  obtain ⟨Q,_,hq⟩ := (hs.lowerSemicontinuousOn univ).exists_isMinOn
    (show (univ : Set (G N m)).Nonempty from ⟨P,trivial⟩) isCompact_univ
  refine ⟨Q,le_antisymm (le_iInf fun R => ?_) (iInf_le _ Q)⟩
  exact ENNReal.div_le_div_right (hq (show R ∈ univ from trivial)) _

open Rescaling
local notation "D" => ball (0 : E N) 1
local notation "Iₙ" => LinearIsometryEquiv.refl ℝ (E N)

lemma zoomTilt (V B : Varifold D m) (P : G N m) (x : E N) {r s : ℝ} (hr : 0 < r)
    (hs : s ≤ 1) (i : D ⊆ forward x r Iₙ '' D)
    (hb : B.val = (V.push (simDiff x r Iₙ hr V.property.1)).comap
      (fun z : GrassmannBundle D m => (inclusion i z.1,z.2))) :
    B.tilt P 0 s = V.tilt P x (s*r) := by
  let A := simDiff x r Iₙ hr V.property.1
  let k := fun z : GrassmannBundle D m => (inclusion i z.1,z.2)
  let u := {z : GrassmannBundle D m | z.1.val ∈ ball 0 s}
  have hu : MeasurableSet u := (measurable_subtype_coe.comp measurable_fst) measurableSet_ball
  have hk : MeasurableEmbedding k :=
    ((IsOpenEmbedding.of_comp (inclusion i) A.property.2.1.isOpenEmbedding_subtypeVal
      B.property.1.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id).measurableEmbedding
  have pre : bundleMap A ⁻¹' (k '' u) =
      {z : GrassmannBundle D m | z.1.val ∈ ball x (s*r)} := by
    ext z
    have iff' : forward x r Iₙ z.1.val ∈ ball 0 s ↔ z.1.val ∈ ball x (s*r) := by
      change r⁻¹ • (z.1.val - x) ∈ ball (0 : E N) s ↔ _
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
        inv_mul_lt_iff₀ hr,mem_ball,dist_eq_norm,mul_comm s]
    rw [mem_ofPred_eq,← iff']
    constructor
    · rintro ⟨w,hw,he⟩
      have eq : w.1.val = forward x r Iₙ z.1.val := congrArg (fun t => t.1.val) he
      rwa [← eq]
    · intro h
      exact ⟨(⟨_,ball_subset_ball hs h⟩,(bundleMap A z).2),h,rfl⟩
  let g := fun z : GrassmannBundle (forward x r Iₙ '' D) m =>
    ENNReal.ofReal (projectionGapSq z.2 P)
  have hg : Measurable g := ((continuous_projectionGapSq P).comp continuous_snd).measurable.ennreal_ofReal
  have hplane (z : GrassmannBundle D m) : g (bundleMap A z) =
      ENNReal.ofReal (projectionGapSq z.2 P) := by
    have he : (bundleMap A z).2 = z.2 :=
      Subtype.ext (ContinuousLinearMap.ext fun v => Rescaling.proj x r Iₙ hr z.1 z.2 v)
    simp only [g,he]
  change (∫⁻ z in u, g (k z) ∂B.val) / _ = _
  rw [← hk.lintegral_map,hb,hk.restrict_comap,hk.map_comap,Measure.restrict_restrict hk.measurableSet_range,
    inter_eq_self_of_subset_right (image_subset_range _ _),push_eq,Measure.restrict_smul,
    lintegral_smul_measure,setLIntegral_map (hk.measurableSet_image.mpr hu) hg
      (GrassmannPush.bundle_continuous A).1.measurable,pre,tilt,mul_comm s r,
    ENNReal.ofReal_mul hr.le,mul_pow,ENNReal.ofReal_pow (inv_pos.mpr hr).le,
    ENNReal.ofReal_inv_of_pos hr,← ENNReal.inv_pow,smul_eq_mul]
  simp only [mul_comm r s,hplane,div_eq_mul_inv,ENNReal.mul_inv (a := ENNReal.ofReal r ^ m)
    (b := ENNReal.ofReal s ^ m) (by
    exact Or.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')) (by
    exact Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  ac_rfl

def Improves (N m : ℕ) (a t : ℝ) : Prop :=
  ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m) (H : ↥(ball (0 : E N) 1) → E N), V.UnitScale P H t →
    V.curvatureBound H ≤ V.tilt P 0 1 → ∃ Q, V.tilt Q 0 a ≤ V.tilt P 0 1 / 2

set_option maxHeartbeats 800000 in
lemma improve {V : Varifold D m} {P : G N m} {H : ↥D → E N} {ε a t r : ℝ}
    (hu : V.UnitScale P H ε) (ht : 0 < t) (ha : a ≤ 1) (step : Improves N m a t)
    {x : E N} (hx : x ∈ V.relativeSupport) (hr : 0 < r) (hs : ball x r ⊆ D)
    (hm : V.ballMass x r ≤ (ω m + ENNReal.ofReal t) * ENNReal.ofReal r ^ m)
    (Q : G N m) (hq : V.tilt Q x r ≤ ENNReal.ofReal t)
    (hc : ENNReal.ofReal r * V.curvatureBound H ≤ V.tilt Q x r) :
    V.leastTilt x (a*r) ≤ V.tilt Q x r / 2 := by
  obtain ⟨h1,h2,_,hi,_,hH,_⟩ := hu
  have i : D ⊆ forward x r Iₙ '' D := by
    intro y hy
    refine ⟨back x r Iₙ y,hs ((Good.forward_ball _ _ hr).mp ?_),right x r Iₙ hr y⟩
    rwa [right x r Iₙ hr]
  obtain ⟨L,hL,h⟩ := transform V x r hr Iₙ
  have eq : L = simDiff x r Iₙ hr V.property.1 := Subtype.ext hL
  subst L
  obtain ⟨B,j,hb,hj,hw,hM,_,_,_,hcur,hnorm⟩ := h D isOpen_ball i
  have hiB : B.IsIntegral := by
    obtain ⟨S,θ,T,hp,_⟩ := id hi
    obtain ⟨A,ha',_,_,hA⟩ := RectifiablePush.push h1 hp (simDiff x r Iₙ hr V.property.1)
    exact Good.cutIntegral i A B (by rwa [ha']) (hA hi)
  have hz : 0 ∈ B.relativeSupport := by
    let z : ↥D := ⟨0,mem_ball_self one_pos⟩
    refine ⟨z,?_,rfl⟩
    obtain ⟨w,hw',he⟩ := hx
    have hjw : j z = w := Subtype.ext (by rw [hj,back]; simp [z,he])
    rwa [hM,mem_preimage,hjw]
  have mass : B.ballMass 0 1 ≤ ω m + ENNReal.ofReal t := by
    have ej : MeasurableEmbedding j := by
      apply IsOpenEmbedding.measurableEmbedding
      apply IsOpenEmbedding.of_comp j V.property.1.isOpenEmbedding_subtypeVal
      rw [show Subtype.val ∘ j = (simHomeo x r Iₙ hr).symm ∘ (Subtype.val : ↥D → E N) from funext hj]
      exact (simHomeo x r Iₙ hr).symm.isOpenEmbedding.comp B.property.1.isOpenEmbedding_subtypeVal
    rw [← PlaneLimit.total,hw,Measure.smul_apply,ej.comap_apply,smul_eq_mul,
      ENNReal.ofReal_pow (inv_pos.mpr hr).le,ENNReal.ofReal_inv_of_pos hr,← ENNReal.inv_pow,
      mul_comm,← div_eq_mul_inv,ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    unfold ballMass ambientWeight at hm
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball] at hm
    apply le_trans (measure_mono _) hm
    rintro _ ⟨y,_,rfl⟩
    rw [mem_preimage,hj,← Good.forward_ball _ _ hr,right x r Iₙ hr]
    exact y.property
  let K := fun y => r • Iₙ (H (j y))
  have hK : B.curvatureBound K ≤ V.tilt Q x r := by
    have norm := hnorm H univ ∞ MeasurableSet.univ ENNReal.top_ne_zero
    simp only [Measure.restrict_univ,ENNReal.toReal_top,div_zero,sub_zero,Real.rpow_one] at norm
    unfold curvatureBound K
    rw [norm]
    exact le_trans (mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le) hc
  have hq' := Good.cutTilt V B Q x hr i hb
  have hsmall := hK.trans hq
  obtain ⟨R,hR⟩ := step Q B K ⟨h1,h2,ht.le,hiB,hz,
    ⟨hcur H hH.1,hsmall.trans_lt ENNReal.ofReal_lt_top⟩,mass,hsmall,hq'.le.trans hq⟩
    (hK.trans hq'.ge)
  rw [hq',zoomTilt V B R x hr ha i hb] at hR
  exact (iInf_le _ R).trans hR

lemma restrictTilt (V : Varifold U m) (P : G N m) {x y : E N} {s r k : ℝ}
    (hr : 0 < r) (hk : 0 ≤ k) (_hs : 0 < s) (h : ball x s ⊆ ball y r)
    (hkr : r ≤ k*s) :
    V.leastTilt x s ≤ ENNReal.ofReal (k^m) * V.tilt P y r := by
  refine le_trans (iInf_le (fun Q => V.tilt Q x s) P) ?_
  unfold tilt
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm (ENNReal.ofReal _),mul_assoc,ENNReal.ofReal_pow hk,← mul_pow,
    ← ENNReal.ofReal_mul hk]
  have le := pow_le_pow_left₀ (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal r from zero_le)
    (ENNReal.ofReal_le_ofReal hkr) m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le zero_le)
  rw [ENNReal.div_mul_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  exact lintegral_mono_set (fun z hz => h hz)

def energy (V : Varifold U m) (x : E N) (H : U → E N) (a r : ℝ) :=
  V.leastTilt x r + ENNReal.ofReal (4 * a⁻¹ ^ m * r) * V.curvatureBound H

lemma contract {V : Varifold D m} {P : G N m} {H : ↥D → E N} {ε a t r : ℝ}
    (hu : V.UnitScale P H ε) (ht : 0 < t) (ha : 0 < a) (ha' : a < 1/4)
    (step : Improves N m a t) {x : E N} (hx : x ∈ V.relativeSupport)
    (hr : 0 < r) (hs : ball x r ⊆ D)
    (hm : V.ballMass x r ≤ (ω m + ENNReal.ofReal t) * ENNReal.ofReal r ^ m)
    (hsmall : energy V x H a r ≤ ENNReal.ofReal t) :
    energy V x H a (a*r) ≤ ENNReal.ofReal (3/4) * energy V x H a r := by
  obtain ⟨Q,hq⟩ := minimum V P x r
  have ha1 : a ≤ 1 := by linarith
  let L := 4 * a⁻¹ ^ m
  have hl : 0 < L := by unfold L; positivity
  let c := V.curvatureBound H
  have cur : ENNReal.ofReal (L*(a*r)) * c ≤
      ENNReal.ofReal (1/4) * (ENNReal.ofReal (L*r) * c) := by
    rw [← mul_assoc (ENNReal.ofReal (1/4)),← ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (by nlinarith [mul_le_mul_of_nonneg_right ha'.le (mul_pos hl hr).le])) zero_le
  unfold energy at hsmall ⊢
  rw [mul_add]
  by_cases hc : ENNReal.ofReal r * c ≤ V.tilt Q x r
  · have hq' : V.tilt Q x r ≤ ENNReal.ofReal t :=
      hq.le.trans (le_self_add.trans hsmall)
    refine add_le_add ((improve hu ht ha1 step hx hr hs hm Q hq' hc).trans ?_)
      (cur.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) zero_le))
    rw [hq,ENNReal.div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_inv_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have hsub := restrictTilt V Q hr (inv_pos.mpr ha).le (mul_pos ha hr)
      (ball_subset_ball (mul_le_of_le_one_left hr.le ha1) (x := x))
      (by rw [inv_mul_cancel_left₀ ha.ne'])
    have he : V.leastTilt x (a*r) ≤ ENNReal.ofReal (1/4) * (ENNReal.ofReal (L*r) * c) := by
      refine (hsub.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hc) zero_le)).trans_eq ?_
      rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by norm_num),show 1/4*(L*r) = a⁻¹^m*r by unfold L; ring]
    refine le_trans ?_ le_add_self
    refine (add_le_add he cur).trans ?_
    rw [← add_mul,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) zero_le

lemma iterate {f : ℝ → ℝ≥0∞} {a t b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 ≤ b) (hbt : b ≤ t)
    (init : f (1/2) ≤ ENNReal.ofReal b)
    (next : ∀ s, 0 < s → s ≤ 1/2 → f s ≤ ENNReal.ofReal t →
      f (a*s) ≤ ENNReal.ofReal (3/4) * f s) (n : ℕ) :
    f (a^n/2) ≤ ENNReal.ofReal ((3/4)^n*b) := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    have hp := pow_le_one₀ ha.le ha'.le (n := n)
    have hsmall : (3/4)^n*b ≤ t :=
      (mul_le_of_le_one_left hb (pow_le_one₀ (by norm_num) (by norm_num))).trans hbt
    rw [pow_succ',mul_div_assoc,pow_succ',mul_assoc,ENNReal.ofReal_mul (by norm_num)]
    exact (next _ (by positivity) (by linarith) (ih.trans
      (ENNReal.ofReal_le_ofReal hsmall))).trans (mul_le_mul_of_nonneg_left ih zero_le)

lemma exponent {a : ℝ} (ha : 0 < a) (ha' : a < 1/4) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ β = Real.log (4/3) / Real.log (1/a) ∧ a^β = 3/4 := by
  have h : 4/3 < 1/a := (lt_div_iff₀ ha).mpr (by linarith)
  have h1 := Real.log_pos (show (1 : ℝ) < 4/3 by norm_num)
  have h2 := Real.log_pos (show 1 < 1/a by linarith)
  refine ⟨_,div_pos h1 h2,(div_lt_one h2).mpr (Real.log_lt_log (by norm_num) h),rfl,?_⟩
  apply Real.log_injOn_pos (by simp only [mem_Ioi]; positivity) (by norm_num)
  rw [Real.log_rpow ha,show (3/4 : ℝ) = (4/3)⁻¹ by norm_num,Real.log_inv]
  have hn : Real.log a = -Real.log (1/a) := by rw [one_div,Real.log_inv,neg_neg]
  rw [hn,mul_neg,div_mul_cancel₀ _ h2.ne']

lemma between {V : Varifold D m} (P : G N m) {H : ↥D → E N} {a r β b : ℝ}
    {x : E N} (ha : 0 < a) (ha' : a < 1) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hβ : 0 < β) (heq : a^β = 3/4) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, energy V x H a (a^n/2) ≤ ENNReal.ofReal ((3/4)^n*b)) :
    V.leastTilt x r ≤ ENNReal.ofReal (a⁻¹^m * (2/a)^β * b * r^β) := by
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near_of_lt_one (show 0 < 2*r by positivity)
    (by linarith) ha ha'
  rw [pow_succ'] at hl
  obtain ⟨Q,hq⟩ := minimum V P x (a^n/2)
  have hsub : ball x r ⊆ ball x (a^n/2) := ball_subset_ball (by linarith)
  have hle : a^n/2 ≤ a⁻¹*r := (le_inv_mul_iff₀ ha).mpr (by linarith)
  have ht := restrictTilt V Q (by positivity) (inv_pos.mpr ha).le hr hsub hle
  rw [hq] at ht
  have hE : V.leastTilt x (a^n/2) ≤ ENNReal.ofReal ((3/4)^n*b) :=
    le_trans le_self_add (h n)
  refine (ht.trans (mul_le_mul_of_nonneg_left hE zero_le)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← heq,Real.rpow_pow_comm ha.le]
  apply ENNReal.ofReal_le_ofReal
  have hp : a^n ≤ 2/a*r := by rw [div_mul_eq_mul_div,le_div_iff₀ ha]; nlinarith
  calc
    _ ≤ a⁻¹^m * (((2/a*r)^β)*b) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity) hr.le]; ring

lemma massBound {V : Varifold D m} {x : E N} {b t : ℝ} (hb : b ≤ t)
    (h : ∀ s : ℝ, 0 < s → s < 1/2 →
      V.ballMass x s ≤ (ω m + ENNReal.ofReal b) * ENNReal.ofReal s ^ m)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    V.ballMass x r ≤ (ω m + ENNReal.ofReal t) * ENNReal.ofReal r ^ m := by
  apply le_of_tendsto (V.ballMass_left x r)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hr)] with s hs hs'
  have hsr : s < r := hs
  exact (h s hs' (hsr.trans_le hr')).trans (by gcongr)

lemma start {V : Varifold D m} {P : G N m} {H : ↥D → E N} {ε a : ℝ}
    (hu : V.UnitScale P H ε) (ha : 0 < a) {x : E N} (hx : x ∈ ball 0 (1/4)) :
    energy V x H a (1/2) ≤ ENNReal.ofReal (((2:ℝ)^m + 4*a⁻¹^m/2)*ε) := by
  have hε := hu.2.2.1
  have hin : ball x (1/2) ⊆ D :=
    ball_subset_ball' (by have := mem_ball.mp hx; linarith)
  have h := restrictTilt V P one_pos (show (0 : ℝ) ≤ 2 by norm_num)
    (by norm_num) hin (by norm_num)
  have hc := hu.2.2.2.2.2.2.2.1
  have he := hu.2.2.2.2.2.2.2.2
  unfold energy
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := (2:ℝ)^m) (by positivity),ENNReal.ofReal_mul (p := 4*a⁻¹^m/2) (by positivity),
    ← mul_one_div (4*a⁻¹^m) 2]
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_left he zero_le))
    (mul_le_mul_of_nonneg_left hc zero_le)

end Decay
open Decay

set_option maxHeartbeats 800000 in
theorem leastTiltDecay_conditional (one : OneStepSpec.oneStep) :
    LeastTiltSpec.leastTiltDecay := by
  intro N m hm hn
  obtain ⟨a,t,ha,ha',ht,step⟩ := one hm hn
  have ha1 : a < 1 := by linarith
  obtain ⟨β,hβ,hβ',hlog,hpow⟩ := exponent ha ha'
  let b := min t (1/4)
  have hb : 0 < b := lt_min ht (by norm_num)
  obtain ⟨d,hd,flat⟩ := flatLimit (N := N) (m := m) b hb
    ((min_le_right _ _).trans_lt (by norm_num))
  let L := 4*a⁻¹^m
  let A := (2:ℝ)^m + L/2
  let C := a⁻¹^m * (2/a)^β * A
  have hl : 0 < L := by unfold L; positivity
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨min d (t/(A+C+L)),a,β/2,C,lt_min hd (by positivity),ha,ha',
    by positivity,by linarith,by linarith,hC,?_⟩
  intro ε hδ P V H hu x hx r hr hr'
  have hε := hu.2.2.1
  have hbudget := (le_div_iff₀ (show 0 < A+C+L by positivity)).mp (le_min_iff.mp hδ).2
  have hinit : A*ε ≤ t := by nlinarith [mul_nonneg hC.le hε,mul_nonneg hl.le hε]
  have hfinal : C*ε + L*ε ≤ t := by nlinarith [mul_nonneg hA.le hε]
  have mass := (flat P V H (Good.enlarge hu (le_min_iff.mp hδ).1)).2 x hx.2
  let f := energy V x H a
  have next : ∀ s, 0 < s → s ≤ 1/2 → f s ≤ ENNReal.ofReal t →
      f (a*s) ≤ ENNReal.ofReal (3/4) * f s := by
    intro s hs hs'
    have hin : ball x s ⊆ ball 0 1 :=
      ball_subset_ball' (by have := mem_ball.mp hx.2; linarith)
    exact contract hu ht ha ha' step hx.1 hs hin (massBound (min_le_left _ _) mass hs hs')
  have seq := iterate (f := f) ha ha1 (mul_nonneg hA.le hε) hinit (start hu ha hx.2) next
  have decay : V.leastTilt x r ≤ ENNReal.ofReal (C*ε*r^β) := by
    unfold C
    rw [mul_assoc (a⁻¹^m * (2/a)^β) A ε]
    exact between P ha ha1 hr hr' hβ hpow (mul_nonneg hA.le hε) seq
  have hs : f r ≤ ENNReal.ofReal t := by
    have h1 : r ≤ 1 := by linarith
    have hle : C*ε*r^β ≤ C*ε :=
      mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hr.le h1 hβ.le)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hfinal)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hl.le]
    exact add_le_add (decay.trans (ENNReal.ofReal_le_ofReal hle))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hl.le h1))
        hu.2.2.2.2.2.2.2.1)
  refine ⟨minimum V P x r,?_,?_⟩
  · have h := next r hr hr' hs
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at h
    exact h
  · rw [show 2*(β/2) = β by ring]
    exact decay

end A056.Varifold

theorem _root_.«A056».«Varifold».«leastTiltDecay» : _root_.«A056».«Varifold».«LeastTiltSpec».«leastTiltDecay» :=
  @_root_.«A056».«Varifold».«leastTiltDecay_conditional» (@_root_.«A056».«Varifold».«oneStep»)
