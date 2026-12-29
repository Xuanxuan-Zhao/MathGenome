import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_TANGENT_CONE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_INTEGRAL_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_CONSTANCY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_DENSITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TangentConeData
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal CompactlySupported
namespace A056.Varifold
namespace Blowup
open TangentExtraction DensityLimitSpec
open private ballOpen from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_RADIAL
open private B mb bm varEq from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_LP
open private properties moveBound from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.UpperDensityLimit
variable {N m : ℕ} {U : Set (E N)} {V : Varifold U m} {H : U → E N}
  {p : ℝ} {x : E N} {R : ℝ}

lemma rep (h : V.HasGeneralizedMeanCurvature H) :
    ∃ ν : LocalVectorMeasure U (E N), V.HasFirstVariation ν ∧
      (∀ a t, CurvatureSpec.localRepresentation V a t ν (-H)) ∧
      ∃ l, V.HasNegativeFirstVariation l ∧
        ∀ a t, CurvatureSpec.localRepresentation V a t l H := by
  obtain ⟨_,ν,hν,he⟩ := h
  let l : LocalVectorMeasure U (E N) := ⟨fun W => -ν.val W, by
    constructor
    · intro W
      rw [VectorMeasure.variation_neg]
      exact ν.property.1 W
    · intro W Z hW
      rw [VectorMeasure.restrict_neg, ν.property.2 W Z hW]⟩
  refine ⟨ν,hν,?_,l,?_,?_⟩
  · intro a t W s hs _ hw
    simp [he W s hs, inter_eq_left.mpr hw, integral_neg]
  · intro X W hX
    simp only [l, VectorMeasure.integral_neg_vectorMeasure, neg_neg]
    exact hν X W hX
  · intro a t W s hs _ hw
    simp [l,he W s hs,inter_eq_left.mpr hw]

lemma localBound (h : V.HasGeneralizedMeanCurvature H) (hp : (m : ℝ) < p)
    (ha : V.admissibleRadius x R) {A : ℝ}
    (hL : eLpNorm H (ENNReal.ofReal p) (V.weight.restrict (B x R)) ≤ ENNReal.ofReal A)
    (hA : 0 ≤ A) : bound V x R (some p) A := by
  obtain ⟨_,_,_,l,hl,he⟩ := rep h
  refine ⟨ha,l,H,hl,he x R,hp,lt_of_le_of_lt hL ENNReal.ofReal_lt_top,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq (ENNReal.toReal_ofReal hA)

lemma finiteExponent (_h : V.HasGeneralizedMeanCurvature H) (hm : 1 ≤ m)
    {q : ℝ≥0∞} (hq : (m : ℝ≥0∞) < q)
    (hl : ∀ K : Set U, IsCompact K → MemLp H q (V.weight.restrict K))
    (a : U) : ∃ p R : ℝ, (m : ℝ) < p ∧ V.admissibleRadius a.val R ∧
      MemLp H (ENNReal.ofReal p) (V.weight.restrict (B a.val R)) := by
  obtain ⟨s,hs,hsq⟩ := exists_between hq
  have hf := hsq.ne_top
  have hp : (m : ℝ) < s.toReal := by
    rw [← ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hf]
    simpa using hs
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp (V.property.1.mem_nhds a.property)
  refine ⟨_,_,hp,⟨hm,a.property,hR,hr⟩,?_⟩
  have hk := compactPre (isCompact_closedBall _ _) hr
  have := (GrassmannPush.weight_radon V).2.1
  have := isFiniteMeasure_restrict.mpr (hk.measure_lt_top (μ := V.weight)).ne
  rw [ENNReal.ofReal_toReal hf]
  apply ((hl _ hk).mono_exponent hsq.le).mono_measure
  exact Measure.restrict_mono (fun z hz => mem_closedBall.mpr (by
    change dist z.val a.val ≤ R; rw [dist_eq_norm]; exact le_of_lt hz)) le_rfl

lemma variation (hm : 1 ≤ m) (hp : (m : ℝ) < p)
    {ν : LocalVectorMeasure U (E N)}
    (he : ∀ a t, CurvatureSpec.localRepresentation V a t ν (-H))
    (ha : V.admissibleRadius 0 (R+1))
    (hL : MemLp H (ENNReal.ofReal p) (V.weight.restrict (B 0 R))) :
    ν.variation (Subtype.val ⁻¹' ball (0 : E N) R) ≤
      eLpNorm H (ENNReal.ofReal p) (V.weight.restrict (B 0 R)) *
        V.ballMass 0 R ^ (1-1/p) := by
  have hp0 : 0 < p := (Nat.cast_nonneg m).trans_lt hp
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr
    ((show (1:ℝ) ≤ m by exact_mod_cast hm).trans hp.le)
  obtain ⟨W,hw⟩ := ballOpen V 0 ha
  have hs : B (U := U) 0 R ⊆ W.val := fun z hz => hw (lt_trans hz (lt_add_one R))
  have hEq : (Subtype.val : U → E N) ⁻¹' ball 0 R = B 0 R := by
    ext z; simp only [mem_preimage,mem_ball,dist_eq_norm,B,mem_ofPred]
  have : IsFiniteMeasure (V.weight.restrict (B 0 R)) := by
    constructor
    rw [Measure.restrict_apply_univ,bm]
    exact lt_of_le_of_lt (measure_mono (ball_subset_ball (lt_add_one R).le))
      (V.ballMass_finite _ ha).lt_top
  have hi := hL.integrable hp'
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp' hi.1
  rw [Measure.restrict_apply_univ, bm, ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hp0.le] at hh
  rw [hEq,← inter_eq_left.mpr hs, ← Measure.restrict_apply (mb 0 R),
    LocalVectorMeasure.variation_restrict, varEq V 0 (he 0 _) W hw (lt_add_one R) hi.neg,
    eLpNorm_neg]
  rw [inter_eq_left.mpr hs]
  exact hh

lemma rescaled (h : V.HasGeneralizedMeanCurvature H) (hi : V.IsIntegral)
    (hm : 1 ≤ m) (a : E N) {s : ℝ} (hs : 0 < s) (p : ℝ) (hp : (m : ℝ) < p) :
    ∃ (W : Varifold (η a s '' U) m) (G : ↥(η a s '' U) → E N),
      W.val = V.rescale a s hs ∧ W.IsIntegral ∧ W.HasGeneralizedMeanCurvature G ∧
      (∀ y : ↥(η a s '' U), ∀ c, W.HasTheta y.val c → V.HasTheta (a + s • y.val) c) ∧
      ∀ t, eLpNorm G (ENNReal.ofReal p) (W.weight.restrict (B 0 t)) ≤
        ENNReal.ofReal (s ^ (1 - (m : ℝ)/p)) *
        eLpNorm H (ENNReal.ofReal p) (V.weight.restrict (B a (s*t))) := by
  let Q := LinearIsometryEquiv.refl ℝ (E N)
  obtain ⟨F,hF,hf⟩ := Rescaling.transform V a s hs Q
  obtain ⟨W,j,hw,hj,_,_,ht,_,_,hg,hn⟩ := hf (η a s '' U)
    (V.rescaleDiffeo a s hs).property.2.1 (Subset.refl _)
  have he : W.val = V.rescale a s hs := by
    have eq : F = V.rescaleDiffeo a s hs := Subtype.ext hF
    change W.val = (V.push F).comap (fun x => x) at hw
    rw [Measure.comap_id] at hw
    exact hw.trans (congrArg V.push eq)
  refine ⟨W,_,he,?_,hg H h,?_,?_⟩
  · obtain ⟨M,w,T,hv,_⟩ := id hi
    obtain ⟨P,hP,_,_,hiP⟩ := RectifiablePush.push hm hv (V.rescaleDiffeo a s hs)
    exact (show P = W from Subtype.ext (hP.trans he.symm)) ▸ hiP hi
  · intro y c hy
    have eq : a + s • y.val = (j y).val := by rw [hj,add_comm]; rfl
    rw [eq]; exact (ht y c).mp hy
  · intro t
    have hp0 := (Nat.cast_nonneg m).trans_lt hp
    rw [hn H _ _ (mb 0 t) (ENNReal.ofReal_pos.mpr hp0).ne', ENNReal.toReal_ofReal hp0.le]
    apply mul_le_mul_right
    apply eLpNorm_mono_measure
    apply Measure.restrict_mono _ le_rfl
    rintro _ ⟨y,hy,rfl⟩
    change ‖(j y).val - a‖ < s*t
    rw [hj]
    change ‖s • y.val + a - a‖ < s*t
    rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hs.le]
    apply mul_lt_mul_of_pos_left _ hs
    simpa [B] using hy

variable {D : ℕ → Set (E N)} {v : ∀ i, Varifold (D i) m}
    {G : ∀ i, D i → E N} {C : Varifold (Whole N) m}
    {τ : ∀ i, LocalVectorMeasure (D i) (E N)}
    {b : ℝ≥0∞} {T : ℕ → ℝ} {W : ℕ → Varifold (Whole N) m}

lemma limitVariation (hm : 1 ≤ m) (hp : (m : ℝ) < p)
    (hd : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ D i)
    (he : ∀ i a t, CurvatureSpec.localRepresentation (v i) a t (τ i) (-(G i)))
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun i => eLpNorm (G i) (ENNReal.ofReal p)
      ((v i).weight.restrict (B 0 R))) atTop (𝓝 0))
    (hb : b ≠ ∞)
    (hmass : ∀ R : ℝ, 0 < R → Tendsto (fun i => (v i).ballMass 0 R) atTop
      (𝓝 (b * ENNReal.ofReal R ^ m))) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun i => (τ i).variation (Subtype.val ⁻¹' ball (0 : E N) R)) atTop (𝓝 0) := by
  have hp1 := (show (1:ℝ) ≤ m by exact_mod_cast hm).trans_lt hp
  have hq : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < p)).mpr (by linarith))
  have hf := ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.mul_ne_top hb
    (ENNReal.pow_ne_top (n := m) (ENNReal.ofReal_ne_top (r := R))))
  have lim := ENNReal.Tendsto.mul (hl R hR) (Or.inr hf)
    ((hmass R hR).ennrpow_const (1-1/p)) (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hd _ (isCompact_closedBall 0 (R+1)),
    (hl R hR).eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hi hi'
  have hr : 0 < R+1 := by positivity
  exact variation hm hp (he i) ⟨hm,hi (mem_closedBall_self hr.le),hr,hi⟩ hi'

lemma weakTrunc
    (hw : ∀ i, (W i).val = ((v i).val.map (liftB (D i) m)).restrict
      (base (Whole N) m ⁻¹' ball 0 (T i)))
    (hT : Tendsto T atTop atTop)
    (hv : VaguelyConverges atTop (fun i => (v i).val.map (liftB (D i) m)) C.val) :
    WeaklyConverges atTop W C := by
  intro f
  have hc : Continuous (base (Whole N) m) := continuous_subtype_val.comp continuous_fst
  obtain ⟨R,_,hs⟩ := (f.hasCompactSupport.image hc).isBounded.subset_ball_lt 0 0
  apply (hv f).congr'
  filter_upwards [hT.eventually (eventually_ge_atTop R)] with i hi
  rw [hw,setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  exact image_eq_zero_of_notMem_tsupport fun h => hz (ball_subset_ball hi (hs (mem_image_of_mem _ h)))

lemma moving (hm : 1 ≤ m) (hp : (m : ℝ) < p)
    (hd : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ D i)
    (hg : ∀ i, (v i).HasGeneralizedMeanCurvature (G i))
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun i => eLpNorm (G i) (ENNReal.ofReal p)
      ((v i).weight.restrict (B 0 R))) atTop (𝓝 0))
    (hv : VaguelyConverges atTop (fun i => (v i).val.map (liftB (D i) m)) C.val)
    (hs : C.Stationary) {y : ℕ → E N} (hy : Tendsto y atTop (𝓝 x)) :
    limsup (fun i => (v i).theta (y i)) atTop ≤ C.theta x ∧
    ∀ᶠ i in atTop, ∃ z : D i, z.val = y i ∧ (v i).HasTheta (y i) ((v i).theta (y i)) := by
  let t := 2 * (dist x 0 + 1)
  have ht : 0 < t := by unfold t; positivity
  have hB : ∀ᶠ i in atTop, bound (v i) x (t/2) (some p) 1 := by
    filter_upwards [hd _ (isCompact_closedBall 0 t),
      (hl t ht).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr one_pos))] with i hi hL
    exact moveBound (localBound (hg i) hp ⟨hm,hi (mem_closedBall_self ht.le),ht,hi⟩
      (le_of_lt hL) zero_le_one) (by unfold t; linarith)
  constructor
  · apply density_weak D v C (fun K hk _ => hd K hk) _ x y hy _ _ _ _ hB
    rotate_left
    · let l : LocalVectorMeasure (Whole N) (E N) :=
        ⟨fun _ => 0, fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩
      refine ⟨⟨hm,trivial,by positivity,subset_univ _⟩,l,0,?_,?_,hp,?_,?_⟩
      · intro X O _; simp [hs X,l]
      · intro O s _ _ _; simp [l]
      · exact MemLp.zero
      · simp
    · let f := Prod.map (Subtype.val : Whole N → E N) (id : A056.G N m → A056.G N m)
      have hf : MeasurableEmbedding f :=
        (isOpen_univ.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id).measurableEmbedding
      have he (i) : ((v i).val.map (Prod.map Subtype.val id)).comap f =
          (v i).val.map (liftB (D i) m) := by
        refine Eq.trans ?_ (hf.comap_map _)
        rw [Measure.map_map hf.measurable contLift.measurable]
        rfl
      simp_rw [show Prod.map (Subtype.val : Whole N → E N) (id : A056.G N m → A056.G N m) = f from rfl,he]
      exact hv
  · filter_upwards [hB,hy.eventually (ball_mem_nhds x (by positivity : 0 < t/2/2))] with i hi hi'
    have hz := moveBound hi (mem_ball.mp hi')
    exact ⟨⟨_,hz.1.2.1⟩,rfl,(properties hz).1.1⟩

lemma homogeneous (hm : 1 ≤ m) (hs : C.Stationary) (hi : C.IsIntegral)
    (hb : 0 < b) (he : ∀ t : ℝ, 0 < t → C.ballMass 0 t = b * ENNReal.ofReal t ^ m) :
    C.val ≠ 0 ∧ C.IsCone := by
  constructor
  · intro hz
    have h := he 1 one_pos
    rw [ball_eq,hz] at h
    simp at h
    exact hb.ne h
  have hr (r : ℝ) (h : 0 < r) : C.massRatio 0 r = b := by
    rw [massRatio,he r h, ENNReal.mul_div_cancel_right
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr h).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  obtain ⟨M,w,P,h,_⟩ := hi
  intro r hr'
  have hc := (constancy_radial C 0 hm hs (fun s t h k => (hr s h).trans (hr t k).symm)).2
    ⟨M,w,P,h⟩ _ (inv_pos.mpr hr')
  refine Eq.trans ?_ hc
  let F := C.rescaleDiffeo 0 r hr'
  have hf : F.val.1 = (dilation 0 r⁻¹ (inv_pos.mpr hr')).val.1 := by
    funext x
    change η 0 r x = 0 + r⁻¹ • (x - 0)
    rw [zero_add]; rfl
  change (C.push F).map (liftB _ m) = _
  rw [push,Measure.map_map contLift.measurable (GrassmannPush.bundle_continuous F).1.measurable,push]
  congr 1
  rotate_left
  · rw [hf]
  · funext z
    apply Prod.ext
    · exact Subtype.ext (congrFun hf _)
    · change planeImage (fderiv ℝ F.val.1 z.1.val) z.2 = _
      rw [hf]; rfl

lemma presentation (hm : 1 ≤ m) (hi : ∀ i, (v i).IsIntegral)
    (hd : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ D i)
    (hv : VaguelyConverges atTop (fun i => (v i).val.map (liftB (D i) m)) C.val)
    (ht : ∀ i, (v i).HasFirstVariation (τ i))
    (hz : ∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (τ i).variation (Subtype.val ⁻¹' ball (0 : E N) R)) atTop (𝓝 0))
    (hs : C.Stationary) : C.IsRectifiable := by
  let l : LocalVectorMeasure (Whole N) (E N) :=
    ⟨fun _ => 0, fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩
  have hC : C.LocallyBoundedFirstVariation := ⟨l,by intro X O _; simp [hs X,l]⟩
  have hbad (R : ℝ) (_ : 0 < R) : Tendsto (fun i =>
      (v i).ambientWeight (FlatTangent.bad (v i) 1 ∩ ball 0 R)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro i
    symm
    apply measure_mono_null inter_subset_left
    rw [ambientWeight,FlatTangent.bad,Measure.map_apply measurable_subtype_coe
      (measurableSet_lt (v i).measurable_lowerTheta measurable_const)]
    apply measure_mono_null _ (ae_iff.mp (IntegralCompactness.lower hm (hi i)))
    exact fun _ h => not_le.mpr h
  have hp : ∀ᵐ z ∂C.weight, 0 < C.theta z.val := by
    filter_upwards [Measure.support_mem_ae (μ := C.weight),finite_density_ae C hm hC]
      with z hz' h
    obtain ⟨c,_,hc⟩ := h
    rw [C.theta_eq_lowerTheta _ ⟨c,hc⟩]
    exact (ENNReal.ofReal_pos.mpr one_pos).trans_le
      (FlatTangent.lowerSupport v C hm hd hv τ ht hz 1 one_pos hbad z hz')
  obtain ⟨M,w,P,h,_⟩ := positiveDensityRectifiability C hm hC hp
  exact ⟨M,w,P,h⟩

open DiagonalPlane

lemma nearCenter {a : E N} {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hT : Tendsto T atTop atTop) (R : ℝ) :
    ∀ᶠ i in atTop, ball a (s i * R) ⊆ ball 0 (T i) := by
  have hl : Tendsto (fun i => s i * R) atTop (𝓝 0) := by simpa using hs.mul_const R
  filter_upwards [hl.eventually (gt_mem_nhds one_pos),
    hT.eventually (eventually_ge_atTop (dist a 0 + 1))] with i hi ht
  intro z hz
  rw [mem_ball] at hz ⊢
  exact (dist_triangle z a 0).trans_lt (by linarith)

lemma cutEval (a : Whole N) (z : ∀ i, D i)
    (ha : ∀ i, (z i).val = a.val)
    (hw : ∀ i, (W i).val = ((v i).val.map (liftB (D i) m)).restrict
      (base (Whole N) m ⁻¹' ball 0 (T i)))
    (hT : Tendsto T atTop atTop) {s : ℕ → ℝ} (hp : ∀ i, 0 < s i)
    (hs : Tendsto s atTop (𝓝 0)) (f : Test N m) :
    ∀ᶠ i in atTop, eval a (s i) (W i) f = eval (z i) (s i) (v i) f := by
  obtain ⟨R,_,hr⟩ := VarifoldTheory.test_radius (x := a.val) f
  filter_upwards [nearCenter (a := a.val) hs hT R] with i hi
  have hc : Continuous (pull a (s i) f) := by unfold pull η; fun_prop
  rw [eval,eval,hw,setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_map contLift.measurable.aemeasurable hc.aestronglyMeasurable]
  · unfold pull
    rw [ha]
    rfl
  intro w h
  exact hr _ (hp i) w.1.val (fun hh => h (hi hh)) w.2

set_option maxHeartbeats 1800000 in
lemma integerAt (hm : 1 ≤ m) (hi : ∀ i, (v i).IsIntegral)
    (ht : ∀ i, (v i).HasFirstVariation (τ i))
    (hz : ∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (τ i).variation (Subtype.val ⁻¹' ball (0 : E N) R)) atTop (𝓝 0))
    (hw : ∀ i, (W i).val = ((v i).val.map (liftB (D i) m)).restrict
      (base (Whole N) m ⁻¹' ball 0 (T i)))
    (hT : Tendsto T atTop atTop) (hd : ∀ i, closedBall (0 : E N) (T i) ⊆ D i)
    (hc : WeaklyConverges atTop W C)
    (a : Whole N) (P : A056.G N m) (c : ℝ) (hp : 0 < c)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝[>] 0))
    (hl : ∀ f : Test N m, Tendsto (fun n => eval a (r n) C f) atTop
      (𝓝 (c * ∫ y, f (y,P) ∂(A056.H m).restrict (planeSubspace P : Set (E N))))) :
    ∃ k : ℕ, c = k := by
  have := plane_compact N m
  let L := dist a.val 0 + 2
  have hL : 0 < L := by unfold L; positivity
  let A : ℕ × ℕ → ℕ → ℝ≥0∞ := fun q _ => factor m (r q.1) *
    (τ q.2).variation (Subtype.val ⁻¹' ball (0 : E N) L)
  have hA (k) : Tendsto (fun q => A q k) diagFilter (𝓝 0) := by
    intro S hS
    apply mem_curry_iff.mpr
    filter_upwards with n
    have hf : factor m (r n) ≠ ∞ := ENNReal.ofReal_ne_top
    have hh := ENNReal.Tendsto.const_mul (hz L hL) (Or.inr hf)
    rw [mul_zero] at hh
    exact hh hS
  obtain ⟨u,hu,hj,hf,hv⟩ := extract (fun q => eval a (r q.1) (W q.2))
    (fun f => c * ∫ y, f (y,P) ∂(A056.H m).restrict (planeSubspace P : Set (E N))) A
    (fun f => evalLimit W hc a hr hr0 f _ (hl f)) hA (evalBound a W hr hr0)
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((hT.comp hj.tendsto_atTop).eventually
    (eventually_ge_atTop (dist a.val 0)))
  let j := fun i => (u (i+n)).2
  let s := fun i => r (u (i+n)).1
  have hj' : Tendsto j atTop atTop := hj.tendsto_atTop.comp (tendsto_add_atTop_nat n)
  have hs : Tendsto s atTop (𝓝 0) :=
    (hr0.mono_right nhdsWithin_le_nhds).comp (hu.tendsto_atTop.comp (tendsto_add_atTop_nat n))
  have hs' : ∀ i, 0 < s i := fun _ => hr _
  let z : ∀ i, D (j i) := fun i =>
    ⟨a.val,hd _ (mem_closedBall.mpr (hn (i+n) (Nat.le_add_left _ _)))⟩
  choose B' σ hB using fun i => transport (v (j i)) (z i) (s i) (hs' i) hm (hi _)
    (τ (j i)).variation ⟨_,ht _,rfl⟩
  refine IntegralCompactness.planeInteger B' hm (fun i => (hB i).2.1) ?_ P c hp ?_
    σ (fun i => (hB i).2.2.1) ?_
  · intro K hK
    obtain ⟨R,_,hR⟩ := hK.isBounded.subset_ball_lt 0 0
    filter_upwards [nearCenter (a := a.val) hs (hT.comp hj') R] with i hh
    intro y hy
    refine ⟨s i • y + a.val,hd _ (ball_subset_closedBall (hh ?_)),?_⟩
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (hs' i).le]
      exact mul_lt_mul_of_pos_left (by simpa using mem_ball.mp (hR hy)) (hs' i)
    · change η a.val (s i) _ = _
      simp [η, inv_smul_smul₀ (hs' i).ne']
  · intro f
    apply ((hf f).comp (tendsto_add_atTop_nat n)).congr'
    filter_upwards [cutEval a z (fun _ => rfl) (fun i => hw (j i)) (hT.comp hj') hs' hs f]
      with i he
    rw [(hB i).1]
    exact he.trans (eval_eq _ _ (hs' i) (.inl (hi _)) f)
  · intro R
    have lim := (hv 0).comp (tendsto_add_atTop_nat n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun _ => zero_le) ?_
    have hr' : Tendsto (fun i => s i * R) atTop (𝓝 0) := by simpa using hs.mul_const R
    filter_upwards [hr'.eventually (gt_mem_nhds one_pos)] with i h
    refine ((hB i).2.2.2 R).trans (mul_le_mul_right (measure_mono ?_) _)
    intro y hy
    change dist y.val a.val ≤ s i * R at hy
    change dist y.val 0 < L
    unfold L
    exact (dist_triangle y.val a.val 0).trans_lt (by linarith)

lemma integralLimitExpanding (hm : 1 ≤ m) (hi : ∀ i, (v i).IsIntegral)
    (ht : ∀ i, (v i).HasFirstVariation (τ i))
    (hz : ∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (τ i).variation (Subtype.val ⁻¹' ball (0 : E N) R)) atTop (𝓝 0))
    (hw : ∀ i, (W i).val = ((v i).val.map (liftB (D i) m)).restrict
      (base (Whole N) m ⁻¹' ball 0 (T i)))
    (hT : Tendsto T atTop atTop) (hd : ∀ i, closedBall (0 : E N) (T i) ⊆ D i)
    (hc : WeaklyConverges atTop W C) (hrc : C.IsRectifiable) : C.IsIntegral := by
  obtain ⟨M,w,P,h⟩ := hrc
  refine ⟨M,w,P,h,?_⟩
  have hg := VarifoldTheory.tangent hm h
  rw [h.weight_eq,surfaceWeight,ae_withDensity_iff' h.1.2.2.2.2.2.1.ennreal_ofReal] at hg
  filter_upwards [hg,h.1.2.2.2.2.2.2.1] with a ha hp
  obtain ⟨r,_,hr,ht'⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  apply integerAt hm hi ht hz hw hT hd hc a (P a.val) _ hp hr ht'
  intro f
  apply (((ha (ENNReal.ofReal_pos.mpr hp).ne').2.1 f).comp ht').congr
  intro i
  simp only [Function.comp_apply,dif_pos (hr i)]
  exact (eval_eq a _ (hr i) (.inr ⟨M,w,P,h⟩) f).symm

end Blowup

open Blowup TangentExtraction
open private B from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_LP
open private properties from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.UpperDensityLimit

set_option maxHeartbeats 2400000 in
theorem tangentCone : TangentConeSpec.theorem95 := by
  intro N m U V hm hi H hH q hq hloc a ha r hr hlim
  obtain ⟨p,R,hp,had,hL⟩ := finiteExponent hH hm hq hloc a
  have hb := localBound hH hp had
    (ENNReal.ofReal_toReal hL.eLpNorm_ne_top).symm.le ENNReal.toReal_nonneg
  have h1 := one_le_theta_of_mem_support V hi a ha _ _ _ hb
  obtain ⟨hdens,hfin⟩ := (properties hb).1
  let D := fun i => η a.val (r i) '' U
  obtain ⟨T,hT,hD⟩ := expand a.property V.property.1 hr hlim
  have hd (K : Set (E N)) (hk : IsCompact K) : ∀ᶠ i in atTop, K ⊆ D i := by
    obtain ⟨t,_,hs⟩ := hk.isBounded.subset_ball_lt 0 0
    filter_upwards [hT.eventually (eventually_ge_atTop t)] with i h
    exact hs.trans ((ball_subset_ball h).trans (ball_subset_closedBall.trans (hD i)))
  choose v G hv hi' hg htheta hnorm using fun i => rescaled hH hi hm a.val (hr i) p hp
  have hl (t : ℝ) (_ : 0 < t) : Tendsto (fun i => eLpNorm (G i) (ENNReal.ofReal p)
      ((v i).weight.restrict (B 0 t))) atTop (𝓝 0) := by
    have hα : 0 < 1 - (m:ℝ)/p :=
      sub_pos.mpr ((div_lt_one ((Nat.cast_nonneg m).trans_lt hp)).mpr hp)
    have lim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      (hlim.rpow_const_nhds_zero hα)) (Or.inr hL.eLpNorm_ne_top)
    rw [ENNReal.ofReal_zero,zero_mul] at lim
    have ht : Tendsto (fun i => r i * t) atTop (𝓝 0) := by simpa using hlim.mul_const t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [ht.eventually (gt_mem_nhds had.2.2.1)] with i hh
    refine (hnorm i t).trans (mul_le_mul_right (eLpNorm_mono_measure H ?_) _)
    exact Measure.restrict_mono (fun z hz => lt_trans hz hh) le_rfl
  have hmass (t : ℝ) (ht : 0 < t) : Tendsto (fun i => (v i).ballMass 0 t) atTop
      (𝓝 (V.theta a.val * ω m * ENNReal.ofReal t ^ m)) := by
    have hpos : Tendsto (fun i => r i * t) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hlim.mul_const t,
        Eventually.of_forall fun i => mul_pos (hr i) ht⟩
    unfold HasTheta hasDensity at hdens
    refine (ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.mul_const (hdens.comp hpos) (Or.inr (ω_lt_top m).ne))
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).congr ?_
    intro i
    exact (normMass V a.val (hr i) ht).trans (mass V (hr i) (v i) (hv i) t).symm
  have hf := ENNReal.mul_ne_top hfin.ne (ω_lt_top m).ne
  choose τ ht he _ using fun i => rep (hg i)
  have hz := limitVariation hm hp hd he hl hf hmass
  choose W hW hw using fun i => trunc (v i) (T i) (hD i)
  have hwMass (t : ℝ) (h : 0 < t) := (hmass t h).congr' (truncatedMass hw hT t).symm
  have eq (i) : V.ambientRescale a.val (r i) (hr i) = (v i).val.map (liftB (D i) m) := by
    rw [hv]; rfl
  constructor
  · obtain ⟨φ,C,hφ,hc,_⟩ := weakCompactness hm V.property.2.1 isOpen_univ W
      (uniform hW hf hwMass)
    have hs := stationary hφ hc hw hT hD τ ht hz
    have hvag := recover hφ hc hw hT
    have hM := limitMass hc hf (fun t h => (hwMass t h).comp hφ.tendsto_atTop)
    have hrct := presentation hm (fun i => hi' (φ i))
      (fun K hk => hφ.tendsto_atTop.eventually (hd K hk)) hvag
      (fun i => ht (φ i)) (fun t h => (hz t h).comp hφ.tendsto_atTop) hs
    have hint := integralLimitExpanding hm (fun i => hi' (φ i)) (fun i => ht (φ i))
      (fun t h => (hz t h).comp hφ.tendsto_atTop) (fun i => hw (φ i))
      (hT.comp hφ.tendsto_atTop) (fun i => hD (φ i)) hc hrct
    obtain ⟨hne,hcone⟩ := homogeneous hm hs hint
      (pos_iff_ne_zero.mpr (mul_ne_zero (zero_lt_one.trans_le h1).ne' (ω_pos m).ne')) hM
    refine ⟨φ,C,hφ,⟨?_,?_⟩,hne,hs,hint,hcone,hM⟩
    · intro f
      have hbase : Continuous (base (Whole N) m) := continuous_subtype_val.comp continuous_fst
      filter_upwards [hφ.tendsto_atTop.eventually (hd _ (f.hasCompactSupport.image hbase))]
        with i h
      exact fun z hz' => h (mem_image_of_mem _ hz')
    · simp only [Function.comp_apply,eq]
      exact hvag
  · intro C hc y x hy
    have hvag := hc.2
    simp_rw [eq] at hvag
    have hweak := weakTrunc hw hT hvag
    have hs := stationary (φ := id) strictMono_id hweak hw hT hD τ ht hz
    obtain ⟨hbound,hex⟩ := moving hm hp hd hg hl hvag hs hy
    refine le_trans (limsup_le_limsup ?_) hbound
    filter_upwards [hex] with i h
    obtain ⟨z,hz',hd'⟩ := h
    rw [← hz'] at hd' ⊢
    exact le_of_eq (Tendsto.limUnder_eq (htheta i z _ hd'))
end A056.Varifold
