import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GoodTiltGraph
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_FLAT_LIMIT
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VarifoldRescaling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.UnitSupportMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiablePush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LipschitzExtension

noncomputable section
open MeasureTheory Metric Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace
namespace A056.Varifold
namespace Good
variable {N m : ℕ} {U W : Set (E N)}

lemma cutTangent {S : Set (E N)} {T : E N → G N m} (h : HasChartTangents S T)
    (hw : IsOpen W) : HasChartTangents (S ∩ W) T := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨fun i => D i ∩ W, measure_mono_null ?_ hD, fun i =>
    ⟨inter_subset_inter (hd i).1 (Subset.refl W), (measure_mono inter_subset_left).trans_lt (hd i).2.1,
    measure_mono_null ?_ (hd i).2.2⟩⟩
  · simp only [← iUnion_inter]
    grind
  rintro x ⟨⟨hx,hxw⟩,hn⟩
  refine ⟨hx, fun ht => hn ?_⟩
  obtain ⟨d,hd₀,hsub⟩ := Metric.isOpen_iff.mp hw x hxw
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, (D i ∩ W) ∩ ball x r = D i ∩ ball x r := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd₀)] with r hr
    have := (ball_subset_ball (le_of_lt hr) : ball x r ⊆ ball x d).trans hsub
    grind
  constructor
  · unfold setUpperDensity
    rw [limsup_congr (show setDensityRatio m (D i ∩ W) x =ᶠ[𝓝[>] 0] setDensityRatio m (D i) x from
      he.mono fun r hr => by simp only [setDensityRatio, hr])]
    exact ht.1
  · intro a ha
    exact (ht.2 a ha).congr' (by filter_upwards [he] with r hr; simp only [hr])

set_option maxHeartbeats 800000 in
lemma cutIntegral (i : W ⊆ U) (V : Varifold U m) (B : Varifold W m)
    (hb : B.val = V.val.comap (fun z : GrassmannBundle W m => (inclusion i z.1, z.2)))
    (h : V.IsIntegral) : B.IsIntegral := by
  obtain ⟨S,θ,T,⟨hp,hv⟩,hn⟩ := h
  obtain ⟨hs,hm,hr,ht,hT,hθ,hpos,hl⟩ := hp
  have hp : IsRectifiablePresentation S θ T := ⟨hs,hm,hr,ht,hT,hθ,hpos,hl⟩
  let j := inclusion i
  have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp j
    V.property.1.isOpenEmbedding_subtypeVal B.property.1.isOpenEmbedding_subtypeVal
  have hjm := hj.measurableEmbedding
  let k := fun z : GrassmannBundle W m => (j z.1,z.2)
  have hk : MeasurableEmbedding k := (hj.prodMap IsOpenEmbedding.id).measurableEmbedding
  have he : surfaceMeasure W m (S ∩ W) = (surfaceMeasure U m S).comap j := by
    ext s hs'
    rw [hjm.comap_apply, surfaceMeasure, surfaceMeasure,
      B.property.1.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply,
      V.property.1.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply,
      ← image_comp, inter_comm S W, ← Measure.restrict_restrict B.property.1.measurableSet,
      Measure.restrict_apply (B.property.1.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hs'),
      inter_eq_self_of_subset_left (show (Subtype.val : W → E N) '' s ⊆ W by rintro _ ⟨x,_,rfl⟩; exact x.property)]
    rfl
  have hq : QuasiMeasurePreserving j (surfaceMeasure W m (S ∩ W)) (surfaceMeasure U m S) := by
    refine ⟨hjm.measurable,?_⟩
    rw [he,hjm.map_comap]
    exact Measure.restrict_le_self.absolutelyContinuous
  have hw : surfaceWeight m (S ∩ W) (θ ∘ j) = (surfaceWeight m S θ).comap j := by
    ext s hs'
    rw [surfaceWeight,surfaceWeight,hjm.comap_apply,withDensity_apply _ hs',
      withDensity_apply _ (hjm.measurableSet_image.mpr hs'),he,
      ← Rescaling.map_cut hjm _ hs', hjm.lintegral_map]
    rfl
  have hl' : IsLocallyFiniteMeasure (surfaceWeight m (S ∩ W) (θ ∘ j)) := by
    rw [hw]
    constructor
    intro x
    obtain ⟨s,hs',hf⟩ := hl.finiteAtNhds (j x)
    refine ⟨j ⁻¹' s,hj.continuous.continuousAt hs',?_⟩
    rw [hjm.comap_apply]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt hf
  have hr' : CountablyRectifiable m (S ∩ W) := by
    obtain ⟨D,f,hf,hd⟩ := hr
    exact ⟨D,f,hf,measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) hd⟩
  have hp' : IsRectifiablePresentation (S ∩ W) (θ ∘ j) T :=
    ⟨inter_subset_right,hm.inter B.property.1.measurableSet.nullMeasurableSet,hr',
    cutTangent ht B.property.1,hT.comp_quasiMeasurePreserving hq,
    hθ.comp_quasiMeasurePreserving hq,hq.ae hpos,hl'⟩
  refine ⟨_,_,_,⟨hp',?_⟩,hq.ae hn⟩
  ext s hs'
  rw [hb,hv,hk.comap_apply,tangentGraphMeasure,tangentGraphMeasure,
    Measure.map_apply_of_aemeasurable hp.graph_aemeasurable (hk.measurableSet_image.mpr hs'),
    Measure.map_apply_of_aemeasurable hp'.graph_aemeasurable hs',hw,hjm.comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y,Q⟩,hy,hxy⟩
    change (j y,Q) = (x,T x.val) at hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
    exact ⟨y,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(y,T y.val),hy,rfl⟩

open Rescaling
local notation "D" => ball (0 : E N) 1
local notation "IdE" => LinearIsometryEquiv.refl ℝ (E N)

lemma forward_ball (x y : E N) {r : ℝ} (hr : 0 < r) :
    forward x r IdE y ∈ D ↔ y ∈ ball x r := by
  change r⁻¹ • (y - x) ∈ D ↔ _
  simp only [mem_ball,sub_zero,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one,dist_eq_norm]

set_option maxHeartbeats 600000 in
lemma cutTilt (V B : Varifold D m) (P : G N m) (x : E N) {r : ℝ} (hr : 0 < r)
    (i : D ⊆ forward x r IdE '' D)
    (hb : B.val = (V.push (simDiff x r IdE hr V.property.1)).comap
      (fun z : GrassmannBundle D m => (inclusion i z.1,z.2))) :
    B.tilt P 0 1 = V.tilt P x r := by
  let F := simDiff x r IdE hr V.property.1
  let U := forward x r IdE '' D
  let k := fun z : GrassmannBundle D m => (inclusion i z.1,z.2)
  have hi := IsOpenEmbedding.of_comp (inclusion i)
    F.property.2.1.isOpenEmbedding_subtypeVal B.property.1.isOpenEmbedding_subtypeVal
  have hk : MeasurableEmbedding k := (hi.prodMap IsOpenEmbedding.id).measurableEmbedding
  let g := fun z : GrassmannBundle U m => ENNReal.ofReal (projectionGapSq z.2 P)
  have hg : Measurable g := ((continuous_projectionGapSq P).comp continuous_snd).measurable.ennreal_ofReal
  have hs : {z : GrassmannBundle D m | z.1.val ∈ D} = univ :=
    eq_univ_of_forall fun z => z.1.property
  have hpre : bundleMap F ⁻¹' range k = {z : GrassmannBundle D m | z.1.val ∈ ball x r} := by
    ext z
    rw [mem_ofPred_eq, ← forward_ball x _ hr]
    constructor
    · rintro ⟨w,hw⟩
      have h : w.1.val = forward x r IdE z.1.val := congrArg (fun t => t.1.val) hw
      exact h ▸ w.1.property
    · intro h
      exact ⟨(⟨_,h⟩,(bundleMap F z).2),rfl⟩
  have he (z : GrassmannBundle D m) : g (bundleMap F z) = ENNReal.ofReal (projectionGapSq z.2 P) := by
    have eq : (bundleMap F z).2 = z.2 := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro v
      exact Rescaling.proj x r IdE hr z.1 z.2 v
    simp only [g,eq]
  unfold tilt
  rw [hs,Measure.restrict_univ,ENNReal.ofReal_one,one_pow,div_one]
  change (∫⁻ z, g (k z) ∂B.val) = _
  rw [← hk.lintegral_map,hb,hk.map_comap,push_eq,Measure.restrict_smul,
    lintegral_smul_measure,setLIntegral_map hk.measurableSet_range hg
      (GrassmannPush.bundle_continuous F).1.measurable,hpre,
    ENNReal.ofReal_pow (inv_pos.mpr hr).le,ENNReal.ofReal_inv_of_pos hr,← ENNReal.inv_pow,
    div_eq_mul_inv,mul_comm]
  simp only [he,smul_eq_mul]

def Slab (N m : ℕ) (b e : ℝ) : Prop :=
  ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m) (F : ↥(ball (0 : E N) 1) → E N),
    V.UnitScale P F e → ∀ z ∈ V.relativeSupport ∩ ball 0 (1/2), ‖z - P.val z‖ < b

set_option maxHeartbeats 1200000 in
lemma localSlab {V : Varifold D m} {P : G N m} {F : ↥D → E N} {b e t r : ℝ}
    (hu : V.UnitScale P F e) (hle : e ≤ t) (ht : Slab N m b t)
    {x y : E N} (hx : x ∈ V.relativeSupport) (hy : y ∈ V.relativeSupport)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : ball x r ⊆ D) (hd : dist y x < r/2)
    (hm : V.ballMass x r ≤ (ω m + ENNReal.ofReal t) * ENNReal.ofReal r ^ m)
    (hg : V.tilt P x r ≤ ENNReal.ofReal t) :
    ‖(y - P.val y) - (x - P.val x)‖ ≤ r * b := by
  obtain ⟨h1,h2,he,hi,_,hF,_,hc,_⟩ := hu
  have i : D ⊆ forward x r IdE '' D := by
    intro z hz
    refine ⟨back x r IdE z,hs ((forward_ball _ _ hr).mp ?_),right x r IdE hr z⟩
    rwa [right x r IdE hr]
  obtain ⟨L,hL,h⟩ := transform V x r hr IdE
  have eq : L = simDiff x r IdE hr V.property.1 := Subtype.ext hL
  subst L
  obtain ⟨B,j,hb,hj,hw,hM,_,_,_,hcur,hnorm⟩ := h D isOpen_ball i
  have hiB : B.IsIntegral := by
    obtain ⟨S,θ,T,hp,_⟩ := id hi
    obtain ⟨A,ha,_,_,ha'⟩ := RectifiablePush.push h1 hp (simDiff x r IdE hr V.property.1)
    apply cutIntegral i A B _ (ha' hi)
    rwa [ha]
  have hj' : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp j V.property.1.isOpenEmbedding_subtypeVal
    rw [show Subtype.val ∘ j = (simHomeo x r IdE hr).symm ∘ (Subtype.val : ↥D → E N) from funext hj]
    exact (simHomeo x r IdE hr).symm.isOpenEmbedding.comp B.property.1.isOpenEmbedding_subtypeVal
  have supp (z : E N) (hz : z ∈ V.relativeSupport) (hz' : z ∈ ball x r) :
      forward x r IdE z ∈ B.relativeSupport := by
    obtain ⟨w,hw',rfl⟩ := hz
    refine ⟨⟨_,(forward_ball _ _ hr).mpr hz'⟩,?_,rfl⟩
    rw [hM,mem_preimage]
    have hjw : j ⟨forward x r IdE w.val,(forward_ball _ _ hr).mpr hz'⟩ = w :=
      Subtype.ext ((hj _).trans (left x r IdE hr _))
    rwa [hjw]
  have hz := supp x hx (mem_ball_self hr)
  rw [show forward x r IdE x = 0 by simp [forward,η]] at hz
  have mass : B.ballMass 0 1 ≤ ω m + ENNReal.ofReal t := by
    have him : j '' univ = (Subtype.val : ↥D → E N) ⁻¹' ball x r := by
      ext w
      constructor
      · rintro ⟨z,_,rfl⟩
        rw [mem_preimage,hj,← forward_ball _ _ hr,right x r IdE hr]
        exact z.property
      · intro hw'
        exact ⟨⟨_,(forward_ball _ _ hr).mpr hw'⟩,trivial,Subtype.ext ((hj _).trans (left x r IdE hr _))⟩
    unfold ballMass ambientWeight at hm ⊢
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball] at hm
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball,Subtype.coe_preimage_self,
      hw,Measure.smul_apply,hj'.measurableEmbedding.comap_apply,him,smul_eq_mul,
      ENNReal.ofReal_pow (inv_pos.mpr hr).le,ENNReal.ofReal_inv_of_pos hr,← ENNReal.inv_pow,
      mul_comm,← div_eq_mul_inv]
    exact (ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mpr hm
  have cur := hnorm F univ ∞ MeasurableSet.univ ENNReal.top_ne_zero
  simp only [Measure.restrict_univ,ENNReal.toReal_top,div_zero,sub_zero,Real.rpow_one] at cur
  have hc' : B.curvatureBound (fun z => r • IdE (F (j z))) ≤ ENNReal.ofReal t := by
    rw [curvatureBound,cur]
    apply le_trans _ (hc.trans (ENNReal.ofReal_le_ofReal hle))
    exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr hr1)).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have huB : B.UnitScale P (fun z => r • IdE (F (j z))) t :=
    ⟨h1,h2,he.trans hle,hiB,hz,⟨hcur F hF.1,hc'.trans_lt ENNReal.ofReal_lt_top⟩,mass,hc',
      (cutTilt V B P x hr i hb).le.trans hg⟩
  have hy' : forward x r IdE y ∈ ball 0 (1/2) := by
    change r⁻¹ • (y-x) ∈ ball (0 : E N) (1/2)
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr,← dist_eq_norm]
    linarith
  have hh := ht P B _ huB _ ⟨supp y hy (mem_ball.mpr (by linarith)),hy'⟩
  change ‖r⁻¹ • (y-x) - P.val (r⁻¹ • (y-x))‖ < b at hh
  rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    inv_mul_lt_iff₀ hr,map_sub,show y-x-(P.val y-P.val x) = y-P.val y-(x-P.val x) by abel] at hh
  exact hh.le

lemma closedMass (μ : Measure (E N)) (r : ℝ) (c : ℝ≥0∞) :
    IsClosed {x | μ (ball x r) ≤ c} := by
  rw [← isOpen_compl_iff,Metric.isOpen_iff]
  intro x hx
  change ¬ μ (ball x r) ≤ c at hx
  let I := {q : ℚ // (q : ℝ) < r}
  let A := fun q : I => ball x (q.val : ℝ)
  have he : ball x r = ⋃ q, A q := by
    ext y
    constructor
    · intro hy
      obtain ⟨q,hq,hqr⟩ := exists_rat_btwn (mem_ball.mp hy)
      exact mem_iUnion.mpr ⟨⟨q,hqr⟩,mem_ball.mpr hq⟩
    · intro hy
      obtain ⟨q,hq⟩ := mem_iUnion.mp hy
      exact ball_subset_ball q.property.le hq
  have hd : Directed (· ⊆ ·) A := by
    intro q p
    rcases le_total (q.val : ℝ) p.val with h|h
    · exact ⟨p,ball_subset_ball h,Subset.rfl⟩
    · exact ⟨q,Subset.rfl,ball_subset_ball h⟩
  rw [he,hd.measure_iUnion,iSup_le_iff,not_forall] at hx
  obtain ⟨q,hq⟩ := hx
  refine ⟨r-q.val,sub_pos.mpr q.property,fun y hy h => hq ((measure_mono ?_).trans h)⟩
  intro z hz
  rw [mem_ball] at hy ⊢
  have hz' : dist z x < (q.val : ℝ) := hz
  linarith [dist_triangle z x y,dist_comm x y]

lemma goodMeasurable (V : Varifold D m) (P : G N m) (t : ℝ) :
    MeasurableSet (V.goodTiltSet P t) := by
  let μ := V.val.withDensity (fun z => ENNReal.ofReal (projectionGapSq z.2 P))
  let ν := μ.map (fun z => z.1.val)
  have he : V.goodTiltSet P t = (V.relativeSupport ∩ ball 0 (1/128)) ∩
      ⋂ r : ℝ, ⋂ (_ : 0 < r), ⋂ (_ : r < 1/16),
      {x | ν (ball x r) ≤ ENNReal.ofReal t * ENNReal.ofReal r ^ m} := by
    ext x
    simp only [goodTiltSet,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    refine and_congr_right fun _ => forall_congr' fun r => forall_congr' fun hr =>
      forall_congr' fun _ => ?_
    have hm : Measurable (fun z : GrassmannBundle D m => z.1.val) :=
      measurable_subtype_coe.comp measurable_fst
    rw [tilt,ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),show ν = _ from rfl,
      Measure.map_apply hm measurableSet_ball,withDensity_apply _ (hm measurableSet_ball)]
    rfl
  rw [he]
  exact ((V.property.1.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
    Measure.isClosed_support.measurableSet).inter measurableSet_ball).inter
      (isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        closedMass ν r _).measurableSet

def factor (n : ℕ) : ℝ := (NNReal.sqrt n : ℝ) + 1

lemma factor_one (n : ℕ) : 1 ≤ factor n := le_add_of_nonneg_left (NNReal.coe_nonneg _)

set_option maxHeartbeats 800000 in
lemma extendBounded {s : Set (E N)} {u : E N → E N} {l β : ℝ}
    (hl : 0 < l) (hb : 0 < β)
    (hu : ∀ x ∈ s, ∀ y ∈ s, dist (u x) (u y) ≤ l / factor N * dist x y)
    (hβ : ∀ x ∈ s, ‖u x‖ ≤ β / factor N) :
    ∃ g : E N → E N, LipschitzWith l.toNNReal g ∧ (∀ z, ‖g z‖ ≤ β) ∧ EqOn g u s := by
  have hd : 0 < factor N := lt_of_lt_of_le zero_lt_one (factor_one _)
  have hd' : (NNReal.sqrt N : ℝ) ≤ factor N := le_add_of_nonneg_right zero_le_one
  let L := (l / factor N).toNNReal
  let c := β / factor N
  have hc : 0 < c := div_pos hb hd
  have hL : (L : ℝ) = l / factor N := Real.coe_toNNReal _ (div_pos hl hd).le
  have hlu : LipschitzOnWith L u s := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [hL]
    exact hu x hx y hy
  obtain ⟨v,_,hv,_,hi⟩ := LipschitzExtension.extendVector hlu
  let w := fun x i => min (max (v x i) (-c)) c
  have hw : LipschitzWith L w := LipschitzWith.of_dist_le_mul fun x y =>
    (dist_pi_le_iff (mul_nonneg L.prop dist_nonneg)).2 fun i =>
      (((hi i).1.max_const (-c)).min_const c).dist_le_mul x y
  have ht : LipschitzWith (NNReal.sqrt N) (@WithLp.toLp 2 (Fin N → ℝ)) := by
    simpa [NNReal.sqrt_eq_rpow, ENNReal.toReal_div] using
      PiLp.lipschitzWith_toLp 2 (fun _ : Fin N => ℝ)
  refine ⟨fun x => WithLp.toLp 2 (w x), (ht.comp hw).weaken ?_, ?_, ?_⟩
  · apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_mul,hL,Real.coe_toNNReal _ hl.le]
    exact (mul_le_mul_of_nonneg_right hd' (div_pos hl hd).le).trans_eq (mul_div_cancel₀ l hd.ne')
  · intro z
    have hwz : dist (w z) 0 ≤ c := (dist_pi_le_iff hc.le).mpr fun i => by
      rw [Pi.zero_apply,Real.dist_eq,sub_zero,abs_le]
      exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩
    have h := ht.dist_le_mul (w z) 0
    rw [WithLp.toLp_zero,dist_zero_right] at h
    exact h.trans ((mul_le_mul hd' hwz dist_nonneg hd.le).trans_eq (mul_div_cancel₀ β hd.ne'))
  · intro x hx
    ext i
    have h : |u x i| ≤ c := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (u x) i).trans (hβ x hx)
    change min (max (v x i) (-c)) c = u x i
    rw [hv hx,max_eq_left (abs_le.mp h).1,min_eq_left (abs_le.mp h).2]

set_option maxHeartbeats 600000 in
lemma graph (P : G N m) {s : Set (E N)} {l β : ℝ} (hl : 0 < l) (hb : 0 < β)
    (hs : s ⊆ ball 0 (1/128))
    (hu : ∀ x ∈ s, ∀ y ∈ s, dist (x-P.val x) (y-P.val y) ≤ l / factor N * dist (P.val x) (P.val y))
    (hh : ∀ x ∈ s, ‖x-P.val x‖ ≤ β / factor N) :
    ∃ f : planeSubspace P → ↥(planeSubspace P)ᗮ,
        LipschitzWith (Real.toNNReal l) f ∧ (∀ z, ‖f z‖ ≤ β) ∧
        (s = ∅ → f = 0) ∧
        s ⊆ (fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P (1/128) := by
  by_cases h : s = ∅
  · subst s
    exact ⟨0,(LipschitzWith.const _).weaken zero_le,by simp [hb.le],fun _ => rfl,empty_subset _⟩
  have hin : InjOn P.val s := by
    intro x hx y hy he
    have hd := hu x hx y hy
    rw [he,dist_self,mul_zero,dist_le_zero] at hd
    simpa using congrArg (fun z => z + P.val y) hd
  let u := fun z => Function.invFunOn P.val s z - z
  have hu' (x) (hx : x ∈ s) : u (P.val x) = x - P.val x := by
    simp only [u,hin.leftInvOn_invFunOn hx]
  obtain ⟨g,hg,hg',he⟩ := extendBounded (s := P.val '' s) (u := u) hl hb
    (by rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; rw [hu' x hx,hu' y hy]; exact hu x hx y hy)
    (by rintro _ ⟨x,hx,rfl⟩; rw [hu' x hx]; exact hh x hx)
  let K := (planeSubspace P)ᗮ
  refine ⟨fun z => K.orthogonalProjectionOnto (g z), ?_,
    fun z => (K.norm_orthogonalProjectionOnto_apply_le _).trans (hg' _),
    fun he => (h he).elim, ?_⟩
  · exact LipschitzWith.of_dist_le_mul fun x y => by
      apply (K.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (g x) (g y)).trans
      rw [NNReal.coe_one,one_mul]
      exact hg.dist_le_mul x y
  intro x hx
  refine ⟨⟨P.val x,x,rfl⟩,?_,?_⟩
  · rw [planeDisk,mem_ball,dist_zero_right]
    change ‖P.val x‖ < _
    rw [plane_projection]
    exact ((planeSubspace P).norm_starProjection_apply_le _).trans_lt (by simpa using hs hx)
  · change P.val x + K.starProjection (g (P.val x)) = x
    rw [he (mem_image_of_mem _ hx),hu' x hx,← plane_perp_projection P]
    have hp : P.val (P.val x) = P.val x := DFunLike.congr_fun P.property.1.isIdempotentElem.eq x
    simp [perpProj,map_sub,hp]

lemma quarter {x : E N} (hx : x ∈ ball 0 (1/128)) : x ∈ ball 0 (1/4) :=
  ball_subset_ball (by norm_num : (1:ℝ)/128 ≤ 1/4) hx

lemma slope {V : Varifold D m} {P : G N m} {F : ↥D → E N} {k e t : ℝ}
    (hk : 0 < k) (hk' : k ≤ 1)
    (hu : V.UnitScale P F e) (hle : e ≤ t) (ht : Slab N m (k/10) t)
    (hm : ∀ x ∈ ball (0 : E N) (1/4), ∀ r : ℝ, 0 < r → r < 1/2 →
      V.ballMass x r ≤ (ω m + min (ENNReal.ofReal t) (ω m / 2)) * ENNReal.ofReal r ^ m)
    (x : E N) (hx : x ∈ V.goodTiltSet P t) (y : E N) (hy : y ∈ V.goodTiltSet P t) :
    dist (x-P.val x) (y-P.val y) ≤ k * dist (P.val x) (P.val y) := by
  by_cases h : y = x
  · simp [h]
  let r := 5/2 * dist y x
  have hp := dist_pos.mpr h
  have hr : 0 < r := by unfold r; positivity
  have hx' := mem_ball.mp hx.1.2
  have hy' := mem_ball.mp hy.1.2
  have hr' : r < 1/16 := by
    unfold r
    linarith [dist_triangle_right y x 0]
  have hs : ball x r ⊆ D := by
    intro z hz
    exact mem_ball.mpr (by linarith [dist_triangle z x 0,mem_ball.mp hz])
  have hmass := (hm x (quarter hx.1.2) r hr (by linarith)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left _ _) _) zero_le)
  have ha := localSlab hu hle ht hx.1.1 hy.1.1 hr (by linarith) hs
    (by unfold r; linarith) hmass (hx.2 r hr hr')
  rw [← dist_eq_norm] at ha
  have hb : dist y x ≤ dist (y-P.val y) (x-P.val x) + dist (P.val y) (P.val x) := by
    simpa using dist_add_add_le (y-P.val y) (P.val y) (x-P.val x) (P.val x)
  unfold r at ha
  rw [dist_comm,dist_comm (P.val x)]
  have hc : dist y x ≤ 2 * dist (P.val y) (P.val x) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc hk.le]

lemma enlarge {V : Varifold D m} {P : G N m} {F : ↥D → E N} {e d : ℝ}
    (hu : V.UnitScale P F e) (h : e ≤ d) : V.UnitScale P F d := by
  obtain ⟨h1,h2,he,hi,hz,hF,hm,hc,hg⟩ := hu
  have hh := ENNReal.ofReal_le_ofReal h
  exact ⟨h1,h2,he.trans h,hi,hz,hF,hm.trans (add_le_add_right hh _),hc.trans hh,hg.trans hh⟩

lemma mass_lt (m : ℕ) (t : ℝ) :
    ω m + min (ENNReal.ofReal t) (ω m / 2) < 2 * ω m := by
  rw [two_mul]
  apply ENNReal.add_lt_add_left (ω_lt_top m).ne
  apply lt_of_le_of_lt (min_le_right _ _)
  rw [ENNReal.div_lt_iff (.inl (by norm_num)) (.inl (by norm_num)),mul_two]
  exact ENNReal.lt_add_right (ω_lt_top m).ne (ω_pos m).ne'

end Good
open Good

set_option maxHeartbeats 800000 in
theorem goodTiltGraph : GoodTiltGraphSpec.goodTiltGraph := by
  intro N m l hl hl'
  have hd := factor_one N
  have hd' : 0 < factor N := zero_lt_one.trans_le hd
  let k := l / factor N
  have hk : 0 < k := div_pos hl hd'
  have hk' : k ≤ 1 := (div_le_self hl.le hd).trans hl'.le
  obtain ⟨t,ht,hflat⟩ := flatLimit (N := N) (m := m) (k/10) (by positivity) (by linarith)
  have hslab : Slab N m (k/10) t := fun P V F hu => (hflat P V F hu).1
  refine ⟨t,ht,?_⟩
  intro β hb hb'
  let d := min (β / factor N) (min t ((ω m).toReal / 2))
  have ho := ENNReal.toReal_pos (ω_pos m).ne' (ω_lt_top m).ne
  have hd₀ : 0 < d := by unfold d; positivity
  have hdβ : d ≤ β / factor N := min_le_left _ _
  have hdβ' := hdβ.trans (div_le_self hb.le hd)
  have hdt : ENNReal.ofReal d ≤ min (ENNReal.ofReal t) (ω m / 2) := by
    apply le_min
    · exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_left _ _))
    · apply (ENNReal.ofReal_le_ofReal (show d ≤ (ω m).toReal / 2 from
        (min_le_right _ _).trans (min_le_right _ _))).trans
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_toReal (ω_lt_top m).ne]
      norm_num
  obtain ⟨e,he,hsmall⟩ := flatLimit (N := N) (m := m) d hd₀ (by linarith)
  refine ⟨min e t,lt_min he ht,?_⟩
  intro P V F hu
  obtain ⟨hh,hm⟩ := hsmall P V F (enlarge hu (min_le_left _ _))
  have mass : ∀ x ∈ ball (0 : E N) (1/4), ∀ r : ℝ, 0 < r → r < 1/2 →
      V.ballMass x r ≤ (ω m + min (ENNReal.ofReal t) (ω m / 2)) * ENNReal.ofReal r ^ m :=
    fun x hx r hr hr' => (hm x hx r hr hr').trans
      (mul_le_mul_of_nonneg_right (add_le_add_right hdt _) zero_le)
  have height (x) (hx : x ∈ V.relativeSupport ∩ ball 0 (1/128)) : ‖x-P.val x‖ ≤ d :=
    (hh x ⟨hx.1,ball_subset_ball (by norm_num : (1:ℝ)/128 ≤ 1/2) hx.2⟩).le
  obtain ⟨hmeas,hone⟩ := unit_support_measure V hu.1 hu.2.2.2.1 F hu.2.2.2.2.2.1
    0 (1/128) _ (mass_lt m t) (by
      intro x hx
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
        with r hr hr'
      exact mass x (quarter hx.2) r hr hr')
  exact ⟨hmeas,hone,mass,fun x hx => (height x hx).trans hdβ',goodMeasurable V P t,
    graph P hl hb (fun _ hx => hx.1.2)
      (slope hk hk' hu (min_le_right _ _) hslab mass)
      (fun x hx => (height x hx.1).trans hdβ)⟩

end A056.Varifold
