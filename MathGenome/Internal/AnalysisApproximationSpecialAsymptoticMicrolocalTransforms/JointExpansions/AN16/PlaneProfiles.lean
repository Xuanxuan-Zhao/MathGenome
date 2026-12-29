import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneProfiles
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneFrames
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MomentUniqueness
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneMomentData
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 Filter
open scoped RealInnerProductSpace ContDiff Topology
namespace JointExpansions.AN16.PlaneProfiles
open PlaneFrames
set_option maxHeartbeats 1000000
variable {d n : ℕ} {g : (V : Plane d n) → planeOffset V → ℂ}
open private Rapid avg_est avg from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FrameIntegrals

-- Compact support gives all the weighted derivative bounds for frame integration.
private lemma smoothAvg {A Z : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : A × ℝ × Z → ℂ) (a : A) (r : ℝ)
    (h : ∀ᶠ b in 𝓝 a, ∀ t z, ContDiffAt ℝ ∞ f (b,t,z) ∧
      (r < |t| ∨ r < ‖z‖ → f (b,t,z) = 0)) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun p : A × ℝ => ∫ z, f (p.1,p.2,z)) (a,s) := by
  obtain ⟨ε,he,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have hr : Rapid (Metric.ball a ε) f := by
    refine ⟨fun b hb w => (hsub (Metric.ball_subset_closedBall hb) w.1 w.2).1, ?_⟩
    intro k N M
    let K := Metric.closedBall a ε ×ˢ (Metric.closedBall (0 : ℝ) r ×ˢ Metric.closedBall (0 : Z) r)
    have hk : IsCompact K := (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    let F := fun p : A × ℝ × Z =>
      (1 + ‖p.2.1‖)^N * (1 + ‖p.2.2‖)^M * ‖iteratedFDeriv ℝ k f p‖
    have hc : ContinuousOn F K := by
      intro p hp
      have hi := (hsub hp.1 p.2.1 p.2.2).1.continuousAt_iteratedFDeriv (k := k) (by simp)
      exact (ContinuousAt.mul (by fun_prop) hi.norm).continuousWithinAt
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
    refine ⟨max C 0, fun b hb t z => ?_⟩
    by_cases hw : r < |t| ∨ r < ‖z‖
    · have hz : f =ᶠ[𝓝 (b,t,z)] fun _ => 0 := by
        have ho : IsOpen {p : A × ℝ × Z | r < |p.2.1| ∨ r < ‖p.2.2‖} :=
          (isOpen_lt continuous_const (show Continuous (fun p : A × ℝ × Z => |p.2.1|) by fun_prop)).union (isOpen_lt continuous_const (show Continuous (fun p : A × ℝ × Z => ‖p.2.2‖) by fun_prop))
        filter_upwards [ho.mem_nhds hw, continuousAt_fst.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hb)] with p hp hp'
        exact (hsub (Metric.ball_subset_closedBall hp') _ _).2 hp
      rw [(hz.iteratedFDeriv ℝ k).self_of_nhds]
      simp [le_max_iff]
    · push Not at hw
      have hm : (b,t,z) ∈ K := ⟨Metric.ball_subset_closedBall hb,
        by simpa using hw.1, by simpa using hw.2⟩
      exact (le_abs_self (F (b,t,z))).trans ((hC _ hm).trans (le_max_left _ _))
  exact contDiffAt_infty.mpr fun k =>
    (avg_est Metric.isOpen_ball hr k).1 a (Metric.mem_ball_self he) s

private lemma existsPlane (hd : d < n) (w : Direction n) :
    ∃ V : Plane d n, w.val ∈ planeOffset V := by
  have h := (line w).space.finrank_add_finrank_orthogonal
  rw [(line w).rank, show Module.finrank ℝ (E n) = n by simp [E]] at h
  have hl : d ≤ Module.finrank ℝ (perp w) := by
    change d ≤ Module.finrank ℝ (line w).spaceᗮ
    omega
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank hl
  let v := (perp w).subtype ∘ f
  have hv := hf.map' (perp w).subtype (Submodule.ker_subtype _)
  refine ⟨⟨Submodule.span ℝ (Set.range v), by simpa only [Fintype.card_fin] using finrank_span_eq_card hv⟩, ?_⟩
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (show x ∈ perp w from Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (f i).property) hx)

private lemma coord {V : Plane d n} {u : planeOffset V} (hu : ‖u‖ = 1)
    (s : ℝ) (z : sliceSpace u) : ⟪s • u + z.val, u⟫ = s := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property]
  simp

private lemma large {V : Plane d n} {u : planeOffset V} (hu : ‖u‖ = 1)
    (s : ℝ) (z : sliceSpace u) {r : ℝ} (h : r < |s| ∨ r < ‖z‖) :
    r < ‖s • u + z.val‖ := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (s • u) z.val
    (by rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property,
      mul_zero])
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at he
  change r < |s| ∨ r < ‖z.val‖ at h
  rcases h with h|h
  · exact h.trans_le (by nlinarith [norm_nonneg (s • u + z.val), sq_nonneg ‖z.val‖])
  · exact h.trans_le (by nlinarith [norm_nonneg (s • u + z.val), sq_nonneg |s|])

private lemma moment (hg : planeMomentCondition g) (V : Plane d n)
    (u : planeOffset V) (hu : ‖u‖ = 1) (j : ℕ) :
    (∫ s : ℝ, (s : ℂ)^j * profile g V u s) =
      ∫ y : planeOffset V, (dot y.val u.val : ℂ)^j * g V y := by
  let L := Submodule.span ℝ {u}
  let e := LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) u hu
  let f := fun y : planeOffset V => (dot y.val u.val : ℂ)^j * g V y
  rw [FiberVolume.fubini L f (hg.1.2.2.2 j V u),
    ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with s
  unfold profile
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change _ = (⟪s • u + z.val, u⟫ : ℂ)^j * g V (s • u + z.val)
  rw [coord hu s z]

private lemma fiberSmooth (hg : smoothPlaneData g) (V : Plane d n) :
    ContDiff ℝ ∞ (g V) := by
  obtain ⟨T,U,hc,h⟩ := hg
  obtain ⟨W,hw,A,ha,rfl⟩ := hc V
  obtain ⟨_,_,F,_,hf⟩ := h W hw
  have he : g (graphPlane W A) = fun y => planeChart g W F (A,(F A).symm y) := by
    funext y
    simp [planeChart]
  rw [he, contDiff_iff_contDiffAt]
  intro y
  exact (hf A (subset_closure ha) _).comp y
    (contDiffAt_const.prodMk (F A).symm.toContinuousLinearEquiv.contDiff.contDiffAt)

private lemma regular (hg : smoothPlaneData g) {r : ℝ}
    (hr : ∀ V y, r < ‖y‖ → g V y = 0)
    (V : Plane d n) (u : planeOffset V) (hu : ‖u‖ = 1) :
    Continuous (profile g V u) ∧ HasCompactSupport (profile g V u) := by
  constructor
  · let f := fun p : ℝ × ℝ × sliceSpace u => g V (p.2.1 • u + p.2.2.val)
    have hf : ContDiff ℝ ∞ f := (fiberSmooth hg V).comp
      ((contDiff_fst.comp contDiff_snd).smul contDiff_const |>.add
        ((sliceSpace u).subtypeL.contDiff.comp (contDiff_snd.comp contDiff_snd)))
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (smoothAvg f 0 r (Eventually.of_forall fun b t z =>
      ⟨hf.contDiffAt, fun h => hr _ _ (large hu t z h)⟩) s).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) r)
    intro s hs
    have h : r < |s| := by simpa using hs
    exact integral_eq_zero_of_ae (Eventually.of_forall fun z => hr _ _ (large hu s z (.inl h)))

private lemma transfer {V W : Plane d n} {u : planeOffset V} {v : planeOffset W}
    (e : planeOffset V ≃ₗᵢ[ℝ] planeOffset W) (he : e u = v) (s : ℝ) :
    profile g W v s = ∫ z : sliceSpace u, g W (e (s • u + z.val)) := by
  have hm : (sliceSpace u).map e.toLinearEquiv.toLinearMap = sliceSpace v := by
    unfold sliceSpace
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span, Set.image_singleton]
    change (Submodule.span ℝ {e u})ᗮ = _
    rw [he]
  let L := (e.submoduleMap (sliceSpace u)).trans (LinearIsometryEquiv.ofEq _ _ hm)
  unfold profile
  rw [← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding]
  simp only [map_add,map_smul,he]
  rfl

private lemma negProfile (V : Plane d n) (u : planeOffset V) (s : ℝ) :
    profile g V (-u) (-s) = profile g V u s := by
  have he : sliceSpace (-u) = sliceSpace u := by
    ext z
    simp [sliceSpace, Submodule.mem_orthogonal_singleton_iff_inner_right]
  let L := LinearIsometryEquiv.ofEq _ _ he
  unfold profile
  rw [← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding]
  simp only [neg_smul,smul_neg,neg_neg]
  rfl

-- Correct each graph vector along a fixed normal u to make it perpendicular
-- to w b. At the center the correction vanishes.
private lemma graphChoice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (w : X → E n) (hw : ContDiff ℝ ∞ w) (x : X) (hn : ‖w x‖ = 1)
    (W : Plane d n) (A : graphModel W) (ha : w x ∈ planeOffset (graphPlane W A)) :
    ∃ B : X → graphModel W, B x = A ∧
      ∀ᶠ b in 𝓝 x, ContDiffAt ℝ ∞ B b ∧ w b ∈ planeOffset (graphPlane W (B b)) := by
  have hx (y : W.space) : ⟪y.val + (A y).val, w x⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp ha _ ⟨y,rfl⟩
  let u := (planeOffset W).orthogonalProjectionOnto (w x)
  have hu : ⟪u.val, w x⟫ ≠ 0 := by
    intro h
    have hh : w x - u.val ∈ (planeOffset W)ᗮ :=
      (planeOffset W).sub_starProjection_mem_orthogonal _
    have hz : u = 0 := by
      have h' := (Submodule.mem_orthogonal _ _).mp hh u.val u.property
      rw [inner_sub_right,h,zero_sub,neg_eq_zero,inner_self_eq_zero] at h'
      exact Subtype.ext h'
    rw [Submodule.orthogonal_orthogonal,hz,Submodule.coe_zero,sub_zero] at hh
    have he := hx ⟨w x,hh⟩
    have hzero := (Submodule.mem_orthogonal _ _).mp (A ⟨w x,hh⟩).property _ hh
    rw [inner_add_left, real_inner_comm (w x) (A ⟨w x,hh⟩).val,hzero,add_zero] at he
    change ⟪w x,w x⟫ = 0 at he
    simp [hn] at he
  let L := W.space.subtypeL + (planeOffset W).subtypeL.comp A
  let B : X → graphModel W := fun b =>
    A - (⟪u.val,w b⟫)⁻¹ • (((innerSL ℝ (w b)).comp L).smulRight u)
  refine ⟨B, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    change A y - ⟪u.val,w x⟫⁻¹ • (⟪w x,L y⟫ • u) = A y
    rw [real_inner_comm (L y) (w x), show ⟪L y,w x⟫ = 0 from hx y,zero_smul,smul_zero,sub_zero]
  filter_upwards [((contDiff_const.inner ℝ hw).continuous.continuousAt
    (isOpen_ne.mem_nhds hu))] with b hb
  change ⟪u.val,w b⟫ ≠ 0 at hb
  constructor
  · rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro y
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ∞ (fun t => A y - ⟪u.val,w t⟫⁻¹ • (⟪w t,L y⟫ • u)) b
    exact contDiffAt_const.sub (((contDiffAt_const.inner ℝ hw.contDiffAt).inv hb).smul
      ((hw.contDiffAt.inner ℝ contDiffAt_const).smul contDiffAt_const))
  · apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨y,rfl⟩
    change ⟪y.val + ((B b) y).val,w b⟫ = 0
    simp only [B,sub_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
      Submodule.coe_sub, Submodule.coe_smul_of_tower, ← add_sub_assoc,inner_sub_left,
      real_inner_smul_left]
    change ⟪L y,w b⟫ - _ = 0
    rw [real_inner_comm (w b)]
    field_simp
    ring

private def turn {V : Plane d n} (u v : planeOffset V) :=
  (Submodule.span ℝ {v + u}).reflection

private lemma turns {V : Plane d n} {u v : planeOffset V} (h : ‖v‖ = ‖u‖) :
    turn u v u = v := by
  have hi : Function.Involutive (turn u v) := Submodule.reflection_involutive _
  have ht := Submodule.reflection_sub (v := v) (w := -u) (by rw [norm_neg,h])
  rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply, neg_inj] at ht
  exact hi.eq_iff.mpr ht.symm

private lemma turnSmooth {V : Plane d n} {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (u : planeOffset V) {v y : X → planeOffset V} {x : X}
    (hv : ContDiffAt ℝ ∞ v x) (hy : ContDiffAt ℝ ∞ y x) (h : v x + u ≠ 0) :
    ContDiffAt ℝ ∞ (fun b => turn u (v b) (y b)) x := by
  simp only [turn, Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id,id_eq,two_smul]
  have hu := hv.add (contDiffAt_const (c := u))
  have ht := ((hu.inner ℝ hy).div (hu.norm_sq ℝ)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).smul hu
  exact (ht.add ht).sub hy

-- Pull the moving normal back by the adjoint of the given chart frame.
private lemma localFrame (hg : smoothPlaneData g) (hd : d < n) (c : Direction n)
    (x : perp c) :
    ∃ (W : Plane d n) (F : planeFrame W) (B : perp c → graphModel W)
      (v : perp c → planeOffset W), ‖v x‖ = 1 ∧
      ∀ᶠ b in 𝓝 x, ContDiffAt ℝ ∞ B b ∧ ContDiffAt ℝ ∞ v b ∧
        v b + v x ≠ 0 ∧ (F (B b) (v b)).val = (angularParam c b).val ∧
        ∀ y, ContDiffAt ℝ ∞ (planeChart g W F) (B b,y) := by
  let w := fun b => (angularParam c b).val
  have hw : ContDiff ℝ ∞ w := contDiff_stereoInvFunAux.comp (perp c).subtypeL.contDiff
  have hn (b) : ‖w b‖ = 1 := by simp [w]
  obtain ⟨V,hv⟩ := existsPlane hd (angularParam c x)
  obtain ⟨T,U,hc,h⟩ := hg
  obtain ⟨W,ht,A,ha,rfl⟩ := hc V
  obtain ⟨ho,_,F,hF,hg'⟩ := h W ht
  obtain ⟨B,hx,hB⟩ := graphChoice w hw x (hn x) W A hv
  let v := fun b => (emb F (B b)).adjoint (w b)
  have ht' : ∀ᶠ b in 𝓝 x, ContDiffAt ℝ ∞ B b ∧ ContDiffAt ℝ ∞ v b ∧
      (F (B b) (v b)).val = w b ∧ ∀ y, ContDiffAt ℝ ∞ (planeChart g W F) (B b,y) := by
    filter_upwards [hB, hB.self_of_nhds.1.continuousAt
      (ho.mem_nhds (show B x ∈ U W by rwa [hx]))] with b hb hu
    refine ⟨hb.1, ?_, ?_, hg' _ (subset_closure hu)⟩
    · have he : ContDiffAt ℝ ∞ (emb F) (B b) := by
        rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
        exact fun y => (hF _ (subset_closure hu) y).contDiffWithinAt
      let L : (planeOffset W →L[ℝ] E n) →L[ℝ] (E n →L[ℝ] planeOffset W) :=
        ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
      exact (L.contDiff.contDiffAt.comp b (he.comp b hb.1)).clm_apply hw.contDiffAt
    · unfold v
      rw [show (emb F (B b)).adjoint (w b) = (F (B b)).symm ⟨w b,hb.2⟩ from
        emb_inv F _ ⟨w b,hb.2⟩, LinearIsometryEquiv.apply_symm_apply]
  have hn' : ‖v x‖ = 1 := by
    rw [← (F (B x)).norm_map, ← Submodule.norm_coe, ht'.self_of_nhds.2.2.1,hn]
  refine ⟨W,F,B,v,hn',?_⟩
  have hz : v x + v x ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by rw [hn']; norm_num))
  filter_upwards [ht', (ht'.self_of_nhds.2.1.continuousAt.add continuousAt_const)
    (isOpen_ne.mem_nhds hz)] with b hb hne
  exact ⟨hb.1,hb.2.1,hne,hb.2.2⟩

-- The reflection in the line through v b + v x identifies the slices
-- isometrically, leaving a single fixed integration space in the chart.
private lemma smoothCommon (hg : smoothPlaneData g) (hd : d < n) {r : ℝ}
    (hr : ∀ V y, r < ‖y‖ → g V y = 0)
    (H : Direction n → ℝ → ℂ)
    (eq : ∀ (V : Plane d n) (w : Direction n) (h : w.val ∈ planeOffset V),
      H w = profile g V ⟨w.val,h⟩) : smoothHyperplaneData H := by
  classical
  obtain ⟨t, -, ht, h⟩ := (isCompact_univ (X := Direction n)).finite_cover_balls
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨ht.toFinset.image Neg.neg,fun c => Metric.ball (-c) 1,?_,?_⟩
  · intro w
    have hh : ∃ c ∈ ht.toFinset, w ∈ Metric.ball c 1 := by simpa using h (Set.mem_univ w)
    obtain ⟨c,hc,hw⟩ := hh
    exact ⟨-c, Finset.mem_image.mpr ⟨c,hc,rfl⟩, by simpa using hw⟩
  intro c _
  refine ⟨Metric.isOpen_ball,isClosed_closure.isCompact,?_,?_⟩
  · intro hc
    have hh : dist c (-c) ≤ 1 := Metric.closure_ball_subset_closedBall hc
    change dist c.val (-c.val) ≤ 1 at hh
    rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul] at hh
    norm_num at hh
  intro x _ s
  obtain ⟨W,F,B,v,hn,hb⟩ := localFrame hg hd c x
  let u := v x
  let Z := sliceSpace u
  let f := fun p : perp c × ℝ × Z =>
    planeChart g W F (B p.1, turn u (v p.1) (p.2.1 • u + p.2.2.val))
  have hs : ∀ᶠ b in 𝓝 x, ∀ t z, ContDiffAt ℝ ∞ f (b,t,z) ∧
      (r < |t| ∨ r < ‖z‖ → f (b,t,z) = 0) := by
    filter_upwards [hb] with b h
    intro t z
    let p := (b,t,z)
    constructor
    · have hy : ContDiffAt ℝ ∞ (fun q : perp c × ℝ × Z => q.2.1 • u + q.2.2.val) p :=
        ((contDiffAt_fst.comp p contDiffAt_snd).smul contDiffAt_const).add
          (Z.subtypeL.contDiff.contDiffAt.comp p (contDiffAt_snd.comp p contDiffAt_snd))
      exact (h.2.2.2.2 _).comp p ((h.1.comp p contDiffAt_fst).prodMk
        (turnSmooth u (h.2.1.comp p contDiffAt_fst) hy h.2.2.1))
    · intro hl
      unfold f planeChart
      apply hr
      simp only [LinearIsometryEquiv.norm_map]
      exact large hn t z hl
  apply (smoothAvg f x r hs s).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds hb] with p hp
  obtain ⟨b,t⟩ := p
  have he : (F (B b) (v b)).val = (angularParam c b).val := hp.2.2.2.1
  let e := (turn u (v b)).trans (F (B b))
  have hnorm : ‖v b‖ = ‖u‖ := by
    rw [← (F (B b)).norm_map, ← Submodule.norm_coe, he,show ‖u‖ = 1 from hn]
    simp
  have hmem : (angularParam c b).val ∈ planeOffset (graphPlane W (B b)) :=
    he ▸ (F (B b) (v b)).property
  change H (angularParam c b) t = _
  rw [eq _ _ hmem]
  exact transfer e (u := u) (by
    change F (B b) (turn u (v b) u) = _
    rw [turns hnorm]
    exact Subtype.ext he) t

private lemma unique (hg : planeMomentCondition g) {r : ℝ}
    (hr : ∀ V y, r < ‖y‖ → g V y = 0)
    (V W : Plane d n) (w : Direction n)
    (hv : w.val ∈ planeOffset V) (hw : w.val ∈ planeOffset W) :
    profile g V ⟨w.val,hv⟩ = profile g W ⟨w.val,hw⟩ := by
  let u : planeOffset V := ⟨w.val,hv⟩
  let v : planeOffset W := ⟨w.val,hw⟩
  have hu : ‖u‖ = 1 := by simp [u]
  have hv' : ‖v‖ = 1 := by simp [v]
  obtain ⟨hc,hk⟩ := regular hg.1.2.2.1 hr V u hu
  obtain ⟨hc',hk'⟩ := regular hg.1.2.2.1 hr W v hv'
  apply sub_eq_zero.mp
  apply MomentUniqueness.real _ (hc.sub hc') (hk.sub hk')
  intro j
  obtain ⟨P,_,hp⟩ := hg.2 j
  have hi (f : ℝ → ℂ) (h : Continuous f) (k : HasCompactSupport f) :
      Integrable (fun s : ℝ => (s : ℂ)^j * f s) :=
    ((Complex.continuous_ofReal.pow j).mul h).integrable_of_hasCompactSupport
      k.mul_left
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub (hi _ hc hk) (hi _ hc' hk'), moment hg V u hu, moment hg W v hv']
  exact sub_eq_zero.mpr ((hp V u).trans (hp W v).symm)

theorem profiles : Expected.profiles := by
  intro d n g hg hc
  obtain ⟨r,hr0,hr⟩ := hc
  have hd := hg.1.2.1
  choose V hv using (existsPlane hd)
  let u := fun w : Direction n => (⟨w.val,hv w⟩ : planeOffset (V w))
  have hn (w) : ‖u w‖ = 1 := by simp [u]
  let H := fun w => profile g (V w) (u w)
  have he (W : Plane d n) (w : Direction n) (h : w.val ∈ planeOffset W) :
      H w = profile g W ⟨w.val,h⟩ := unique hg hr _ _ _ (hv w) h
  have hm (j : ℕ) (w : Direction n) :
      (∫ s : ℝ, (s : ℂ)^j * H w s ∂offsetVolume) =
        ∫ y : planeOffset (V w), (dot y.val w.val : ℂ)^j * g (V w) y
          ∂subspaceVolume (planeOffset (V w)) := moment hg _ _ (hn w) j
  refine ⟨H,existsPlane hd,?_,smoothCommon hg.1.2.2.1 hd hr H he,⟨r,hr0,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro W w h
    refine ⟨he W w h,fun hz s => ?_⟩
    rw [he W w h,profile,FiberVolume.zeroVolume hz,integral_dirac]
    simp
  · intro w s hs
    exact integral_eq_zero_of_ae
      (Eventually.of_forall fun z => hr _ _ (large (hn w) s z (.inl hs)))
  · intro w s
    have hh : (-w).val ∈ planeOffset (V w) := (planeOffset (V w)).neg_mem (hv w)
    rw [he _ _ hh]
    exact negProfile (V w) (u w) s
  · intro j
    obtain ⟨P,hP,hj⟩ := hg.2 j
    exact ⟨P,hP,fun w => (hm j w).trans (hj _ (u w))⟩
  · intro j
    obtain ⟨P,hP,hj⟩ := hg.2 j
    exact ⟨P,hP,hj,fun w => (hm j w).trans (hj _ (u w))⟩
  · intro K _ _ _ hK w s hw
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro y
    apply hK
    intro z hz
    apply hw _ hz
    unfold dot
    rw [inner_add_left, (Submodule.mem_orthogonal _ _).mp (hv w) _ z.property,add_zero]
    exact coord (hn w) s y

end JointExpansions.AN16.PlaneProfiles
