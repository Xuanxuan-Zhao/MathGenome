import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanValue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CurvatureInequality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_02
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff InnerProductSpace Topology Pointwise
namespace IndexGeometry.GEO12.YM.CurvatureRegularityD0202
open Specs.IndexGeometry.GEO12.MeanValue
set_option maxHeartbeats 600000

lemma weighted {c : V} {r D : ℝ} (hr : 0 < r) (hd0 : 0 ≤ D) (hd : D < 1)
    {f : V → ℝ} (hc : ContinuousOn f (ball c r)) (hn : ∀ x, 0 ≤ f x)
    (mv : ∀ y s, 0 < s → s ≤ r → closedBall y s ⊆ ball c r →
      (∀ z ∈ ball y s, s^2 * f z ≤ 4) → s^2 * f y ≤ D)
    (x : V) (hx : x ∈ ball c (r/2)) : r^2 * f x ≤ 64 * D := by
  let R := 3*r/4
  have lt : R < r := by unfold R; linarith
  have h : x ∈ closedBall c R := mem_closedBall.mpr (by
    unfold R; linarith [mem_ball.mp hx])
  let d := fun z => R - dist z c
  have cd : Continuous d := by unfold d; fun_prop
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall c R).exists_isMaxOn ⟨x,h⟩
    ((cd.pow 2).continuousOn.mul (hc.mono (closedBall_subset_ball lt)))
  have best (z) (hz : z ∈ closedBall c R) : d z ^ 2 * f z ≤ d y ^ 2 * f y := hm hz
  have dx : r/4 ≤ d x := by unfold d R; linarith [mem_ball.mp hx]
  have d0 : 0 ≤ d y := sub_nonneg.mpr (mem_closedBall.mp hy)
  have localBound (s : ℝ) (hs : 0 < s) (sl : s ≤ d y / 2) (sm : s^2*f y ≤ 1) :
      s^2*f y ≤ D := by
    have sub (z) (hz : z ∈ closedBall y s) : s ≤ d z := by
      unfold d at *
      linarith [mem_closedBall.mp hz, dist_triangle z y c]
    apply mv y s hs (by unfold d at sl; linarith [dist_nonneg (x := y) (y := c)])
    · intro z hz
      exact mem_ball.mpr (by have := sub z hz; unfold d at this; linarith)
    intro z hz
    have dz := sub z (ball_subset_closedBall hz)
    have hzR : z ∈ closedBall c R := mem_closedBall.mpr (by unfold d at dz; linarith)
    have eq : d y ^ 2 * (s^2*f z) ≤ d y ^ 2 * 4 := by
      have half : d y / 2 ≤ d z := by
        unfold d at *
        linarith [mem_ball.mp hz, dist_triangle z y c]
      have w := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) half 2)
        (hn z)).trans (best z hzR)
      nlinarith only [mul_le_mul_of_nonneg_left w (sq_nonneg s),
        mul_le_mul_of_nonneg_left sm (sq_nonneg (d y))]
    exact le_of_mul_le_mul_left eq (sq_pos_of_pos (by linarith))
  have bd : (d y / 2)^2*f y ≤ 1 := by
    by_contra! big
    have fy : 0 < f y := pos_of_mul_pos_right (by linarith : 0 < (d y/2)^2*f y) (sq_nonneg _)
    let s := (Real.sqrt (f y))⁻¹
    have sp : 0 < s := by unfold s; positivity
    have eq : s^2*f y = 1 := by unfold s; rw [inv_pow,Real.sq_sqrt fy.le,inv_mul_cancel₀ fy.ne']
    have sl : s ≤ d y / 2 := by
      have q := lt_of_mul_lt_mul_right (eq.trans_lt big) fy.le
      nlinarith
    linarith [localBound s sp sl eq.le]
  have main : (d y/2)^2*f y ≤ D := by
    by_cases hp : 0 < d y
    · exact localBound _ (by positivity) le_rfl bd
    have yz : d y = 0 := by linarith
    simpa [yz] using hd0
  nlinarith only [main,best x h,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) dx 2) (hn x)]

lemma zoom_ball {y : V} {s : ℝ} (hs : 0 < s) :
    MapsTo (zoom y s) (ball 0 1) (ball y s) := by
  intro z hz
  simp only [mem_ball,dist_zero_right] at hz
  simpa [zoom,dist_eq_norm,norm_smul,abs_of_pos hs] using (mul_lt_mul_of_pos_left hz hs)

lemma zoom_integral (h : V → ℝ) (y : V) {s : ℝ} (hs : 0 < s) :
    (∫ z in ball (0 : V) 1, h (zoom y s z)) = (s^4)⁻¹ * ∫ w in ball y s, h w := by
  have p : MeasurePreserving (fun x => y + x) volume volume := measurePreserving_add_left volume y
  have m : MeasurableEmbedding (fun x => y + x) :=
    (Homeomorph.addLeft y).measurableEmbedding
  have k := p.setIntegral_preimage_emb m h (ball y s)
  have e : (fun x => y + x) ⁻¹' ball y s = ball 0 s := by
    ext x; simp [dist_eq_norm]
  rw [e] at k
  have a := Measure.setIntegral_comp_smul_of_pos volume (fun x => h (y+x)) (ball (0 : V) 1) hs
  rw [smul_ball hs.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hs,mul_one,k] at a
  simpa [V,zoom,finrank_euclideanSpace] using a

local notation "Ω" => ball (0 : V) 1

lemma local_mem {W : Type} [NormedAddCommGroup W] {f : V → W}
    (hf : ContinuousOn f Ω) {r : ℝ} (hr : r < 1) :
    MemLp f 2 (volume.restrict (ball 0 r)) := by
  have h := hf.mono (closedBall_subset_ball hr)
  apply (memLp_two_iff_integrable_sq_norm (hf.mono (ball_subset_ball hr.le)
    |>.aestronglyMeasurable measurableSet_ball)).mpr
  exact ((h.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

lemma weak_gradient {u φ : V → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (ht : Test 0 (d := 4) φ) (ξ : V) :
    (∫ x in Ω, φ x * ⟪gradient u x, ξ⟫_ℝ) =
        -(∫ x in Ω, u x * ⟪gradient φ x, ξ⟫_ℝ) := by
  have hφ := ht.1.continuous_fderiv (by simp)
  have du := hu.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have cont (a b : V → ℝ) (ha : Continuous a) (ka : tsupport a ⊆ tsupport φ)
      (hb : ContinuousOn b Ω) : Integrable (fun x => a x * b x) := by
    have c : Continuous (fun x => a x * b x) := continuous_of_tsupport fun x hx =>
      ha.continuousAt.mul (hb.continuousAt (isOpen_ball.mem_nhds
        (ht.2.2 (ka (tsupport_mul_subset_left hx)))))
    exact c.integrable_of_hasCompactSupport
      (ht.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_left.trans ka))
  have sub : tsupport (fun x => fderiv ℝ φ x ξ) ⊆ tsupport φ :=
    (tsupport_comp_subset (g := fun L : V →L[ℝ] ℝ => L ξ) rfl _).trans (tsupport_fderiv_subset ℝ)
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (cont _ _ (hφ.clm_apply continuous_const) sub hu.continuousOn)
    (cont φ _ ht.1.continuous le_rfl (du.clm_apply continuousOn_const))
    (cont φ _ ht.1.continuous le_rfl hu.continuousOn)
    (fun x _ => ht.1.differentiable (by simp) x)
    (fun x hx => (hu.contDiffAt (isOpen_ball.mem_nhds (ht.2.2 hx))).differentiableAt (by simp))
  simp_rw [inner_gradient_left, mul_comm (u _)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (ht.2.2 h)),zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x ξ)
          (fun h => hx (ht.2.2 (sub h))),zero_mul])]
  exact eq

lemma limit_square {p d t : ℝ} (h : ∀ δ : ℝ, 0 < δ → p ≤ d + δ^2*t) : p ≤ d := by
  have c : Continuous (fun δ : ℝ => d + δ^2*t) := by fun_prop
  have q := ge_of_tendsto (c.continuousWithinAt (x := 0) (s := Ioi 0))
    (eventually_mem_nhdsWithin.mono fun δ hδ => h δ hδ)
  simpa using q

variable {c y : V} {r s B L K : ℝ} {ρ f : V → ℝ} {a : V → V →L[ℝ] V}

lemma center_bound (hk : 0 < K)
    (m : ∀ v, Subsolution 0 L (ρ ∘ zoom y s) (a ∘ zoom y s) v →
      IntegrableOn (fun z => ρ (zoom y s z) * v z ^ 2) Ω →
      Upper 0 (1/2) v (K * Real.sqrt (∫ z in Ω, ρ (zoom y s z) * v z ^ 2)))
    (hs : 0 < s) (sub : closedBall y s ⊆ ball c r)
    (cf : ContinuousOn f (ball c r)) (cr : ContinuousOn ρ (ball c r))
    (hn : ∀ z, 0 ≤ f z) (hp : ∀ z ∈ ball c r, 0 ≤ ρ z)
    (hi : IntegrableOn (fun z => ρ z * f z^2) (ball c r))
    (reg : ∀ δ : ℝ, 0 < δ → Subsolution 0 L (ρ ∘ zoom y s) (a ∘ zoom y s)
      (fun z => Real.sqrt (f (zoom y s z)^2 + δ^2))) :
    s^2*f y ≤ K * Real.sqrt (∫ z in ball c r, ρ z * f z^2) := by
  let E := fun z => ρ z * f z^2
  let w := zoom y s
  have wz : MapsTo w (closedBall 0 1) (ball c r) := by
    intro z hz
    apply sub
    simp only [mem_closedBall,dist_zero_right] at hz
    simpa [w,zoom,dist_eq_norm,norm_smul,abs_of_pos hs] using (mul_le_mul_of_nonneg_left hz hs.le)
  have cw : Continuous w := by unfold w zoom; fun_prop
  have cf' := cf.comp cw.continuousOn wz
  have cr' := cr.comp cw.continuousOn wz
  have int {u : V → ℝ} (hu : ContinuousOn u (closedBall 0 1)) : IntegrableOn u Ω :=
    (hu.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have he : IntegrableOn (E ∘ w) Ω := int (cr'.mul (cf'.pow 2))
  have hrho := int cr'
  have en : ∀ z ∈ ball c r, 0 ≤ E z := fun z hz => mul_nonneg (hp z hz) (sq_nonneg _)
  have cmp : (∫ z in ball y s, E z) ≤ ∫ z in ball c r, E z :=
    setIntegral_mono_set hi (by filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
                                exact en z hz) (Eventually.of_forall (ball_subset_closedBall.trans sub))
  have pos : 0 ≤ ∫ z in ball c r, E z := setIntegral_nonneg measurableSet_ball en
  have bound : (s^2*f y)^2 ≤ K^2 * (∫ z in ball c r, E z) := by
    apply limit_square (t := K^2*s^4*(∫ z in Ω, ρ (w z)))
    intro δ hδ
    let v := fun z => Real.sqrt (f (w z)^2 + δ^2)
    have cv : ContinuousOn v (closedBall 0 1) :=
      ((cf'.pow 2).add continuousOn_const).sqrt
    have i := int (cr'.mul (cv.pow 2))
    have q := (m v (reg δ hδ) i).2
      (cv.mono ((ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)).trans ball_subset_closedBall))
      0 (mem_ball_self (by norm_num))
    have le : f y ≤ v 0 := by
      simp only [v,w,zoom,smul_zero,add_zero]
      simpa [Real.sqrt_sq (hn y)] using Real.sqrt_le_sqrt (show f y ^ 2 ≤ f y ^ 2 + δ ^ 2 by nlinarith)
    have eq : (∫ z in Ω, ρ (zoom y s z) * v z ^ 2) =
        (s^4)⁻¹ * (∫ z in ball y s, E z) + δ^2 * ∫ z in Ω, ρ (w z) := by
      rw [← zoom_integral E y hs, ← integral_const_mul]
      erw [← integral_add he (hrho.const_mul (δ^2))]
      apply setIntegral_congr_fun measurableSet_ball
      intro z _
      simp only [Function.comp_apply,v,w,E,Real.sq_sqrt (by positivity : 0 ≤ f (zoom y s z)^2 + δ^2)]
      ring
    rw [eq] at q
    have nn : 0 ≤ (s^4)⁻¹ * (∫ z in ball y s, E z) + δ^2 * ∫ z in Ω, ρ (w z) := by
      rw [← eq]
      exact setIntegral_nonneg measurableSet_ball fun z hz =>
        mul_nonneg (hp _ (wz (ball_subset_closedBall hz))) (sq_nonneg _)
    have b := pow_le_pow_left₀ (hn y) (le.trans q) 2
    rw [mul_pow, Real.sq_sqrt nn] at b
    have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ s^4 by positivity)
    field_simp at b'
    nlinarith only [b',mul_le_mul_of_nonneg_left cmp (sq_nonneg K)]
  change _ ≤ K * Real.sqrt (∫ z in ball c r, E z)
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow K,Real.sq_sqrt pos]

variable {M : Manifold} {g : RiemannianMetric M} {U : Set M} {e : V → M}
variable (q : Coordinates g U c r e ρ a)
include q

lemma domain_open : IsOpen U := q.target ▸ q.chart.open_target

lemma emaps : MapsTo e (ball c r) U := by
  simpa only [q.source,q.target,q.eq_chart] using q.chart.mapsTo

lemma econt : ContinuousOn e (ball c r) := by
  simpa only [q.source,q.eq_chart] using q.chart.continuousOn

open scoped _root_.Manifold

omit q in
lemma zoom_grad {f : V → ℝ} {z : V} (h : DifferentiableAt ℝ f (zoom y s z)) :
    gradient (f ∘ zoom y s) z = s • gradient f (zoom y s z) := by
  have d : HasFDerivAt (zoom y s) (s • ContinuousLinearMap.id ℝ V) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul s).const_add y
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,real_inner_smul_left,inner_gradient_left,
    (h.hasFDerivAt.comp z d).fderiv]
  simp

omit q in
/-- Construct all scaled chart data from a single smooth chart, its volume
density (in the sense of measures), and its densitized cometric (on covectors
written as differentials). No scaled transformation laws are required. -/
def coordinatesOfChart (b : OpenPartialHomeomorph V M)
    (src : b.source = ball c r) (tgt : b.target = U)
    (bd : Disjoint U (M.model.boundary M))
    (hb : ContMDiffOn (modelWithCornersSelf ℝ V) M.model ∞ b (ball c r))
    (hi : ContMDiffOn M.model (modelWithCornersSelf ℝ V) ∞ b.symm U)
    (cr : ContinuousOn ρ (ball c r)) (ca : ContinuousOn a (ball c r))
    (P : Geometry.ChartPartition M)
    (vol : ∀ h : M → ℝ, Continuous h → HasCompactSupport h → tsupport h ⊆ U →
      Gauge.integral g P h = ∫ x in ball c r, ρ x * h (b x))
    (met : ∀ u v : M → ℝ, ScalarOn M U u → ScalarOn M U v → ∀ x ∈ ball c r,
      ⟪a x (gradient (u ∘ b) x), gradient (v ∘ b) x⟫_ℝ =
      ρ x * g.g (b x) (Geometry.gradient g u (b x)) (Geometry.gradient g v (b x))) :
    Coordinates g U c r b ρ a := by
  have m : MapsTo b (ball c r) U := by simpa only [src,tgt] using b.mapsTo
  have o : IsOpen U := tgt ▸ b.open_target
  have pull (u : M → ℝ) (hu : ScalarOn M U u) :
      ContDiffOn ℝ ∞ (u ∘ b) (ball c r) :=
    contMDiffOn_iff_contDiffOn.mp (hu.comp hb m)
  refine ⟨b,rfl,src,tgt,bd,cr,ca,P,?_,?_,?_,?_⟩
  · intro y s hs sub u hu
    exact (pull u hu).comp (by unfold zoom; fun_prop) ((zoom_ball hs).mono_right sub)
  · intro y s hs sub φ ht
    let w := fun x : V => s⁻¹ • (x - y)
    have inv (z) : w (zoom y s z) = z := by simp [w,zoom,hs.ne']
    have inv' (x) : zoom y s (w x) = x := by simp [w,zoom,hs.ne']
    let ψ := U.indicator (φ ∘ w ∘ b.symm)
    have inb (z) (hz : z ∈ Ω) : zoom y s z ∈ b.source := src.symm ▸ sub (zoom_ball hs hz)
    have k : IsCompact ((b ∘ zoom y s) '' tsupport φ) :=
      ht.2.1.image_of_continuousOn (b.continuousOn.comp
        (by unfold zoom; fun_prop) fun _ hz => inb _ (ht.2.2 hz))
    have t : tsupport ψ ⊆ (b ∘ zoom y s) '' tsupport φ := by
      apply closure_minimal _ k.isClosed
      intro x hx
      by_cases hxU : x ∈ U
      · refine ⟨w (b.symm x),subset_tsupport φ ?_,?_⟩
        · simpa [ψ,Function.mem_support,hxU] using hx
        · rw [Function.comp_apply,inv',b.right_inv (by rwa [tgt])]
      · exact False.elim (hx (indicator_of_notMem hxU _))
    have t' : tsupport ψ ⊆ b '' ball y s := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := t hx
      exact ⟨_,zoom_ball hs (ht.2.2 hz),rfl⟩
    refine ⟨ψ,?_,k.of_isClosed_subset (isClosed_tsupport _) t,t',?_⟩
    · intro x _
      by_cases hx : x ∈ U
      · have cw : ContDiff ℝ ∞ (φ ∘ w) := ht.1.comp (by unfold w; fun_prop)
        have cm := cw.contMDiff.comp_contMDiffOn hi
        apply ContMDiffAt.contMDiffWithinAt
        apply (cm.contMDiffAt (o.mem_nhds hx)).congr_of_eventuallyEq
        filter_upwards [o.mem_nhds hx] with z hz
        exact indicator_of_mem hz _
      · apply ContMDiffAt.contMDiffWithinAt
        apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx ((m.mono_left sub).image_subset (t' h)))
    · intro z hz
      simp only [ψ,Function.comp_apply, indicator_of_mem (m (sub (zoom_ball hs hz))),
        b.left_inv (inb z hz),inv]
  · intro y s hs sub h ch kh th
    rw [vol h ch kh (th.trans (m.mono_left sub).image_subset)]
    have z := zoom_integral (fun x => ρ x * h (b x)) y hs
    rw [z,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball sub
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := h) (x := b x) ?_,mul_zero]
    intro he
    obtain ⟨w,hw,eq⟩ := th he
    exact hx.2 ((b.injOn (by rw [src]; exact sub hw) (by rw [src]; exact hx.1) eq) ▸ hw)
  · intro y s hs sub u v hu hv z hz
    have hz' := sub (zoom_ball hs hz)
    have diff (f) (h : ScalarOn M U (K := ℝ) f) :=
      ((pull f h).contDiffAt (isOpen_ball.mem_nhds hz')).differentiableAt (by simp)
    change ⟪a _ (gradient ((u ∘ b) ∘ zoom y s) z),gradient ((v ∘ b) ∘ zoom y s) z⟫_ℝ = _
    rw [zoom_grad (diff u hu),zoom_grad (diff v hv),map_smul,real_inner_smul_left,
      real_inner_smul_right,met u v hu hv _ hz']
    ring

lemma scaled_bounds (hs : 0 < s) (sub : ball y s ⊆ ball c r)
    (bp : 0 < B) (bl : B ≤ L)
    (h : ∀ x ∈ ball c r, B⁻¹ ≤ ρ x ∧ ρ x ≤ B ∧ ‖a x‖ ≤ B ∧
      (∀ ξ, B⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ) ∧ r^2 * rmNorm g (e x) ≤ B) :
    Bounds 0 L (ρ ∘ zoom y s) (a ∘ zoom y s) := by
  have hz := (zoom_ball (y := y) hs).mono_right sub
  have cz : Continuous (zoom y s) := by unfold zoom; fun_prop
  refine ⟨(q.density.comp cz.continuousOn hz).aestronglyMeasurable measurableSet_ball,
    (q.coeff.comp cz.continuousOn hz).aestronglyMeasurable measurableSet_ball, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz'
  obtain ⟨b,d,n,l,_⟩ := h _ (hz hz')
  have i := one_div_le_one_div_of_le bp bl
  simp only [one_div] at i
  exact ⟨i.trans b,d.trans bl,n.trans bl,fun ξ =>
    (mul_le_mul_of_nonneg_right i (sq_nonneg _)).trans (l ξ)⟩

omit q in
lemma test_int {h φ : V → ℝ} (ht : Test 0 (d := 4) φ) (hc : ContinuousOn h Ω)
    (hz : ∀ x ∉ tsupport φ, h x = 0) : IntegrableOn h Ω := by
  have k : tsupport h ⊆ tsupport φ :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (hz x hn)) (isClosed_tsupport _)
  have c : Continuous h := continuous_of_tsupport fun _ hx =>
    hc.continuousAt (isOpen_ball.mem_nhds (ht.2.2 (k hx)))
  exact (c.integrable_of_hasCompactSupport
    (ht.2.1.of_isClosed_subset (isClosed_tsupport _) k)).integrableOn

omit q in
lemma grad_cont {v : V → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) :
    ContinuousOn (gradient v) Ω :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp_continuousOn
    (hv.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))

lemma subsolution_coord {u : M → ℝ} (hs : 0 < s) (sub : ball y s ⊆ ball c r)
    (hu : ScalarOn M U u) (hn : ∀ x, 0 ≤ u x)
    (h : ∀ φ, Test 0 (d := 4) φ → (∀ x, 0 ≤ φ x) →
      (∫ z in Ω, ⟪a (zoom y s z) (gradient (u ∘ e ∘ zoom y s) z), gradient φ z⟫_ℝ) ≤
        L * ∫ z in Ω, ρ (zoom y s z) * u (e (zoom y s z)) * φ z) :
    Subsolution 0 L (ρ ∘ zoom y s) (a ∘ zoom y s) (u ∘ e ∘ zoom y s) := by
  have hv := q.pull y s hs sub u hu
  exact ⟨Eventually.of_forall (fun _ => hn _), gradient (u ∘ e ∘ zoom y s),
    fun _ hr => ⟨local_mem hv.continuousOn hr, local_mem (grad_cont hv) hr⟩,
    fun φ ht => ⟨weak_gradient hv ht,h φ ht⟩⟩

lemma scalar_scaled {u : M → ℝ} (hs : 0 < s) (sub : closedBall y s ⊆ ball c r)
    (hu : ScalarOn M U u) (hn : ∀ x, 0 ≤ u x)
    (hp : ∀ z ∈ ball c r, 0 ≤ ρ z)
    (lap : ∀ w ∈ ball y s, s^2 * (-Geometry.laplacian g u (e w)) ≤ L * u (e w))
    (green : ∀ ψ : M → ℝ, ScalarOn M Set.univ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ e '' ball y s →
      ∃ d : M → ℝ, Continuous d ∧ HasCompactSupport d ∧ tsupport d ⊆ e '' ball y s ∧
        Gauge.integral g q.partition d = 0 ∧
        ∀ x ∈ U, d x = g.g x (Geometry.gradient g u x) (Geometry.gradient g ψ x) +
          ψ x * Geometry.laplacian g u x) :
    Subsolution 0 L (ρ ∘ zoom y s) (a ∘ zoom y s) (u ∘ e ∘ zoom y s) := by
  have sb := ball_subset_closedBall.trans sub
  apply subsolution_coord q hs sb hu hn
  intro φ ht pos
  obtain ⟨ψ,hψ,kψ,tψ,eqψ⟩ := q.push y s hs sb φ ht
  obtain ⟨d,cd,kd,td,zd,de⟩ := green ψ hψ kψ tψ
  rw [q.volume_coord y s hs sb d cd kd td] at zd
  have dz := (mul_eq_zero.mp zd).resolve_left (by positivity)
  let w := zoom y s
  have cw : Continuous w := by unfold w zoom; fun_prop
  have wz : MapsTo w (closedBall 0 1) (ball c r) := by
    intro z hz
    apply sub
    simp only [mem_closedBall,dist_zero_right] at hz
    simpa [w,zoom,dist_eq_norm,norm_smul,abs_of_pos hs] using (mul_le_mul_of_nonneg_left hz hs.le)
  have wo := (zoom_ball (y := y) hs).mono_right sb
  let v := u ∘ e ∘ w
  have hv : ContDiffOn ℝ ∞ v Ω := q.pull y s hs sb u hu
  let flux := fun z => ⟪a (w z) (gradient v z), gradient φ z⟫_ℝ
  have i : IntegrableOn flux Ω := by
    apply test_int ht
    · exact ((q.coeff.comp cw.continuousOn wo).clm_apply (grad_cont hv)).inner
        (grad_cont ht.1.contDiffOn)
    intro x hx
    have z : fderiv ℝ φ x = 0 := by
      by_contra n
      exact hx (support_fderiv_subset ℝ (f := φ) n)
    simp [flux,gradient,z]
  let pot := fun z => ρ (w z) * v z * φ z
  have j : IntegrableOn pot Ω := test_int ht
    (((q.density.comp cw.continuousOn wo).mul hv.continuousOn).mul ht.1.continuous.continuousOn)
    (fun z hz => by simp [pot,image_eq_zero_of_notMem_tsupport hz])
  let corr := fun z => ρ (w z) * d (e (w z))
  have k : IntegrableOn corr Ω :=
    (((q.density.comp cw.continuousOn wz).mul
      (cd.comp_continuousOn ((econt q).comp cw.continuousOn wz))).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  change (∫ z in Ω, flux z) ≤ L * ∫ z in Ω, pot z
  have zero : (∫ z in Ω, corr z) = 0 := dz
  rw [← add_zero (L * _), ← mul_zero (s^2), ← zero,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (j.const_mul L) (k.const_mul (s^2))]
  apply setIntegral_mono_on i ((j.const_mul L).add (k.const_mul _)) measurableSet_ball
  intro z hz
  have hze := emaps q (wo hz)
  have eq : ψ ∘ e ∘ zoom y s =ᶠ[𝓝 z] φ :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) eqψ
  have com := q.cometric y s hs sb u ψ hu (hψ.mono (subset_univ _)) z hz
  rw [eq.gradient_eq] at com
  change flux z ≤ L * pot z + s^2 * corr z
  unfold flux pot corr v w
  rw [com,de _ hze]
  have ep : ψ (e (zoom y s z)) = φ z := eqψ hz
  rw [ep]
  simp only [Function.comp_apply]
  nlinarith only [mul_le_mul_of_nonneg_right (lap _ (zoom_ball hs hz))
    (mul_nonneg (hp _ (wo hz)) (pos z))]

omit q in
lemma scaled_lap {b t k δ : ℝ} (hs : 0 < s) (sr : s ≤ r)
    (hk : 0 < k) (hb : 0 ≤ b) (ht : 0 ≤ t) (hr : r^2*b ≤ B) (hf : s^2*t ≤ 4)
    (hl : k*(B+4) ≤ L) {p : ℝ} (h : -p ≤ k*(b+t)*t) :
    s^2 * (-p) ≤ L * Real.sqrt (t^2 + δ^2) := by
  have q : s^2 * k * (b+t) ≤ L := by
    apply le_trans _ hl
    have q := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le sr 2) hb).trans hr
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add q hf) hk.le]
  calc
    _ ≤ s^2 * (k * (b+t) * t) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = s^2 * k * (b+t) * t := by ring
    _ ≤ _ := mul_le_mul q (by
      simpa [Real.sqrt_sq ht] using Real.sqrt_le_sqrt (show t^2 ≤ t^2 + δ^2 by nlinarith))
      ht (le_trans (by positivity) q)

omit q in
lemma assemble (mean : Specs.IndexGeometry.GEO12.MeanValue.l2)
    (curv : Specs.IndexGeometry.GEO12.curvatureInequality)
    (smooth : ∀ {n : ℕ} (G : Gauge.StructureGroup n) {M : Manifold} (g : RiemannianMetric M)
      {U : Set M}, IsOpen U → ∀ {A : Gauge.Form M n 1}, Gauge.SmoothOnForm U A →
      (∀ x ∈ U, ∀ v, Gauge.part A x v ∈ G.lie) → ∀ {F}, Gauge.Curvature U A F →
      ContinuousOn (size g F G) U ∧
      ∀ δ : ℝ, 0 < δ → ScalarOn M U (regularize (size g F G) δ))
    (ibp : ∀ {M : Manifold} (g : RiemannianMetric M) (U : Set M), IsOpen U →
      Disjoint U (M.model.boundary M) → ∀ (P : Geometry.ChartPartition M)
      (u : M → ℝ), ScalarOn M U u → ∀ ψ : M → ℝ, ScalarOn M Set.univ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ d : M → ℝ, Continuous d ∧ HasCompactSupport d ∧ tsupport d ⊆ tsupport ψ ∧
        Gauge.integral g P d = 0 ∧
        ∀ x ∈ U, d x = g.g x (Geometry.gradient g u x) (Geometry.gradient g ψ x) +
          ψ x * Geometry.laplacian g u x) :
    Specs.IndexGeometry.GEO12.smallEnergy := by
  intro n G B hb
  obtain ⟨k,hk,ineq⟩ := curv G
  let L := max B (k*(B+4))
  have bl : B ≤ L := le_max_left _ _
  obtain ⟨H,hH,mv⟩ := mean 4 (.inr rfl) L (hb.trans bl)
  let K := H / (1-(1:ℝ)/2)^2
  have kp : 0 < K := div_pos hH (by norm_num)
  refine ⟨(K⁻¹)^2,64*K,by positivity,by positivity,?_⟩
  intro M dim g U c r hr e ρ a q bd A ha lie ym F hF f E hi he x hx
  have o := domain_open q
  have bp : 0 < B := by linarith
  have hp : ∀ z ∈ ball c r, 0 ≤ ρ z := fun z hz =>
    (inv_pos.mpr bp).le.trans (bd z hz).1
  obtain ⟨cf,reg⟩ := smooth G g o ha lie hF
  have fn : ∀ z, 0 ≤ f z := fun _ => Real.sqrt_nonneg _
  have fc : ContinuousOn f (ball c r) := cf.comp (econt q) (emaps q)
  have small : K * Real.sqrt (∫ z in ball c r, E z) < 1 := by
    rw [mul_comm,← lt_div_iff₀ kp,one_div]
    exact (Real.sqrt_lt' (by positivity)).mpr he
  rw [mul_assoc 64]
  refine weighted hr (by positivity) small fc fn ?_ x hx
  intro y s hs sr sub cap
  have sb := ball_subset_closedBall.trans sub
  have ab := scaled_bounds q hs sb bp bl bd
  apply center_bound kp (L := L) (a := a) (fun v hv iv =>
    mv 0 _ _ ab L le_rfl v hv (1/2) 1 (by norm_num) (by norm_num) le_rfl iv)
    hs sub fc q.density fn hp hi
  intro δ hδ
  apply scalar_scaled q (u := regularize (size g F G) δ) hs sub (reg δ hδ)
    (fun _ => Real.sqrt_nonneg _) hp
  · intro w hw
    have z := (ineq dim g U o q.interior A ha lie ym F hF).2.1 δ hδ _ (emaps q (sb hw))
    exact scaled_lap (δ := δ) hs sr hk (Real.sqrt_nonneg _) (fn w)
      (bd w (sb hw)).2.2.2.2 (cap w hw) (le_max_right _ _) z
  · intro ψ hψ kψ tψ
    obtain ⟨d,dc,dk,dt,dz,de⟩ := ibp g U o q.interior q.partition _ (reg δ hδ)
      ψ hψ kψ (tψ.trans ((emaps q).mono_left sb).image_subset)
    exact ⟨d,dc,dk,dt.trans tψ,dz,de⟩

end IndexGeometry.GEO12.YM.CurvatureRegularityD0202

namespace IndexGeometry.GEO12
open YM YM.CurvatureEstimate Geometry Gauge
set_option maxHeartbeats 600000

theorem smallEnergy : Specs.IndexGeometry.GEO12.smallEnergy := by
  apply YM.CurvatureRegularityD0202.assemble Support.MeanValue.l2 Support.curvatureInequality
  · intro n G M g U o A s ha F hf
    exact ⟨size_continuous g G o hf.1,fun _ hd =>
      regularize_smooth o (halfSquare_smooth g G o s ha hf) hd⟩
  intro M g U o bd P u hu ψ hψ kψ tψ
  let X := ψ • Geometry.gradient g u
  have off (x) (hx : x ∉ tsupport ψ) : X x = 0 := by
    simp [X,image_eq_zero_of_notMem_tsupport hx]
  have gu := gradient_smooth g o hu
  have hX : VectorFieldOn M Set.univ X := by
    intro x _
    by_cases hx : x ∈ U
    · have hv : VectorFieldOn M U X := (hψ.mono (subset_univ U)).smul_section gu
      exact (hv.contMDiffAt (o.mem_nhds hx)).contMDiffWithinAt
    have hz : VectorFieldOn M Set.univ (0 : TangentField M) := Bundle.contMDiffOn_zeroSection _ _
    apply ContMDiffAt.contMDiffWithinAt
    apply (hz.contMDiffAt (isOpen_univ.mem_nhds (mem_univ x))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds
      (show x ∈ (tsupport ψ)ᶜ from fun h => hx (tψ h))] with z hz'
    simp only [off z hz', Pi.zero_apply]
  have supp : tsupport (divergence g X) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    apply hx
    apply div_off g hX
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hn] with z hz
    exact off z hz
  exact ⟨divergence g X,
    continuousOn_univ.mp (divergence_smooth g isOpen_univ hX).continuousOn,
    kψ.of_isClosed_subset (isClosed_tsupport _) supp,supp,
    divergence_zero_integral g P hX kψ (Disjoint.mono_left tψ bd) off,
    fun _ hx => divergence_mul g o (hψ.mono (subset_univ _)) gu hx⟩

/-- The two radius regimes of D02.02, with an explicit supremum.
The second alternative is the Euclidean coordinate normalization. -/
theorem smallEnergy_radii {n : ℕ} (G : StructureGroup n) (B : ℝ) (hb : 1 ≤ B) :
    ∃ r₀ ε C : ℝ, 0 < r₀ ∧ 0 < ε ∧ 0 < C ∧
    ∀ {M : Manifold}, M.dim = 4 → ∀ (g : RiemannianMetric M) (U : Set M)
      (c : CurvatureRegularityD0202.V) (r : ℝ), 0 < r → ∀ e ρ a, CurvatureRegularityD0202.Coordinates g U c r e ρ a →
      ((r ≤ r₀ ∧ ∀ x ∈ ball c r, B⁻¹ ≤ ρ x ∧ ρ x ≤ B ∧ ‖a x‖ ≤ B ∧
        (∀ ξ, B⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ) ∧ rmNorm g (e x) ≤ B) ∨
       (∀ x ∈ ball c r, ρ x = 1 ∧ a x = ContinuousLinearMap.id ℝ CurvatureRegularityD0202.V ∧
        rmNorm g (e x) = 0)) →
      ∀ A : Form M n 1, SmoothOnForm U A →
      (∀ x ∈ U, ∀ v, part A x v ∈ G.lie) → YangMillsOn U g A →
      ∀ F : Form M n 2, Curvature U A F →
      let f := size g F G ∘ e
      let E := fun x => ρ x * f x ^ 2
      IntegrableOn E (ball c r) → (∫ x in ball c r, E x) < ε →
      BddAbove (f '' ball c (r/2)) ∧
      r^2 * sSup (f '' ball c (r/2)) ≤ C * Real.sqrt (∫ z in ball c r, E z) := by
  obtain ⟨ε,C,hε,hC,est⟩ := smallEnergy G B hb
  refine ⟨1,ε,C,one_pos,hε,hC,?_⟩
  intro M dim g U c r hr e ρ a q geom A ha lie ym F hF f E hi he
  have bound := est dim g U c r hr e ρ a q
  have p : ∀ x ∈ ball c (r/2), r^2 * f x ≤ C * Real.sqrt (∫ z in ball c r, E z) := by
    refine bound ?_ A ha lie ym F hF hi he
    intro x hx
    rcases geom with ⟨hr',h⟩ | h
    · obtain ⟨l,u,d,k,b⟩ := h x hx
      exact ⟨l,u,d,k,(mul_le_of_le_one_left (Real.sqrt_nonneg _)
        (pow_le_one₀ hr.le hr')).trans b⟩
    · obtain ⟨l,d,b⟩ := h x hx
      rw [l,d,b,mul_zero,ContinuousLinearMap.norm_id]
      have ii : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
      refine ⟨ii,hb,hb,fun ξ => ?_,by linarith⟩
      rw [ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq]
      exact mul_le_of_le_one_left (sq_nonneg _) ii
  have ub : C * Real.sqrt (∫ z in ball c r, E z) / r^2 ∈ upperBounds (f '' ball c (r/2)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact p x hx)
  refine ⟨⟨_,ub⟩,?_⟩
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  exact csSup_le ((nonempty_ball.mpr (by positivity)).image f) ub

end IndexGeometry.GEO12

open scoped Manifold ENNReal Matrix
namespace IndexGeometry.GEO12.YM.CurvatureRegularityD0202
open Geometry Gauge
set_option maxHeartbeats 1200000

lemma chartPartition {M : Manifold} (o : M) : Nonempty (ChartPartition M) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let S := fun x : M => (extChartAt M.model x).source
  obtain ⟨s,hs,h⟩ := TopologicalSpace.countable_cover_nhds
    (f := S) (fun x => (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
  obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (show o ∈ ⋃ x ∈ s, S x by rw [h]; trivial)
  obtain ⟨a,rfl⟩ := hs.exists_eq_range ⟨x,hx⟩
  let U := S ∘ a
  refine ⟨⟨univ,fun i => a i,fun i => disjointed U i,
    fun i => MeasurableSet.disjointed (f := U)
      (fun j => (isOpen_extChartAt_source (a j)).measurableSet) i,
    fun i => disjointed_subset U i,
    fun i j ne => disjoint_disjointed U (mt Subtype.ext ne),?_⟩⟩
  rw [← h, biUnion_range]
  change (⋃ i : (univ : Set ℕ), disjointed U i) = ⋃ i, U i
  rw [← iUnion_disjointed (f := U)]
  exact iUnion_congr_of_surjective (fun i : (univ : Set ℕ) => i.val)
    (fun i => ⟨⟨i,trivial⟩,rfl⟩) (fun _ => rfl)

lemma det_change {n : ℕ} (hn : n = 4) :
    ∃ L : (Fin n → ℝ) ≃L[ℝ] V, MeasurePreserving L ∧
    ∀ (D : V →L[ℝ] (Fin n → ℝ)) (H : Matrix (Fin n) (Fin n) ℝ),
      Real.sqrt (Matrix.of fun i j =>
        ∑ a, ∑ b, D (unitVec i) a * (D (unitVec j) b * H a b)).det =
        |(L.toContinuousLinearMap.comp D).det| * Real.sqrt H.det := by
  subst n
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  refine ⟨L, PiLp.volume_preserving_toLp _, ?_⟩
  intro D H
  let A := LinearMap.toMatrix unitVec unitVec (L.toContinuousLinearMap.comp D).toLinearMap
  have ha (i j) : A i j = D (unitVec j) i := by
    unfold A
    rw [LinearMap.toMatrix_apply]
    unfold unitVec
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rfl
  have eq : (Matrix.of fun i j =>
        ∑ a, ∑ b, D (unitVec i) a * (D (unitVec j) b * H a b)) = Aᵀ * (H * A) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, ha, Finset.mul_sum]
    simp [mul_comm]
  rw [eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    show A.det * (H.det * A.det) = A.det ^ 2 * H.det by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  unfold A
  rw [LinearMap.det_toMatrix]

namespace Patch
variable (p : Patch) {r : ℝ}
lemma sub (hr : r ≤ p.R) : ball (0 : V) r ⊆ p.e.source :=
  p.src.symm ▸ ball_subset_ball hr

lemma image (hr : 0 < r) (h : r ≤ p.R) : p.e '' ball 0 r = p.domain r := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change distance _ _ _ < _
    rw [p.radial z (p.sub h hz),ENNReal.ofReal_lt_ofReal_iff hr]
    simpa using hz
  intro hx
  have ht := p.covers x (lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal h))
  refine ⟨p.e.symm x,?_,p.e.right_inv ht⟩
  have eq := p.radial _ (p.e.map_target ht)
  rw [p.e.right_inv ht] at eq
  rw [mem_ball,dist_zero_right,← ENNReal.ofReal_lt_ofReal_iff hr,← eq]
  exact hx

lemma density_one {z : V} (h : ∀ u v, p.metric z u v = ⟪u,v⟫_ℝ) : p.density z = 1 := by
  have eq : (Matrix.of fun i j => p.metric z (unitVec i) (unitVec j)) = 1 := by
    ext i j
    rw [Matrix.of_apply,h,Matrix.one_apply]
    exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal i j
  rw [density,eq,Matrix.det_one,Real.sqrt_one]

lemma scalar {z : V} (hz : z ∈ p.e.source) {U : Set p.M} (hu : U ∈ 𝓝 (p.e z))
    {f : p.M → ℝ} (hf : ScalarOn p.M U f) (v : V) :
    ⟪_root_.gradient (f ∘ p.e) z, v⟫_ℝ = d f (p.e z) (p.push z v) := by
  rw [inner_gradient_left]
  have h := mfderiv_comp_apply z ((hf.contMDiffAt hu).mdifferentiableAt (by simp))
    ((p.smooth.contMDiffAt (p.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at h
  exact h

lemma duality {z : V} (hz : z ∈ p.e.source) {U : Set p.M} (hu : U ∈ 𝓝 (p.e z))
    {f : p.M → ℝ} (hf : ScalarOn p.M U f)
    (L : V →L[ℝ] V) (dual : ∀ u v, p.metric z (L u) v = ⟪u,v⟫_ℝ) :
    p.push z (L (_root_.gradient (f ∘ p.e) z)) = Geometry.gradient p.g f (p.e z) := by
  have inj : Function.Injective (p.push z) := by
    intro a b hab
    apply ext_inner_left ℝ
    intro u
    rw [← dual,← dual]
    simp only [metric,hab]
  have rank : Module.finrank ℝ V = Module.finrank ℝ (Tangent p.M (p.e z)) := by
    rw [Module.finrank_eq_card_basis unitVec,Module.finrank_eq_card_basis (basis (p.e z))]
    simp [p.dim]
  have sur : Function.Surjective (p.push z).toLinearMap := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank
    ).mp inj
  have eq (w : Tangent p.M (p.e z)) :
      p.g.g _ (p.push z (L (_root_.gradient (f ∘ p.e) z))) w =
      p.g.g _ (Geometry.gradient p.g f (p.e z)) w := by
    obtain ⟨v,rfl⟩ := sur w
    rw [p.g.symm _ (Geometry.gradient p.g f (p.e z))]
    exact (dual _ v).trans ((p.scalar hz hu hf v).trans
      (TensorCalculus.metricDual p.M p.g _ (mfderiv p.M.model 𝓘(ℝ,ℝ) f (p.e z)).toLinearMap _).symm)
  apply sub_eq_zero.mp
  by_contra ne
  have h := p.g.positive _ _ ne
  rw [map_sub (p.g.g _),LinearMap.sub_apply,eq,sub_self] at h
  exact lt_irrefl _ h

lemma measurable_piece {M : Manifold} (P : ChartPartition M) (i : P.indices) :
    MeasurableSet (extChartAt M.model (P.center i) '' P.piece i) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let a := P.center i
  let c := chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) a
  have sub : P.piece i ⊆ c.source := by simpa only [extChartAt_source] using P.subordinate i
  have emb : MeasurableEmbedding (fun x : c.source => (c x.val).val) :=
    (MeasurableEmbedding.subtype_coe (SmoothManifolds.isClosed_modelSet M.dim M.kind).measurableSet).comp
      ((MeasurableEmbedding.subtype_coe c.open_target.measurableSet).comp
        c.toHomeomorphSourceTarget.measurableEmbedding)
  have eq (x : M) : extChartAt M.model a x = (c x).val := M.inclusion _
  convert emb.measurableSet_image' (measurable_subtype_coe (P.borel i) :
    MeasurableSet ((Subtype.val : c.source → M) ⁻¹' P.piece i)) using 1
  ext z
  exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,sub hx⟩,hx,(eq x).symm.trans h⟩,
    fun ⟨x,hx,h⟩ => ⟨x.val,hx,(eq x.val).trans h⟩⟩

def jac (a : p.M) (z : V) : V →L[ℝ] Model p.M :=
  (mfderiv p.M.model 𝓘(ℝ, Model p.M) (extChartAt p.M.model a) (p.e z)).comp (p.push z)

lemma jac_deriv {a : p.M} {z : V} (hz : z ∈ p.e.source)
    (hx : p.e z ∈ (extChartAt p.M.model a).source) :
    HasFDerivAt (extChartAt p.M.model a ∘ p.e) (p.jac a z) z := by
  have h := (p.smooth.contMDiffAt (p.e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have k : MDifferentiableAt p.M.model 𝓘(ℝ, Model p.M) (extChartAt p.M.model a) (p.e z) :=
    mdifferentiableAt_extChartAt (by simpa using hx)
  have d := mdifferentiableAt_iff_differentiableAt.mp (k.comp z h)
  convert d.hasFDerivAt using 1
  have eq := mfderiv_comp z k h
  rw [mfderiv_eq_fderiv] at eq
  exact eq.symm

def weight (a x : p.M) := Real.sqrt (Matrix.of (fun i j =>
    p.g.g x (chartFrame a x i) (chartFrame a x j))).det

lemma gram_change (a : p.M) {z : V} (hx : p.e z ∈ (extChartAt p.M.model a).source)
    (i j : Fin 4) :
    p.metric z (unitVec i) (unitVec j) =
      ∑ k, ∑ l, p.jac a z (unitVec i) k * (p.jac a z (unitVec j) l *
        p.g.g (p.e z) (chartFrame a (p.e z) k) (chartFrame a (p.e z) l)) := by
  have span (v : V) : (∑ k, p.jac a z v k • chartFrame a (p.e z) k) = p.push z v :=
    TensorCalculus.coframe_span hx (p.push z v)
  unfold metric
  rw [← span,← span]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_left_comm]

lemma volume_on (P : ChartPartition p.M) {K : Set V}
    (mk : MeasurableSet K) (sub : K ⊆ p.e.source)
    (h : p.M → ℝ) (offK : ∀ x ∉ p.e '' K, h x = 0)
    (intK : IntegrableOn (fun z => p.density z * h (p.e z)) K) :
    Gauge.integral p.g P h = ∫ z in K, p.density z * h (p.e z) := by
  let : MeasurableSpace p.M := borel p.M
  let : BorelSpace p.M := ⟨rfl⟩
  let S := fun i => K ∩ p.e ⁻¹' P.piece i
  have ms (i) : MeasurableSet (S i) := by
    have m := (continuousOn_iff_continuous_domRestrict.mp
      (p.e.continuousOn.mono sub)).measurable
    have eq : S i = (Subtype.val : K → V) '' (K.domRestrict p.e ⁻¹' P.piece i) := by
      ext z
      exact ⟨fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
    rw [eq]
    exact (MeasurableEmbedding.subtype_coe mk).measurableSet_image' (m (P.borel i))
  have ds : Pairwise (Function.onFun Disjoint S) := by
    intro i j ne
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (P.disjoint ne) hx.2 hy.2
  have un : ⋃ i, S i = K := by simp [S,← inter_iUnion,← preimage_iUnion,P.covers]
  have hi : IntegrableOn (fun z => p.density z * h (p.e z)) (⋃ i, S i) := by
    rw [un]
    exact intK
  rw [← un, integral_iUnion ms ds hi]
  unfold Gauge.integral
  apply tsum_congr
  intro i
  let a := P.center i
  let b := extChartAt p.M.model a
  let w := fun x => h (b.symm x) * p.weight a (b.symm x)
  change (∫ x in b '' P.piece i, w x) = _
  have ss : (b ∘ p.e) '' S i ⊆ b '' P.piece i := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hz.2,rfl⟩
  have off : ∀ x ∈ b '' P.piece i \ (b ∘ p.e) '' S i, w x = 0 := by
    rintro _ ⟨⟨y,hy,rfl⟩,hn⟩
    unfold w
    rw [b.left_inv (P.subordinate i hy)]
    apply mul_eq_zero_of_left
    apply offK
    rintro ⟨z,hz,rfl⟩
    exact hn ⟨z,⟨hz,hy⟩,rfl⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurable_piece P i) ss off]
  obtain ⟨L,mL,dL⟩ := det_change p.dim
  let f := L ∘ (b ∘ p.e)
  have df : ∀ z ∈ S i, HasFDerivWithinAt f (L.toContinuousLinearMap.comp (p.jac a z)) (S i) z :=
    fun z hz => (L.hasFDerivAt.comp z (p.jac_deriv (sub hz.1)
      (P.subordinate i hz.2))).hasFDerivWithinAt
  have inj : InjOn f (S i) := fun _ hx _ hy eq =>
    p.e.injOn (sub hx.1) (sub hy.1) (b.injOn (P.subordinate i hx.2)
      (P.subordinate i hy.2) (L.injective eq))
  have cv := mL.setIntegral_image_emb L.toHomeomorph.measurableEmbedding
    (w ∘ L.symm) ((b ∘ p.e) '' S i)
  simp only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,image_image] at cv
  refine cv.symm.trans ((integral_image_eq_integral_abs_det_fderiv_smul volume (ms i) df inj (w ∘ L.symm)).trans ?_)
  apply setIntegral_congr_fun (ms i)
  intro z hz
  have hx := P.subordinate i hz.2
  have eq : p.density z = |(L.toContinuousLinearMap.comp (p.jac a z)).det| *
      p.weight a (p.e z) := by
    unfold density weight
    simp_rw [p.gram_change a hx]
    exact dL (p.jac a z) (Matrix.of fun i j => p.g.g _ (chartFrame a (p.e z) i) (chartFrame a (p.e z) j))
  simp only [f,w,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,
    b.left_inv hx,eq,smul_eq_mul]
  ring

/-- This also compares the full energy, with no support condition at the
boundary of the ball. Apply to h = |F|². -/
lemma integral_domain (P : ChartPartition p.M) (hr : 0 < r) (hs : r ≤ p.R)
    (h : p.M → ℝ) (hi : IntegrableOn (fun z => p.density z * h (p.e z)) (ball 0 r)) :
    Gauge.integral p.g P ((p.domain r).indicator h) =
      ∫ z in ball 0 r, p.density z * h (p.e z) := by
  rw [← p.image hr hs]
  have eq : EqOn (fun z => p.density z * (p.e '' ball 0 r).indicator h (p.e z))
      (fun z => p.density z * h (p.e z)) (ball 0 r) :=
    fun z hz => congrArg (p.density z * ·) (indicator_of_mem (mem_image_of_mem p.e hz) h)
  rw [p.volume_on P measurableSet_ball (p.sub hs) _ (fun _ hx => indicator_of_notMem hx _)
    (hi.congr_fun eq.symm measurableSet_ball)]
  exact setIntegral_congr_fun measurableSet_ball eq

lemma volume_change (P : ChartPartition p.M) (hr : r ≤ p.R)
    (cd : ContinuousOn p.density (ball 0 r))
    (h : p.M → ℝ) (ch : Continuous h) (kh : HasCompactSupport h)
    (th : tsupport h ⊆ p.e '' ball 0 r) :
    Gauge.integral p.g P h = ∫ z in ball 0 r, p.density z * h (p.e z) := by
  let : MeasurableSpace p.M := borel p.M
  let : BorelSpace p.M := ⟨rfl⟩
  have sub := p.sub hr
  have t : tsupport h ⊆ p.e.target := th.trans (p.e.mapsTo.mono_left sub).image_subset
  let K := p.e.symm '' tsupport h
  have ck : IsCompact K := IsCompact.image_of_continuousOn kh (p.e.symm.continuousOn.mono t)
  have ks : K ⊆ ball 0 r := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := th hx
    rwa [p.e.left_inv (sub hz)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball ks
    (fun z hz => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun ht => hz.2 ⟨p.e z,ht,p.e.left_inv (sub hz.1)⟩)))]
  refine p.volume_on P ck.measurableSet (ks.trans sub) h ?_ ?_
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun ht =>
      hx ⟨p.e.symm x,⟨x,ht,rfl⟩,p.e.right_inv (t ht)⟩)
  exact ContinuousOn.integrableOn_compact ck ((cd.mono ks).mul
    (ch.comp_continuousOn (p.e.continuousOn.mono (ks.trans sub))))

lemma coords (hr : 0 < r) (h : r ≤ p.R)
    (L : V → V →L[ℝ] V) (dual : ∀ z ∈ ball (0 : V) r, ∀ u v, p.metric z (L z u) v = ⟪u,v⟫_ℝ)
    (cd : ContinuousOn p.density (ball 0 r))
    (ca : ContinuousOn (fun z => p.density z • L z) (ball 0 r)) :
    Nonempty (Coordinates p.g (p.domain r) 0 r p.e p.density (fun z => p.density z • L z)) := by
  obtain ⟨P⟩ := chartPartition (p.e 0)
  let b := p.e.restrOpen (ball 0 r) isOpen_ball
  have bs : b.source = ball 0 r := inter_eq_self_of_subset_right (p.sub h)
  have bt : b.target = p.domain r := by
    rw [← b.image_source_eq_target,bs]
    exact p.image hr h
  have t : p.domain r ⊆ p.e.target := by
    rw [← p.image hr h]
    exact (p.e.mapsTo.mono_left (p.sub h)).image_subset
  refine ⟨coordinatesOfChart b bs bt (p.inside.mono_left t)
    (p.smooth.mono (p.sub h)) (p.invSmooth.mono t) cd ca P ?_ ?_⟩
  · intro f cf kf tf
    rw [← p.image hr h] at tf
    exact p.volume_change P h cd f cf kf tf
  intro u v hu hv z hz
  have m : p.domain r ∈ 𝓝 (p.e z) := by
    rw [← bt]
    exact b.open_target.mem_nhds (b.map_source (bs.symm ▸ hz))
  change ⟪(p.density z • L z) (_root_.gradient (u ∘ p.e) z),
    _root_.gradient (v ∘ p.e) z⟫_ℝ = _
  rw [smul_apply,real_inner_smul_left,real_inner_comm,
    p.scalar (p.sub h hz) m hv]
  erw [← p.duality (p.sub h hz) m hu (L z) (dual z hz)]
  exact congrArg (p.density z * ·) (TensorCalculus.metricDual p.M p.g _
    (mfderiv p.M.model 𝓘(ℝ,ℝ) v (p.e z)).toLinearMap _).symm

end Patch

lemma uniform (est : Specs.IndexGeometry.GEO12.smallEnergy) {n : ℕ} (G : StructureGroup n)
    (B : ℝ) (hb : 1 ≤ B) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (p : Patch) (r : ℝ), 0 < r → r ≤ p.R →
    ∀ L : V → V →L[ℝ] V,
    (∀ z ∈ ball (0 : V) r, ∀ u v, p.metric z (L z u) v = ⟪u,v⟫_ℝ) →
    ContinuousOn p.density (ball 0 r) →
    ContinuousOn (fun z => p.density z • L z) (ball 0 r) →
    (∀ z ∈ ball (0 : V) r, B⁻¹ ≤ p.density z ∧ p.density z ≤ B ∧
      ‖p.density z • L z‖ ≤ B ∧
      (∀ ξ, B⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪(p.density z • L z) ξ, ξ⟫_ℝ) ∧
      r^2 * rmNorm p.g (p.e z) ≤ B) → p.estimate G r ε C := by
  obtain ⟨ε,C,hε,hC,h⟩ := est G B hb
  refine ⟨ε,C,hε,hC,?_⟩
  intro p r hr hs L dual cd ca bd A ha lie ym F hF E hi he
  obtain ⟨q⟩ := p.coords hr hs L dual cd ca
  have res := h p.dim p.g _ _ r hr _ _ _ q bd A ha lie ym F hF hi he
  rw [← p.image (half_pos hr) ((half_le_self hr.le).trans hs),image_image]
  have ub : C * Real.sqrt (∫ z in ball 0 r, E z) / r^2 ∈
      upperBounds ((fun z => size p.g F G (p.e z)) '' ball 0 (r/2)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact res x hx)
  refine ⟨⟨_,ub⟩,?_⟩
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  exact csSup_le ((nonempty_ball.mpr (half_pos hr)).image _) ub


open TensorCalculus Transport.Native

/-- In Euclidean coordinates the metric gradients of linear coordinates form a
commuting parallel frame. Derive vanishing of the intrinsic curvature tensor. -/
lemma flat_rm (p : Patch)
    (met : ∀ z ∈ p.e.source, ∀ u v, p.metric z u v = ⟪u,v⟫_ℝ) :
    ∀ x ∈ p.e.target, ∀ a b c d, rm p.g x a b c d = 0 := by
  let l := fun u : V => InnerProductSpace.toDual ℝ V u
  let f := fun u : V => l u ∘ p.e.symm
  let X := fun u => Geometry.gradient p.g (f u)
  have o := p.e.open_target
  have sf (u) : ScalarOn p.M p.e.target (f u) :=
    (l u).contDiff.contMDiff.comp_contMDiffOn p.invSmooth
  have sx (u) : VectorFieldOn p.M p.e.target (X u) :=
    CurvatureEstimate.gradient_smooth p.g o (sf u)
  have val (z) (hz : z ∈ p.e.source) (u) : p.push z u = X u (p.e z) := by
    have eq : f u ∘ p.e =ᶠ[𝓝 z] l u := by
      filter_upwards [p.e.open_source.mem_nhds hz] with y hy
      simp [f,p.e.left_inv hy]
    have gg : _root_.gradient (f u ∘ p.e) z = u := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_gradient_left,eq.fderiv_eq,(l u).fderiv]
      rfl
    have h := p.duality hz (o.mem_nhds (p.e.map_source hz)) (sf u)
      (ContinuousLinearMap.id ℝ V) (met z hz)
    rw [gg,ContinuousLinearMap.id_apply] at h
    exact h
  have pair (x) (hx : x ∈ p.e.target) (u v) :
      p.g.g x (X u x) (X v x) = ⟪u,v⟫_ℝ := by
    obtain ⟨z,hz,rfl⟩ := p.e.image_source_eq_target.symm.subset hx
    rw [← val z hz,← val z hz]
    exact met z hz u v
  have span (x) (hx : x ∈ p.e.target) (w : Tangent p.M x) : ∃ u, X u x = w := by
    obtain ⟨z,hz,rfl⟩ := p.e.image_source_eq_target.symm.subset hx
    have inj : Function.Injective (p.push z) := by
      intro a b eq
      apply ext_inner_right ℝ
      intro v
      rw [← met z hz,← met z hz]
      simp only [Patch.metric,eq]
    have rank : Module.finrank ℝ V = Module.finrank ℝ (Tangent p.M (p.e z)) := by
      rw [Module.finrank_eq_card_basis unitVec,Module.finrank_eq_card_basis (basis (p.e z))]
      simp [p.dim]
    have sur : Function.Surjective (p.push z).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj
    obtain ⟨u,hu⟩ := sur w
    exact ⟨u,(val z hz u).symm.trans hu⟩
  have df (u x w) : d (f u) x w = p.g.g x w (X u x) :=
    (metricDual p.M p.g x (mfderiv p.M.model 𝓘(ℝ,ℝ) (f u) x).toLinearMap w).symm
  have dc {x : p.M} {h : p.M → ℝ} {b : ℝ} (e : h =ᶠ[𝓝 x] fun _ => b) (w) :
      d h x w = 0 := by rw [d_congr e]; simp [d]; rfl
  have br (x) (hx : x ∈ p.e.target) (u v) : bracket (X u) (X v) x = 0 := by
    apply metric_ext p.g x
    intro i
    obtain ⟨w,hw⟩ := span x hx (basis x i)
    rw [← hw,p.g.symm,← df, map_zero]
    have e (t) : act (X t) (f w) =ᶠ[𝓝 x] fun _ => ⟪t,w⟫_ℝ := by
      filter_upwards [o.mem_nhds hx] with y hy
      rw [act,df,pair y hy]
    exact (act_commute o hx (sf w) (sx u) (sx v)).symm.trans
      (by change d (act (X v) (f w)) x (X u x) - d (act (X u) (f w)) x (X v x) = 0; rw [dc (e v), dc (e u), sub_zero])
  have par (x) (hx : x ∈ p.e.target) (u v) : nabla p.g (X u) (X v) x = 0 := by
    apply metric_ext p.g x
    intro i
    obtain ⟨w,hw⟩ := span x hx (basis x i)
    have di (t) := diff_of_smooth o hx (sx t)
    have dg (a b) (t : Tangent p.M x) :
        d (fun y => p.g.g y (X a y) (X b y)) x t = 0 :=
      dc (b := ⟪a,b⟫_ℝ) (by filter_upwards [o.mem_nhds hx] with y hy using pair y hy a b) t
    rw [← hw,koszul_field p.g (di u) (di v) (di w)]
    simp [expression,dg,br x hx]
  intro x hx a b c w
  obtain ⟨u,rfl⟩ := span x hx a
  obtain ⟨v,rfl⟩ := span x hx b
  obtain ⟨t,rfl⟩ := span x hx c
  have di (s) := diff_of_smooth o hx (sx s)
  have second (j k) : nabla p.g (X j) (nabla p.g (X k) (X t)) x = 0 := by
    have eq : nabla p.g (X k) (X t) =ᶠ[𝓝 x] X t - X t := by
      filter_upwards [o.mem_nhds hx] with y hy
      rw [par y hy,sub_self]; rfl
    rw [nabla_congr p.g _ eq,nabla_sub_right p.g (di j) (di t) (di t),sub_self]
  rw [← representsCurvature p.M p.g _ o _ _ _ (sx u) (sx v) (sx t) x hx,curvature,
    second,second,sub_zero]
  have zz : nabla p.g (bracket (X u) (X v)) (X t) x = 0 := by
    rw [nabla,br x hx]
    exact map_zero (leviLinear p.g (di t))
  rw [zz,sub_zero,map_zero]
  rfl
lemma flat (est : Specs.IndexGeometry.GEO12.smallEnergy) :
    Specs.IndexGeometry.GEO12.smallEnergyFlat := by
  intro n G
  obtain ⟨ε,C,hε,hC,h⟩ := uniform est G 1 le_rfl
  refine ⟨ε,C,hε,hC,?_⟩
  intro p metric
  have zero := flat_rm p metric
  have den (z) (hz : z ∈ ball (0 : V) p.R) :=
    p.density_one (metric z (p.sub le_rfl hz))
  have cd : ContinuousOn p.density (ball 0 p.R) :=
    continuousOn_const.congr den
  refine h p p.R p.pos le_rfl (fun _ => ContinuousLinearMap.id ℝ V)
    (fun z hz => metric z (p.sub le_rfl hz)) cd (cd.smul continuousOn_const) ?_
  intro z hz
  have rm0 : rmNorm p.g (p.e z) = 0 := by
    simp [rmNorm,traceMetric,zero _ (p.e.map_source (p.sub le_rfl hz))]
  simp [den z hz,rm0,ContinuousLinearMap.norm_id]

lemma elliptic {A : V →L[ℝ] V} (h : ‖A - ContinuousLinearMap.id ℝ V‖ < 1/2)
    (v : V) : (2 : ℝ)⁻¹ * ‖v‖^2 ≤ ⟪A v,v⟫_ℝ := by
  have b := (real_inner_le_norm ((ContinuousLinearMap.id ℝ V - A) v) v).trans
    (mul_le_mul_of_nonneg_right (((ContinuousLinearMap.id ℝ V - A).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact h.le : ‖ContinuousLinearMap.id ℝ V - A‖ ≤ 1/2)
        (norm_nonneg v))) (norm_nonneg v))
  rw [sub_apply,ContinuousLinearMap.id_apply,inner_sub_left,
    real_inner_self_eq_norm_sq] at b
  linarith

lemma tube {K : Type} [TopologicalSpace K] [CompactSpace K]
    (D : Set (K × V)) (op : IsOpen D) (d : K × V → ℝ) (a : K × V → V →L[ℝ] V)
    (m : K × V → ℝ) (cd : ContinuousOn d D) (ca : ContinuousOn a D) (cm' : ContinuousOn m D)
    (center : ∀ k, (k,0) ∈ D ∧ d (k,0) = 1 ∧ a (k,0) = ContinuousLinearMap.id ℝ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k, ∀ z ∈ ball (0 : V) δ, ∀ r : ℝ, 0 < r → r ≤ δ/2 →
      (k,z) ∈ D ∧ (2 : ℝ)⁻¹ < d (k,z) ∧ d (k,z) < 2 ∧ ‖a (k,z)‖ < 2 ∧
      ‖a (k,z) - ContinuousLinearMap.id ℝ V‖ < 1/2 ∧ r^2 * m (k,z) < 2 := by
  let J := ContinuousLinearMap.id ℝ V
  let W := {q : K × V × ℝ | let x := (q.1,q.2.1)
                            x ∈ D ∧ (2 : ℝ)⁻¹ < d x ∧ d x < 2 ∧ ‖a x‖ < 2 ∧
                            ‖a x - J‖ < 1/2 ∧ q.2.2 ^ 2 * m x < 2}
  have cov : (univ : Set K) ×ˢ ({(0,0)} : Set (V × ℝ)) ⊆ interior W := by
    rintro ⟨k,x⟩ ⟨_,hx⟩
    change x = (0,0) at hx
    subst x
    let q : K × V × ℝ := (k,0,0)
    obtain ⟨h0,hd0,ha0⟩ := center k
    have dn : D ∈ 𝓝 (k,0) := op.mem_nhds h0
    let π := fun q : K × V × ℝ => (q.1,q.2.1)
    have cπ : ContinuousAt π q := by unfold π; fun_prop
    have dd := (cd.continuousAt dn).comp (x := q) cπ
    have aa := (ca.continuousAt dn).comp (x := q) cπ
    have cm := (cm'.continuousAt dn).comp (x := q) cπ
    have mm : ContinuousAt (fun x : K × V × ℝ => x.2.2 ^ 2 * m (π x)) q :=
      ((continuous_snd.snd.continuousAt).pow 2).mul cm
    have d0 : (d ∘ π) q = 1 := hd0
    have a0 : (a ∘ π) q = J := ha0
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (cπ dn) (inter_mem (dd.eventually (lt_mem_nhds (by rw [d0]; norm_num)))
      (inter_mem (dd.eventually (gt_mem_nhds (by rw [d0]; norm_num)))
      (inter_mem (aa.norm.eventually (gt_mem_nhds (by change ‖(a ∘ π) q‖ < 2; rw [a0]; unfold J; rw [ContinuousLinearMap.norm_id]; norm_num)))
      (inter_mem ((aa.sub continuousAt_const).norm.eventually (gt_mem_nhds (by
        change ‖(a ∘ π) q - J‖ < 1/2
        rw [a0,sub_self,norm_zero]; norm_num)))
        (mm.eventually (gt_mem_nhds (by simp [q])))))))
  obtain ⟨u,v,_,ov,su,sv,sub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton isOpen_interior cov
  obtain ⟨δ,hδ,hv⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (sv (mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro k z hz r hr hr'
  apply interior_subset (sub (show (k,z,r) ∈ u ×ˢ v from ⟨su trivial,hv ?_⟩))
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨hz,by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; linarith only [hδ,hr']⟩

lemma normal (est : Specs.IndexGeometry.GEO12.smallEnergy) :
    Specs.IndexGeometry.GEO12.smallEnergyNormal := by
  intro n G K top cp F
  let D := {q : K × V | q.2 ∈ (F.p q.1).e.source}
  let d := fun q : K × V => (F.p q.1).density q.2
  let a := fun q : K × V => d q • F.inv q.1 q.2
  let m := fun q : K × V => rmNorm (F.p q.1).g ((F.p q.1).e q.2)
  have cd : ContinuousOn d D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let H := fun q : D => Matrix.of fun i j =>
      (F.p q.val.1).metric q.val.2 (unitVec i) (unitVec j)
    have cH : Continuous H := continuous_matrix fun i j =>
      continuousOn_iff_continuous_domRestrict.mp (F.tensor (unitVec i) (unitVec j))
    exact cH.matrix_det.sqrt
  have ca : ContinuousOn a D := cd.smul F.inverse
  have center (k) : (k,0) ∈ D ∧ d (k,0) = 1 ∧ a (k,0) = ContinuousLinearMap.id ℝ V := by
    have h0 : (k,0) ∈ D := (F.p k).sub le_rfl (mem_ball_self (F.p k).pos)
    have d0 : d (k,0) = 1 := (F.p k).density_one (F.normal k)
    have i0 : F.inv k 0 = ContinuousLinearMap.id ℝ V := by
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_right ℝ
      intro w
      exact (F.normal k _ w).symm.trans (F.dual k 0 h0 v w)
    refine ⟨h0,d0,?_⟩
    change d (k,0) • F.inv k 0 = _
    rw [d0,i0,one_smul]
  obtain ⟨δ,hδ,all⟩ := tube D F.varying d a m cd ca F.curvature center
  obtain ⟨ε,C,hε,hC,h⟩ := uniform est G 2 (by norm_num)
  refine ⟨δ/2,ε,C,half_pos hδ,hε,hC,?_⟩
  intro k
  have good := all k
  have dom (z : V) (hz : z ∈ ball (0 : V) δ) : z ∈ (F.p k).e.source :=
    (good z hz _ (half_pos hδ) le_rfl).1
  constructor
  · obtain ⟨z,hz⟩ := exists_norm_eq V (half_pos hδ).le
    have hmem := dom z (by rw [mem_ball,dist_zero_right,hz]; linarith only [hδ])
    rw [(F.p k).src,mem_ball,dist_zero_right,hz] at hmem
    exact hmem.le
  intro r hr hr'
  have incl : ball (0 : V) r ⊆ ball 0 δ := ball_subset_ball (by linarith only [hδ,hr'])
  have mp : MapsTo (fun z => (k,z)) (ball (0 : V) r) D := fun z hz => dom z (incl hz)
  have c : Continuous (fun z : V => (k,z)) := continuous_const.prodMk continuous_id
  have bound : r ≤ (F.p k).R := by
    obtain ⟨z,hz⟩ := exists_norm_eq V hr.le
    have hmem := dom z (by rw [mem_ball,dist_zero_right,hz]; linarith only [hδ,hr'])
    rw [(F.p k).src,mem_ball,dist_zero_right,hz] at hmem
    exact hmem.le
  have cdK := cd.comp c.continuousOn mp
  have caK := ca.comp c.continuousOn mp
  refine h (F.p k) r hr bound (F.inv k) (fun z hz => F.dual k z (mp hz))
    cdK caK ?_
  intro z hz
  have g := good z (incl hz) r hr hr'
  exact ⟨g.2.1.le,g.2.2.1.le,g.2.2.2.1.le,elliptic g.2.2.2.2.1,g.2.2.2.2.2.le⟩

end IndexGeometry.GEO12.YM.CurvatureRegularityD0202

namespace IndexGeometry.GEO12
theorem smallEnergyNormal : Specs.IndexGeometry.GEO12.smallEnergyNormal :=
  YM.CurvatureRegularityD0202.normal smallEnergy

theorem smallEnergyFlat : Specs.IndexGeometry.GEO12.smallEnergyFlat :=
  YM.CurvatureRegularityD0202.flat smallEnergy
end IndexGeometry.GEO12
