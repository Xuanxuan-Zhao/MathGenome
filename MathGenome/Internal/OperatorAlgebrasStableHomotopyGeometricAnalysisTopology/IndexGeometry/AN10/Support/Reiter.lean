import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Reiter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MeanApproximation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic.Linarith

noncomputable section
namespace IndexGeometry.AN10.Reiter
open MeasureTheory Filter Haar Amenability
open Amenability.Spec (ccToLp translate unitFunction)
open MeanApproximation.Spec (Probability)
open scoped Topology ComplexOrder ENNReal
universe u
local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

open private ci pairInt average left leftConv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MeanApproximation
open private kernel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Convolution

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private lemma normOne (v : ScalarLp μ 1) (f : G → ℂ) (h : ⇑v =ᵐ[μ] f) :
    ‖v‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (h.fun_comp norm)

include hμ in
private lemma mass (p : Cc G) (hp : ∀ x, 0 ≤ p x) :
    ‖ccToLp μ hμ 1 p‖ = (∫ x, p x ∂μ).re := by
  rw [normOne μ _ _ (ccToLp_ae μ hμ 1 p)]
  refine Eq.trans ?_ (show (∫ x, (p x).re ∂μ) = (∫ x, p x ∂μ).re from
    integral_re (ci μ hμ p p.continuous p.hasCompactSupport))
  exact integral_congr_ae (Eventually.of_forall fun x => (Complex.re_eq_norm.mpr (hp x)).symm)

include hμ in
private lemma probConv (c : Cc G → Cc G → Cc G)
    (cv : ∀ f g x, c f g x = ∫ t, f t * g (t⁻¹*x) ∂μ)
    (g p : Cc G) (hg : Probability μ g) (hp : Probability μ p) :
    Probability μ (c g p) := by
  constructor
  · intro x
    rw [cv]
    exact integral_nonneg fun t => mul_nonneg (hg.1 t) (hp.1 _)
  let F := fun z : G × G => g z.2 * p (z.2⁻¹*z.1)
  have hs := kernel g p F (fun _ _ h => h)
  have he := (HaarIntegration.fubini μ hμ μ hμ F (by unfold F; fun_prop) hs).2.2.2.2
  simp only [cv]
  refine he.trans (Eq.trans ?_ hg.2)
  apply integral_congr_ae
  filter_upwards with t
  simp only [F, integral_const_mul, (HaarIntegration.changes μ hμ p).1 t⁻¹, hp.2, mul_one]

private lemma translated (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : G) (f : Cc G) :
    ⇑(leftTranslation μ hμ p s (ccToLp μ hμ p f)) =ᵐ[μ] fun x => f (s⁻¹*x) := by
  have hp : MeasurePreserving (fun x => s⁻¹*x) μ μ :=
    ⟨(continuous_const_mul _).measurable,
      D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
  exact (leftTranslation_ae μ hμ p s _).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (ccToLp_ae μ hμ p f))

private lemma diffRep (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : G) (f : Cc G) :
    ⇑(leftTranslation μ hμ p s (ccToLp μ hμ p f) - ccToLp μ hμ p f) =ᵐ[μ]
      fun x => f (s⁻¹*x) - f x :=
  (Lp.coeFn_sub _ _).trans ((translated μ hμ p s f).sub (ccToLp_ae μ hμ p f))

private lemma simultaneous {P I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : P → I → E) (l : Filter P) [l.NeBot]
    (hc : Convex ℝ (Set.range A))
    (hw : ∀ i (L : E →L[ℂ] ℂ), Tendsto (fun p => L (A p i)) l (𝓝 0))
    (δ : ℝ) (hd : 0 < δ) : ∃ p, ∀ i, ‖A p i‖ ≤ δ := by
  classical
  have h : 0 ∈ closure (Set.range A) := by
    by_contra hn
    obtain ⟨L,r,hl,hr⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      hc.closure isClosed_closure hn
    let S := ContinuousLinearMap.single ℂ (fun _ : I => E)
    have e (v : I → E) : ∑ i, S i (v i) = v := by
      ext i
      change (∑ j, Pi.single j (v j) : I → E) i = v i
      simp [Finset.sum_apply, Pi.single_apply]
    have t := tendsto_finsetSum (f := fun i p => L (S i (A p i))) (a := fun _ => (0 : ℂ))
      Finset.univ (fun i _ => hw i (L.comp (S i)))
    simp only [← map_sum, e, Finset.sum_const_zero] at t
    rw [map_zero] at hr
    exact hr.not_ge (le_of_tendsto ((Complex.continuous_re.tendsto _).comp t)
      (Eventually.of_forall fun p => (hl _ (subset_closure (Set.mem_range_self p))).le))
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := Metric.mem_closure_iff.mp h δ hd
  rw [dist_zero_left] at hp
  exact ⟨p,fun i => (norm_le_pi_norm _ i).trans hp.le⟩

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private lemma normTwo (v : ScalarLp μ 2) (f : G → ℂ) (h : ⇑v =ᵐ[μ] f) :
    ‖v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

set_option maxHeartbeats 1200000 in
theorem oneOfMean (hm : Amenable G) : ReiterOne μ hμ := by
  classical
  obtain ⟨m,pos,unit,inv⟩ := hm
  obtain ⟨l,hl,_,hw⟩ := (MeanApproximation.approximation μ hμ m pos unit inv).2
  obtain ⟨i,c,_,B,_,_,_,rep,cv,_,_,_,extB,_,_,bd,_⟩ := C04.convolution.2 μ hμ
  let P := {p : Cc G // Probability μ p}
  obtain ⟨g,hg⟩ := (show Nonempty P from nonempty_of_neBot l).some
  have ri (f) : ccToLp μ hμ 1 f = i f :=
    Lp.ext ((ccToLp_ae μ hμ 1 f).trans (rep f).symm)
  have n (p : P) : ‖i p.val‖ = 1 := by
    rw [← ri, mass μ hμ _ p.property.1,p.property.2,Complex.one_re]
  intro K hK ε he
  let V := fun s => leftTranslation μ hμ 1 s (i g)
  have hc : Continuous V := (C04.convolution.1 μ hμ 1 (by simp)).2 _
  have hd : 0 < ε / 3 := by linarith
  let U := fun t => V ⁻¹' Metric.ball (V t) (ε/3)
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball.preimage hc)
    (fun s _ => Set.mem_iUnion.mpr ⟨s,Metric.mem_ball_self hd⟩)
  let A : P → S → ScalarLp μ 1 := fun p t =>
    leftTranslation μ hμ 1 t.val (i (c g p.val)) - i (c g p.val)
  have convex : Convex ℝ (Set.range A) := by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
    let w := (a : ℂ) • p.val + (b : ℂ) • q.val
    have hp := ci μ hμ p.val p.val.continuous p.val.hasCompactSupport
    have hq := ci μ hμ q.val q.val.continuous q.val.hasCompactSupport
    have hw' : Probability μ w := by
      constructor
      · intro x
        exact add_nonneg (mul_nonneg (Complex.zero_le_real.mpr ha) (p.property.1 x))
          (mul_nonneg (Complex.zero_le_real.mpr hb) (q.property.1 x))
      · change (∫ x, (a : ℂ) * p.val x + (b : ℂ) * q.val x ∂μ) = 1
        rw [integral_add (hp.const_mul _) (hq.const_mul _), integral_const_mul,
          integral_const_mul,p.property.2,q.property.2,mul_one,mul_one,← Complex.ofReal_add,hab,
          Complex.ofReal_one]
    refine ⟨⟨w,hw'⟩,?_⟩
    funext t
    simp only [A,Pi.add_apply,Pi.smul_apply,← extB,w,map_add,map_smul,
      smul_sub]
    simp only [Complex.coe_smul]
    exact (sub_add_sub_comm _ _ _ _).symm
  have weak (t : S) (L : ScalarLp μ 1 →L[ℂ] ℂ) :
      Tendsto (fun p => L (A p t)) l (𝓝 0) := by
    simpa only [ri] using (hw c cv g hg t.val).1 L
  obtain ⟨p,hp⟩ := simultaneous A l convex weak _ hd
  have pr := probConv μ hμ c cv g p.val hg p.property
  refine ⟨c g p.val,pr.1,?_, ε/3 + ε/3,by linarith,?_⟩
  · rw [mass μ hμ _ pr.1,pr.2,Complex.one_re]
  intro s hs
  obtain ⟨t,ht,hst⟩ := Set.mem_iUnion₂.mp (hS hs)
  change dist (V s) (V t) < ε/3 at hst
  rw [dist_eq_norm] at hst
  have vl (x : G) : V x = i (left x g) :=
    Lp.ext (by unfold V; rw [← ri g]; exact (translated μ hμ 1 x g).trans (rep (left x g)).symm)
  have eq (x : G) : leftTranslation μ hμ 1 x (i (c g p.val)) = B (V x) (i p.val) := by
    rw [vl, extB, leftConv μ hμ i rep c cv]
  rw [ri]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (leftTranslation μ hμ 1 t (i (c g p.val))) _).trans
    (add_le_add ?_ (hp ⟨t,ht⟩))
  rw [eq,eq,← sub_apply,← map_sub]
  exact (bd _ _).trans (by rw [n p,mul_one]; exact hst.le)

private lemma sqrtBound (z w : ℂ) :
    ‖(Real.sqrt ‖z‖ : ℂ) - (Real.sqrt ‖w‖ : ℂ)‖ ^ 2 ≤ ‖z-w‖ := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hz := Real.sq_sqrt (norm_nonneg z)
  have hw := Real.sq_sqrt (norm_nonneg w)
  rcases le_total (Real.sqrt ‖z‖) (Real.sqrt ‖w‖) with h|h
  · have h' := norm_sub_norm_le w z
    rw [norm_sub_rev] at h'
    nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg ‖z‖)]
  · nlinarith [norm_sub_norm_le z w,mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg ‖w‖)]

theorem twoOfOne (h : ReiterOne μ hμ) : ReiterTwo μ hμ := by
  intro K hK ε he
  obtain ⟨p,_,hp,r,hr,hs⟩ := h K hK ((ε/2)^2) (by positivity)
  let f : Cc G := ⟨⟨fun x => (Real.sqrt ‖p x‖ : ℂ), by fun_prop⟩,
    p.hasCompactSupport.comp_left (g := fun z => (Real.sqrt ‖z‖ : ℂ)) (by simp)⟩
  refine ⟨f,?_,ε/2,by linarith,?_⟩
  · have e : ‖ccToLp μ hμ 2 f‖ ^ 2 = ‖ccToLp μ hμ 1 p‖ := by
      rw [normTwo μ _ _ (ccToLp_ae μ hμ 2 f), normOne μ _ _ (ccToLp_ae μ hμ 1 p)]
      apply integral_congr_ae
      filter_upwards with x
      change ‖(Real.sqrt ‖p x‖ : ℂ)‖ ^ 2 = ‖p x‖
      rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (norm_nonneg _)]
    rw [hp] at e
    nlinarith [norm_nonneg (ccToLp μ hμ 2 f)]
  intro s hsk
  rw [leftRegular_apply]
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans ?_ ((hs s hsk).trans hr.le)
  rw [normTwo μ _ _ (diffRep μ hμ 2 s f),L1.norm_eq_integral_norm]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
  filter_upwards [diffRep μ hμ 1 s p] with x hx
  rw [hx]
  exact sqrtBound _ _

private lemma sqDiff (z w : ℂ) :
    ‖(↑(‖z‖^2) : ℂ) - ↑(‖w‖^2)‖ ≤ ‖z-w‖ * ‖z+w‖ := by
  rw [← Complex.ofReal_sub,Complex.norm_real]
  have e : inner ℝ (z-w) (z+w) = ‖z‖^2 - ‖w‖^2 := by
    rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_comm w z,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  rw [← e]
  exact norm_inner_le_norm _ _

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private lemma cauchy (v w : ScalarLp μ 2) (p : ScalarLp μ 1)
    (h : ∀ᵐ x ∂μ, ‖p x‖ ≤ ‖v x‖ * ‖w x‖) :
    ‖p‖ ≤ ‖v‖ * ‖w‖ := by
  let N := fun u : ScalarLp μ 2 => (Lp.memLp u).norm.toLp _
  have eq (u : ScalarLp μ 2) : ‖N u‖ = ‖u‖ := by
    unfold N
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.aestronglyMeasurable u),Lp.norm_def]
  have b := real_inner_le_norm (N v) (N w)
  rw [eq,eq,L2.inner_def] at b
  rw [L1.norm_eq_integral_norm]
  refine le_trans (integral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp p)).norm
    (L2.integrable_inner (𝕜 := ℝ) (N v) (N w)) ?_) b
  filter_upwards [h,(Lp.memLp v).norm.coeFn_toLp,(Lp.memLp w).norm.coeFn_toLp] with x hx hv hw
  unfold N
  rw [hv,hw,Real.inner_apply]
  exact hx

theorem oneOfTwo (h : ReiterTwo μ hμ) : ReiterOne μ hμ := by
  intro K hK ε he
  obtain ⟨f,hf,r,hr,hs⟩ := h K hK (ε/2) (by positivity)
  let p : Cc G := ⟨⟨fun x => (↑(‖f x‖ ^ 2) : ℂ), by fun_prop⟩,
    f.hasCompactSupport.comp_left (g := fun z => (↑(‖z‖ ^ 2) : ℂ)) (by simp)⟩
  refine ⟨p,fun x => Complex.zero_le_real.mpr (sq_nonneg _),?_,r*2,by linarith,?_⟩
  · rw [normOne μ _ _ (ccToLp_ae μ hμ 1 p)]
    have e := normTwo μ _ _ (ccToLp_ae μ hμ 2 f)
    rw [hf,one_pow] at e
    refine Eq.trans ?_ e.symm
    exact integral_congr_ae (Eventually.of_forall fun x => Complex.norm_of_nonneg (sq_nonneg ‖f x‖))
  intro s hsk
  let v := ccToLp μ hμ 2 f
  let w := leftTranslation μ hμ 2 s v
  have nv : ‖v‖ = 1 := hf
  have nw : ‖w‖ = 1 := ((leftTranslation μ hμ 2 s).norm_map v).trans nv
  refine (cauchy μ (w-v) (w+v) _ ?_).trans (mul_le_mul (hs s hsk)
    ((norm_add_le w v).trans (by rw [nw,nv]; norm_num)) (norm_nonneg _)
    ((norm_nonneg _).trans (hs s hsk)))
  filter_upwards [diffRep μ hμ 1 s p,diffRep μ hμ 2 s f,Lp.coeFn_add w v,
    translated μ hμ 2 s f,ccToLp_ae μ hμ 2 f] with x hp hd ha hw hv
  change w x = _ at hw
  change v x = _ at hv
  change (w-v) x = _ at hd
  rw [hp,hd,ha,Pi.add_apply,hw,hv]
  exact sqDiff (f (s⁻¹*x)) (f x)

private lemma avgBound (p : Cc G) (f : X G) :
    ‖average μ hμ p f‖ ≤ ‖ccToLp μ hμ 1 p‖ * ‖f‖ := by
  rw [normOne μ _ _ (ccToLp_ae μ hμ 1 p),← integral_mul_const]
  refine (norm_integral_le_integral_norm (fun x => p x * f.val x)).trans ?_
  apply integral_mono (pairInt μ hμ p f).norm
    ((ci μ hμ p p.continuous p.hasCompactSupport).norm.mul_const _)
  intro x
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.val.norm_coe_le_norm x) (norm_nonneg _)

private lemma avgShift (p : Cc G) (f : X G) (s : G) :
    ‖average μ hμ p (translate s f) - average μ hμ p f‖ ≤
      ‖leftTranslation μ hμ 1 s (ccToLp μ hμ 1 p) - ccToLp μ hμ 1 p‖ * ‖f‖ := by
  let q := left s p - p
  have eq : ccToLp μ hμ 1 q =
      leftTranslation μ hμ 1 s (ccToLp μ hμ 1 p) - ccToLp μ hμ 1 p :=
    Lp.ext ((ccToLp_ae μ hμ 1 q).trans (diffRep μ hμ 1 s p).symm)
  have e : average μ hμ p (translate s f) = average μ hμ (left s p) f := by
    change (∫ x, p x * f.val (s*x) ∂μ) = ∫ x, p (s⁻¹*x) * f.val x ∂μ
    rw [← (HaarIntegration.changes μ hμ (fun x => p (s⁻¹*x) * f.val x)).1 s]
    simp only [inv_mul_cancel_left]
  rw [e,← eq]
  have d : average μ hμ (left s p) f - average μ hμ p f = average μ hμ q f := by
    change (∫ x, left s p x * f.val x ∂μ) - (∫ x, p x * f.val x ∂μ) =
      ∫ x, (left s p x - p x) * f.val x ∂μ
    simp only [sub_mul,integral_sub (pairInt μ hμ (left s p) f) (pairInt μ hμ p f)]
  rw [d]
  exact avgBound μ hμ q f

set_option backward.isDefEq.respectTransparency false in
theorem meanOfOne (h : ReiterOne μ hμ) : Amenable G := by
  classical
  let I := Finset G × ℕ
  have ex (i : I) := h (i.1 : Set G) i.1.finite_toSet.isCompact (1 / ((i.2 : ℝ)+1))
    (by positivity)
  choose p hp hn using ex
  let A : I → WeakDual ℂ (X G) := fun i => average μ hμ (p i)
  have hb (i : I) : WeakDual.toStrongDual (A i) ∈
      Metric.closedBall (0 : StrongDual ℂ (X G)) 1 := by
    refine Metric.mem_closedBall.mpr ((dist_zero_right (WeakDual.toStrongDual (A i))).le.trans ?_)
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    exact (avgBound μ hμ (p i) f).trans (by rw [(hn i).1])
  obtain ⟨m,_,hm⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ (X G)) 1).exists_mapClusterPt
    (f := (atTop : Filter I)) (u := A) (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hb)))
  have ev (f : X G) : Continuous (fun L : WeakDual ℂ (X G) => L f) := by
    rw [continuous_iff_continuousAt]
    intro L
    exact tendsto_iff_forall_eval_tendsto_topDualPairing.mp (tendsto_id (α := WeakDual ℂ (X G))
      (x := 𝓝 L)) f
  refine ⟨(WeakDual.toStrongDual m).toLinearMap,?_,?_,?_⟩
  · intro f hf
    apply Complex.re_eq_norm.mp
    exact (isClosed_eq (Complex.continuous_re.comp (ev f)) (ev f).norm).mem_of_mapClusterPt hm
      (Eventually.of_forall fun i => Complex.re_eq_norm.mpr
        (integral_nonneg (μ := μ) (fun x => mul_nonneg (hp i x) (hf x))))
  · apply (isClosed_eq (ev (unitFunction G)) (continuous_const (y := (1 : ℂ)))).mem_of_mapClusterPt hm
    refine Eventually.of_forall fun i => ?_
    change (∫ x, p i x * 1 ∂μ) = 1
    simp only [mul_one]
    have hn' := integral_nonneg (μ := μ) (hp i)
    apply Complex.ext
    · exact (mass μ hμ (p i) (hp i)).symm.trans (hn i).1
    · exact (Complex.nonneg_iff.mp hn').2.symm
  intro s f
  change m (translate s f) = m f
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖f‖
  rw [zero_mul] at lim
  apply ge_of_tendsto lim
  refine Eventually.of_forall fun n => ?_
  apply (isClosed_le ((ev (translate s f)).sub (ev f)).norm
    (continuous_const (y := 1 / ((n : ℝ)+1) * ‖f‖))).mem_of_mapClusterPt hm
  filter_upwards [eventually_ge_atTop (({s},n) : I)] with i hi
  obtain ⟨r,hr,hs⟩ := (hn i).2
  refine (avgShift μ hμ (p i) f s).trans (mul_le_mul_of_nonneg_right
    (((hs s (hi.1 (Finset.mem_singleton_self s))).trans hr.le).trans ?_) (norm_nonneg _))
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hi.2) _)

theorem equivalences : Spec.equivalences.{u} := by
  intro G _ _ _ _ _ μ hμ
  exact ⟨⟨oneOfMean μ hμ,meanOfOne μ hμ⟩,⟨twoOfOne μ hμ,oneOfTwo μ hμ⟩⟩

end IndexGeometry.AN10.Reiter
