import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MetricAdjoint
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.CapPairing
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.AdjointCap
/-! Duality on the Holmgren cap (EQ01-D01-07).

The half-space integration formula is proved one weak derivative at a time.
For a trace-zero test the smooth transition introduces a uniformly bounded
error tending pointwise to zero. The remaining normal traces pass to each
coordinate derivative by commutation and tangential differentiation.
Stone–Weierstrass then separates the compactly supported moments.
-/
noncomputable section
namespace FourVolumes.EQ01.CapPairing
open MeasureTheory Set Filter Spatial.Spec Symbols.Spec AdjointCap.Spec
open scoped Topology ContDiff
variable {n d N m : ℕ}

def realPolys (n : ℕ) : Subalgebra ℝ C(Space n, ℝ) where
  carrier := {g | ∃ p : MvPolynomial (Fin n) ℂ, ∀ x : Space n,
    MvPolynomial.eval (fun k => (x k : ℂ)) p = (g x : ℂ)}
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q, fun x => by simp [hp x, hq x]⟩
  mul_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q, fun x => by simp [hp x, hq x]⟩
  algebraMap_mem' := by
    intro r
    exact ⟨MvPolynomial.C (r : ℂ), fun x => by simp⟩
  zero_mem' := ⟨0, fun x => by simp⟩
  one_mem' := ⟨1, fun x => by simp⟩

lemma separates (n : ℕ) : (realPolys n).SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! he
    exact h (PiLp.ext he)
  let g : C(Space n, ℝ) := ⟨fun z => z i, (EuclideanSpace.proj i).continuous⟩
  exact ⟨g, ⟨g, ⟨MvPolynomial.X i, fun z => by simp [g]; rfl⟩, rfl⟩, hi⟩

theorem zero_of_moments {K : Set (Space n)} (hK : IsCompact K)
    {f : Space n → ℂ} (hf : IntegrableOn f K)
    (hm : ∀ p : MvPolynomial (Fin n) ℂ,
      (∫ x in K, f x * star (MvPolynomial.eval (fun k => (x k : ℂ)) p)) = 0) :
    ∀ᵐ x ∂volume.restrict K, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (Integrable.locallyIntegrable hf)
  intro g hg _
  apply norm_le_zero_iff.mp
  let M := ∫ x in K, ‖f x‖
  have ht : Tendsto (fun r : ℝ => r * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (tendsto_id.mul_const M : Tendsto _ (𝓝 (0 : ℝ)) _))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨b,hb,he⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (separates n) ⟨g,hg.continuous⟩ hK hr
  obtain ⟨p,hp⟩ := hb
  have hz : (∫ x in K, b x • f x) = 0 := by
    simpa only [hp, Complex.star_def, Complex.conj_ofReal, mul_comm, Complex.real_smul] using hm p
  rw [← sub_zero (∫ x in K, g x • f x), ← hz,
    ← integral_sub (hf.continuousOn_smul hg.continuous.continuousOn hK)
      (hf.continuousOn_smul b.continuous.continuousOn hK)]
  unfold M
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((Integrable.norm hf).const_mul r)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [← sub_smul, norm_smul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (he x hx).le (norm_nonneg _)

lemma compact_cap (i : Fin (d+1)) (h : ℝ) : IsCompact (cap i h) := by
  apply (isCompact_closedBall (0 : Space (d+1)) (Real.sqrt (h^2+h))).of_isClosed_subset
  · exact (isClosed_le (continuous_finsetSum _ fun j _ =>
      ((EuclideanSpace.proj (i.succAbove j)).continuous.pow 2))
        (EuclideanSpace.proj i).continuous).inter
      (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)
  rintro x ⟨ha,hb⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by
    have : 0 ≤ x i := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha
    nlinarith)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ i]
  simp only [Real.norm_eq_abs, sq_abs]
  have : 0 ≤ x i := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha
  exact add_le_add (pow_le_pow_left₀ this hb 2) (ha.trans hb)

open P102.U4 (sobolevUnderlying sobolevDerivative)
open MetricAdjoint.Spec
variable {Ω : Domain (d+1)}

def CapIdentity : Prop :=
  ∀ {d N m : ℕ} {Ω : Domain (d+1)} (i : Fin (d+1))
    (A : Coefficients ℂ (d+1) N N m) (u : Fin N → W ℂ Ω m 2)
    (h : ℝ) (V : Set (Space (d+1))), IsOpen V → cap i h ⊆ V →
    V ⊆ (Ω : Set (Space (d+1))) →
    (∀ a j k, AnalyticOnNhd ℝ (fun x => A x a j k) V) →
    (∀ᵐ x ∂domainMeasure Ω, Spec.weakAction A u x = 0) →
    (∀ᵐ x ∂domainMeasure Ω, x i < ∑ j : Fin d, (x (i.succAbove j))^2 →
      ∀ k, sobolevUnderlying (u k) x = 0) →
    ∀ v : Field (d+1) N, AnalyticOnNhd ℝ v V →
    (∀ x ∈ V, x i = h → ∀ l < m, ∀ j,
      multiPartial (fun y => v y j) (Multiset.replicate l i) x = 0) →
    (∫ x in cap i h, ∑ k, sobolevUnderlying (u k) x *
      star (adjoint A (fun _ => 1) (fun _ => 1) v x k)) = 0

theorem reduce_to_identity (hc : AdjointCap.Spec.statement) (hid : CapIdentity) :
    Spec.statement := by
  intro d N m hm i A Ω hΩ ha hn u hu hs
  let U := {x | x ∈ Ω ∧ ∀ a j k, AnalyticAt ℝ (fun y => A y a j k) x}
  have hU : U ∈ 𝓝 (0 : Space (d+1)) := by
    exact inter_mem (Ω.isOpen.mem_nhds hΩ) (eventually_all.mpr fun a =>
      eventually_all.mpr fun j => eventually_all.mpr fun k => (ha a j k).eventually_analyticAt)
  obtain ⟨h,hh,V,hV,hK,hVU,sol⟩ := hc hm i A U hU ha hn
  have sub : V ⊆ (Ω : Set (Space (d+1))) := fun _ hx => (hVU hx).1
  have zeros : ∀ k, ∀ᵐ x ∂volume.restrict (cap i h), sobolevUnderlying (u k) x = 0 := by
    intro k
    apply zero_of_moments (compact_cap i h)
    · exact (P102.U4.domainLp_locallyIntegrable Ω 2 (sobolevUnderlying (u k))).integrableOn_compact_subset
        (hK.trans sub) (compact_cap i h)
    intro p
    obtain ⟨v,hv,he,ht⟩ := sol (fun j => if j = k then p else 0)
    refine Eq.trans ?_ (hid i A u h V hV hK sub (fun a j l x hx => (hVU hx).2 a j l) hu hs v hv ht)
    apply setIntegral_congr_fun (compact_cap i h).measurableSet
    intro x hx
    simp only [he x (hK hx)]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  let B := {x : Space (d+1) | x i < h}
  refine ⟨(Ω : Set (Space (d+1))) ∩ B, inter_mem (Ω.isOpen.mem_nhds hΩ)
    ((isOpen_lt (EuclideanSpace.proj i).continuous continuous_const).mem_nhds hh),
    inter_subset_left, ?_⟩
  have hB : MeasurableSet B := (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const).measurableSet
  have hz := (ae_restrict_iff' (compact_cap i h).measurableSet).mp (ae_all_iff.mpr zeros)
  filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter hB), ae_restrict_of_ae hs,
    ae_restrict_of_ae (ae_restrict_of_ae hz)] with x hx hsupport hzero
  rcases lt_or_ge (x i) (∑ j : Fin d, (x (i.succAbove j))^2) with e|e
  · exact hsupport e
  · exact hzero ⟨e, le_of_lt hx.2⟩

open P102.U4 (partialWord coordinateVector)
section Tests
variable {D : Domain n}

lemma limit_test (u : P102.U4.DomainLp ℂ D 2)
    (F : ℝ → Space n → ℂ) (g : Space n → ℂ)
    {K : Set (Space n)} (hk : IsCompact K) (hs : K ⊆ (D : Set (Space n)))
    (hc : ∀ r, Continuous (F r)) (hz : ∀ r x, x ∉ K → F r x = 0)
    (hb : ∃ C : ℝ, ∀ r : ℝ, 0 < r → ∀ x, ‖F r x‖ ≤ C)
    (ht : ∀ x, ∀ᶠ r in atTop, F r x = g x) :
    Tendsto (fun r => ∫ x in (D : Set (Space n)), u x * F r x) atTop
      (𝓝 (∫ x in (D : Set (Space n)), u x * g x)) := by
  obtain ⟨C,hC⟩ := hb
  have hi := (P102.U4.domainLp_locallyIntegrable D 2 u).integrableOn_compact_subset hs hk
  apply tendsto_integral_filter_of_dominated_convergence
    (K.indicator (fun x => ‖u x‖ * C))
  · exact Eventually.of_forall fun r =>
      (Lp.aestronglyMeasurable u).mul (hc r).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul_of_nonneg_left (hC r hr x) (norm_nonneg _)
    · simp [hx, hz r x hx]
  · exact (integrable_indicator_iff hk.measurableSet).mpr
      ((Integrable.norm hi).mul_const C |>.mono_measure (Measure.restrict_mono le_rfl Measure.restrict_le_self))
  · exact Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((ht x).mono fun r he => by rw [← he])

open Real
open P102.U4.DifferenceQuotient (norm_coordinateVector)
def ramp (i : Fin n) (h r : ℝ) (x : Space n) := smoothTransition (r * (h - x i))

lemma ramp_smooth (i : Fin n) (h r : ℝ) : ContDiff ℝ ∞ (ramp i h r) :=
  smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))

lemma ramp_eventually (i : Fin n) (h : ℝ) (x : Space n) (hx : x i ≠ h) :
    ∀ᶠ r in atTop, ramp i h r =ᶠ[𝓝 x] fun _ => if x i < h then 1 else 0 := by
  rcases hx.lt_or_gt with e|e
  · filter_upwards [eventually_gt_atTop (1 / (h - x i))] with r hr
    have h1 := (div_lt_iff₀ (sub_pos.mpr e)).mp hr
    filter_upwards [((continuous_const.mul
      (continuous_const.sub (EuclideanSpace.proj i).continuous)).continuousAt
        (x := x)).eventually (lt_mem_nhds h1)] with y hy
    rw [ite_eq_left e]; exact smoothTransition.one_of_one_le (le_of_lt hy)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    filter_upwards [(EuclideanSpace.proj i).continuous.continuousAt
      (x := x) |>.eventually (lt_mem_nhds e)] with y hy
    rw [ite_eq_right e.not_gt]; exact smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (le_of_lt hy)))

lemma transition_bound : ∃ C : ℝ, ∀ t : ℝ, ‖fderiv ℝ smoothTransition t‖ * ‖t‖ ≤ C := by
  have hc : HasCompactSupport (fun t => ‖fderiv ℝ smoothTransition t‖ * ‖t‖) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    intro x hx
    have h : ∃ c : ℝ, smoothTransition =ᶠ[𝓝 x] fun _ => c := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx|hx
      · exact ⟨0, (gt_mem_nhds hx).mono fun _ hy => smoothTransition.zero_of_nonpos (le_of_lt hy)⟩
      · exact ⟨1, (lt_mem_nhds hx).mono fun _ hy => smoothTransition.one_of_one_le (le_of_lt hy)⟩
    obtain ⟨c,e⟩ := h
    simp [e.fderiv_eq]
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous
    (((smoothTransition.contDiff (n := ⊤)).continuous_fderiv (by simp)).norm.mul continuous_norm)
  exact ⟨C, fun t => (le_abs_self _).trans (hC t)⟩

/-- The test vanishes on the top, so its size there is bounded by its
Lipschitz constant times the distance to the top. This cancels the scale
factor from differentiating the transition. -/
lemma ramp_bound (i j : Fin n) (h : ℝ) (φ : Test ℂ D)
    (hz : ∀ x : Space n, x i = h → φ x = 0) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → ∀ x : Space n,
      ‖fderiv ℝ (fun y => ramp i h r y • φ y) x (coordinateVector n j)‖ ≤ C := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport φ.contDiff (by simp)
  obtain ⟨C,hC⟩ := transition_bound
  obtain ⟨M,hM⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (φ.contDiff.continuous_fderiv (by simp))
  refine ⟨M + C * ‖(EuclideanSpace.proj (𝕜 := ℝ) i) (coordinateVector n j)‖ * L, ?_⟩
  intro r hr x
  rw [fderiv_fun_smul ((ramp_smooth i h r).differentiable (by simp) x)
    (φ.contDiff.differentiable (by simp) x), _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (show ‖ramp i h r x‖ ≤ 1 by
      rw [ramp, Real.norm_eq_abs, abs_of_nonneg (smoothTransition.nonneg _)]
      exact smoothTransition.le_one _)).trans
    simpa [norm_coordinateVector] using ((fderiv ℝ φ x).le_opNorm (coordinateVector n j)).trans
      (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hb : ‖φ x‖ ≤ L * ‖h - x i‖ := by
    have e : (x + (h - x i) • coordinateVector n i) i = h := by
      simp [coordinateVector, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    have b := hL.dist_le_mul x (x + (h - x i) • coordinateVector n i)
    simpa [hz _ e, dist_eq_norm, norm_smul, norm_coordinateVector] using b
  let g : Space n → ℝ := fun y => r * (h - y i)
  have dg := ((hasFDerivAt_const (𝕜 := ℝ) h x).sub
    ((EuclideanSpace.proj i).hasFDerivAt (x := x))).const_mul r
  change HasFDerivAt g _ x at dg
  change ‖fderiv ℝ (smoothTransition ∘ g) x _ • φ x‖ ≤ _
  rw [norm_smul, fderiv_comp x ((smoothTransition.contDiffAt (n := ⊤)).differentiableAt (by simp)) dg.differentiableAt,
    ContinuousLinearMap.comp_apply]
  apply (mul_le_mul ((fderiv ℝ smoothTransition (g x)).le_opNorm _) hb (norm_nonneg _) (by positivity)).trans
  rw [show fderiv ℝ g x = _ from dg.fderiv]
  simp only [_root_.smul_apply, zero_sub, _root_.neg_apply, norm_smul, norm_neg]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC (g x))
    (norm_nonneg _)) (by positivity))
  unfold g
  rw [norm_mul]
  exact le_of_eq (by ring)

def below (i : Fin n) (h : ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  if x i < h then f x else 0

def cut (i : Fin n) (h r : ℝ) (φ : Test ℂ D) : Test ℂ D :=
  ⟨fun x => ramp i h r x • φ x, (ramp_smooth i h r).smul φ.contDiff,
    HasCompactSupport.intro φ.hasCompactSupport (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]),
    (tsupport_smul_subset_right (ramp i h r) ⇑φ).trans φ.tsupport_subset⟩

set_option maxHeartbeats 600000 in
/-- Weak integration by parts below the top for one coordinate. -/
lemma step (u : W ℂ D m 2) (i j : Fin n) (h : ℝ) (φ : Test ℂ D)
    (hz : ∀ x : Space n, x i = h → φ x = 0)
    (a : P102.U4.SobolevIndex n m) (b : P102.U4.SobolevIndex n m)
    (hab : b.val = {j} + a.val) :
    (∫ x in (D : Set (Space n)), sobolevDerivative u b x * below i h φ x) =
    - (∫ x in (D : Set (Space n)), sobolevDerivative u a x *
      below i h (partialWord φ [j]) x) := by
  have eq : ∀ ψ : Test ℂ D,
      (∫ x in (D : Set (Space n)), sobolevDerivative u b x * ψ x) =
      - (∫ x in (D : Set (Space n)), sobolevDerivative u a x * partialWord ψ [j] x) := by
    intro ψ
    have e := P102.U4.sobolev_derivative_distribution D m 2 u b
    rw [hab, P102.U4.derivative_add, P102.U4.sobolev_derivative_distribution] at e
    simpa only [P102.U4.lpTestPairing_eq_integral, Multiset.card_singleton,
      pow_one, neg_one_mul, Multiset.sort_singleton, P102.U4.testPartialWord_coe] using
      (P102.U4.distributionPartial_eq_regularLp_iff D 2 {j} _ _).mp e ψ
  have t1 := limit_test (sobolevDerivative u b) (fun r => ⇑(cut i h r φ)) (below i h φ)
    φ.hasCompactSupport φ.tsupport_subset (fun r => (cut i h r φ).continuous)
    (fun r x hx => image_eq_zero_of_notMem_tsupport
      (fun he => hx (tsupport_smul_subset_right (ramp i h r) ⇑φ he)))
  have t2 := limit_test (sobolevDerivative u a) (fun r => partialWord (cut i h r φ) [j])
    (below i h (partialWord φ [j])) φ.hasCompactSupport φ.tsupport_subset
    (fun r => ((cut i h r φ).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun r x hx => by
      have he : fderiv ℝ (cut i h r φ) x = 0 := image_eq_zero_of_notMem_tsupport
        (fun he => hx (tsupport_smul_subset_right (ramp i h r) ⇑φ (tsupport_fderiv_subset ℝ he)))
      simp [partialWord, he])
    (ramp_bound i j h φ hz)
  refine tendsto_nhds_unique (t1 ?_ ?_) ((t2 ?_).neg.congr (fun r => (eq (cut i h r φ)).symm))
  · obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    refine ⟨C, fun r _ x => ?_⟩
    change ‖ramp i h r x • φ x‖ ≤ C
    rw [norm_smul, ramp, Real.norm_eq_abs, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)).trans (hC x)
  · intro x
    by_cases hx : x i = h
    · exact Eventually.of_forall fun r => by simp [cut, below, hx, hz x hx]
    filter_upwards [ramp_eventually i h x hx] with r hr
    change ramp i h r x • φ x = _
    rw [hr.eq_of_nhds]
    simp [below, ite_smul]
  · intro x
    by_cases hx : x i = h
    · apply Eventually.of_forall
      intro r
      change fderiv ℝ (fun y => ramp i h r y • φ y) x _ = _
      rw [fderiv_fun_smul ((ramp_smooth i h r).differentiable (by simp) x)
        (φ.contDiff.differentiable (by simp) x)]
      simp [ramp, hx, hz x hx, smoothTransition.zero, below]
    filter_upwards [ramp_eventually i h x hx] with r hr
    have he : ⇑(cut i h r φ) =ᶠ[𝓝 x] fun y => (if x i < h then (1 : ℝ) else 0) • φ y :=
      hr.smul (EventuallyEq.refl _ _)
    simp only [partialWord, he.fderiv_eq, below]
    split <;> simp
open P102.U4 (testPartialWord testPartialWord_coe partialWord_append partialWord_perm)

def traces (i : Fin n) (h : ℝ) (m : ℕ) (φ : Space n → ℂ) : Prop :=
  ∀ l < m, ∀ x : Space n, x i = h → partialWord φ (List.replicate l i) x = 0

/-- Even after a tangential derivative the lower normal traces vanish. -/
lemma trace_step (i j : Fin n) (h : ℝ) (φ : Test ℂ D)
    (ht : traces i h (m+1) φ) : traces i h m (testPartialWord D [j] φ) := by
  intro l hl x hx
  rw [testPartialWord_coe, ← partialWord_append, partialWord_perm φ.contDiff List.perm_append_comm]
  by_cases e : j = i
  · subst j
    simpa only [List.replicate_succ, List.singleton_append] using ht (l+1) (by omega) x hx
  let f := partialWord φ (List.replicate l i)
  have hf : ContDiff ℝ ∞ f := by
    simpa only [testPartialWord_coe] using (testPartialWord D (List.replicate l i) φ).contDiff
  change fderiv ℝ f x (coordinateVector n j) = 0
  rw [← (hf.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have he : (fun t : ℝ => f (x + t • coordinateVector n j)) = fun _ => 0 := by
    funext t
    exact ht l (by omega) _ (by
      simp [coordinateVector, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Ne.symm e, hx])
  unfold lineDeriv
  rw [he, deriv_const]

lemma iterate (u : W ℂ D m 2) (i : Fin n) (h : ℝ) (φ : Test ℂ D)
    (l : List (Fin n)) (hl : l.length ≤ m) (ht : traces i h l.length φ) :
    (∫ x in (D : Set (Space n)), sobolevDerivative u ⟨l, by simpa using hl⟩ x * below i h φ x) =
    (-1 : ℂ)^l.length * (∫ x in (D : Set (Space n)), sobolevUnderlying u x *
      below i h (partialWord φ l) x) := by
  induction l generalizing φ with
  | nil => simp only [List.length_nil, pow_zero, one_mul]; rfl
  | cons j l ih =>
    have hl' : l.length ≤ m := by simp at hl; omega
    rw [step u i j h φ (ht 0 (by simp)) ⟨l, by simpa using hl'⟩ ⟨j :: l, by simpa using hl⟩ (by
      simp [Multiset.singleton_add]), ← testPartialWord_coe D [j] φ, ih _ hl' (trace_step i j h φ ht),
      testPartialWord_coe, ← partialWord_append, partialWord_perm φ.contDiff List.perm_append_comm,
      List.singleton_append, List.length_cons, pow_succ]
    ring

end Tests

open private sw sc wc wsum wadd integrateSum from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MetricAdjoint
open P102.U4 (partialWord_append testPartialWord testPartialWord_coe)
variable {D V : Domain n}
local notation "Sm" => ContDiffOn ℝ ∞

lemma mul_trace {f g : Space n → ℂ} (hf : Sm f V) (hg : Sm g V)
    (i : Fin n) (l : ℕ) {x : Space n} (hx : x ∈ V)
    (hz : ∀ k ≤ l, partialWord g (List.replicate k i) x = 0) :
    partialWord (fun y => f y * g y) (List.replicate l i) x = 0 := by
  induction l generalizing f g with
  | zero => simp [partialWord, show g x = 0 from hz 0 le_rfl]
  | succ l ih =>
    have repl (k : ℕ) : List.replicate (k+1) i = List.replicate k i ++ [i] := by
      rw [← List.replicate_one (a := i), ← List.replicate_add]
    rw [repl, partialWord_append]
    have he : ∀ y ∈ V, partialWord (fun z => f z * g z) [i] y =
        f y * partialWord g [i] y + partialWord f [i] y * g y := by
      intro y hy
      have df := (hf.contDiffAt (V.isOpen.mem_nhds hy)).differentiableAt (by simp)
      have dg := (hg.contDiffAt (V.isOpen.mem_nhds hy)).differentiableAt (by simp)
      simp only [partialWord, fderiv_fun_mul df dg, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    rw [wadd (hf.mul (sw hg [i])) ((sw hf [i]).mul hg) he _ x hx,
      ih hf (sw hg [i]) (fun k hk => by
        rw [← partialWord_append, ← repl]; exact hz _ (by omega)),
      ih (sw hf [i]) hg (fun k hk => hz k (by omega)), add_zero]

lemma word_congr {f g : Space n → ℂ} {x : Space n} (e : f =ᶠ[𝓝 x] g)
    (l : List (Fin n)) : partialWord f l =ᶠ[𝓝 x] partialWord g l := by
  induction l with
  | nil => exact e
  | cons j l ih => exact ih.eventuallyEq_nhds.mono fun y hy => by simp only [partialWord, hy.fderiv_eq]

lemma local_test (χ : Test ℝ V) (sub : (V : Set (Space n)) ⊆ D)
    {f : Space n → ℂ} (hf : Sm f V) :
    ∃ φ : Test ℂ D, (∀ x, φ x = (χ x : ℂ) * star (f x)) ∧ tsupport φ ⊆ (V : Set (Space n)) := by
  let g := fun x => (χ x : ℂ) * star (f x)
  have hs : tsupport g ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    exact fun he => hx (by simp [g, show χ x = 0 from he])
  have hc : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ V
    · exact ((Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt).mul
        ((sc hf).contDiffAt (V.isOpen.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun he => hx (χ.tsupport_subset (hs he))))
  exact ⟨⟨g,hc,χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (χ.tsupport_subset.trans sub)⟩, fun _ => rfl, hs.trans χ.tsupport_subset⟩


lemma word_zero {φ : Space n → ℂ} {x : Space n} (hx : x ∉ tsupport φ)
    (l : List (Fin n)) : partialWord φ l x = 0 := by
  rw [(word_congr (notMem_tsupport_iff_eventuallyEq.mp hx) l).eq_of_nhds]
  suffices partialWord (0 : Space n → ℂ) l = 0 by rw [this]; rfl
  clear hx
  induction l with
  | nil => rfl
  | cons j l ih => funext y; simp [partialWord, ih]

lemma test_traces (χ : Test ℝ V) {φ : Test ℂ D} {f : Space n → ℂ}
    (hf : Sm f V) (e : ∀ x, φ x = (χ x : ℂ) * star (f x))
    (hs : tsupport φ ⊆ (V : Set (Space n))) (i : Fin n) (h : ℝ)
    (ht : ∀ x ∈ V, x i = h → ∀ l < m, partialWord f (List.replicate l i) x = 0) :
    traces i h m φ := by
  intro l hl x hx
  by_cases hv : x ∈ V
  · rw [show ⇑φ = _ from funext e]
    apply mul_trace (Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffOn (sc hf) i l hv
    intro k hk
    rw [wc hf _ x hv, ht x hv hx k (by omega), star_zero]
  exact word_zero (fun he => hv (hs he)) _

lemma below_integrable (u : P102.U4.DomainLp ℂ D 2) (φ : Test ℂ D)
    (i : Fin n) (h : ℝ) :
    Integrable (fun x => u x * below i h φ x) (domainMeasure D) := by
  have hi := (P102.U4.domainLp_locallyIntegrable D 2 u).integrableOn_compact_subset
    φ.tsupport_subset φ.hasCompactSupport
  have ht := (hi.mul_continuousOn φ.continuous.continuousOn φ.hasCompactSupport).integrable_indicator
    φ.hasCompactSupport.measurableSet
  have he : Integrable (fun x => u x * φ x) := by
    refine ht.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  have hb : MeasurableSet {x : Space n | x i < h} :=
    (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const).measurableSet
  refine (he.indicator hb).restrict.congr (Eventually.of_forall fun x => ?_)
  simp [below, Set.indicator, mul_ite]

lemma ae_off_plane (i : Fin n) (h : ℝ) : ∀ᵐ x : Space n, x i ≠ h := by
  let p : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
  have ne : LinearMap.ker p.toLinearMap ≠ ⊤ := by
    intro he
    have hh : coordinateVector n i ∈ LinearMap.ker p.toLinearMap := by rw [he]; trivial
    change (coordinateVector n i) i = 0 at hh
    simp [coordinateVector, EuclideanSpace.basisFun_apply, EuclideanSpace.single] at hh
  have e := Measure.addHaar_submodule volume _ ne
  rw [← measure_preimage_add_right volume ((-h) • coordinateVector n i)] at e
  apply ae_iff.mpr
  refine measure_mono_null (fun x hx => ?_) e
  change (x + (-h) • coordinateVector n i) i = 0
  have : x i = h := not_not.mp hx
  simp [coordinateVector, EuclideanSpace.basisFun_apply, EuclideanSpace.single, this]

lemma weak_pair (u : W ℂ D m 2) (a : Index n m)
    (i : Fin n) (h : ℝ) (φ : Test ℂ D) (ht : traces i h m φ) :
    let b : P102.U4.SobolevIndex n m := ⟨a.2.val, by rw [a.2.property]; exact Nat.le_of_lt_succ a.1.isLt⟩
    let L := fun x => sobolevDerivative u b x * below i h φ x
    let R := fun x => (-1 : ℂ)^a.2.val.card *
      (sobolevUnderlying u x * below i h (multiPartial φ a.2.val) x)
    Integrable L (domainMeasure D) ∧ Integrable R (domainMeasure D) ∧
      (∫ x, L x ∂domainMeasure D) = ∫ x, R x ∂domainMeasure D := by
  intro b L R
  let l := a.2.val.sort (· ≤ ·)
  have hl : l.length = a.2.val.card := Multiset.length_sort _
  have hm : l.length ≤ m := by rw [hl,a.2.property]; exact Nat.le_of_lt_succ a.1.isLt
  refine ⟨below_integrable _ φ i h, ?_, ?_⟩
  · have hi := below_integrable (sobolevUnderlying u) (testPartialWord D l φ) i h
    rw [testPartialWord_coe] at hi
    exact hi.const_mul _
  · unfold R
    rw [integral_const_mul]
    have he := iterate u i h φ l hm (fun k hk => ht k (hk.trans_le hm))
    have eb : (⟨l, by simpa using hm⟩ : P102.U4.SobolevIndex n m) = b :=
      Subtype.ext (Multiset.sort_eq _ _)
    rw [eb, hl] at he
    exact he

open Matrix
def fluxComponent (A : Coefficients ℂ n N N m) (v : Field n N) (j : Fin N) (a : Index n m)
    (x : Space n) := (flux A (fun _ => 1) a x *ᵥ v x) j

lemma smooth_flux (A : Coefficients ℂ n N N m) (v : Field n N)
    (ha : ∀ a j k, AnalyticOnNhd ℝ (fun x => A x a j k) V)
    (hv : AnalyticOnNhd ℝ v V) (i : Fin n) (h : ℝ)
    (ht : ∀ x ∈ V, x i = h → ∀ l < m, ∀ j,
      multiPartial (fun y => v y j) (Multiset.replicate l i) x = 0)
    (j : Fin N) (a : Index n m) :
    Sm (fluxComponent A v j a) V ∧ ∀ x ∈ V, x i = h → ∀ l < m,
      partialWord (fluxComponent A v j a) (List.replicate l i) x = 0 := by
  have hA (k : Fin N) : Sm (fun y => flux A (fun _ => 1) a y j k) V := by
    simp only [flux, Matrix.mul_one, Matrix.conjTranspose_apply]
    exact sc (ha a k j).contDiffOn_of_completeSpace
  have hv' (k : Fin N) : Sm (fun y => v y k) V :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k).contDiff.comp_contDiffOn hv.contDiffOn_of_completeSpace
  have hg (k : Fin N) := (hA k).mul (hv' k)
  refine ⟨ContDiffOn.sum (s := Finset.univ) (fun k _ => hg k), ?_⟩
  intro x hx e l hl
  refine (wsum hg _ x hx).trans (Finset.sum_eq_zero fun k _ => ?_)
  apply mul_trace (hA k) (hv' k) i l hx
  intro r hr
  have he := ht x hx e r (hr.trans_lt hl) k
  change partialWord _ ((Multiset.replicate r i).sort (· ≤ ·)) x = 0 at he
  rw [← Multiset.coe_replicate, Multiset.coe_sort, List.mergeSort_of_pairwise
    (by simp [List.pairwise_replicate])] at he
  exact he

def weakIndex (a : Index n m) : P102.U4.SobolevIndex n m :=
  ⟨a.2.val, by rw [a.2.property]; exact Nat.le_of_lt_succ a.1.isLt⟩

lemma homogeneous_sum (A : Coefficients ℂ n N N m) (u : Fin N → W ℂ D m 2)
    (v : Field n N) (x : Space n) (hu : Spec.weakAction A u x = 0) :
    ∑ j, ∑ a : Index n m, sobolevDerivative (u j) (weakIndex a) x * star (fluxComponent A v j a x) = 0 := by
  let z := fun a j => sobolevDerivative (u j) (weakIndex a) x
  rw [Finset.sum_comm]
  calc
    _ = ∑ a, (A x a *ᵥ z a) ⬝ᵥ star (v x) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [fluxComponent,flux,Matrix.mul_one]
      change z a ⬝ᵥ star ((A x a)ᴴ *ᵥ v x) = _
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_comm,
        ← Matrix.dotProduct_mulVec, dotProduct_comm]
    _ = Spec.weakAction A u x ⬝ᵥ star (v x) := by rw [Spec.weakAction, sum_dotProduct]; rfl
    _ = 0 := by rw [hu, zero_dotProduct]

lemma homogeneous_cut_sum (i : Fin n) (h : ℝ) (χ : Test ℝ V) (A : Coefficients ℂ n N N m)
    (u : Fin N → W ℂ D m 2) (v : Field n N)
    (φ : Fin N → Index n m → Test ℂ D)
    (e : ∀ j a x, φ j a x = (χ x : ℂ) * star (fluxComponent A v j a x))
    (x : Space n) (hu : Spec.weakAction A u x = 0) :
    ∑ j, ∑ a : Index n m, sobolevDerivative (u j) (weakIndex a) x * below i h (φ j a) x = 0 := by
  by_cases hx : x i < h
  · simp only [below, ite_eq_left hx, e]
    convert congrArg (fun z : ℂ => (χ x : ℂ) * z) (homogeneous_sum A u v x hu) using 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
    · simp
  · simp [below,hx]


lemma on_cap_sum (i : Fin n) (h : ℝ) (A : Coefficients ℂ n N N m)
    (u : Fin N → W ℂ D m 2) (v : Field n N)
    (φ : Fin N → Index n m → Test ℂ D)
    (hf : ∀ j a, Sm (fluxComponent A v j a) V)
    (x : Space n) (hx : x ∈ V) (hlt : x i < h)
    (he : ∀ j a, ⇑(φ j a) =ᶠ[𝓝 x] fun y => star (fluxComponent A v j a y)) :
    (∑ j, ∑ a : Index n m, (-1 : ℂ)^a.2.val.card *
      (sobolevUnderlying (u j) x * below i h (multiPartial (φ j a) a.2.val) x)) =
      ∑ j, sobolevUnderlying (u j) x * star (adjoint A (fun _ => 1) (fun _ => 1) v x j) := by
  simp only [adjoint, inv_one, Matrix.one_mulVec, divergence, star_sum, Finset.mul_sum,
    star_mul, star_pow, star_neg, star_one, below, ite_eq_left hlt]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  have e : multiPartial (φ j a) a.2.val x = star (multiPartial (fluxComponent A v j a) a.2.val x) :=
    ((word_congr (he j a) (a.2.val.sort (· ≤ ·))).eq_of_nhds).trans
      (wc (hf j a) _ x hx)
  rw [e]
  unfold fluxComponent
  ring

set_option maxHeartbeats 1000000 in
theorem cap_identity : CapIdentity := by
  intro d N m Ω i A u h V hV hK sub ha hu hs v hv ht
  let O : Domain (d+1) := ⟨V,hV⟩
  obtain ⟨χ,_,U,hKU,_,hχ⟩ := P102.U4.cutoff _ O ⟨cap i h, compact_cap i h⟩ hK
  have hf := smooth_flux (V := O) A v ha hv i h ht
  choose φ he hφ using fun j a => local_test (D := Ω) χ sub (hf j a).1
  have htr (j a) := test_traces χ (hf j a).1
    (he j a) (hφ j a) i h (hf j a).2
  let L := fun j (a : Index (d+1) m) x =>
    sobolevDerivative (u j) (weakIndex a) x * below i h (φ j a) x
  let R := fun j (a : Index (d+1) m) x => (-1 : ℂ)^a.2.val.card *
    (sobolevUnderlying (u j) x * below i h (multiPartial (φ j a) a.2.val) x)
  have hi (j a) : Integrable (L j a) (domainMeasure Ω) ∧
      Integrable (R j a) (domainMeasure Ω) ∧
      (∫ x, L j a x ∂domainMeasure Ω) = ∫ x, R j a x ∂domainMeasure Ω :=
    weak_pair (u j) a i h (φ j a) (htr j a)
  have heq := (integrateSum fun j => integrateSum (hi j)).2.2
  have hz : (∫ x, ∑ j, ∑ a, L j a x ∂domainMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu] with x hx
    exact homogeneous_cut_sum i h χ A u v φ he x hx
  rw [heq] at hz
  refine Eq.trans ?_ hz
  have hmeasure : (domainMeasure Ω).restrict (cap i h) = volume.restrict (cap i h) :=
    Measure.restrict_restrict_of_subset (hK.trans sub)
  rw [← hmeasure, ← integral_indicator (compact_cap i h).measurableSet]
  apply integral_congr_ae
  filter_upwards [hs, ae_restrict_of_ae (ae_off_plane i h)] with x hx hn
  by_cases hk : x ∈ cap i h
  · rw [indicator_of_mem hk]
    apply (on_cap_sum (V := O) i h A u v φ (fun j a => (hf j a).1) x (hK hk)
      (lt_of_le_of_ne hk.2 hn) ?_).symm
    intro j a
    filter_upwards [U.isOpen.mem_nhds (hKU hk)] with y hy
    simp [he j a y, hχ y hy]
  rw [indicator_of_notMem hk]
  by_cases hl : x i < h
  · have hzero := hx (lt_of_not_ge fun e => hk ⟨e,hl.le⟩)
    simp [R, hzero]
  simp [R, below, hl]

theorem solve_conditional (hc : AdjointCap.Spec.statement) : Spec.statement :=
  reduce_to_identity hc cap_identity

end FourVolumes.EQ01.CapPairing

theorem _root_.«FourVolumes».«EQ01».«CapPairing».«solve» : _root_.«FourVolumes».«EQ01».«CapPairing».«Spec».«statement» :=
  @_root_.«FourVolumes».«EQ01».«CapPairing».«solve_conditional» (@_root_.«FourVolumes».«EQ01».«AdjointCap».«solve»)
