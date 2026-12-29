import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AffineHeightDecay
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_HARMONIC_APPROX
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ImageEstimate
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GraphResidual
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace ContDiff
namespace A056.Varifold
open Disk
set_option maxHeartbeats 900000
variable {N m k : ℕ}
open private opBound from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_HARMONIC_APPROX

private lemma l2sq {D : Disk m} {B : Type} [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [CompleteSpace B] (w : Lp B 2 D.measure)
    {u : E m → B} (h : w =ᵐ[D.measure] u) :
    (∫ x, ‖u x‖ ^ 2 ∂D.measure) = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private lemma scaleHarmonic {D : Disk m} {u : E m → E k} (hu : D.IsHarmonic u) (c : ℝ) :
    D.IsHarmonic (c • u) ∧ jacobian (c • u) = c • jacobian u := by
  have hs (f : E m → ℝ) (i : Fin m) : partialD (c • f) i = c • partialD f i := by
    funext x
    rw [partialD, fderiv_const_smul_field]
    rfl
  refine ⟨⟨hu.1.const_smul c, ?_⟩, ?_⟩
  · intro x hx j
    change ∑ i, partialD (partialD (c • fun y => u y j) i) i x = 0
    simp only [hs, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.2 x hx j, mul_zero]
  · funext x
    ext i j
    simp only [jacobian, partialD, fderiv_const_smul_field]
    rfl

private lemma testBound {D : Disk m} {φ : E m → E k} (h : D.IsTest φ) :
    ∀ x ∈ D.domain, ‖jacobian φ x‖ ≤ ⨆ z : D.domain, ‖jacobian φ z‖ := by
  have hc : Continuous (jacobian φ) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (h.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  intro x hx
  apply le_ciSup (f := fun z : D.domain => ‖jacobian φ z‖) _ (⟨x,hx⟩ : D.domain)
  apply ((isCompact_closedBall D.center D.radius).bddAbove_image hc.norm.continuousOn).mono
  rintro _ ⟨z,rfl⟩
  exact ⟨z,ball_subset_closedBall z.property,rfl⟩

private lemma scaledApprox (D : Disk m) (hD : D.center = 0)
    (k : ℕ) {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
    ∃ e : ℝ, 0 < e ∧ ∀ d : ℝ, 0 < d → d ≤ e → ∀ g : D.Pair k, g ∈ D.W12 k →
      (∫ x, ‖g.snd x‖ ^ 2 ∂D.measure) ≤ C*d →
      (∀ φ : E m → E k, D.IsTest φ → ∀ K : ℝ, 0 ≤ K →
        (∀ x ∈ D.domain, ‖jacobian φ x‖ ≤ K) →
        |∫ x, ⟪g.snd x, jacobian φ x⟫_ℝ ∂D.measure| ≤ C*d*K) →
      ∃ u : E m → E k, D.IsHarmonic u ∧
        ∃ w : D.Pair k, w.fst =ᵐ[D.measure] u ∧ w.snd =ᵐ[D.measure] jacobian u ∧
          ‖w.snd‖^2 ≤ C*d ∧ ‖g.fst - w.fst‖^2 ≤ τ*d := by
  obtain ⟨ε,hε,ha⟩ := HarmonicApprox.approximation k D hD C hC τ hτ
  refine ⟨(ε/C)^2, by positivity, ?_⟩
  intro d hd hde g hg he hr
  let r := Real.sqrt d
  have rp : 0 < r := Real.sqrt_pos.mpr hd
  have r2 : r^2 = d := Real.sq_sqrt hd.le
  have re : r*C ≤ ε := (le_div_iff₀ hC).mp
    ((Real.sqrt_le_sqrt hde).trans (Real.sqrt_sq (by positivity : 0 ≤ ε/C)).le)
  obtain ⟨S,hS,_⟩ := closedGraph D k (D.W12 k) (.inl rfl)
  rw [← hS] at hg
  have hv : r⁻¹ • g ∈ D.W12 k := by rw [← hS]; exact S.smul_mem _ hg
  have hE : ‖(r⁻¹ • g).snd‖^2 ≤ C := by
    change ‖r⁻¹ • g.snd‖^2 ≤ C
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr rp), mul_pow, inv_pow,
      r2, inv_mul_le_iff₀ hd, mul_comm d]
    rwa [l2sq g.snd EventuallyEq.rfl] at he
  have hR : ∀ φ : E m → E k, D.IsTest φ →
      |∫ x, ⟪jacobian φ x, (r⁻¹ • g).snd x⟫_ℝ ∂D.measure| ≤
        ε * ⨆ x : D.domain, ‖jacobian φ x‖ := by
    intro φ hφ
    let K := ⨆ x : D.domain, ‖jacobian φ x‖
    have hk : 0 ≤ K := (norm_nonneg _).trans (testBound hφ D.center (mem_ball_self D.radius_pos))
    have eq : (∫ x, ⟪jacobian φ x, (r⁻¹ • g).snd x⟫_ℝ ∂D.measure) =
        r⁻¹ * ∫ x, ⟪g.snd x, jacobian φ x⟫_ℝ ∂D.measure := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul r⁻¹ g.snd] with x hx
      change ⟪jacobian φ x, (r⁻¹ • g.snd) x⟫_ℝ = _
      rw [hx, Pi.smul_apply, real_inner_smul_right, real_inner_comm]
    rw [eq, abs_mul, abs_of_pos (inv_pos.mpr rp), inv_mul_le_iff₀ rp]
    exact (hr φ hφ K hk (testBound hφ)).trans (calc
      C*d*K = r*(r*C*K) := by rw [← r2]; ring
      _ ≤ _ := by gcongr)
  obtain ⟨v,_,⟨u,hu,hf,hj⟩,he',ht⟩ := ha _ hv hE hR
  obtain ⟨hs,hsj⟩ := scaleHarmonic hu r
  refine ⟨r • u,hs,r • v,(Lp.coeFn_smul r v.fst).trans (hf.const_smul r),?_,?_,?_⟩
  · rw [hsj]
    exact (Lp.coeFn_smul r v.snd).trans (hj.const_smul r)
  · change ‖r • v.snd‖^2 ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos rp, mul_pow,r2,mul_comm]
    gcongr
  · have eq : g.fst - (r • v).fst = r • ((r⁻¹ • g).fst - v.fst) := by
      change g.fst - r • v.fst = r • (r⁻¹ • g.fst - v.fst)
      rw [smul_sub, smul_inv_smul₀ rp.ne']
    rw [eq,norm_smul, Real.norm_eq_abs, abs_of_pos rp, mul_pow,r2,mul_comm]
    gcongr

section Geometry
variable {P : G N m} (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
  (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m))

private lemma project_add (z : planeSubspace P) (w : ↥(planeSubspace P)ᗮ) :
    P.val (z.val + w.val) = z.val := by
  rw [plane_projection, Submodule.starProjection_apply]
  simp only [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal w.property, add_zero]

private lemma graphPlane (L : E m →L[ℝ] E (N-m)) :
    ∃ R : G N m, (planeSubspace R : Set (E N)) =
      Set.range (fun y : E m => (I y).val + (J.symm (L y)).val) := by
  let A : E m →ₗ[ℝ] E N := (planeSubspace P).subtype.comp I.toLinearEquiv.toLinearMap +
    (planeSubspace P)ᗮ.subtype.comp (J.symm.toLinearEquiv.toLinearMap.comp L.toLinearMap)
  have hinj : Function.Injective A := by
    intro x y h
    have he := congrArg P.val h
    change P.val ((I x).val + (J.symm (L x)).val) =
      P.val ((I y).val + (J.symm (L y)).val) at he
    rw [project_add,project_add] at he
    exact I.injective (Subtype.ext he)
  obtain ⟨R,hR⟩ := plane_exists A.range
    ((LinearMap.finrank_range_of_inj hinj).trans (finrank_euclideanSpace_fin (𝕜 := ℝ)))
  exact ⟨R, by rw [hR]; rfl⟩

private lemma project_ball {q : E N} (hq : P.val q = 0) {r : ℝ} {x : E N}
    (hx : x ∈ ball q r) : ‖P.val x‖ < r := by
  rw [← sub_zero (P.val x), ← hq, ← map_sub, plane_projection]
  exact (Submodule.norm_starProjection_apply_le _ _).trans_lt (by
    rwa [mem_ball,dist_eq_norm] at hx)

private lemma compare_plane {L : E m →L[ℝ] E (N-m)} {R : G N m}
    (hR : (planeSubspace R : Set (E N)) =
      Set.range (fun y : E m => (I y).val + (J.symm (L y)).val))
    (x q : E N) (y : E m) :
    ‖perpProj R (x-q)‖ ≤ ‖x-q-((I y).val + (J.symm (L y)).val)‖ := by
  let z := (I y).val + (J.symm (L y)).val
  have hz : z ∈ planeSubspace R := by
    change z ∈ (planeSubspace R : Set (E N))
    rw [hR]
    exact ⟨y,rfl⟩
  have he : perpProj R z = 0 := by
    rw [perpProj, sub_apply, one_apply_eq_self, plane_projection,
      Submodule.starProjection_eq_self_iff.mpr hz, sub_self]
  have hb := Submodule.norm_starProjection_apply_le (planeSubspace R)ᗮ (x-q-z)
  rw [← plane_perp_projection, map_sub, he, sub_zero] at hb
  exact hb

private lemma graph_cover {q : E N} (hq : P.val q = 0) {r : ℝ}
    {f : planeSubspace P → ↥(planeSubspace P)ᗮ} {S : Set (E N)}
    (hs : S ⊆ (fun z : planeSubspace P => z.val + (f z).val) '' planeDisk P (1/128)) :
    ball q r ∩ S ⊆ (fun y => (I y).val + (f (I y)).val) '' ball (0 : E m) r := by
  rintro x ⟨hx,h⟩
  obtain ⟨z,_,rfl⟩ := hs h
  have hz := project_ball hq hx
  rw [project_add] at hz
  exact ⟨I.symm z, by simpa [mem_ball] using hz, by simp⟩

end Geometry

private lemma graph_integral {g : E m → E N} (hg : LipschitzWith 2 g)
    {r : ℝ} {S : Set (E N)} (hs : S ⊆ g '' ball 0 r)
    {p : E N → ℝ} (hp : Continuous p) (hn : ∀ x, 0 ≤ p x) :
    Integrable p ((H m).restrict S) ∧
    (∫ x in S, p x ∂H m) ≤ 2^m * ∫ y in ball 0 r, p (g y) ∂euclideanVolume m := by
  let μ := (euclideanVolume m).restrict (ball 0 r)
  have hm : (H m).restrict S ≤ (2^m : ℝ≥0∞) • μ.map g := by
    apply Measure.le_iff.mpr
    intro s h
    rw [Measure.restrict_apply h, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hg.continuous.measurable h, show μ = _ from rfl,
      Measure.restrict_apply (hg.continuous.measurable h)]
    have hi : s ∩ S ⊆ g '' (g ⁻¹' s ∩ ball 0 r) := by
      rintro x ⟨hx,hx'⟩
      obtain ⟨y,hy,rfl⟩ := hs hx'
      exact ⟨y,⟨hx,hy⟩,rfl⟩
    refine (measure_mono hi).trans ?_
    simpa only [H_eq_euclideanVolume, ENNReal.rpow_natCast, ENNReal.coe_ofNat] using
      H_image_le_lipschitz (hg.lipschitzOnWith (s := g ⁻¹' s ∩ ball 0 r)) (Nat.cast_nonneg m)
  have hi : Integrable p (μ.map g) :=
    (integrable_map_measure hp.aestronglyMeasurable hg.continuous.aemeasurable).mpr
      (((hp.comp hg.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall)
  have hi' := hi.smul_measure (c := (2:ℝ≥0∞)^m) (by finiteness)
  refine ⟨hi'.mono_measure hm, (integral_mono_measure hm (Eventually.of_forall hn) hi').trans_eq ?_⟩
  rw [integral_smul_measure, integral_map hg.continuous.aemeasurable hp.aestronglyMeasurable,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul]

private lemma split_height {g : E m → E N} (hg : LipschitzWith 2 g)
    {r B M : ℝ} {q : E N} {A S : Set (E N)} (hA : MeasurableSet A) (hs : MeasurableSet S)
    (hc : ball q r ∩ S ⊆ g '' ball 0 r)
    (hm : H m (A \ S) ≤ ENNReal.ofReal M)
    {p : E N → ℝ} (hp : Continuous p) (hn : ∀ x, 0 ≤ p x)
    (hb : 0 ≤ B) (hM : 0 ≤ M) (hd : ∀ x ∈ ball q r ∩ A, p x ≤ B) :
    (∫ x in ball q r ∩ A, p x ∂H m) ≤
      2^m * (∫ y in ball 0 r, p (g y) ∂euclideanVolume m) + M * B := by
  let T := ball q r ∩ (A \ S)
  have ht : MeasurableSet T := measurableSet_ball.inter (hA.diff hs)
  have htm : H m T ≤ ENNReal.ofReal M :=
    (measure_mono (inter_subset_right (s := ball q r))).trans hm
  have : IsFiniteMeasure ((H m).restrict T) :=
    isFiniteMeasure_restrict.mpr (htm.trans_lt ENNReal.ofReal_lt_top).ne
  have hle : p ≤ᵐ[(H m).restrict T] fun _ => B := by
    filter_upwards [ae_restrict_mem ht] with x hx
    exact hd x ⟨hx.1,hx.2.1⟩
  have hi : Integrable p ((H m).restrict T) := by
    refine (integrable_const B).mono' hp.aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (hn x)]
  have hbad : (∫ x in T, p x ∂H m) ≤ M * B := by
    refine (integral_mono_ae hi (integrable_const B) hle).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top htm).trans_eq (ENNReal.toReal_ofReal hM)) hb
  obtain ⟨hi',hgood⟩ := graph_integral hg hc hp hn
  have sub : ball q r ∩ A ⊆ (ball q r ∩ S) ∪ T := by unfold T; grind
  have hmeas := (Measure.restrict_mono sub (le_refl (H (X := E N) m))).trans
    (Measure.restrict_union_le _ _)
  refine (integral_mono_measure hmeas (Eventually.of_forall hn) (hi'.add_measure hi)).trans ?_
  rw [integral_add_measure hi' hi]
  exact add_le_add hgood hbad

private lemma l2_center {D : Disk m} {g w : Lp (E k) 2 D.measure}
    {β τ d : ℝ} (hβ : 0 < β) (hg : ∀ᵐ x ∂D.measure, ‖g x‖ ≤ β)
    (he : ‖g-w‖^2 ≤ τ*d) :
    ‖w‖ ≤ (Real.sqrt (D.measure.real univ) + 1) * (β + Real.sqrt (τ*d)) := by
  have : IsFiniteMeasure D.measure := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h : ‖g‖^2 ≤ (Real.sqrt (D.measure.real univ) * β)^2 := by
    rw [← l2sq g EventuallyEq.rfl,mul_pow,Real.sq_sqrt measureReal_nonneg]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg ‖g x‖)
      (integrable_const (β^2)) ?_).trans_eq ?_
    · filter_upwards [hg] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    · rw [integral_const,smul_eq_mul]
  have h1 := le_of_sq_le_sq h (by positivity)
  have h2 := Real.le_sqrt_of_sq_le he
  have h3 := norm_sub_le g (g-w)
  rw [sub_sub_cancel] at h3
  nlinarith [mul_nonneg (Real.sqrt_nonneg (D.measure.real univ)) (Real.sqrt_nonneg (τ*d))]

private def taylorCost (m : ℕ) (c : ℝ) : ℝ :=
  (A056.ω m).toReal * 4^m * (2 * (c*4^2)^2)

private lemma integrate_good {D : Disk m} (hD : D.center = 0)
    {η τ c d : ℝ} (he : 0 < η) (hr : 4*η < D.radius) (hd : 0 < d)
    {p e : E m → ℝ} (hn : ∀ y, 0 ≤ p y) (hne : ∀ y, 0 ≤ e y)
    (hi : Integrable e D.measure) (ht : (∫ y, e y ∂D.measure) ≤ τ*d)
    (hp : ∀ y ∈ ball (0 : E m) (4*η), p y ≤ 2*e y + 2*(c*(4*η)^2*Real.sqrt d)^2) :
    (∫ y in ball 0 (4*η), p y ∂euclideanVolume m) ≤
      2*(τ*d) + taylorCost m c * η^(m+4)*d := by
  let s := ball (0 : E m) (4*η)
  let μ := (euclideanVolume m).restrict s
  have hμ : μ ≤ D.measure := by
    unfold Disk.measure Disk.domain
    rw [hD]
    exact Measure.restrict_mono (ball_subset_ball hr.le) le_rfl
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvol : μ.real univ = (A056.ω m).toReal * (4*η)^m := by
    rw [Measure.real, show μ = (euclideanVolume m).restrict s from rfl,
      Measure.restrict_apply_univ, ← lebesgueVolume_apply, lebesgueVolume_ball _ (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  let b := 2*(c*(4*η)^2*Real.sqrt d)^2
  have h' : p ≤ᵐ[μ] fun y => 2*e y + b := by
    filter_upwards [ae_restrict_mem (show MeasurableSet s from measurableSet_ball)] with y hy
    exact hp y hy
  have h2 := (hi.mono_measure hμ).const_mul (2:ℝ)
  refine (integral_mono_of_nonneg (Eventually.of_forall hn)
    (h2.add (integrable_const b)) h').trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h2 (integrable_const b),integral_const_mul,integral_const,smul_eq_mul,hvol]
  apply add_le_add (mul_le_mul_of_nonneg_left
    ((integral_mono_measure hμ (Eventually.of_forall hne) hi).trans ht) (by norm_num))
  unfold b taylorCost
  rw [mul_pow _ (Real.sqrt d), Real.sq_sqrt hd.le, pow_add, mul_pow]
  exact le_of_eq (by ring)

private def badCost (a b : ℝ) := 3 * (1 + 2*a^2 + b^2)

private lemma square_bad {a b β τ d η x : ℝ} (hx : 0 ≤ x) (ht : 0 < τ) (hd : 0 < d)
    (h : x ≤ β + a*(β+Real.sqrt (τ*d)) + b*η*Real.sqrt d) :
    x^2 ≤ badCost a b * (β^2 + τ*d + η^2*d) := by
  let z := a*(β+Real.sqrt (τ*d))
  let w := b*η*Real.sqrt d
  have hz : z^2 ≤ 2*a^2*(β^2 + τ*d) := by
    unfold z
    rw [mul_pow, mul_comm 2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [sq_nonneg (β-Real.sqrt (τ*d)),Real.sq_sqrt (show 0 ≤ τ*d by positivity)]
  have hw : w^2 = b^2*(η^2*d) := by
    unfold w
    rw [mul_pow,Real.sq_sqrt hd.le,mul_pow,mul_assoc]
  calc
    x^2 ≤ (β+z+w)^2 := pow_le_pow_left₀ hx h _
    _ ≤ 3*(β^2+z^2+w^2) := by
      nlinarith [sq_nonneg (β-z),sq_nonneg (β-w),sq_nonneg (z-w)]
    _ ≤ _ := by
      rw [hw]
      unfold badCost
      have h1 : 0 ≤ η^2*d := by positivity
      have h2 : 0 ≤ τ*d := by positivity
      nlinarith [mul_nonneg (sq_nonneg a) h1,
        mul_nonneg (sq_nonneg b) (add_nonneg (sq_nonneg β) h2)]

private def totalCost (m : ℕ) (C a b c : ℝ) :=
  (2:ℝ)^m*(2+taylorCost m c) + 2*C*badCost a (4*m*b)

private lemma assemble (m : ℕ) {C a b c d τ β η : ℝ} (hC : 0 < C)
    (hd : 0 < d) (ht : 0 < τ) (he : 0 < η) :
    2^m*(2*(τ*d) + taylorCost m c*η^(m+4)*d) +
      (2*C*d)*(badCost a (4*m*b)*(β^2+τ*d+η^2*d)) ≤
    totalCost m C a b c*d*(τ+η^(m+4)+β^2+τ*d+η^2*d) := by
  let s := τ+η^(m+4)+β^2+τ*d+η^2*d
  have h1 : τ ≤ s := by unfold s; linarith [sq_nonneg β, show 0 ≤ η^(m+4) by positivity, show 0 ≤ τ*d by positivity,show 0 ≤ η^2*d by positivity]
  have h2 : η^(m+4) ≤ s := by unfold s; linarith [sq_nonneg β, show 0 ≤ τ*d by positivity, show 0 ≤ η^2*d by positivity]
  have h3 : β^2+τ*d+η^2*d ≤ s := by unfold s; linarith [show 0 ≤ η^(m+4) by positivity]
  have hc : 0 ≤ taylorCost m c := by unfold taylorCost; positivity
  have hb : 0 ≤ badCost a (4*m*b) := by unfold badCost; positivity
  calc
    _ ≤ 2^m*(2*(s*d) + taylorCost m c*s*d) + (2*C*d)*(badCost a (4*m*b)*s) := by
      gcongr
    _ = _ := by unfold totalCost s; ring

private lemma height_estimate (P : G N m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
    (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m))
    {f : planeSubspace P → ↥(planeSubspace P)ᗮ} (hf : LipschitzWith 1 f)
    {A S : Set (E N)} (ha : MeasurableSet A) (hs : MeasurableSet S)
    (hsub : S ⊆ (fun z : planeSubspace P => z.val + (f z).val) '' planeDisk P (1/128))
    {C a b c d τ β η : ℝ} (hC : 0 < C) (hd : 0 < d) (ht : 0 < τ) (he : 0 < η)
    (hm : H m (A \ S) ≤ ENNReal.ofReal (2*C*d))
    (hβ : ∀ x ∈ A, ‖x - P.val x‖ ≤ β)
    {D : Disk m} (hD : D.center = 0) (hr : 4*η < D.radius)
    {u : E m → E (N-m)}
    (hi : Integrable (fun x => ‖J (f (I x)) - u x‖^2) D.measure)
    (hu : (∫ x, ‖J (f (I x)) - u x‖^2 ∂D.measure) ≤ τ*d)
    (hq : ‖u 0‖ ≤ a*(β + Real.sqrt (τ*d)))
    (hl : ‖fderiv ℝ u 0‖ ≤ m*(b*Real.sqrt d))
    (htay : ∀ y ∈ ball (0 : E m) (4*η),
      ‖u y-u 0-fderiv ℝ u 0 y‖ ≤ c*(4*η)^2*Real.sqrt d)
    {R : G N m} (hR : (planeSubspace R : Set (E N)) =
      Set.range (fun y : E m => (I y).val + (J.symm (fderiv ℝ u 0 y)).val)) :
    let q := (J.symm (u 0)).val
    (∫ x in ball q (4*η) ∩ A, ‖perpProj R (x-q)‖^2 ∂H m) ≤
      totalCost m C a b c*d*(τ+η^(m+4)+β^2+τ*d+η^2*d) := by
  intro q
  let L := fderiv ℝ u 0
  let g (y : E m) := (I y).val + (f (I y)).val
  let p (x : E N) := ‖perpProj R (x-q)‖^2
  have hp : Continuous p := by unfold p; fun_prop
  have hn (x) : 0 ≤ p x := sq_nonneg _
  have hg : LipschitzWith 2 g := by
    have h1 : LipschitzWith 1 (fun z : planeSubspace P => (z : E N)) :=
      isometry_subtype_coe.lipschitzWith
    have h2 : LipschitzWith 1 (fun z : planeSubspace P => (f z : E N)) :=
      (isometry_subtype_coe.lipschitzWith.comp hf).weaken (by simp)
    exact ((h1.add h2).comp I.isometry.lipschitzWith).weaken (by norm_num)
  have h0 : P.val q = 0 := by simpa [q] using project_add (P := P) 0 (J.symm (u 0))
  have hq' : ‖q‖ = ‖u 0‖ := J.symm.norm_map _
  have hb : ∀ x ∈ ball q (4*η) ∩ A,
      p x ≤ badCost a (4*m*b)*(β^2+τ*d+η^2*d) := by
    intro x hx
    let y := I.symm ⟨P.val x, x,rfl⟩
    have hy : (I y).val = P.val x := by simp [y]
    have hy' : ‖y‖ ≤ 4*η := by
      rw [← I.norm_map y, ← Submodule.norm_coe, hy]
      exact (project_ball h0 hx.1).le
    apply square_bad (norm_nonneg _) ht hd
    refine (compare_plane I J hR x q y).trans ?_
    rw [hy,show x-q-(P.val x+(J.symm (L y)).val) =
      (x-P.val x)-q-(J.symm (L y)).val by abel]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hβ x hx.2) (hq'.le.trans hq))) ?_)
    rw [Submodule.norm_coe,J.symm.norm_map]
    exact (L.le_of_opNorm_le hl y).trans ((mul_le_mul_of_nonneg_left hy'
      (by exact (norm_nonneg _).trans hl)).trans_eq (by ring))
  refine (split_height hg ha hs (graph_cover I h0 hsub) hm hp hn
    (by unfold badCost; positivity) (by positivity) hb).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl) (assemble m (a := a) (b := b) (c := c) hC hd ht he)
  refine integrate_good hD he hr hd (fun y => hn (g y)) (fun _ => sq_nonneg _) hi hu ?_
  intro y hy
  have hdist : ‖perpProj R (g y-q)‖ ≤ ‖J (f (I y))-u y‖ + c*(4*η)^2*Real.sqrt d := by
    refine (compare_plane I J hR (g y) q y).trans ?_
    have eq : g y-q-((I y).val+(J.symm (L y)).val) =
        (J.symm ((J (f (I y))-u y)+(u y-u 0-L y))).val := by
      simp only [g,q,map_add,map_sub,LinearIsometryEquiv.symm_apply_apply,
        Submodule.coe_add,Submodule.coe_sub]
      abel
    rw [eq,Submodule.norm_coe,J.symm.norm_map]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (htay y hy))
  refine (pow_le_pow_left₀ (norm_nonneg _) hdist 2).trans ?_
  nlinarith [sq_nonneg (‖J (f (I y))-u y‖ - c*(4*η)^2*Real.sqrt d)]

theorem affineHeightDecay_conditional (residual : GraphResidualSpec.graphResidual) :
    AffineHeightDecaySpec.affineHeightDecay := by
  intro N m hm l hl hl'
  let D : Disk m := ⟨hm,0,(1/128)/4,by norm_num⟩
  have hD : D.center = 0 := rfl
  obtain ⟨t,C,ht,hC,hres⟩ := residual (N := N) (m := m) l hl hl'
  obtain ⟨K,hK,hint⟩ := HarmonicKernel.interiorBounds m (N-m) D.radius D.radius_pos
  obtain ⟨T,hT,htay⟩ := HarmonicApprox.estimates (N-m) D hD
  let a := K * (Real.sqrt (D.measure.real univ) + 1)
  let b := K * Real.sqrt C
  let c := T * Real.sqrt C
  let Z := max (max C a) (max b (totalCost m C a b c))
  have cz : C ≤ Z := (le_max_left _ _).trans (le_max_left _ _)
  have az : a ≤ Z := (le_max_right _ _).trans (le_max_left _ _)
  have bz : b ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have tz : totalCost m C a b c ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨t,Z,ht,hC.trans_le cz,?_⟩
  intro β τ hβ hβ' hτ
  obtain ⟨e,he,hg⟩ := hres β hβ hβ'
  obtain ⟨δ,hδ,hs⟩ := scaledApprox D hD (N-m) hC hτ
  refine ⟨min e δ,lt_min he hδ,?_⟩
  intro P V F hv hF hpos d
  obtain ⟨hm',hn,_,hv',h0,hcur,hMass,hbound,htilt⟩ := hv
  have hle := ENNReal.ofReal_le_ofReal (min_le_left e δ)
  have hunit : V.UnitScale P F e :=
    ⟨hm',hn,he.le,hv',h0,hcur,hMass.trans (add_le_add le_rfl hle),hbound.trans hle,htilt.trans hle⟩
  have hfin : V.tilt P 0 1 ≠ ⊤ := (htilt.trans_lt ENNReal.ofReal_lt_top).ne
  have hd : 0 < d := ENNReal.toReal_pos hpos.ne' hfin
  have hd' : d ≤ δ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (htilt.trans (ENNReal.ofReal_le_ofReal (min_le_right e δ)))).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  obtain ⟨hμ,_,hheight,hmeas,f,hf,hfβ,_,hsub,hbad,hpair⟩ := hg P V F hunit hF
  refine ⟨f,hf,hfβ,hsub,hbad.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal cz) _),?_⟩
  intro I J
  obtain ⟨g,hg',hgf,_,hge,hgr⟩ := hpair hm I J
  obtain ⟨u,hu,w,hw,hj,he',herr⟩ := hs d hd hd' g hg' hge hgr
  have mu : MemLp u 2 D.measure := (Lp.memLp w.fst).ae_eq hw
  have mj : MemLp (jacobian u) 2 D.measure := (Lp.memLp w.snd).ae_eq hj
  have en := (l2sq w.snd hj).le.trans he'
  have err : (g.fst - w.fst : Lp (E (N-m)) 2 D.measure) =ᵐ[D.measure]
      fun y => J (f (I y)) - u y :=
    (Lp.coeFn_sub g.fst w.fst).trans (hgf.sub hw)
  have he2 := (l2sq (g.fst-w.fst) err).le.trans herr
  have hi : Integrable (fun y => ‖J (f (I y)) - u y‖^2) D.measure := by
    have hmem := (Lp.memLp (g.fst-w.fst)).ae_eq err
    exact ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)
  have hcenter := l2_center (g := g.fst) (w := w.fst) hβ (by
    filter_upwards [hgf] with x hx
    rw [hx,J.norm_map]
    exact hfβ _) herr
  have hr := D.radius_pos
  obtain ⟨hc,hj0⟩ := hint D rfl u hu 0 (by rw [hD]; exact mem_ball_self (by positivity))
  have hq : ‖u 0‖ ≤ a * (β + Real.sqrt (τ*d)) := by
    specialize hc mu
    rw [l2sq w.fst hw,Real.sqrt_sq (norm_nonneg _)] at hc
    unfold a
    rw [mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hcenter hK.le)
  have henergy : Real.sqrt (∫ x, ‖jacobian u x‖^2 ∂D.measure) ≤ Real.sqrt C * Real.sqrt d :=
    (Real.sqrt_le_sqrt en).trans_eq (Real.sqrt_mul hC.le _)
  have hjac : ‖jacobian u 0‖ ≤ b * Real.sqrt d := by
    unfold b
    rw [mul_assoc]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((hj0 mj).trans (mul_le_mul_of_nonneg_left henergy hK.le))
  have hop : ‖fderiv ℝ u 0‖ ≤ m * (b * Real.sqrt d) :=
    opBound _ ((norm_nonneg _).trans hjac) (fun i =>
      (PiLp.norm_apply_le (jacobian u 0) i).trans hjac)
  obtain ⟨R,hR⟩ := graphPlane I J (fderiv ℝ u 0)
  refine ⟨u,hu,mu,mj,en.trans (mul_le_mul_of_nonneg_right cz hd.le),he2,?_⟩
  intro q
  have hqn : ‖q‖ = ‖u 0‖ := J.symm.norm_map _
  refine ⟨hqn.le.trans (hq.trans (mul_le_mul_of_nonneg_right az (by positivity))),
    hjac.trans (mul_le_mul_of_nonneg_right bz (by positivity)),R,hR,?_⟩
  intro η hη hη' hqη
  change η < D.radius / 32 at hη'
  have hsmall : 4*η < D.radius/4 := by linarith
  have htaylor (y : E m) (hy : y ∈ ball (0 : E m) (4*η)) :
      ‖u y-u 0-fderiv ℝ u 0 y‖ ≤ c*(4*η)^2*Real.sqrt d := by
    refine ((htay u hu).2 mj _ (by positivity) hsmall y hy).trans ?_
    unfold c
    exact (mul_le_mul_of_nonneg_left henergy (show 0 ≤ T*(4*η)^2 by positivity)).trans_eq (by ring)
  have hb : H m ((V.relativeSupport ∩ ball 0 (1/128)) \ V.goodTiltSet P t) ≤
      ENNReal.ofReal (2*C*d) := by
    refine ((le_add_of_nonneg_right zero_le).trans hbad).trans ?_
    refine (mul_le_mul_right (add_le_add le_rfl hF) (ENNReal.ofReal C)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, show ENNReal.ofReal d = V.tilt P 0 1 from ENNReal.ofReal_toReal hfin]
    ring
  have hA : MeasurableSet (V.relativeSupport ∩ ball 0 (1/128)) :=
    (V.property.1.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
      Measure.isClosed_support.measurableSet).inter measurableSet_ball
  have hf1 : LipschitzWith 1 f := hf.weaken (by
    rw [← Real.toNNReal_one]; exact Real.toNNReal_mono hl'.le)
  have sub : ball q (4*η) ⊆ ball (0 : E N) (1/128) := by
    intro x hx
    rw [mem_ball,dist_zero_right]
    rw [mem_ball,dist_eq_norm] at hx
    have hsum := norm_add_le (x-q) q
    rw [sub_add_cancel] at hsum
    change η < (1/128)/4/32 at hη'
    linarith
  rw [← Measure.restrict_restrict_of_subset sub,hμ,Measure.restrict_restrict measurableSet_ball]
  refine (height_estimate P I J hf1 hA hmeas hsub hC hd hτ hη hb hheight hD
    (hsmall.trans (by linarith only [hr])) hi he2 hq hop htaylor hR).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tz hd.le) (by positivity)

end A056.Varifold

theorem _root_.«A056».«Varifold».«affineHeightDecay» : _root_.«A056».«Varifold».«AffineHeightDecaySpec».«affineHeightDecay» :=
  @_root_.«A056».«Varifold».«affineHeightDecay_conditional» (@_root_.«A056».«Varifold».«graphResidual»)
