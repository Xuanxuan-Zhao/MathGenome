import MathGenome.Internal.LinearPDE.P201.Elliptic.StrongMaximum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC04_05
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Extrinsic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD03_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanValue

noncomputable section
open MeasureTheory Metric Set
open Specs.IndexGeometry.GEO12.MeanValue
namespace IndexGeometry.GEO12.HarmonicDisk

/-- A local mean value bound only at scales controlled by the center density. -/
def LocalEstimate (f : Plane → ℝ) (c : Plane) (r T : ℝ) : Prop :=
  ∀ z s, 0 < s → ball z s ⊆ ball c r →
    (∀ y ∈ ball z s, f y ≤ 4 * f z) → s^2 * f z ≤ 1 → s^2 * f z ≤ T

private lemma scaleBound {d b T : ℝ} (hd : 0 < d) (hb : 0 < b) (ht : T < 1)
    (h : ∀ s : ℝ, 0 < s → s ≤ d → s^2 * b ≤ 1 → s^2 * b ≤ T) :
    d^2 * b ≤ T := by
  apply h d hd le_rfl
  by_contra! hlarge
  let s := Real.sqrt (1 / b)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = 1 / b := Real.sq_sqrt (by positivity)
  have hsd : s ≤ d := by
    have : s^2 < d^2 := he.trans_lt ((div_lt_iff₀ hb).mpr hlarge)
    nlinarith
  have hone : s^2 * b = 1 := by rw [he, div_mul_cancel₀ _ hb.ne']
  exact ht.not_ge (hone ▸ h s hs hsd hone.le : 1 ≤ T)

theorem weightedBound {f : Plane → ℝ} {c x : Plane} {r R T : ℝ}
    (hc : ContinuousOn f (ball c r)) (hn : ∀ y ∈ ball c r, 0 ≤ f y)
    (hR : 0 < R) (hi : closedBall x R ⊆ ball c r)
    (ht : T < 1) (ht0 : 0 ≤ T) (hl : LocalEstimate f c r T) :
    R^2 * f x ≤ 4 * T := by
  let w := fun y => (R - dist y x)^2 * f y
  have hw : ContinuousOn w (closedBall x R) :=
    ((continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).pow 2).mul
      (hc.mono hi)
  have hx := mem_closedBall_self (x := x) hR.le
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall x R).exists_isMaxOn ⟨x, hx⟩ hw
  have hmax : R^2 * f x ≤ w z := by simpa [w] using hm hx
  apply hmax.trans
  by_cases hp : 0 < w z
  · let d := (R - dist z x) / 2
    have hd : 0 < d := by
      have hle := mem_closedBall.mp hz
      have hne : dist z x ≠ R := by
        intro he
        simp [w, he] at hp
      exact half_pos (sub_pos.mpr (lt_of_le_of_ne hle hne))
    have hb : 0 < f z := pos_of_mul_pos_right hp (sq_nonneg _)
    have loc (y : Plane) (hy : dist y z < d) : d ≤ R - dist y x := by
      unfold d at *
      linarith [dist_triangle y z x]
    have hs : d^2 * f z ≤ T := by
      apply scaleBound hd hb ht
      intro s hpos hsd hscale
      have inside (y) (hy : y ∈ ball z s) : y ∈ closedBall x R := by
        have := loc y ((mem_ball.mp hy).trans_le hsd)
        exact mem_closedBall.mpr (by linarith)
      refine hl z s hpos (fun y hy => hi (inside y hy)) ?_ hscale
      intro y hy
      have hy' := inside y hy
      have h1 := loc y ((mem_ball.mp hy).trans_le hsd)
      have h2 : d^2 * f y ≤ w y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le h1 2) (hn y (hi hy'))
      apply le_of_mul_le_mul_left _ (pow_pos hd 2)
      calc
        _ ≤ w z := h2.trans (hm hy')
        _ = _ := by unfold w d; ring
    calc
      w z = 4 * (d^2 * f z) := by unfold w d; ring
      _ ≤ _ := by gcongr
  · linarith

private lemma scaleIntegral (f : Plane → ℝ) (z : Plane) {s : ℝ} (hs : 0 < s) :
    s^2 * (∫ y in ball (0 : Plane) (1/2), f (z + s • y)) =
      ∫ y in ball z (s/2), f y := by
  let g := (ball z (s/2)).indicator f
  have eq : (ball (0 : Plane) (1/2)).indicator (fun y => f (z + s • y)) =
      fun y => g (z + s • y) := by
    funext y
    have iff : z + s • y ∈ ball z (s/2) ↔ y ∈ ball (0 : Plane) (1/2) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs, mem_ball, dist_zero_right, show s/2 = s * (1/2) by ring]
      exact mul_lt_mul_iff_right₀ hs
    simp only [g, indicator]
    split_ifs <;> tauto
  rw [← integral_indicator measurableSet_ball, eq,
    Measure.integral_comp_smul_of_nonneg volume (fun y => g (z + y)) s (hR := hs.le),
    integral_add_left_eq_self]
  simp only [Plane, Extrinsic.Ambient, finrank_euclideanSpace_fin, smul_eq_mul, g,
    integral_indicator measurableSet_ball]
  field_simp

abbrev IdCoeff := fun _ : Plane => ContinuousLinearMap.id ℝ Plane

private lemma flatBounds {B : ℝ} (hb : 1 ≤ B) :
    Bounds 0 B (fun _ => 1) IdCoeff := by
  refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const,
    Filter.Eventually.of_forall fun x => ?_⟩
  have hi := inv_le_one_of_one_le₀ hb
  refine ⟨hi, hb, ?_, fun ξ => ?_⟩
  · simpa [IdCoeff] using hb
  · simp only [IdCoeff, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) hi

def RescaledSubsolution (B : ℝ) (c : Plane) (r : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ z s, 0 < s → ball z s ⊆ ball c r →
    (∀ y ∈ ball z s, f y ≤ 4 * f z) → s^2 * f z ≤ 1 →
    Subsolution 0 B (fun _ => 1) IdCoeff (fun y => f (z + s • y))

theorem localFromMeanValue {B : ℝ} (hb : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : Plane) (r : ℝ) (f : Plane → ℝ),
    ContinuousOn f (ball c r) → (∀ y ∈ ball c r, 0 ≤ f y) →
    IntegrableOn f (ball c r) → RescaledSubsolution B c r f →
    LocalEstimate f c r (K * ∫ y in ball c r, f y) := by
  obtain ⟨C, hC, hm⟩ := Support.MeanValue.l1 B hb
  let K := C / (1/2 - 1/4 : ℝ)^4
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K, hk, ?_⟩
  intro c r f hc hn hi hw z s hs hsub h4 h1
  let v := fun y : Plane => f (z + s • y)
  have hv : ContinuousOn v (ball 0 1) := by
    apply hc.comp (f := fun y : Plane => z + s • y) (by fun_prop)
    intro y hy
    apply hsub
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs (by simpa [mem_ball] using hy)
  have hv' := hv.mono (closedBall_subset_ball (by norm_num : (1/2 : ℝ) < 1))
  have hint : IntegrableOn v (ball 0 (1/2)) :=
    (hv'.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hm' := hm 0 _ _ (flatBounds hb) B le_rfl v (hw z s hs hsub h4 h1)
    (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num) (by simpa using hint)
  have hz : f z ≤ K * ∫ y in ball (0 : Plane) (1/2), v y := by
    simpa [v, K] using hm'.2 (hv.mono (ball_subset_ball (by norm_num)))
      0 (mem_ball_self (by norm_num))
  have hmono : (∫ y in ball z (s/2), f y) ≤ ∫ y in ball c r, f y :=
    setIntegral_mono_set hi ((ae_restrict_mem measurableSet_ball).mono hn)
      (Filter.Eventually.of_forall (show ball z (s/2) ⊆ ball c r from
        (ball_subset_ball (by linarith : s/2 ≤ s)).trans hsub))
  apply (mul_le_mul_of_nonneg_left hz (sq_nonneg s)).trans
  rw [mul_left_comm, show s^2 * (∫ y in ball (0 : Plane) (1/2), v y) =
    ∫ y in ball z (s/2), f y from scaleIntegral f z hs]
  exact mul_le_mul_of_nonneg_left hmono hk.le

theorem scalarEstimate {B : ℝ} (hb : 1 ≤ B) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (c : Plane) (r : ℝ) (f : Plane → ℝ),
    0 < r → ContinuousOn f (ball c r) → (∀ y ∈ ball c r, 0 ≤ f y) →
    IntegrableOn f (ball c r) → RescaledSubsolution B c r f →
    (∫ y in ball c r, f y) < ε →
    ∀ x ∈ ball c r, (r - dist x c) * Real.sqrt (2 * f x) ≤
      C * Real.sqrt (∫ y in ball c r, f y) := by
  obtain ⟨K, hk, hl⟩ := localFromMeanValue hb
  refine ⟨1 / K, Real.sqrt (32 * K), by positivity, by positivity, ?_⟩
  intro c r f _ hc hn hi hw he x hx
  let E := ∫ y in ball c r, f y
  have hen : 0 ≤ E := setIntegral_nonneg measurableSet_ball hn
  have ht : K * E < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hk).mp he
  let d := r - dist x c
  have hd : 0 < d := sub_pos.mpr (mem_ball.mp hx)
  have hsub : closedBall x (d / 2) ⊆ ball c r := by
    intro y hy
    have h := mem_closedBall.mp hy
    apply mem_ball.mpr
    unfold d at *
    linarith [dist_triangle y x c]
  have h := weightedBound hc hn (half_pos hd) hsub ht (mul_nonneg hk.le hen)
    (hl c r f hc hn hi hw)
  have hh : d^2 * (2 * f x) ≤ 32 * K * E := by
    change (d / 2)^2 * f x ≤ 4 * (K * E) at h
    linarith
  have hsq := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le,
    Real.sqrt_mul (by positivity : 0 ≤ 32 * K)] at hsq
  exact hsq

theorem density_nonneg {N : Manifold} (h : RiemannianMetric N) (u : Plane → N)
    (x : Plane) : 0 ≤ density h u x := by
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  by_cases he : partialMap u i x = 0
  · simp [he]
  exact (h.positive _ _ he).le

/-- The geometric input still needed to apply the scalar estimate. -/
def DiskBochner {N : Manifold} (h : RiemannianMetric N) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : Plane → N) c r ε, Small h u c r ε →
    ContinuousOn (density h u) (ball c r) ∧ RescaledSubsolution B c r (density h u)

theorem gradient_of_bochner {N : Manifold} (h : RiemannianMetric N) (hb : DiskBochner h) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (u : Plane → N) c r, Small h u c r ε →
      ∀ x ∈ ball c (r / 2), r * Real.sqrt (2 * density h u x) ≤
        C * Real.sqrt (∫ y in ball c r, density h u y) := by
  obtain ⟨B, hB, hgeom⟩ := hb
  obtain ⟨ε, C, he, hc, hscalar⟩ := scalarEstimate hB
  refine ⟨ε, 2*C, he, by positivity, ?_⟩
  intro u c r hu x hx
  obtain ⟨hcont, hw⟩ := hgeom u c r ε hu
  have hd := mem_ball.mp hx
  have hr := hu.1
  have ha := hscalar c r _ hr hcont (fun y _ => density_nonneg h u y) hu.2.2.2.1 hw
    hu.2.2.2.2 x (mem_ball.mpr (by linarith))
  linarith [mul_le_mul_of_nonneg_right hd.le (Real.sqrt_nonneg (2 * density h u x))]

end IndexGeometry.GEO12.HarmonicDisk

open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.GEO12.Extrinsic
namespace IndexGeometry.GEO12.HarmonicDisk

private lemma planeBound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Plane →L[ℝ] V) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i : Fin 2, ‖L (EuclideanSpace.single i 1)‖ ≤ A) : ‖L‖ ≤ 2*A := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  calc
    ‖L v‖ = ‖∑ i, (b.repr v) i • L (b i)‖ := by
      simp only [← map_smul, ← map_sum, b.sum_repr]
    _ ≤ ∑ i, ‖(b.repr v) i • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 2, ‖v‖ * A := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul ((PiLp.norm_apply_le (b.repr v) i).trans_eq (b.repr.norm_map v))
        (by simpa [b] using h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem embeddedBound {N : Manifold} (h : RiemannianMetric N) {n : ℕ} {e : N → Ambient n}
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    {D : ℝ} (hd : 0 < D)
    (hdv : ∀ x (v : Tangent N x), ‖mvfderiv N.model e x v‖ ≤ D * Real.sqrt (h.g x v v))
    (u : Plane → N) (x : Plane) (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u x) :
    ‖fderiv ℝ (e ∘ u) x‖ ≤ 2 * (D * Real.sqrt (2 * density h u x)) := by
  apply planeBound _ (by positivity)
  intro i
  have hcomp := mfderiv_comp x ((he (u x)).mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hcomp
  have heq : fderiv ℝ (e ∘ u) x (EuclideanSpace.single i 1) =
      mvfderiv N.model e (u x) (partialMap u i x) :=
    DFunLike.congr_fun hcomp (EuclideanSpace.single i 1)
  rw [heq]
  apply (hdv _ _).trans
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply Real.sqrt_le_sqrt
  unfold density
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  by_cases hz : partialMap u j x = 0
  · simp [hz]
  exact (h.positive _ _ hz).le


theorem scaledFirst {N : Manifold} [CompactSpace N] (h : RiemannianMetric N)
    (hb : DiskBochner h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (e : N → Ambient n),
    ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e →
    (∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x)) →
    ∀ θ : ℝ, θ < 1 → ∃ A : ℝ, 0 < A ∧
    ∀ (u : Plane → N) c r, Small h u c r ε →
    ∀ z ∈ ball (0 : Plane) θ,
      ‖iteratedFDeriv ℝ 1 (fun y : Plane => e (u (c + r • y))) z‖ ≤
      A * Real.sqrt (∫ y in ball c r, density h u y) := by
  obtain ⟨B, hB, hgeom⟩ := hb
  obtain ⟨ε, C, heps, hc, hscalar⟩ := scalarEstimate hB
  refine ⟨ε, heps, ?_⟩
  intro n e he hi θ ht
  obtain ⟨D, hd, hcmp⟩ := comparison N h n e he hi
  have ht' := sub_pos.mpr ht
  refine ⟨2*D*C/(1-θ), by positivity, ?_⟩
  intro u c r hu z hz
  have hr := hu.1
  let F := fun y : Plane => c + r • y
  have hdist : dist (F z) c < r * θ := by
    unfold F
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left (by simpa [mem_ball] using hz) hr
  have hx : F z ∈ ball c r := mem_ball.mpr (hdist.trans (mul_lt_of_lt_one_right hr ht))
  have hs := (hu.2.1 (F z) hx).contMDiffAt (isOpen_ball.mem_nhds hx)
  have hdif : DifferentiableAt ℝ (e ∘ u) (F z) :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((he _).comp _ hs).mdifferentiableAt (by simp))
  have hF : HasFDerivAt F (r • ContinuousLinearMap.id ℝ Plane) z :=
    ((hasFDerivAt_id z).const_smul r).const_add c
  obtain ⟨hcont, hw⟩ := hgeom u c r ε hu
  have ha := hscalar c r _ hr hcont (fun y _ => density_nonneg h u y) hu.2.2.2.1 hw
    hu.2.2.2.2 _ hx
  have hu' := embeddedBound h he hd (fun x v => (hcmp x v).1) u (F z) hs
  rw [norm_iteratedFDeriv_one]
  change ‖fderiv ℝ ((e ∘ u) ∘ F) z‖ ≤ _
  rw [fderiv_comp z hdif hF.differentiableAt, hF.fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_right hu' hr.le).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ ht']
  have hh := mul_le_mul_of_nonneg_right
    (show r * (1-θ) ≤ r - dist (F z) c by linarith)
    (Real.sqrt_nonneg (2 * density h u (F z)))
  linarith only [mul_le_mul_of_nonneg_left (hh.trans ha) hd.le]

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open scoped InnerProductSpace

private abbrev U := ball (0 : Plane) 1
private abbrev axis := EuclideanSpace.basisFun (Fin 2) ℝ
def dir (v : Plane → ℝ) (a : Plane) := fun x => fderiv ℝ v x a
def flatLap (v : Plane → ℝ) (x : Plane) :=
  ∑ i, dir (dir v (axis i)) (axis i) x

private lemma testInt {φ f g : Plane → ℝ} (ht : Test 0 φ) (hf : ContinuousOn f U)
    (hg : Continuous g) (hs : tsupport g ⊆ tsupport φ) :
    Integrable (fun x => f x * g x) := by
  have sub : Function.support (fun x => f x * g x) ⊆ tsupport φ := by
    intro x hx
    exact hs (subset_tsupport g (show g x ≠ 0 from fun h => hx (by simp [h])))
  exact (integrableOn_iff_integrable_of_support_subset sub).mp
    (((hf.mono ht.2.2).mul hg.continuousOn).integrableOn_compact ht.2.1)

private lemma smoothDir {v : Plane → ℝ} (h : ContDiffOn ℝ ∞ v U) (a : Plane) :
    ContDiffOn ℝ ∞ (dir v a) U :=
  (h.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const

private lemma ibp {v φ : Plane → ℝ} (hv : ContDiffOn ℝ ∞ v U) (ht : Test 0 φ) (a : Plane) :
    IntegrableOn (fun x => v x * dir φ a x) U ∧
    IntegrableOn (fun x => dir v a x * φ x) U ∧
    (∫ x in U, v x * dir φ a x) = -(∫ x in U, dir v a x * φ x) := by
  have hφ : Continuous (dir φ a) :=
    (ht.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := testInt ht hv.continuousOn hφ (tsupport_fderiv_apply_subset ℝ a)
  have h2 := testInt ht (smoothDir hv a).continuousOn ht.1.continuous Subset.rfl
  refine ⟨h1.integrableOn, h2.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [show dir φ a x = 0 from image_eq_zero_of_notMem_tsupport
          (fun hh => hx (ht.2.2 (tsupport_fderiv_apply_subset ℝ a hh))), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport
          (fun hh => hx (ht.2.2 hh)), mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := a) h2 h1
    (testInt ht hv.continuousOn ht.1.continuous Subset.rfl)
    (fun x hx => (hv.contDiffAt (isOpen_ball.mem_nhds (ht.2.2 hx))).differentiableAt (by simp))
    (fun x _ => ht.1.differentiable (by simp) x)

private lemma localLp {V : Type} [NormedAddCommGroup V] {f : Plane → V}
    (hf : ContinuousOn f U) {r : ℝ} (hr : r < 1) :
    MemLp f 2 (volume.restrict (ball 0 r)) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Plane) r).exists_bound_of_continuousOn
    (hf.mono (closedBall_subset_ball hr))
  letI : IsFiniteMeasure (volume.restrict (ball (0 : Plane) r)) := ⟨by simp [measure_ball_lt_top]⟩
  exact MemLp.of_bound ((hf.mono (ball_subset_ball hr.le)).aestronglyMeasurable
    measurableSet_ball) C ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
      hC x (ball_subset_closedBall hx))

private lemma innerDir (v φ : Plane → ℝ) (x : Plane) :
    ⟪gradient v x, gradient φ x⟫_ℝ =
      ∑ i, dir v (axis i) x * dir φ (axis i) x := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dir, ← inner_gradient_left, axis, EuclideanSpace.inner_basisFun_real,
    Real.inner_apply]

theorem subsolutionOfClassical {B : ℝ} {v : Plane → ℝ}
    (hv : ContDiffOn ℝ ∞ v (ball 0 1)) (hn : ∀ x ∈ ball 0 1, 0 ≤ v x)
    (ha : ∀ x ∈ ball 0 1, -flatLap v x ≤ B * v x) :
    Subsolution 0 B (fun _ => 1) IdCoeff v := by
  have hg : ContinuousOn (gradient v) U :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
  refine ⟨(ae_restrict_mem measurableSet_ball).mono hn, gradient v,
    fun _ hr => ⟨localLp hv.continuousOn hr, localLp hg hr⟩, ?_⟩
  intro φ ht
  constructor
  · intro a
    have h := (ibp hv ht a).2.2
    simp_rw [inner_gradient_left, mul_comm (φ _)]
    simpa only [neg_neg, dir, U, Plane, Ambient, E] using (congrArg Neg.neg h).symm
  intro hp
  have h (i : Fin 2) := ibp (smoothDir hv (axis i)) ht (axis i)
  have hl : (∫ x in U, ⟪gradient v x, gradient φ x⟫_ℝ) =
      ∫ x in U, -(flatLap v x * φ x) := by
    simp_rw [innerDir, flatLap, Finset.sum_mul]
    rw [integral_neg, integral_finsetSum _ (fun i _ => (h i).1),
      integral_finsetSum _ (fun i _ => (h i).2.1), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).2.2)
  change (∫ x in U, ⟪gradient v x, gradient φ x⟫_ℝ) ≤ B * ∫ x in U, 1 * v x * φ x
  simp only [hl, one_mul, ← integral_const_mul]
  apply integral_mono_ae
  · apply Integrable.neg
    simp_rw [flatLap, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => (h i).2.1
  · exact ((testInt ht hv.continuousOn ht.1.continuous Subset.rfl).integrableOn).const_mul B
  · filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_ball)] with x hx
    simpa only [neg_mul, mul_assoc] using mul_le_mul_of_nonneg_right (ha x hx) (hp x)


private lemma dirScale (f : Plane → ℝ) (z : Plane) (s : ℝ) (a y : Plane)
    (hd : DifferentiableAt ℝ f (z + s • y)) :
    dir (fun t => f (z + s • t)) a y = s * dir f a (z + s • y) := by
  have hF : HasFDerivAt (fun t : Plane => z + s • t) (s • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id y).const_smul s).const_add z
  have h := hd.hasFDerivAt.comp y hF
  change fderiv ℝ (f ∘ (fun t => z + s • t)) y a = _
  rw [h.fderiv]
  simp [dir]

theorem lapScale {f : Plane → ℝ} (z : Plane) (s : ℝ) (y : Plane)
    (hd : ContDiffAt ℝ ∞ f (z + s • y)) :
    flatLap (fun t => f (z + s • t)) y = s^2 * flatLap f (z + s • y) := by
  unfold flatLap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let a := axis i
  let F := fun t : Plane => z + s • t
  have hc : Continuous F := by unfold F; fun_prop
  have he : dir (f ∘ F) a =ᶠ[nhds y] fun t => s * dir f a (F t) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds ((hd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with t ht
    exact dirScale f z s a t ((show ContDiffAt ℝ 1 f (F t) from ht).differentiableAt (by simp))
  have hd' : DifferentiableAt ℝ (dir f a) (F y) :=
    ((hd.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hc' : DifferentiableAt ℝ (dir f a ∘ F) y :=
    hd'.comp y (by unfold F; fun_prop)
  have he' := (hc'.hasFDerivAt.const_smul s).congr_of_eventuallyEq he
  change fderiv ℝ (dir (f ∘ F) a) y a = s^2 * dir (dir f a) a (F y)
  rw [he'.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change s * dir (fun t => dir f a (z + s • t)) a y = _
  rw [dirScale _ _ _ _ _ hd', sq, mul_assoc]

theorem rescaleQuadratic {c : Plane} {r K : ℝ} {f : Plane → ℝ} (hk : 0 ≤ K)
    (hf : ContDiffOn ℝ ∞ f (ball c r)) (hn : ∀ x ∈ ball c r, 0 ≤ f x)
    (hl : ∀ x ∈ ball c r, -flatLap f x ≤ K * (f x)^2) :
    RescaledSubsolution (max 1 (4*K)) c r f := by
  intro z s hs hi h4 h1
  let F := fun t : Plane => z + s • t
  have hF : MapsTo F U (ball z s) := by
    intro y hy
    unfold F
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs (by simpa [U, mem_ball] using hy)
  have hu : MapsTo F U (ball c r) := fun _ hy => hi (hF hy)
  refine subsolutionOfClassical (hf.comp (f := F) (by unfold F; fun_prop) hu)
    (fun y hy => hn _ (hu hy)) ?_
  intro y hy
  have hfy := hn _ (hu hy)
  have he := lapScale z s y (hf.contDiffAt (isOpen_ball.mem_nhds (hu hy)))
  change -(flatLap (fun t => f (z + s • t)) y) ≤ max 1 (4*K) * f (F y)
  rw [he, ← mul_neg]
  have hh : s^2 * f (F y) ≤ 4 := by
    linarith [mul_le_mul_of_nonneg_left (h4 _ (hF hy)) (sq_nonneg s)]
  calc
    _ ≤ s^2 * (K * f (F y)^2) := mul_le_mul_of_nonneg_left (hl _ (hu hy)) (sq_nonneg _)
    _ = (s^2 * f (F y)) * K * f (F y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hh hk).trans (le_max_right _ _)) hfy

theorem diskBochnerOfClassical {N : Manifold} (h : RiemannianMetric N)
    (K : ℝ) (hk : 0 ≤ K)
    (hboch : ∀ (u : Plane → N) c r ε, Small h u c r ε →
      ContDiffOn ℝ ∞ (density h u) (ball c r) ∧
      ∀ x ∈ ball c r, -flatLap (density h u) x ≤ K * (density h u x)^2) :
    DiskBochner h := by
  refine ⟨max 1 (4*K), le_max_left _ _, ?_⟩
  intro u c r ε hu
  obtain ⟨hs, hl⟩ := hboch u c r ε hu
  exact ⟨hs.continuousOn, rescaleQuadratic hk hs (fun y _ => density_nonneg h u y) hl⟩

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry TensorCalculus Transport.Native
variable {N : Manifold} (h : RiemannianMetric N)

private theorem rmOuter (a y : N) (v w : Tangent N y) (p q : Model N) :
    rm h y (liftCoord a y p) v w (liftCoord a y q) =
      ∑ i, ∑ j, p i * (q j * rm h y (coordField a i y) v w (coordField a j y)) := by
  rw [expand, expand]
  change rmFirst h v w _ _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  simp only [rmFirst, LinearMap.coe_mk, AddHom.coe_mk, rm, map_sum, map_smul,
    smul_eq_mul, Finset.mul_sum]

private theorem rmInside (a y : N) (v w : Tangent N y) (p q : Model N) :
    rm h y v (liftCoord a y p) (liftCoord a y q) w =
      ∑ i, ∑ j, p i * (q j * rm h y v (coordField a i y) (coordField a j y) w) := by
  have flip (b c : Tangent N y) : rm h y v b c w = rm h y b v w c := by
    rw [firstSkew N h y v b, lastSkew h b v c w, neg_neg]
  simp only [flip, rmOuter]

private theorem rmScale (y : N) (v w : Tangent N y) (r s : ℝ) :
    rm h y (r • v) (s • w) (s • w) (r • v) = r^2 * s^2 * rm h y v w w v := by
  have out (b c : Tangent N y) (t : ℝ) :
      rm h y (t • b) c c (t • b) = t^2 * rm h y b c c b := by
    rw [rm_smul]
    simp only [rm, map_smul, smul_eq_mul]
    ring
  rw [out, (curvatureIdentities N h y v (s • w) (s • w) v).2.1, out,
    (curvatureIdentities N h y w v v w).2.1, mul_assoc]


set_option maxHeartbeats 600000 in
private theorem chartCurvature (a : N) {K : Set N} (hk : IsCompact K)
    (hs : K ⊆ (extChartAt N.model a).source) :
    ∃ C : ℝ, ∀ y ∈ K, ∀ v w : Tangent N y,
      rm h y v w w v ≤ C * (h.g y v v * h.g y w w) := by
  let S := sphere (0 : Model N) 1
  let T := K ×ˢ (S ×ˢ S)
  let f := fun p : N × Model N × Model N =>
    rm h p.1 (liftCoord a p.1 p.2.1) (liftCoord a p.1 p.2.2)
      (liftCoord a p.1 p.2.2) (liftCoord a p.1 p.2.1)
  have hf : ContinuousOn f T := by
    unfold f
    simp only [rmOuter]
    simp only [rmInside]
    have cp (i : Fin N.dim) : Continuous (fun p : N × Model N × Model N => p.2.1 i) :=
      (continuous_apply i).comp continuous_snd.fst
    have cq (i : Fin N.dim) : Continuous (fun p : N × Model N × Model N => p.2.2 i) :=
      (continuous_apply i).comp continuous_snd.snd
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    apply (cp i).continuousOn.mul
    apply (cp j).continuousOn.mul
    apply continuousOn_finsetSum
    intro k _
    apply continuousOn_finsetSum
    intro l _
    apply (cq k).continuousOn.mul
    apply (cq l).continuousOn.mul
    have hv (b : Fin N.dim) : VectorFieldOn N (extChartAt N.model a).source (coordField a b) :=
      extend_smooth a _
    exact (slice_smooth h (hv k) (hv l) _ (isOpen_extChartAt_source a) Subset.rfl
      _ _ (hv i) (hv j)).continuousOn.comp continuous_fst.continuousOn
        (fun p (hp : p ∈ T) => hs hp.1)
  let g := fun p : N × Model N × Model N =>
    (given a h (p.1,p.2.1))^2 * (given a h (p.1,p.2.2))^2
  have hg : ContinuousOn g T := by
    have hc := continuousGiven a h hs
    exact ((hc.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun p (hp : p ∈ T) => ⟨hp.1,hp.2.1⟩)).pow 2).mul
        ((hc.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
          (fun p (hp : p ∈ T) => ⟨hp.1,hp.2.2⟩)).pow 2)
  have hp (p : N × Model N × Model N) (ht : p ∈ T) : 0 < g p := by
    have pos (z : Model N) (hz : z ∈ S) : 0 < given a h (p.1,z) :=
      Real.sqrt_pos.2 (h.positive _ _ (lift_ne a hs ⟨ht.1,hz⟩))
    exact mul_pos (pow_pos (pos _ ht.2.1) _) (pow_pos (pos _ ht.2.2) _)
  have hS : IsCompact S := isCompact_sphere _ _
  obtain ⟨C,hC⟩ := (hk.prod (hS.prod hS)).exists_bound_of_continuousOn
    (hf.div hg (fun p ht => (hp p ht).ne'))
  refine ⟨C, fun y hy v w => ?_⟩
  have normed (b : Tangent N y) (hb : b ≠ 0) :
      ∃ t : ℝ, 0 < t ∧ ∃ z ∈ S, liftCoord a y z = t • b := by
    let z := components a y b
    have he : liftCoord a y z = b :=
      (isInvertible_mfderiv_extChartAt (hs hy)).inverse_apply_eq.mpr rfl
    have hz : z ≠ 0 := fun h0 => hb (he.symm.trans (by rw [h0, map_zero]))
    refine ⟨‖z‖⁻¹, by positivity, ‖z‖⁻¹ • z, ?_, by rw [map_smul, he]⟩
    simp [S, norm_smul, hz]
  by_cases hv : v = 0
  · simp [hv, rm]
  by_cases hw : w = 0
  · have hh := rmScale h y v w 1 0
    simp only [one_smul, zero_smul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at hh
    simp [hw, hh]
  obtain ⟨r,hr,p,hp',hep⟩ := normed v hv
  obtain ⟨s,hs',q,hq,heq⟩ := normed w hw
  have ht : (y,p,q) ∈ T := ⟨hy,hp',hq⟩
  have hbound := (div_le_iff₀ (hp _ ht)).mp ((le_abs_self _).trans (hC _ ht))
  simp only [f, g, given, lengthG, hep, heq, rmScale, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at hbound
  have hv' := h.positive y v hv
  have hw' := h.positive y w hw
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hbound
  apply le_of_mul_le_mul_left _ (show 0 < r^2 * s^2 by positivity)
  linarith only [hbound]

theorem curvatureBound [CompactSpace N] :
    ∃ C : ℝ, 0 < C ∧ ∀ y : N, ∀ v w : Tangent N y,
      rm h y v w w v ≤ C * (h.g y v v * h.g y w w) := by
  choose V hk ho hs using fun a : N =>
    exists_compact_subset (isOpen_extChartAt_source (I := N.model) a)
      (mem_extChartAt_source a)
  choose D hd using fun a => chartCurvature h a (hk a) (hs a)
  obtain ⟨s, hcover⟩ := CompactSpace.elim_nhds_subcover V
    (fun a => mem_interior_iff_mem_nhds.mp (ho a))
  obtain ⟨C,hC⟩ := (s.finite_toSet.image D).bddAbove
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun y v w => ?_⟩
  have hy : y ∈ ⋃ a ∈ s, V a := by rw [hcover]; trivial
  obtain ⟨a,ha,hay⟩ := mem_iUnion₂.mp hy
  have hn (b : Tangent N y) : 0 ≤ h.g y b b := by
    by_cases hb : b = 0
    · simp [hb]
    exact (h.positive _ _ hb).le
  exact (hd a y hay v w).trans (mul_le_mul_of_nonneg_right
    ((hC (mem_image_of_mem D ha)).trans (le_max_right _ _)) (mul_nonneg (hn v) (hn w)))

theorem curvatureSum [CompactSpace N] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Plane → N) (x : Plane),
      (∑ i, ∑ j, rm h (u x) (partialMap u j x) (partialMap u i x)
        (partialMap u i x) (partialMap u j x)) ≤ K * (density h u x)^2 := by
  obtain ⟨C,hc,he⟩ := curvatureBound h
  refine ⟨4*C, by positivity, fun u x => ?_⟩
  let f := fun i => h.g (u x) (partialMap u i x) (partialMap u i x)
  calc
    _ ≤ ∑ i, ∑ j, C * (f j * f i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he _ _ _
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, density, f]
      ring
end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry TensorCalculus Transport.Native
open scoped Topology
variable {N : Manifold} (h : RiemannianMetric N) {u : Plane → N} {x : Plane}

theorem chartColumn (a : N) (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u x)
    (ha : u x ∈ (extChartAt N.model a).source) (i : Fin 2) :
    components a (u x) (partialMap u i x) =
      fderiv ℝ (extChartAt N.model a ∘ u) x (axis i) := by
  have hc : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) (u x) :=
    contMDiffAt_extChartAt' (by simpa using ha)
  have he := mfderiv_comp x (hc.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  rw [show axis i = EuclideanSpace.single i 1 by simp [axis]]
  exact (DFunLike.congr_fun he (EuclideanSpace.single i 1)).symm

theorem densitySmooth {W : Set Plane} (ho : IsOpen W)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u W) :
    ContDiffOn ℝ ∞ (density h u) W := by
  intro x hx
  let a := u x
  have hux := (hu x hx).contMDiffAt (ho.mem_nhds hx)
  have ha : u x ∈ (extChartAt N.model a).source := mem_extChartAt_source _
  have hc : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) (u x) :=
    contMDiffAt_extChartAt' (by simpa using ha)
  let c := fun i y => fderiv ℝ (extChartAt N.model a ∘ u) y (axis i)
  have hcol (i) : ContDiffAt ℝ ∞ (c i) x :=
    ((hc.comp x hux).contDiffAt.fderiv_right (by simp)).clm_apply contDiffAt_const
  let v := fun i y => liftCoord a (u y) (c i y)
  have he : density h u =ᶠ[𝓝 x] fun y =>
      (∑ i, h.g (u y) (v i y) (v i y)) / 2 := by
    filter_upwards [ho.mem_nhds hx, hux.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha)] with y hy hy'
    have hv (i) : v i y = partialMap u i y :=
      (isInvertible_mfderiv_extChartAt (show u y ∈ (extChartAt N.model a).source from hy')).inverse_apply_eq.mpr
        (chartColumn a ((hu y hy).contMDiffAt (ho.mem_nhds hy)) hy' i).symm
    simp only [density, hv]
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply ContDiffAt.div_const
  simp only [v, expand, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  intro k _
  have hs (b) : ContDiffAt ℝ ∞ (fun y => c i y b) x :=
    (ContinuousLinearMap.proj b : Model N →L[ℝ] ℝ).contDiff.contDiffAt.comp x (hcol i)
  apply (hs _).mul
  apply (hs _).mul
  exact (((h.smooth _ (isOpen_extChartAt_source a) _ _
    (extend_smooth a (basis a k)) (extend_smooth a (basis a j))).contMDiffAt
      ((isOpen_extChartAt_source a).mem_nhds ha)).comp x hux).contDiffAt

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry TensorCalculus Transport.Native
open scoped Topology

/-- All chart centers use one Cartesian chart. -/
def Cartesian (M : Manifold) : Prop :=
  ∀ x y : M, extChartAt M.model x = extChartAt M.model y

namespace Cartesian
variable {M : Manifold} (P : Cartesian M)

include P in
theorem extConst (x y : M) (v : Tangent M x) :
    components y y (extend x v y) = components x x v := by
  unfold components
  rw [← P x y]
  exact ((isInvertible_mfderiv_extChartAt (show y ∈ (extChartAt M.model x).source by
    rw [P x y]; exact mem_extChartAt_source _)).inverse_apply_eq.mp rfl).symm

include P in
theorem coordConst (x y : M) (i : Fin M.dim) :
    coordField x i y = basis y i := by
  apply coframe_ext
  intro j
  change components y y (extend x (basis x i) y) j = components y y (basis y i) j
  rw [P.extConst, coord_basis, coord_basis]

include P in
theorem extAgain (x y : M) (v : Tangent M x) :
    extend y (extend x v y) = extend x v := by
  funext z
  apply coframe_ext
  intro i
  change components z z (extend y (extend x v y) z) i = components z z (extend x v z) i
  rw [P.extConst, P.extConst, P.extConst]

def euclidean (P : Cartesian M) : RiemannianMetric M where
  g := fun x => ∑ i, (coframe x i x).smulRight (coframe x i x)
  symm := by
    intro x v w
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [mul_comm]
  positive := by
    intro x v hv
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    have hne : ∃ i, coframe x i x v ≠ 0 := by
      by_contra! he
      exact hv (coframe_ext (fun i => (he i).trans (map_zero _).symm))
    obtain ⟨i,hi⟩ := hne
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  smooth := by
    intro V ho X Y hX hY x hx
    have hc (i : Fin M.dim) (Z : TangentField M) (hz : VectorFieldOn M V Z) :
        ScalarOn M V (fun y => coframe y i y (Z y)) := by
      apply (coframe_smooth (x := x) i V ho (fun y _ => by
        rw [P x y]; exact mem_extChartAt_source _) Z hz).congr
      intro y _
      unfold coframe
      rw [P x y]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    exact ContMDiffWithinAt.sum (fun i _ => (hc i X hX x hx).mul (hc i Y hY x hx))

theorem ortho (x : M) : orthonormal P.euclidean x (basis x) := by
  unfold orthonormal gram
  ext i j
  simp [euclidean, coframe_center, Module.Basis.coord_apply, Finsupp.single_apply,
    Matrix.one_apply, eq_comm]

theorem parallel (x : M) (u v : Tangent M x) :
    leviCivita P.euclidean (extend x v) x u = 0 := by
  have hc (b c : Tangent M x) : (fun y =>
      P.euclidean.g y (extend x b y) (extend x c y)) = fun _ => P.euclidean.g x b c := by
    funext y
    simp only [euclidean, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    change components y y (extend x b y) i • components y y (extend x c y) i =
      components x x b i • components x x c i
    rw [P.extConst, P.extConst]
  apply metric_ext P.euclidean
  intro i
  rw [map_zero, christoffel]
  unfold coordField
  rw [hc, hc, hc]
  have dz (r : ℝ) (v : Tangent M x) : d (fun _ => r) x v = 0 := by
    unfold d; rw [mfderiv_const]; rfl
  rw [dz,dz,dz,zero_add,sub_self,zero_div]

theorem zeroCurvature (x : M) (v w z : Tangent M x) :
    curvature P.euclidean (extend x v) (extend x w) (extend x z) x = 0 := by
  have hn (a : Tangent M x) :
      nabla P.euclidean (extend x a) (extend x z) = 0 := by
    funext y
    unfold nabla
    rw [← P.extAgain x y z]
    exact P.parallel y _ _
  rw [coordinate_curvature, hn, hn]
  have he : (0 : TangentField M) = extend x 0 := by
    funext y
    change 0 = liftCoord x y (components x x 0)
    have hh : components x x 0 = 0 := map_zero (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model x) x)
    rw [hh,map_zero]
  unfold nabla
  rw [he, P.parallel, P.parallel, sub_zero]

theorem zeroRicci (x : M) (v : Tangent M x) :
    sharp P.euclidean x (ricci P.euclidean x v) = 0 := by
  simp [sharp, ricci, traceMetric, rm, P.zeroCurvature]

theorem bochnerBound {N : Manifold} (h : RiemannianMetric N)
    (f : M → N) (hf : Smooth M N f) (ht : ∀ x, MapEnergy.tension P.euclidean h f x = 0)
    (x : M) :
    -laplacian P.euclidean (MapEnergy.energyDensity P.euclidean h f) x ≤
      ∑ i, ∑ j, rm h (f x) (MapEnergy.differential f x (basis x j))
        (MapEnergy.differential f x (basis x i)) (MapEnergy.differential f x (basis x i))
          (MapEnergy.differential f x (basis x j)) := by
  have hz (v : Tangent M x) :
      MapEnergy.pullbackDerivative h f (MapEnergy.tension P.euclidean h f) x v = 0 := by
    have he : MapEnergy.tension P.euclidean h f = 0 := funext ht
    rw [he]
    have hh := Bochner.MapFormula.derivative_eq h hf isOpen_univ (mem_univ x)
      (along_zero f univ) (Geometry.extend x v)
    rw [extend_self, alongD_zero] at hh
    exact hh
  rw [Bochner.identity P.euclidean h f hf x _ (P.ortho x)]
  simp only [hz, P.zeroRicci, map_zero, LinearMap.zero_apply, Finset.sum_const_zero, add_zero]
  rw [neg_sub, sub_le_self_iff]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Bochner.MapFormula.nonneg h _

end Cartesian
end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry TensorCalculus Transport.Native
open SmoothManifolds
open scoped Topology

abbrev H2 := ModelData.ModelSpace 2 .euclidean
abbrev R2 := Fin 2 → ℝ

def planeModel : ModelWithCorners ℝ R2 H2 :=
  ModelWithCorners.ofTargetUniv ℝ (Homeomorph.Set.univ R2).toEquiv.toPartialEquiv
    rfl rfl (Homeomorph.Set.univ R2).continuous (Homeomorph.Set.univ R2).symm.continuous

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (e : OpenPartialHomeomorph X H2) (he : e.source = univ)

include he in
private theorem singleAtlas : IsContDiffAtlas (⊤ : ℕ∞) ({e} : Set (ModelChart 2 .euclidean X)) := by
  refine ⟨fun p => ⟨e, rfl, by rw [he]; trivial⟩, ?_⟩
  intro c hc d hd
  obtain rfl := (mem_singleton_iff.mp hc).symm
  obtain rfl := (mem_singleton_iff.mp hd).symm
  constructor <;> intro x hx <;>
    refine ⟨univ, isOpen_univ, mem_univ _, id, contDiffOn_id, ?_⟩ <;>
    intro y hy _ <;> exact congrArg Subtype.val (e.right_inv hy.1).symm

def singleSource : Manifold where
  dim := 2
  kind := .euclidean
  carrier := X
  presentation := ⟨⟨inferInstance, inferInstance, {e}, (singleAtlas e he).1⟩,
    ⟨_, maximalExtension_isMaximal (singleAtlas e he)⟩⟩
  model := planeModel
  inclusion := fun _ => rfl
  charts := e.singletonChartedSpace he
  compatible := subset_maximalExtension (singleAtlas e he)
  regular := e.isManifold_singleton he

theorem singleCartesian : Cartesian (singleSource e he) := fun _ _ => rfl

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry TensorCalculus Transport.Native
open scoped Topology


def toPi : Plane ≃L[ℝ] R2 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)

structure Param (M : Manifold) where
  flat : Cartesian M
  index : Fin M.dim ≃ Fin 2
  val : M → Plane
  smooth : ContMDiff M.model 𝓘(ℝ, Plane) ∞ val
  column : ∀ x i, mfderiv M.model 𝓘(ℝ, Plane) val x (basis x i) = axis (index i)

theorem diskParam (c : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ (M : Manifold) (p : Param M), range p.val = ball c r := by
  let X := ↥(ball c r)
  letI : Nonempty X := ⟨⟨c, mem_ball_self hr⟩⟩
  let E : Plane ≃ₜ H2 := toPi.toHomeomorph.trans (Homeomorph.Set.univ R2).symm
  let e := E ∘ (Subtype.val : X → Plane)
  have he : Topology.IsOpenEmbedding e :=
    E.isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal
  let b := he.toOpenPartialHomeomorph e
  have hb : b.source = univ := by simp [b]
  let M := singleSource b hb
  let F : M → Plane := (Subtype.val : X → Plane)
  let L : Model M ≃L[ℝ] Plane := toPi.symm
  have hF (x : M) : F = L ∘ (extChartAt M.model x) := by
    funext y
    exact (toPi.symm_apply_apply (F y)).symm
  have hs : ContMDiff M.model 𝓘(ℝ, Plane) ∞ F := by
    intro x
    rw [hF x]
    exact L.contDiff.contDiffAt.contMDiffAt.comp x contMDiffAt_extChartAt
  have hc (x : M) (i : Fin M.dim) :
      mfderiv M.model 𝓘(ℝ, Plane) F x (basis x i) = axis i := by
    have ha : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model x) x :=
      (contMDiffAt_extChartAt (I := M.model) (x := x) (n := ∞)).mdifferentiableAt (by simp)
    have hg : MDifferentiableAt 𝓘(ℝ, Model M) 𝓘(ℝ, Plane) L (extChartAt M.model x x) :=
      L.differentiable.differentiableAt.mdifferentiableAt
    rw [hF x, mfderiv_comp_apply x hg ha, mfderiv_eq_fderiv, L.fderiv]
    change L (components x x (basis x i)) = axis i
    rw [coord_basis]
    apply PiLp.ext
    intro j
    change Pi.basisFun ℝ (Fin 2) i j = axis i j
    have hax (k : Fin 2) : Pi.basisFun ℝ (Fin 2) k j = axis k j := by
      simp [axis, EuclideanSpace.basisFun_apply, Pi.basisFun_apply, PiLp.single_apply, Pi.single_apply]
    exact hax i
  exact ⟨M, ⟨singleCartesian b hb, Equiv.refl _, F, hs, hc⟩, Subtype.range_val⟩

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk.Param
open Geometry TensorCalculus Transport.Native Bochner.MapFormula
open scoped Topology
variable {M N : Manifold} (p : Param M) (h : RiemannianMetric N) {u : Plane → N}

theorem compD {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : M)
    {f : Plane → V} (hf : DifferentiableAt ℝ f (p.val x)) (i : Fin M.dim) :
    mvfderiv M.model (f ∘ p.val) x (basis x i) =
      fderiv ℝ f (p.val x) (axis (p.index i)) := by
  have he := mfderiv_comp_apply x hf.mdifferentiableAt
    ((p.smooth x).mdifferentiableAt (by simp)) (basis x i)
  rw [p.column, mfderiv_eq_fderiv] at he
  exact he

theorem columnMap (hu : ∀ x, ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u (p.val x))
    (x : M) (i : Fin M.dim) :
    MapEnergy.differential (u ∘ p.val) x (basis x i) =
      partialMap u (p.index i) (p.val x) := by
  have he := mfderiv_comp_apply x ((hu x).mdifferentiableAt (by simp))
    ((p.smooth x).mdifferentiableAt (by simp)) (basis x i)
  rw [p.column, show axis (p.index i) = EuclideanSpace.single (p.index i) 1 by simp [axis]] at he
  exact he

theorem energyEq (hu : ∀ x, ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u (p.val x)) :
    MapEnergy.energyDensity p.flat.euclidean h (u ∘ p.val) = density h u ∘ p.val := by
  funext x
  rw [Function.comp_apply, density, ← Equiv.sum_comp p.index]
  simp_rw [← p.columnMap hu]
  have he := energy_frame p.flat.euclidean h (u ∘ p.val) (p.flat.ortho x)
  simp only [Function.comp_apply] at he
  rw [← he]
  ring

theorem laplaceEq {f : Plane → ℝ} (hf : ∀ x, ContDiffAt ℝ ∞ f (p.val x)) (x : M) :
    laplacian p.flat.euclidean (f ∘ p.val) x = flatLap f (p.val x) := by
  have hs : ScalarOn M univ (f ∘ p.val) :=
    fun y _ => ((hf y).contMDiffAt.comp y (p.smooth y)).contMDiffWithinAt
  rw [laplace_frame _ (p.flat.ortho x) hs, flatLap, ← Equiv.sum_comp p.index]
  apply Finset.sum_congr rfl
  intro i _
  have ha : act (Geometry.extend x (basis x i)) (f ∘ p.val) =
      dir f (axis (p.index i)) ∘ p.val := by
    funext y
    unfold act
    rw [show Geometry.extend x (basis x i) y = basis y i from p.flat.coordConst x y i]
    exact p.compD y ((hf y).differentiableAt (by simp)) i
  rw [ha, p.flat.parallel, show d (f ∘ p.val) x 0 = 0 from
    map_zero (mvfderiv M.model (f ∘ p.val) x), sub_zero]
  have hd : ContDiffAt ℝ ∞ (dir f (axis (p.index i))) (p.val x) :=
    ((hf x).fderiv_right (by simp)).clm_apply contDiffAt_const
  exact p.compD x (hd.differentiableAt (by simp)) i

theorem tensionEq {W : Set Plane} (ho : IsOpen W) (hr : ∀ x, p.val x ∈ W)
    (hu : ContMDiffOn 𝓘(ℝ, Plane) N.model ∞ u W) (x : M) :
    MapEnergy.tension p.flat.euclidean h (u ∘ p.val) x = tension h u (p.val x) := by
  have hs (y) := (hu (p.val y) (hr y)).contMDiffAt (ho.mem_nhds (hr y))
  have hgram : gram p.flat.euclidean x (basis x) = 1 := p.flat.ortho x
  unfold MapEnergy.tension tension
  simp only [hgram, inv_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Equiv.sum_comp p.index]
  apply Finset.sum_congr rfl
  intro i _
  let a := u (p.val x)
  let j := p.index i
  let c := fun t => components a (u t) (partialMap u j t)
  have hc : DifferentiableAt ℝ c (p.val x) := by
    have hchart : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ (extChartAt N.model a) a :=
      contMDiffAt_extChartAt
    have hh : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (extChartAt N.model a ∘ u) t (axis j))
        (p.val x) :=
      (((hchart.comp (p.val x) (hs x)).contDiffAt).fderiv_right (by simp)).clm_apply contDiffAt_const
    apply (hh.differentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds (hr x), (hs x).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := N.model) a).mem_nhds (mem_extChartAt_source a))] with t ht ht'
    exact chartColumn a ((hu t ht).contMDiffAt (ho.mem_nhds ht)) ht' j
  have hd : (fun y => components a (u (p.val y))
      (MapEnergy.differential (u ∘ p.val) y (Geometry.extend x (basis x i) y))) =
      c ∘ p.val := by
    funext y
    rw [show Geometry.extend x (basis x i) y = basis y i from p.flat.coordConst x y i,
      p.columnMap hs]
    rfl
  unfold MapEnergy.mapHessian
  dsimp only
  rw [p.flat.parallel, map_zero, sub_zero]
  unfold MapEnergy.pullbackDerivative
  dsimp only [Function.comp_apply]
  rw [hd, extend_self, p.columnMap hs]
  have he := p.compD x hc i
  rw [show axis (p.index i) = EuclideanSpace.single (p.index i) 1 by simp [axis]] at he
  exact congrArg (fun z => liftCoord a a z +
    leviCivita h (Geometry.extend a (partialMap u j (p.val x))) a (partialMap u j (p.val x))) he

end IndexGeometry.GEO12.HarmonicDisk.Param

namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry
variable {N : Manifold} [CompactSpace N] (h : RiemannianMetric N)

theorem diskBochner : DiskBochner h := by
  obtain ⟨K, hk, hK⟩ := curvatureSum h
  apply diskBochnerOfClassical h K hk
  intro u c r ε hu
  have hd := densitySmooth h isOpen_ball hu.2.1
  refine ⟨hd, ?_⟩
  obtain ⟨M,p,hr⟩ := diskParam c hu.1
  have hm (y) : p.val y ∈ ball c r := hr ▸ mem_range_self y
  have hs (y) := (hu.2.1 _ (hm y)).contMDiffAt (isOpen_ball.mem_nhds (hm y))
  have hf : Smooth M N (u ∘ p.val) := fun y => (hs y).comp y (p.smooth y)
  have ht (y) : MapEnergy.tension p.flat.euclidean h (u ∘ p.val) y = 0 :=
    (p.tensionEq h isOpen_ball hm hu.2.1 y).trans (hu.2.2.1 _ (hm y))
  intro z hz
  obtain ⟨x,rfl⟩ := (show z ∈ range p.val by rwa [hr])
  have hb := p.flat.bochnerBound h _ hf ht x
  rw [p.energyEq h hs, p.laplaceEq (fun y => hd.contDiffAt (isOpen_ball.mem_nhds (hm y)))] at hb
  simp only [p.columnMap hs, Function.comp_apply] at hb
  apply hb.trans
  apply le_trans _ (hK u (p.val x))
  apply le_of_eq
  rw [← Equiv.sum_comp p.index (fun i : Fin 2 =>
    ∑ j, rm h (u (p.val x)) (partialMap u j (p.val x)) (partialMap u i (p.val x))
      (partialMap u i (p.val x)) (partialMap u j (p.val x)))]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp p.index (fun j =>
    rm h (u (p.val x)) (partialMap u j (p.val x)) (partialMap u (p.index i) (p.val x))
      (partialMap u (p.index i) (p.val x)) (partialMap u j (p.val x)))

theorem gradientEstimate :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (u : Plane → N) c r, Small h u c r ε →
      ∀ x ∈ ball c (r / 2), r * Real.sqrt (2 * density h u x) ≤
        C * Real.sqrt (∫ y in ball c r, density h u y) :=
  gradient_of_bochner h (diskBochner h)

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry TensorCalculus Transport.Native
open scoped Topology
variable {M N : Manifold} {n : ℕ}

def D (f : Plane → Ambient n) (i : Fin 2) (x : Plane) :=
  fderiv ℝ f x (axis i)
def Δ (f : Plane → Ambient n) (x : Plane) :=
  ∑ i, D (D f i) i x

theorem Param.vectorLaplaceEq (p : Param M) {f : Plane → Ambient n}
    (hf : ∀ x, ContDiffAt ℝ ∞ f (p.val x)) (x : M) :
    vectorLaplacian p.flat.euclidean (f ∘ p.val) x = Δ f (p.val x) := by
  have hgram : gram p.flat.euclidean x (basis x) = 1 := p.flat.ortho x
  unfold vectorLaplacian contract Δ
  simp only [hgram, inv_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Equiv.sum_comp p.index]
  apply Finset.sum_congr rfl
  intro i _
  have ha : (fun y => mvfderiv M.model (f ∘ p.val) y (Geometry.extend x (basis x i) y)) =
      D f (p.index i) ∘ p.val := by
    funext y
    rw [show Geometry.extend x (basis x i) y = basis y i from p.flat.coordConst x y i]
    exact p.compD y ((hf y).differentiableAt (by simp)) i
  unfold hessian
  rw [ha, p.flat.parallel, map_zero, sub_zero]
  have hd : ContDiffAt ℝ ∞ (D f (p.index i)) (p.val x) :=
    ((hf x).fderiv_right (by simp)).clm_apply contDiffAt_const
  exact p.compD x (hd.differentiableAt (by simp)) i

theorem embeddedEquation (h : RiemannianMetric N) (e : N → Ambient n)
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e) {u : Plane → N}
    {c : Plane} {r ε : ℝ} (hu : Small h u c r ε) (z : Plane) (hz : z ∈ ball c r) :
    Δ (e ∘ u) z = ∑ i, hessian h e (u z) (partialMap u i z) (partialMap u i z) := by
  obtain ⟨M,p,hr⟩ := diskParam c hu.1
  have hm (y) : p.val y ∈ ball c r := hr ▸ mem_range_self y
  have hs (y) := (hu.2.1 _ (hm y)).contMDiffAt (isOpen_ball.mem_nhds (hm y))
  have hf : Smooth M N (u ∘ p.val) := fun y => (hs y).comp y (p.smooth y)
  obtain ⟨x,rfl⟩ := (show z ∈ range p.val by rwa [hr])
  have ht : MapEnergy.tension p.flat.euclidean h (u ∘ p.val) x = 0 :=
    (p.tensionEq h isOpen_ball hm hu.2.1 x).trans (hu.2.2.1 _ (hm x))
  have hgram : gram p.flat.euclidean x (basis x) = 1 := p.flat.ortho x
  rw [← p.vectorLaplaceEq (fun y => ((he _).comp _ (hs y)).contDiffAt),
    Function.comp_assoc, composition _ _ _ h _ e _ he hf x, ht, map_zero, zero_add, contract]
  simp only [hgram, inv_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, p.columnMap hs, Function.comp_apply]
  exact Equiv.sum_comp p.index (fun i => hessian h e _ (partialMap u i _) (partialMap u i _))

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Filter
open scoped Topology

/-- Second order data at the origin of a line. -/
private def Jet (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) ∧ g 0 = a ∧ HasDerivAt g b 0

private theorem Jet.sub {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t - g t) (a-c) (b-d) := by
  obtain ⟨F,hF,ha,hb⟩ := hf
  obtain ⟨G,hG,hc,hd⟩ := hg
  exact ⟨fun t => F t - G t, (hF.and hG).mono (fun _ ht => ht.1.sub ht.2),
    by simp [ha,hc], hb.sub hd⟩

private theorem Jet.nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf : Jet f a b) (hm : IsLocalMax f 0) : b ≤ 0 := by
  obtain ⟨g,hg,_,h⟩ := hf
  exact P201.Elliptic.second_derivative_nonpos_of_local_max hm hg h

private theorem Jet.right {f : ℝ → ℝ} {a b : ℝ}
    (hf : Jet f a b) (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0) : a ≤ 0 := by
  obtain ⟨g,hg,rfl,_⟩ := hf
  have ht := hg.self_of_nhds.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  apply le_of_tendsto ht
  filter_upwards [hm, self_mem_nhdsWithin] with t he hpos
  rw [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (le_of_lt hpos)

private theorem lineJet {f : Plane → ℝ} {x : Plane} (hf : ContDiffAt ℝ ∞ f x)
    (v : Plane) (r : ℝ) :
    Jet (fun t : ℝ => f (x + (r*t) • v)) (r * dir f v x) (r^2 * dir (dir f v) v x) := by
  let γ := fun t : ℝ => x + (r*t) • v
  have hd (t) : HasDerivAt γ (r • v) t := by
    simpa [γ] using ((((hasDerivAt_id' t).const_mul r).smul_const v).const_add x)
  have h0 : γ 0 = x := by simp [γ]
  have hc {g : Plane → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g (γ t)) :
      HasDerivAt (g ∘ γ) (r * dir g v (γ t)) t := by
    simpa only [dir, map_smul, smul_eq_mul] using hg.hasFDerivAt.comp_hasDerivAt t (hd t)
  refine ⟨fun t => r * dir f v (γ t), ?_, by simp only [h0], ?_⟩
  · have ht : Tendsto γ (𝓝 0) (𝓝 x) := h0 ▸ (hd 0).continuousAt
    filter_upwards [ht.eventually ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))]
      with t h
    exact hc (h.differentiableAt (by simp))
  · have hh : ContDiffAt ℝ ∞ (dir f v) (γ 0) := by
      rw [h0]
      exact (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
    have ha := (hc (hh.differentiableAt (by simp))).const_mul r
    rw [h0, ← mul_assoc, ← sq] at ha
    exact ha

private theorem quadJet (a b c : ℝ) :
    Jet (fun t : ℝ => a + b*t + c*t^2) b (2*c) := by
  refine ⟨fun t => b + 2*c*t, Eventually.of_forall fun t => ?_, by ring, ?_⟩
  · convert (((hasDerivAt_id' t).const_mul b).const_add a).add
      (((hasDerivAt_id' t).pow 2).const_mul c) using 1
    ring
  · simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*c)).const_add b)


private def barrier (R B t s : ℝ) := 3*B*R*t + B*s^2 - 2*B*t^2
private def point (x v w : Plane) (t s : ℝ) := x + t • v + s • w

private theorem point_mem {x v w : Plane} {R t s : ℝ}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : |t| ≤ R) (hs : |s| ≤ R) :
    point x v w t s ∈ closedBall x (2*R) := by
  rw [mem_closedBall, dist_eq_norm, point, add_assoc, add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, hv, hw, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

private theorem barrierEstimate {x v w : Plane} {R B M L : ℝ} {f : Plane → ℝ}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hr : 0 < R) (hb : 0 ≤ B)
    (hbM : 2*M ≤ B*R^2) (hbL : L < B)
    (hf : ∀ y ∈ closedBall x (2*R), ContDiffAt ℝ ∞ f y)
    (hm : ∀ y ∈ closedBall x (2*R), |f y| ≤ M)
    (hl : ∀ y ∈ closedBall x (2*R), |dir (dir f v) v y + dir (dir f w) w y| ≤ L) :
    2 * dir f v x ≤ 3*B*R := by
  let S := Icc (0:ℝ) R ×ˢ Icc (-R) R
  let F := fun p : ℝ × ℝ =>
    f (point x v w p.1 p.2) - f (point x v w (-p.1) p.2) - barrier R B p.1 p.2
  have hp (p : ℝ × ℝ) (h : p ∈ S) : point x v w p.1 p.2 ∈ closedBall x (2*R) :=
    point_mem hv hw (by rw [abs_of_nonneg h.1.1]; exact h.1.2) (abs_le.mpr h.2)
  have hn (p : ℝ × ℝ) (h : p ∈ S) : point x v w (-p.1) p.2 ∈ closedBall x (2*R) :=
    point_mem hv hw (by rw [abs_neg, abs_of_nonneg h.1.1]; exact h.1.2) (abs_le.mpr h.2)
  have hcont : ContinuousOn f (closedBall x (2*R)) :=
    fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hc : ContinuousOn F S := by
    unfold F
    apply ContinuousOn.sub
    · apply ContinuousOn.sub
      · exact hcont.comp (f := fun p : ℝ × ℝ => point x v w p.1 p.2)
          (by unfold point; fun_prop) (fun p h => hp p h)
      · exact hcont.comp (f := fun p : ℝ × ℝ => point x v w (-p.1) p.2)
          (by unfold point; fun_prop) (fun p h => hn p h)
    · unfold barrier; fun_prop
  have h0 : ((0,0) : ℝ × ℝ) ∈ S := ⟨⟨le_rfl,hr.le⟩, neg_nonpos.mpr hr.le,hr.le⟩
  obtain ⟨⟨t,s⟩,hts,hmax⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(0,0),h0⟩ hc
  have hle : F (t,s) ≤ 0 := by
    by_contra! hpos
    have h1 := hp (t,s) hts
    have h2 := hn (t,s) hts
    have h3 := (abs_le.mp (hm _ h1)).2
    have h4 := (abs_le.mp (hm _ h2)).1
    change 0 < f (point x v w t s) - f (point x v w (-t) s) - barrier R B t s at hpos
    have hb' : barrier R B t s < B*R^2 := by linarith
    change (t ∈ Icc (0:ℝ) R ∧ s ∈ Icc (-R) R) at hts
    have ht0 : 0 < t := by
      apply lt_of_le_of_ne hts.1.1
      intro he
      subst t
      simp [barrier] at hpos
      nlinarith [mul_nonneg hb (sq_nonneg s)]
    have htR : t < R := by
      apply lt_of_le_of_ne hts.1.2
      intro he
      rw [he, barrier] at hb'
      linarith [mul_nonneg hb (sq_nonneg s)]
    have hs : s^2 < R^2 := by
      by_contra! hh
      unfold barrier at hb'
      linarith [mul_le_mul_of_nonneg_left hh hb,
        mul_nonneg (mul_nonneg hb ht0.le) (show 0 ≤ 3*R - 2*t by linarith)]
    have hs' : -R < s ∧ s < R := by constructor <;> nlinarith
    have hmt : IsLocalMax (fun a => F (t+a,s)) 0 := by
      have hh : Continuous (fun a : ℝ => t+a) := by fun_prop
      filter_upwards [hh.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (by simpa using ht0 : (0:ℝ) < t+0) (by simpa using htR : t+0 < R))]
        with a ha
      change F (t+a,s) ≤ F (t+0,s)
      rw [add_zero]
      exact hmax (show (t+a,s) ∈ S from ⟨ha,hts.2⟩)
    have hms : IsLocalMax (fun a => F (t,s+a)) 0 := by
      have hh : Continuous (fun a : ℝ => s+a) := by fun_prop
      filter_upwards [hh.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (by simpa using hs'.1 : -R < s+0) (by simpa using hs'.2 : s+0 < R))]
        with a ha
      change F (t,s+a) ≤ F (t,s+0)
      rw [add_zero]
      exact hmax (show (t,s+a) ∈ S from ⟨hts.1,ha⟩)
    let y := point x v w t s
    let z := point x v w (-t) s
    have hy : ContDiffAt ℝ ∞ f y := hf _ h1
    have hz : ContDiffAt ℝ ∞ f z := hf _ h2
    have hte : (fun a => F (t+a,s)) = fun a : ℝ =>
        f (y + (1*a) • v) - f (z + (-1*a) • v) -
          (barrier R B t s + (3*B*R - 4*B*t)*a + (-2*B)*a^2) := by
      funext a
      simp only [F, y, z, point, add_smul, neg_add, neg_smul, one_mul, neg_mul, barrier]
      rw [show x + (t • v + a • v) + s • w = x + t • v + s • w + a • v by abel,
        show x + (-(t • v) + -(a • v)) + s • w = x + -(t • v) + s • w + -(a • v) by abel]
      ring
    have hse : (fun a => F (t,s+a)) = fun a : ℝ =>
        f (y + (1*a) • w) - f (z + (1*a) • w) -
          (barrier R B t s + (2*B*s)*a + B*a^2) := by
      funext a
      simp only [F,y,z,point,add_smul,one_mul,barrier,add_assoc]
      ring
    rw [hte] at hmt
    rw [hse] at hms
    have it := (((lineJet hy v 1).sub (lineJet hz v (-1))).sub (quadJet _ _ _)).nonpos hmt
    have is' := (((lineJet hy w 1).sub (lineJet hz w 1)).sub (quadJet _ _ _)).nonpos hms
    have yl : -L ≤ dir (dir f v) v y + dir (dir f w) w y := (abs_le.mp (hl _ h1)).1
    have zl : dir (dir f v) v z + dir (dir f w) w z ≤ L := (abs_le.mp (hl _ h2)).2
    linarith only [it,is',yl,zl,hbL]
  have hx := hf x (mem_closedBall_self (by positivity))
  have hj := ((lineJet hx v 1).sub (lineJet hx v (-1))).sub
    (quadJet 0 (3*B*R) (-2*B))
  have hh : 1 * dir f v x - -1 * dir f v x - 3*B*R ≤ 0 := by
    apply hj.right
    filter_upwards [Ioc_mem_nhdsGT hr] with a ha
    have hm' : F (a,0) ≤ 0 := (hmax (show (a,0) ∈ S from
      ⟨⟨ha.1.le,ha.2⟩, h0.2⟩)).trans hle
    simp [F, point, barrier] at hm' ⊢
    linarith
  linarith


theorem poissonDir {x v w : Plane} {R M L : ℝ} {f : Plane → ℝ}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hr : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf : ∀ y ∈ closedBall x (2*R), ContDiffAt ℝ ∞ f y)
    (hm : ∀ y ∈ closedBall x (2*R), |f y| ≤ M)
    (hl : ∀ y ∈ closedBall x (2*R), |dir (dir f v) v y + dir (dir f w) w y| ≤ L) :
    |dir f v x| ≤ 3*M/R + 2*R*L := by
  have aux (a : Plane) (ha : ‖a‖ = 1)
      (hl' : ∀ y ∈ closedBall x (2*R), |dir (dir f a) a y + dir (dir f w) w y| ≤ L) :
      dir f a x ≤ 3*M/R + 2*R*L := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    let B := 2*M/R^2 + L + ε/(2*R)
    have hbm : 2*M ≤ B*R^2 := by
      rw [← div_le_iff₀ (sq_pos_of_pos hr)]
      unfold B
      exact le_trans (le_add_of_nonneg_right hL) (le_add_of_nonneg_right (by positivity))
    have hbl : L < B :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ 2*M/R^2)).trans_lt
        (lt_add_of_pos_right _ (by positivity))
    have ha' := barrierEstimate ha hw hr (hL.trans hbl.le) hbm hbl hf hm hl'
    have heq : 3*B*R = 2*(3*M/R) + 3*R*L + 3*ε/2 := by
      unfold B
      field_simp
    linarith [mul_nonneg hr.le hL]
  have hn : dir f (-v) = -dir f v := by funext y; simp [dir]
  have hnn (y) (hy : y ∈ closedBall x (2*R)) :
      dir (dir f (-v)) (-v) y = dir (dir f v) v y := by
    rw [hn]
    simp [dir, fderiv_neg]
  apply abs_le.mpr
  refine ⟨?_, aux v hv hl⟩
  have hh := aux (-v) (by simpa using hv) (fun y hy => by rw [hnn y hy]; exact hl y hy)
  rw [hn, Pi.neg_apply] at hh
  linarith

theorem poissonAxis {x : Plane} {R M L : ℝ} {f : Plane → ℝ}
    (hr : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf : ∀ y ∈ closedBall x (2*R), ContDiffAt ℝ ∞ f y)
    (hm : ∀ y ∈ closedBall x (2*R), |f y| ≤ M)
    (hl : ∀ y ∈ closedBall x (2*R), |flatLap f y| ≤ L) (i : Fin 2) :
    |dir f (axis i) x| ≤ 3*M/R + 2*R*L := by
  fin_cases i
  · exact poissonDir (axis.norm_eq_one 0) (axis.norm_eq_one 1) hr hM hL hf hm
      (fun y hy => by simpa [flatLap, Fin.sum_univ_two] using hl y hy)
  · exact poissonDir (axis.norm_eq_one 1) (axis.norm_eq_one 0) hr hM hL hf hm
      (fun y hy => by simpa [flatLap, Fin.sum_univ_two, add_comm] using hl y hy)


/-- A system of scalar functions on a smaller disk. The bound on the right
hand sides can depend linearly on a simultaneous bound on their derivatives. -/
theorem interiorSystem {ι : Type} (f : ι → Plane → ℝ) {M L a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hm : 0 ≤ M) (hl : 1 ≤ L)
    (hf : ∀ i, ∀ y ∈ closedBall (0 : Plane) b, ContDiffAt ℝ ∞ (f i) y)
    (hv : ∀ i, ∀ y ∈ closedBall (0 : Plane) b, |f i y| ≤ M)
    (hd : ∃ D : ℝ, ∀ i j, ∀ y ∈ closedBall (0 : Plane) b, |dir (f i) (axis j) y| ≤ D)
    (he : ∀ y ∈ closedBall (0 : Plane) b, ∀ G : ℝ, 0 ≤ G →
      (∀ i j, |dir (f i) (axis j) y| ≤ G) →
      ∀ i, |flatLap (f i) y| ≤ L * (M + G)) :
    ∀ i j, ∀ x ∈ ball (0 : Plane) a, |dir (f i) (axis j) x| ≤
      64 * L * M / (b-a) := by
  obtain ⟨D, hD⟩ := hd
  have hL : 0 < L := by linarith
  let S := {t : ℝ | t = 0 ∨ ∃ i j, ∃ x ∈ ball (0 : Plane) b,
    t = (b - ‖x‖) * |dir (f i) (axis j) x|}
  have h0 : 0 ∈ S := Or.inl rfl
  have hbd : BddAbove S := by
    refine ⟨max D 0, ?_⟩
    rintro t (rfl | ⟨i,j,x,hx,rfl⟩)
    · exact le_max_right _ _
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [norm_nonneg x])).trans
      ((hD i j x (ball_subset_closedBall hx)).trans (le_max_left _ _))
  let T := sSup S
  have ht : 0 ≤ T := le_csSup hbd h0
  have htx (i j) (x : Plane) (hx : x ∈ ball 0 b) :
      (b - ‖x‖) * |dir (f i) (axis j) x| ≤ T :=
    le_csSup hbd (show _ ∈ S from Or.inr ⟨i,j,x,hx,rfl⟩)
  have hT : T ≤ 32 * L * M + T / 2 := by
    apply csSup_le ⟨0,h0⟩
    rintro t (rfl | ⟨i,j,x,hx,rfl⟩)
    · positivity
    let d := b - ‖x‖
    have hd0 : 0 < d := sub_pos.mpr (by simpa using hx)
    have hd1 : d ≤ 1 := by unfold d; linarith [norm_nonneg x]
    let R := d / (8*L)
    have hr : 0 < R := by unfold R; positivity
    have hr' : 2*R ≤ d/2 := by
      have h : R ≤ d/4 := by
        apply (div_le_iff₀ (by positivity : 0 < 8 * L)).mpr
        nlinarith
      linarith
    have hs (y : Plane) (hy : y ∈ closedBall x (2*R)) : d/2 ≤ b - ‖y‖ := by
      have hdist := mem_closedBall.mp hy
      have hh := dist_triangle y x 0
      rw [dist_zero_right,dist_zero_right] at hh
      unfold d at *
      linarith
    have hin (y : Plane) (hy : y ∈ closedBall x (2*R)) : y ∈ ball 0 b := by
      rw [mem_ball, dist_zero_right]
      linarith [hs y hy]
    let G := 2*T/d
    have hg : 0 ≤ G := by unfold G; positivity
    have hdel (y) (hy : y ∈ closedBall x (2*R)) : |flatLap (f i) y| ≤ L * (M + G) := by
      refine he y (ball_subset_closedBall (hin y hy)) G hg ?_ i
      intro k l
      apply (le_div_iff₀ hd0).mpr
      linarith [htx k l y (hin y hy), mul_le_mul_of_nonneg_right
        (hs y hy) (abs_nonneg (dir (f k) (axis l) y))]
    have hev := poissonAxis hr hm (show 0 ≤ L * (M + G) by positivity)
      (fun y hy => hf i y (ball_subset_closedBall (hin y hy)))
      (fun y hy => hv i y (ball_subset_closedBall (hin y hy))) hdel j
    apply (mul_le_mul_of_nonneg_left hev hd0.le).trans
    have heq : d * (3*M/R + 2*R*(L*(M+G))) =
        24*L*M + d^2*M/4 + d*T/2 := by
      unfold R G
      field_simp
      ring
    rw [heq]
    linarith [mul_le_mul_of_nonneg_right (show d^2 ≤ 1 by nlinarith) hm,
      mul_le_mul_of_nonneg_right hd1 ht, mul_le_mul_of_nonneg_right hl hm]
  intro i j x hx
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  have hx' : ‖x‖ < a := by simpa using hx
  linarith [htx i j x (ball_subset_ball hab.le hx),
    mul_le_mul_of_nonneg_right hx'.le (abs_nonneg (dir (f i) (axis j) x))]

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Geometry TensorCalculus Transport.Native
open scoped Topology
variable {N : Manifold} {n : ℕ}

/-- A fixed Euclidean immersion. Injectivity of the differential suffices here. -/
structure Imm (N : Manifold) (n : ℕ) where
  val : N → Ambient n
  smooth : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ val
  inj : ∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) val x)

namespace Imm
open Geometry
variable (e : Imm N n)

def coord (i : Fin n) (y : N) := e.val y i
def form (i : Fin n) : OneForm N :=
  fun y => (mvfderiv N.model (e.coord i) y).toLinearMap

theorem smoothCoord (i : Fin n) : ContMDiff N.model 𝓘(ℝ, ℝ) ∞ (e.coord i) :=
  (EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ).contMDiff.comp e.smooth

theorem smoothForm (i : Fin n) : CovectorFieldOn N univ (e.form i) :=
  fun V ho _ Z hZ => directional_smooth ho (e.smoothCoord i).contMDiffOn hZ

theorem form_eq (x : N) (i : Fin n) (v : Tangent N x) :
    e.form i x v = mvfderiv N.model e.val x v i := by
  let L : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  change mvfderiv N.model (L ∘ e.val) x v = _
  rw [mvfderiv_comp_apply x (L.differentiable.differentiableAt.mdifferentiableAt)
    ((e.smooth x).mdifferentiableAt (by simp))]
  rw [show mvfderiv 𝓘(ℝ, Ambient n) L (e.val x) = L.comp
      (NormedSpace.fromTangentSpace (e.val x)).toContinuousLinearMap by
        unfold mvfderiv; rw [mfderiv_eq_fderiv, L.fderiv]; rfl]
  rfl

def inducedMetric : RiemannianMetric N where
  g := fun x => ∑ i, (e.form i x).smulRight (e.form i x)
  symm := by
    intro x v w
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [mul_comm]
  positive := by
    intro x v hv
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    have hne : ∃ i, e.form i x v ≠ 0 := by
      by_contra! he
      apply hv
      apply e.inj x
      rw [map_zero]
      change mvfderiv N.model e.val x v = 0
      apply PiLp.ext
      intro i
      exact (e.form_eq x i v).symm.trans (he i)
    obtain ⟨i,hi⟩ := hne
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  smooth := by
    intro V ho X Y hX hY x hx
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    exact ContMDiffWithinAt.sum (fun i _ => (e.smoothForm i V ho (subset_univ _) X hX x hx).mul
      (e.smoothForm i V ho (subset_univ _) Y hY x hx))

def frame (i : Fin n) : TangentField N := raised e.inducedMetric (e.form i)

theorem smoothFrame (i : Fin n) : VectorFieldOn N univ (e.frame i) :=
  raised_smooth _ isOpen_univ (e.smoothForm i)

theorem resolve (x : N) (v : Tangent N x) :
    ∑ i, e.form i x v • e.frame i x = v := by
  apply metric_ext e.inducedMetric
  intro j
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, frame, raised, metricDual N e.inducedMetric]
  simp only [inducedMetric, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_comm]

def Q (h : RiemannianMetric N) (i j k : Fin n) (x : N) :=
  covectorD h (e.frame j) (e.form i) x (e.frame k x)

theorem smoothQ (h : RiemannianMetric N) (i j k : Fin n) :
    ContMDiff N.model 𝓘(ℝ, ℝ) ∞ (e.Q h i j k) :=
  contMDiffOn_univ.mp (covectorD_smooth h isOpen_univ (e.smoothForm i)
    (e.smoothFrame j) _ isOpen_univ Subset.rfl _ (e.smoothFrame k))


theorem hessianCoord (h : RiemannianMetric N) (x : N) (v w : Tangent N x)
    (i : Fin n) : hessian h e.val x v w i =
    covectorD h (Geometry.extend x v) (e.form i) x w := by
  have hs := isOpen_extChartAt_source (I := N.model) x
  have hx := mem_extChartAt_source (I := N.model) x
  have hf : CovectorFieldOn N (extChartAt N.model x).source (e.form i) :=
    fun V ho _ => e.smoothForm i V ho (subset_univ _)
  have he := covectorD_eval h hs hx hf (extend_smooth x v) (extend_smooth x w)
  simp only [dualD, nabla, extend_self, e.form_eq] at he
  rw [he]
  let F := fun y => mvfderiv N.model e.val y (Geometry.extend x w y)
  have hF := smoothD (e.smooth x) ((extend_smooth x w).contMDiffAt (hs.mem_nhds hx))
  let L : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hL : MDifferentiableAt 𝓘(ℝ, Ambient n) 𝓘(ℝ, ℝ) L (F x) := L.differentiable.differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp_apply x hL
    (hF.mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv, L.fderiv] at hcomp
  exact congrArg (fun a : ℝ => a - mvfderiv N.model e.val x
    (leviCivita h (Geometry.extend x w) x v) i) hcomp.symm

theorem hessianSum (h : RiemannianMetric N) (x : N) (v w : Tangent N x)
    (i : Fin n) : hessian h e.val x v w i =
    ∑ j, ∑ k, e.form j x v * (e.form k x w * e.Q h i j k x) := by
  rw [e.hessianCoord, covectorD, nabla, extend_self]
  let L := leviLinear h (diff_of_smooth isOpen_univ (mem_univ x)
    (raised_smooth h isOpen_univ (e.smoothForm i)))
  change h.g x (L v) w = _
  conv_lhs => rw [← e.resolve x v, ← e.resolve x w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change _ = _ * (_ * h.g x (L (e.frame j x)) (e.frame k x))
  ring

theorem coordDir {u : Plane → N} {x : Plane}
    (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u x) (i : Fin n) (a : Fin 2) :
    dir (e.coord i ∘ u) (axis a) x = e.form i (u x) (partialMap u a x) := by
  have he := mfderiv_comp_apply x ((e.smoothCoord i _).mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp)) (EuclideanSpace.single a 1)
  rw [mfderiv_eq_fderiv] at he
  unfold dir
  rw [show axis a = EuclideanSpace.single a 1 by simp [axis]]
  exact he

theorem coordChain {u : Plane → N} {x : Plane}
    (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u x)
    {b : N → ℝ} (hb : ContMDiff N.model 𝓘(ℝ, ℝ) ∞ b) (a : Fin 2) :
    dir (b ∘ u) (axis a) x =
      ∑ j, dir (e.coord j ∘ u) (axis a) x * d b (u x) (e.frame j (u x)) := by
  have he := mfderiv_comp_apply x ((hb _).mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp)) (EuclideanSpace.single a 1)
  rw [mfderiv_eq_fderiv] at he
  have eq : dir (b ∘ u) (axis a) x = mvfderiv N.model b (u x) (partialMap u a x) := by
    unfold dir
    rw [show axis a = EuclideanSpace.single a 1 by simp [axis]]
    exact he
  rw [eq, ← e.resolve _ (partialMap u a x)]
  simp only [map_sum, map_smul, smul_eq_mul, e.coordDir hu]
  rfl

private theorem projectDir {f : Plane → Ambient n} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) (a : Fin 2) :
    dir (fun y => f y i) (axis a) x = D f a x i := by
  let L : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (L ∘ f) x (axis a) = _
  rw [fderiv_comp _ L.differentiable.differentiableAt hf, L.fderiv]
  rfl

theorem projectLap {f : Plane → Ambient n} {x : Plane}
    (hf : ContDiffAt ℝ ∞ f x) (i : Fin n) :
    flatLap (fun y => f y i) x = Δ f x i := by
  unfold flatLap Δ
  rw [show (∑ a, D (D f a) a x) i = ∑ a, D (D f a) a x i from
    map_sum (EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ) (fun a => D (D f a) a x) Finset.univ]
  apply Finset.sum_congr rfl
  intro a _
  have hd : ContDiffAt ℝ ∞ (D f a) x := (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
  have he : dir (fun y => f y i) (axis a) =ᶠ[𝓝 x] fun y => D f a y i := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy
    exact projectDir (hy.differentiableAt (by simp)) i a
  exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (axis a)) he.fderiv_eq).trans
    (projectDir (hd.differentiableAt (by simp)) i a)

def Equation (h : RiemannianMetric N) (u : Plane → N) : Prop :=
  ∀ x ∈ ball (0 : Plane) 1, ∀ i, flatLap (e.coord i ∘ u) x =
    ∑ a, ∑ j, ∑ k, dir (e.coord j ∘ u) (axis a) x *
      (dir (e.coord k ∘ u) (axis a) x * e.Q h i j k (u x))

theorem scaledEquation (h : RiemannianMetric N) {u : Plane → N}
    {c : Plane} {r ε : ℝ} (hu : Small h u c r ε) :
    e.Equation h (fun t => u (c + r • t)) := by
  intro x hx i
  let z := c + r • x
  have hz : z ∈ ball c r := by
    unfold z
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hu.1]
    exact mul_lt_of_lt_one_right hu.1 (by simpa using hx)
  have hs := (hu.2.1 z hz).contMDiffAt (isOpen_ball.mem_nhds hz)
  have hc (j) : ContDiffAt ℝ ∞ (e.coord j ∘ u) z :=
    ((e.smoothCoord j _).comp z hs).contDiffAt
  have hdir (j a) : dir (e.coord j ∘ (fun t => u (c + r • t))) (axis a) x =
      r * e.form j (u z) (partialMap u a z) :=
    (dirScale (e.coord j ∘ u) c r (axis a) x ((hc j).differentiableAt (by simp))).trans
      (congrArg (r * ·) (e.coordDir hs j a))
  have hΔ : flatLap (e.coord i ∘ u) z = Δ (e.val ∘ u) z i :=
    projectLap (((e.smooth _).comp z hs).contDiffAt) i
  have hh : flatLap (e.coord i ∘ (fun t => u (c + r • t))) x =
      r^2 * flatLap (e.coord i ∘ u) z := lapScale c r x (hc i)
  rw [hh, hΔ, embeddedEquation h _ e.smooth hu z hz]
  let L : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hsum (F : Fin 2 → Ambient n) : (∑ a, F a) i = ∑ a, F a i := map_sum L F Finset.univ
  simp only [hsum, hdir, e.hessianSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  unfold z
  ring

end Imm
end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Filter
open scoped Topology

/-- Bounds at one point. Lower orders use A and the highest order uses B. -/
def Tower (x : Plane) (A B : ℝ) : ℕ → (Plane → ℝ) → Prop
  | 0, f => ContDiffAt ℝ ∞ f x ∧ |f x| ≤ B
  | k+1, f => ContDiffAt ℝ ∞ f x ∧ |f x| ≤ A ∧
      ∀ i : Fin 2, Tower x A B k (dir f (axis i))

namespace Tower
variable {x : Plane} {A B C D : ℝ} {k : ℕ} {f g : Plane → ℝ}

theorem smooth (hf : Tower x A B k f) : ContDiffAt ℝ ∞ f x := by
  cases k <;> exact hf.1

theorem congr (hf : Tower x A B k f) (he : g =ᶠ[𝓝 x] f) : Tower x A B k g := by
  have hs := hf.smooth.congr_of_eventuallyEq he
  induction k generalizing f g with
  | zero => exact ⟨hs, he.self_of_nhds.symm ▸ hf.2⟩
  | succ k ih =>
    refine ⟨hs, by rw [he.self_of_nhds]; exact hf.2.1, fun i => ?_⟩
    have he' : dir g (axis i) =ᶠ[𝓝 x] dir f (axis i) :=
      he.eventuallyEq_nhds.mono fun y hy => congrArg (fun L : Plane →L[ℝ] ℝ => L (axis i)) hy.fderiv_eq
    exact ih (hf.2.2 i) he' ((hf.2.2 i).smooth.congr_of_eventuallyEq he')

theorem mono (hf : Tower x A B k f) (ha : A ≤ C) (hb : B ≤ D) : Tower x C D k f := by
  induction k generalizing f with
  | zero => exact ⟨hf.1, hf.2.trans hb⟩
  | succ k ih => exact ⟨hf.1, hf.2.1.trans ha, fun i => ih (hf.2.2 i)⟩

theorem truncate (hf : Tower x A B (k+1) f) : Tower x A A k f := by
  induction k generalizing f with
  | zero => exact ⟨hf.1, hf.2.1⟩
  | succ k ih => exact ⟨hf.1, hf.2.1, fun i => ih (hf.2.2 i)⟩

private theorem nearDiff (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
    fun _ hy => hy.differentiableAt (by simp)

theorem add (hf : Tower x A B k f) (hg : Tower x C D k g) :
    Tower x (A+C) (B+D) k (fun y => f y + g y) := by
  induction k generalizing f g with
  | zero =>
    exact ⟨hf.1.add hg.1, (abs_add_le _ _).trans (add_le_add hf.2 hg.2)⟩
  | succ k ih =>
    refine ⟨hf.1.add hg.1, (abs_add_le _ _).trans (add_le_add hf.2.1 hg.2.1), fun i => ?_⟩
    apply (ih (hf.2.2 i) (hg.2.2 i)).congr
    filter_upwards [nearDiff hf.1, nearDiff hg.1] with y hy hz
    simp only [dir, fderiv_fun_add hy hz, ContinuousLinearMap.add_apply]

theorem zero (x : Plane) (k : ℕ) : Tower x 0 0 k (fun _ => 0) := by
  induction k with
  | zero => exact ⟨contDiffAt_const, by simp⟩
  | succ k ih =>
    refine ⟨contDiffAt_const, by simp, fun i => ih.congr ?_⟩
    exact Eventually.of_forall fun y => by simp [dir]

theorem sum {ι : Type} (s : Finset ι) (F : ι → Plane → ℝ) (a b : ι → ℝ)
    (h : ∀ i, Tower x (a i) (b i) k (F i)) :
    Tower x (∑ i ∈ s, a i) (∑ i ∈ s, b i) k (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero x k
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem mul (hf : Tower x A B k f) (hg : Tower x C D k g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hac : A ≤ B) (hcd : C ≤ D) (hk : 0 < k) :
    Tower x (2^k * A*C) (2^k * (A*D+B*C)) k (fun y => f y * g y) := by
  induction k generalizing A B C D f g with
  | zero => omega
  | succ k ih =>
    have hlow : |f x * g x| ≤ 2^(k+1) * A*C := by
      rw [abs_mul]
      apply (mul_le_mul hf.2.1 hg.2.1 (abs_nonneg _) ha).trans
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha
        (one_le_pow₀ (by norm_num))) hc
    refine ⟨hf.1.mul hg.1, hlow, fun i => ?_⟩
    have he : dir (fun y => f y * g y) (axis i) =ᶠ[𝓝 x] fun y =>
        dir f (axis i) y * g y + f y * dir g (axis i) y := by
      filter_upwards [nearDiff hf.1, nearDiff hg.1] with y hy hz
      simp only [dir, fderiv_fun_mul hy hz, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    apply Tower.congr _ he
    by_cases h : 0 < k
    · have h1 := ih (hf.2.2 i) hg.truncate ha hb hc hc hac le_rfl h
      have h2 := ih hf.truncate (hg.2.2 i) ha ha hc hd le_rfl hcd h
      apply (h1.add h2).mono
      · rw [pow_succ]; exact le_of_eq (by ring)
      · rw [pow_succ]
        linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcd ha)
          (show (0:ℝ) ≤ 2^k by positivity), mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hac hc) (show (0:ℝ) ≤ 2^k by positivity)]
    · have : k = 0 := by omega
      subst k
      refine ⟨((hf.2.2 i).smooth.mul hg.1).add (hf.1.mul (hg.2.2 i).smooth), ?_⟩
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (hf.2.2 i).2 hg.2.1 (abs_nonneg _) hb
      have h2 := mul_le_mul hf.2.1 (hg.2.2 i).2 (abs_nonneg _) ha
      simp only [zero_add, pow_one]
      linarith [mul_nonneg ha hd, mul_nonneg hb hc]


/-- Multiplication by a coefficient with uniform lower derivatives. -/
theorem product {m g' : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hmg : m ≤ g') (h1 : m ≤ 1)
    (hf : Tower x (A*m) (A*g') k f)
    (hg : Tower x C (C * max 1 g') k g) (hk : 0 < k) :
    Tower x ((2^(k+1)*A*C)*m) ((2^(k+1)*A*C)*g') k (fun y => f y * g y) := by
  have hg' := hm.trans hmg
  apply (hf.mul hg (by positivity) (by positivity) hc (by positivity)
    (mul_le_mul_of_nonneg_left hmg ha) (le_mul_of_one_le_right hc (le_max_left _ _)) hk).mono
  · rw [pow_succ]
    linarith [show 0 ≤ 2^k*A*C*m by positivity]
  · have he : m * max 1 g' ≤ g' := by
      rcases le_total 1 g' with h|h
      · rw [max_eq_right h]
        exact mul_le_of_le_one_left hg' h1
      · rw [max_eq_left h, mul_one]; exact hmg
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 2^k*A*C by positivity)]

theorem boundedMul (hf : Tower x A A k f) (hg : Tower x C C k g)
    (ha : 0 ≤ A) (hc : 0 ≤ C) :
    Tower x (2^(k+1)*A*C) (2^(k+1)*A*C) k (fun y => f y * g y) := by
  cases k with
  | zero =>
    refine ⟨hf.1.mul hg.1, ?_⟩
    rw [abs_mul]
    apply (mul_le_mul hf.2 hg.2 (abs_nonneg _) ha).trans
    norm_num
    linarith [mul_nonneg ha hc]
  | succ k =>
    simpa using product (m := 1) (g' := 1) zero_le_one ha hc le_rfl le_rfl
      (by simpa using hf : Tower x (A*1) (A*1) (k+1) f)
      (by simpa using hg : Tower x C (C * max 1 1) (k+1) g) (Nat.succ_pos k)

end Tower

namespace Imm
open Geometry
variable {N : Manifold} [CompactSpace N] {n : ℕ} (e : Imm N n)

def Jets (u : Plane → N) (x : Plane) (k : ℕ) (A B : ℝ) : Prop :=
  ∀ i j, Tower x A B k (dir (e.coord i ∘ u) (axis j))

def DiskSmooth (u : Plane → N) := ∀ x ∈ ball (0 : Plane) 1,
    ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u x

theorem coeffTower (k : ℕ) (A : ℝ) (ha : 0 ≤ A)
    (b : N → ℝ) (hb : ContMDiff N.model 𝓘(ℝ, ℝ) ∞ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Plane → N) (x : Plane), DiskSmooth u →
    x ∈ ball 0 1 → ∀ B, e.Jets u x k A B → Tower x C C k (b ∘ u) := by
  induction k generalizing b with
  | zero =>
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuous.continuousOn
    refine ⟨max 0 C, le_max_left _ _, fun u x hu hx B _ => ?_⟩
    exact ⟨((hb _).comp x (hu x hx)).contDiffAt,
      (hC (u x) (mem_univ _)).trans (le_max_right _ _)⟩
  | succ k ih =>
    let b' := fun (i : Fin n) (y : N) => d b y (e.frame i y)
    have hb' (i) : ContMDiff N.model 𝓘(ℝ, ℝ) ∞ (b' i) :=
      contMDiffOn_univ.mp (Transport.Native.directional_smooth isOpen_univ hb.contMDiffOn (e.smoothFrame i))
    choose C hc hC using fun i => ih (b' i) (hb' i)
    obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuous.continuousOn
    let P := fun i => 2^(k+1)*A*C i
    refine ⟨max D (∑ i, P i), le_trans (Finset.sum_nonneg (fun i _ =>
      show 0 ≤ P i by unfold P; have := hc i; positivity)) (le_max_right _ _), ?_⟩
    intro u x hu hx B hJ
    refine ⟨((hb _).comp x (hu x hx)).contDiffAt,
      (hD (u x) (mem_univ _)).trans (le_max_left _ _), ?_⟩
    intro j
    have ht (i) := Tower.boundedMul (hJ i j).truncate
      (hC i u x hu hx A (fun a b => (hJ a b).truncate)) ha (hc i)
    let F := fun i y => dir (e.coord i ∘ u) (axis j) y * b' i (u y)
    apply ((Tower.sum Finset.univ F P P ht).mono (le_max_right _ _) (le_max_right _ _)).congr
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact e.coordChain (hu y hy) hb j


private theorem sumTower {ι : Type} [Fintype ι] {x : Plane} {m G : ℝ}
    {k : ℕ} {F : ι → Plane → ℝ} {C : ι → ℝ}
    (h : ∀ i, Tower x (C i * m) (C i * G) k (F i)) :
    Tower x ((∑ i, C i)*m) ((∑ i, C i)*G) k (fun y => ∑ i, F i y) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Tower.sum Finset.univ F _ _ h

theorem equationTower (h : RiemannianMetric N) {k : ℕ} (hk : 0 < k)
    {A : ℝ} (ha : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : Plane → N) (x : Plane), DiskSmooth u →
    e.Equation h u → x ∈ ball 0 1 → ∀ m G, 0 ≤ m → m ≤ 1 → m ≤ G →
    e.Jets u x k (A*m) (A*G) → ∀ i, Tower x (C*m) (C*G) k (flatLap (e.coord i ∘ u)) := by
  have ha' : 0 ≤ A := zero_le_one.trans ha
  choose C hc hC using fun i j l => e.coeffTower k A ha' _ (e.smoothQ h i j l)
  let K := 2^(k+1)*A*A
  have hk' : 0 ≤ K := by unfold K; positivity
  let R := fun i j l => 2^(k+1)*K*C i j l
  let S := fun i => ∑ _a : Fin 2, ∑ j, ∑ l, R i j l
  obtain ⟨D,hD⟩ := (Set.finite_range S).bddAbove
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  intro u x hu he hx m G hm hm1 hmg hJ i
  have hg := hm.trans hmg
  have hle := (hD (mem_range_self i)).trans (le_max_right (1:ℝ) D)
  have hJ' : e.Jets u x k A (A*G) := fun j a =>
    (hJ j a).mono (mul_le_of_le_one_right ha' hm1) le_rfl
  let F := fun (a : Fin 2) (j l : Fin n) y => dir (e.coord j ∘ u) (axis a) y *
    dir (e.coord l ∘ u) (axis a) y * e.Q h i j l (u y)
  have hF (a j l) : Tower x (R i j l*m) (R i j l*G) k (F a j l) := by
    have h1 := Tower.product hm ha' ha' hmg hm1 (hJ j a)
      ((hJ' l a).mono le_rfl (mul_le_mul_of_nonneg_left (le_max_right 1 G) ha')) hk
    exact Tower.product hm hk' (hc i j l) hmg hm1 h1
      ((hC i j l u x hu hx _ hJ').mono le_rfl
        (le_mul_of_one_le_right (hc i j l) (le_max_left _ _))) hk
  have h2 (a j) := sumTower (C := R i j) (F := F a j) (hF a j)
  have h3 (a) := sumTower (C := fun j => ∑ l, R i j l)
    (F := fun j y => ∑ l, F a j l y) (h2 a)
  have h4 := sumTower (C := fun _ : Fin 2 => ∑ j, ∑ l, R i j l)
    (F := fun a y => ∑ j, ∑ l, F a j l y) h3
  apply (h4.mono (mul_le_mul_of_nonneg_right hle hm) (mul_le_mul_of_nonneg_right hle hg)).congr
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  simpa only [F, mul_assoc] using he y hy i

end Imm
end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
open Filter
open scoped Topology

abbrev Word (k : ℕ) := Fin k → Fin 2

def partials : {k : ℕ} → Word k → (Plane → ℝ) → Plane → ℝ
  | 0, _, f => f
  | _+1, w, f => partials (Fin.tail w) (dir f (axis (w 0)))

variable {x : Plane} {k : ℕ} {f g : Plane → ℝ} {A B : ℝ}

theorem smoothPart (hf : ContDiffAt ℝ ∞ f x) (w : Word k) :
    ContDiffAt ℝ ∞ (partials w f) x := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    rw [partials]
    apply ih
    exact (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem Tower.top (hf : Tower x A B k f) (w : Word k) : |partials w f x| ≤ B := by
  induction k generalizing f with
  | zero => exact hf.2
  | succ k ih => exact ih (hf.2.2 (w 0)) (Fin.tail w)

theorem promote (hf : Tower x A A k f)
    (hd : ∀ (w : Word k) (i : Fin 2), |dir (partials w f) (axis i) x| ≤ B) :
    Tower x A B (k+1) f := by
  induction k generalizing f with
  | zero =>
    refine ⟨hf.1,hf.2,fun i => ?_⟩
    exact ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiffAt_const, hd (fun _ => 0) i⟩
  | succ k ih =>
    refine ⟨hf.1,hf.2.1,fun i => ih (hf.2.2 i) ?_⟩
    intro w j
    simpa only [partials, Fin.cons_zero, Fin.tail_cons] using hd (Fin.cons i w) j

private theorem dirComm (hf : ContDiffAt ℝ ∞ f x) (a b : Plane) :
    dir (dir f a) b x = dir (dir f b) a x := by
  have hd := ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he (v w : Plane) : dir (dir f v) w x = fderiv ℝ (fderiv ℝ f) x w v := by
    unfold dir
    rw [(hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)).fderiv]
    simp
  rw [he,he]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

theorem partialsCongr (he : f =ᶠ[𝓝 x] g) (w : Word k) :
    partials w f =ᶠ[𝓝 x] partials w g := by
  induction k generalizing f g with
  | zero => exact he
  | succ k ih =>
    rw [partials, partials]
    apply ih
    filter_upwards [he.eventuallyEq_nhds] with y hy
    unfold dir
    rw [hy.fderiv_eq]

theorem partialsLap (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (w : Word k) :
    flatLap (partials w f) x = partials w (flatLap f) x := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    rw [partials, partials, ih (smoothDir hf _) hx]
    refine (partialsCongr (x := x) (f := flatLap (dir f (axis (w 0)))) (g := dir (flatLap f) (axis (w 0))) ?_ (Fin.tail w)).self_of_nhds
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have comm (a b : Plane) :
        dir (dir (dir f a) b) b y = dir (dir (dir f b) b) a y := by
      have he : dir (dir f a) b =ᶠ[𝓝 y] dir (dir f b) a :=
        (isOpen_ball.eventually_mem hy).mono fun z hz =>
          dirComm (hf.contDiffAt (isOpen_ball.mem_nhds hz)) a b
      exact (congrArg (fun L : Plane →L[ℝ] ℝ => L b) he.fderiv_eq).trans
        (dirComm ((smoothDir hf b).contDiffAt (isOpen_ball.mem_nhds hy)) a b)
    have hd (i : Fin 2) : DifferentiableAt ℝ (dir (dir f (axis i)) (axis i)) y :=
      ((smoothDir (smoothDir hf _) _).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    simp only [flatLap, Fin.sum_univ_two, comm]
    rw [show flatLap f = fun z => dir (dir f (axis 0)) (axis 0) z + dir (dir f (axis 1)) (axis 1) z by funext z; simp only [flatLap, Fin.sum_univ_two]]
    exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (axis (w 0)))
      (fderiv_fun_add (hd 0) (hd 1))).symm

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk.Imm
variable {N : Manifold} [CompactSpace N] {n : ℕ} (e : Imm N n)

theorem boost (h : RiemannianMetric N) (k : ℕ)
    {A a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hA : 1 ≤ A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (u : Plane → N), DiskSmooth u → e.Equation h u →
    ∀ m, 0 ≤ m → m ≤ 1 → (∀ x ∈ closedBall (0 : Plane) b, e.Jets u x k (A*m) (A*m)) →
    ∀ x ∈ ball (0 : Plane) a, e.Jets u x (k+1) (D*m) (D*m) := by
  obtain ⟨C,hc,he⟩ := e.equationTower h (Nat.succ_pos k) hA
  let D := max A (64*C*A/(b-a))
  refine ⟨D, hA.trans (le_max_left _ _), ?_⟩
  intro u hu hu' m hm hm' hj
  have hA' := zero_le_one.trans hA
  have hin : closedBall (0 : Plane) b ⊆ U := closedBall_subset_ball hb
  let I := Fin n × Fin 2 × Word k
  let F := fun p : I => partials p.2.2 (dir (e.coord p.1 ∘ u) (axis p.2.1))
  have sf (i : Fin n) : ContDiffOn ℝ ∞ (e.coord i ∘ u) U := fun y hy =>
    (((e.smoothCoord i _).comp y (hu y hy)).contDiffAt).contDiffWithinAt
  have hs (p : I) (y) (hy : y ∈ closedBall (0 : Plane) b) :
      ContDiffAt ℝ ∞ (F p) y :=
    smoothPart (hj y hy p.1 p.2.1).smooth p.2.2
  have hv (p : I) (y) (hy : y ∈ closedBall (0 : Plane) b) :
      |F p y| ≤ A*m := (hj y hy p.1 p.2.1).top p.2.2
  have hd : ∃ D : ℝ, ∀ p i, ∀ y ∈ closedBall (0 : Plane) b, |dir (F p) (axis i) y| ≤ D := by
    have hc' (q : I × Fin 2) :
        ContinuousOn (dir (F q.1) (axis q.2)) (closedBall (0 : Plane) b) := by
      intro y hy
      have hdiff : ContDiffAt ℝ ∞ (dir (F q.1) (axis q.2)) y :=
        ((hs q.1 y hy).fderiv_right (by simp)).clm_apply contDiffAt_const
      exact hdiff.continuousAt.continuousWithinAt
    choose B hB using fun q => (isCompact_closedBall _ _).exists_bound_of_continuousOn (hc' q)
    obtain ⟨D,hD⟩ := (Set.finite_range B).bddAbove
    exact ⟨D, fun p i y hy => (hB (p,i) y hy).trans (hD (mem_range_self _))⟩
  have hl (y) (hy : y ∈ closedBall (0 : Plane) b) (G : ℝ) (hg : 0 ≤ G)
      (hg' : ∀ p i, |dir (F p) (axis i) y| ≤ G) (p : I) :
      |flatLap (F p) y| ≤ C*(A*m+G) := by
    have hmg : m ≤ A*m+G := by nlinarith
    have hj' : e.Jets u y (k+1) (A*m) (A*(A*m+G)) := by
      intro i j
      apply promote (hj y hy i j)
      intro w l
      exact (hg' (i,j,w) l).trans ((le_add_of_nonneg_left (by positivity : 0 ≤ A*m)).trans
        (le_mul_of_one_le_left (by positivity) hA))
    have hh := (he u y hu hu' (hin hy) m _ hm hm' hmg hj' p.1).top (Fin.cons p.2.1 p.2.2)
    rw [← partialsLap (sf p.1) (hin hy)] at hh
    simpa only [partials, Fin.cons_zero, Fin.tail_cons, F] using hh
  have hi := interiorSystem F ha hab hb.le (mul_nonneg hA' hm) hc hs hv hd hl
  intro x hx i j
  apply Tower.mono (A := A*m) (B := D*m) _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hm) le_rfl
  apply promote (hj x (ball_subset_closedBall (ball_subset_ball hab.le hx)) i j)
  intro w l
  apply (hi (i,j,w) l x hx).trans
  rw [← mul_assoc, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm

end IndexGeometry.GEO12.HarmonicDisk.Imm

namespace IndexGeometry.GEO12.HarmonicDisk
variable {k : ℕ} {x : Plane} {f : Plane → ℝ} {A B : ℝ}

theorem Tower.norm_bound (hf : Tower x A B k f) (hb : 0 ≤ B) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ 2^k*B := by
  induction k generalizing f with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul]
    exact hf.2
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.1.fderiv_right (by simp)
    rw [pow_succ', mul_assoc, mul_assoc]
    apply planeBound _ (by positivity)
    intro i
    let L : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (axis i)
    have ha := (iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) x).le_of_opNorm_le
      (ih (hf.2.2 i)) m
    rw [L.iteratedFDeriv_comp_left hd (by simp)] at ha
    rw [← show axis i = EuclideanSpace.single i 1 by simp [axis]]
    rw [← mul_assoc]
    exact ha

private theorem normAmbient {n : ℕ} (v : Ambient n) (ha : 0 ≤ A)
    (hv : ∀ i, ‖v i‖ ≤ A) : ‖v‖ ≤ n * A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    ‖v‖ = ‖∑ i, (b.repr v) i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖(b.repr v) i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, A := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, b.norm_eq_one, mul_one]
      exact hv i
    _ = _ := by simp

theorem Imm.Jets.norm_bound {N : Manifold} {n : ℕ} {e : Imm N n} {u : Plane → N}
    (hj : e.Jets u x k A A) (ha : 0 ≤ A)
    (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u x) :
    ‖iteratedFDeriv ℝ (k+1) (e.val ∘ u) x‖ ≤ n * (2^(k+1)*A) := by
  have hs := ((e.smooth _).comp x hu).contDiffAt
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [mul_assoc]
  apply normAmbient _ (by positivity)
  intro i
  let L : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj i
  have ht : Tower x (max A |e.coord i (u x)|) A (k+1) (e.coord i ∘ u) :=
    ⟨((e.smoothCoord i _).comp x hu).contDiffAt, le_max_right _ _, fun j => (hj i j).mono (le_max_left _ _) le_rfl⟩
  have hh := (iteratedFDeriv ℝ (k+1) (L ∘ e.val ∘ u) x).le_of_opNorm_le
    (ht.norm_bound ha) m
  rw [L.iteratedFDeriv_comp_left hs (by simp)] at hh
  exact hh

end IndexGeometry.GEO12.HarmonicDisk

namespace IndexGeometry.GEO12.HarmonicDisk
variable {N : Manifold} {n : ℕ}
theorem Small.mono {h : RiemannianMetric N} {u : Plane → N} {c : Plane} {r ε δ : ℝ}
    (hu : Small h u c r ε) (hle : ε ≤ δ) : Small h u c r δ :=
  ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.trans_le hle⟩

theorem Small.scaledSmooth {h : RiemannianMetric N} {u : Plane → N} {c : Plane} {r ε : ℝ}
    (hu : Small h u c r ε) : Imm.DiskSmooth (fun y => u (c + r • y)) := by
  intro x hx
  have hz : c + r • x ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hu.1]
    exact mul_lt_of_lt_one_right hu.1 (by simpa using hx)
  have hd : ContDiff ℝ ∞ (fun y : Plane => c + r • y) := by fun_prop
  exact ((hu.2.1 _ hz).contMDiffAt (isOpen_ball.mem_nhds hz)).comp x hd.contDiffAt.contMDiffAt

theorem Imm.initialJets (e : Imm N n) {u : Plane → N} {x : Plane}
    (hu : ContMDiffAt 𝓘(ℝ, Plane) N.model ∞ u x) {A : ℝ}
    (hb : ‖iteratedFDeriv ℝ 1 (e.val ∘ u) x‖ ≤ A) :
    e.Jets u x 0 A A := by
  intro i j
  have hc := ((e.smoothCoord i _).comp x hu).contDiffAt
  refine ⟨(hc.fderiv_right (by simp)).clm_apply contDiffAt_const, ?_⟩
  rw [norm_iteratedFDeriv_one] at hb
  have he : dir (e.coord i ∘ u) (axis j) x = D (e.val ∘ u) j x i :=
    projectDir (((e.smooth _).comp x hu).contDiffAt.differentiableAt (by simp)) i j
  rw [he, ← Real.norm_eq_abs]
  apply (PiLp.norm_apply_le _ _).trans
  exact ((fderiv ℝ (e.val ∘ u) x).le_opNorm (axis j)).trans
    (by rw [axis.norm_eq_one, mul_one]; exact hb)

theorem Imm.allJets [CompactSpace N] (e : Imm N n) (h : RiemannianMetric N)
    {ε : ℝ} (he : ε ≤ 1)
    (hfirst : ∀ θ : ℝ, θ < 1 → ∃ A : ℝ, 0 < A ∧
      ∀ (u : Plane → N) c r, Small h u c r ε → ∀ z ∈ ball (0 : Plane) θ,
        ‖iteratedFDeriv ℝ 1 (fun y : Plane => e.val (u (c + r • y))) z‖ ≤
          A * Real.sqrt (∫ y in ball c r, density h u y))
    (k : ℕ) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : Plane → N) c r, Small h u c r ε →
      ∀ z ∈ ball (0 : Plane) θ,
        let M := A * Real.sqrt (∫ y in ball c r, density h u y)
        e.Jets (fun t => u (c + r • t)) z k M M := by
  induction k generalizing θ with
  | zero =>
    obtain ⟨A,_,hA⟩ := hfirst θ ht'
    refine ⟨max 1 A, le_max_left _ _, fun u c r hu z hz => ?_⟩
    exact e.initialJets (hu.scaledSmooth z (ball_subset_ball ht'.le hz))
      ((hA u c r hu z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  | succ k ih =>
    obtain ⟨b, htB, hb⟩ := exists_between ht'
    obtain ⟨a, hba, ha⟩ := exists_between hb
    obtain ⟨A,hA,hbound⟩ := ih a (ht.trans (htB.trans hba)) ha
    obtain ⟨D,hD,hboost⟩ := e.boost h k ht htB hb hA
    refine ⟨D,hD,fun u c r hu z hz => ?_⟩
    have hm := Real.sqrt_le_one.mpr (hu.2.2.2.2.le.trans he)
    exact hboost _ hu.scaledSmooth (e.scaledEquation h hu) _ (Real.sqrt_nonneg _) hm
      (fun x hx => hbound u c r hu x (closedBall_subset_ball hba hx)) z hz

theorem estimates : Specs.IndexGeometry.GEO12.HarmonicDisk.estimates := by
  intro N _ h
  obtain ⟨ε,C,hε,hC,hgrad⟩ := gradientEstimate h
  obtain ⟨δ,hδ,hfirst⟩ := scaledFirst h (diskBochner h)
  let η := min ε (min δ 1)
  have hη : 0 < η := by unfold η; positivity
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,C,hη,hC,fun u c r hu => hgrad u c r (hu.mono (min_le_left _ _)), ?_⟩
  intro n e he _ hi θ ht ht' k
  let F : Imm N n := ⟨e,he,hi⟩
  have hj := F.allJets h hη1 (fun a ha => by
    obtain ⟨A,hA,hb⟩ := hfirst n e he hi a ha
    exact ⟨A,hA,fun u c r hu => hb u c r (hu.mono hηδ)⟩) k θ ht ht'
  obtain ⟨A,hA,hb⟩ := hj
  refine ⟨max 1 (n * (2^(k+1)*A)), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro u c r hu z hz
  have ha := zero_le_one.trans hA
  have hh := (hb u c r hu z hz).norm_bound (by positivity)
    (hu.scaledSmooth z (ball_subset_ball ht'.le hz))
  apply hh.trans
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end IndexGeometry.GEO12.HarmonicDisk
