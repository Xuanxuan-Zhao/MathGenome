import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TransposeHomotopy
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Forms
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
open TopologicalSpace P102.U4 MeasureTheory Set
namespace JointAnalysis.AN11
open Expected
variable {d n : ℕ} {B : Opens (Space d)}

def transposeForm (T : Fin d → TestSpace ℂ B →L[ℂ] TestSpace ℂ B) :
    ScalarForm B (n+1) →ₗ[ℂ] ScalarForm B n where
  toFun ω := ∑ j, (ContinuousLinearMap.precomp ℂ (T j)).toLinearMap.compAlternatingMap
    (ω.curryLeft (Pi.basisFun ℂ (Fin d) j))
  map_add' ω η := by
    simp only [AlternatingMap.curryLeft_add, LinearMap.add_apply,
      LinearMap.compAlternatingMap_add, Finset.sum_add_distrib]
  map_smul' c ω := by
    simp only [AlternatingMap.curryLeft_smul, LinearMap.smul_apply,
      LinearMap.compAlternatingMap_smul, Finset.smul_sum, RingHom.id_apply]

theorem transposeForm_coeff (T : Fin d → TestSpace ℂ B →L[ℂ] TestSpace ℂ B)
    (ω : ScalarForm B (n+1)) (I : Fin n → Fin d) (φ : TestSpace ℂ B) :
    coefficientValue (transposeForm T ω) I φ =
    ∑ j, coefficientValue ω (Fin.cons j I) (T j φ) := by
  let ev : ScalarForm B n →+ ℂ :=
    { toFun := fun η => coefficientValue η I φ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  unfold transposeForm
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  change ev (∑ j, (ContinuousLinearMap.precomp ℂ (T j)).toLinearMap.compAlternatingMap (ω.curryLeft (Pi.basisFun ℂ (Fin d) j))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ω (Fin.cons (Pi.basisFun ℂ (Fin d) j)
    (fun i => Pi.basisFun ℂ (Fin d) (I i))) (T j φ) = _
  unfold coefficientValue
  congr 2
  funext i
  cases i using Fin.cases <;> simp

theorem transposeForm_weak (T : Fin d → TestSpace ℂ B →L[ℂ] TestSpace ℂ B)
    (X : Type) [TopologicalSpace X] (u : X → ScalarForm B (n+1))
    (h : ∀ I φ, Continuous fun x => coefficientValue (u x) I φ)
    (I : Fin n → Fin d) (φ : TestSpace ℂ B) :
    Continuous fun x => coefficientValue (transposeForm T (u x)) I φ := by
  simp_rw [transposeForm_coeff]
  exact continuous_finsetSum _ fun j _ => h _ _

namespace Homotopy
variable (θ φ : TestSpace ℂ B) (j : Fin d)

/-- Integrate over the displacement v = x - a. -/
def kernel (t : ℝ) (y v : Space d) : ℂ :=
  θ (y - t • v) * ↑(v j) * φ (y + (1-t) • v)

def transform (n : ℕ) (y : Space d) : ℂ :=
  ∫ t in Icc (0:ℝ) 1, t^n • ∫ v, kernel θ φ j t y v

private lemma dilate (F : Space d → ℂ) {s : ℝ} (hs : 0 < s) :
    ((s^(d+1))⁻¹ : ℝ) • (∫ x, F x) = ∫ v, s⁻¹ • F (s • v) := by
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume F s (hR := hs.le),
    smul_smul, pow_succ, mul_inv_rev]
  simp [Space]

lemma low_eq {t : ℝ} (ht : t < 1) (y : Space d) :
    lowKernel θ φ j t y = ∫ v, kernel θ φ j t y v := by
  unfold lowKernel
  rw [← integral_add_left_eq_self _ y, dilate _ (sub_pos.mpr ht)]
  apply integral_congr_ae
  filter_upwards with v
  have he : (1-t)⁻¹ • (y - t • (y + (1-t) • v)) = y - t • v := by
    rw [show y - t • (y + (1-t) • v) = (1-t) • (y - t • v) by module,
      inv_smul_smul₀ (sub_pos.mpr ht).ne']
  simp only [he, kernel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    add_sub_cancel_left, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
  have h : (↑(1-t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht).ne'
  field_simp

lemma high_eq {t : ℝ} (ht : 0 < t) (y : Space d) :
    highKernel θ φ j t y = ∫ v, kernel θ φ j t y v := by
  unfold highKernel
  rw [← integral_sub_left_eq_self _ volume y, dilate _ ht]
  apply integral_congr_ae
  filter_upwards with v
  have he : t⁻¹ • (y - (1-t) • (y - t • v)) = y + (1-t) • v := by
    rw [show y - (1-t) • (y - t • v) = t • (y + (1-t) • v) by module,
      inv_smul_smul₀ ht.ne']
  simp only [he, kernel, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    sub_sub_cancel, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
  have h : (↑t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

lemma split_formula (n : ℕ) (y : Space d) :
    transform θ φ j n y = ∫ t in Icc (0:ℝ) 1, t^n •
    (if t ≤ 1/2 then lowKernel θ φ j t y else highKernel θ φ j t y) := by
  apply integral_congr_ae
  filter_upwards with t
  split
  · rw [low_eq θ φ j (by linarith : t < 1)]
  · rw [high_eq θ φ j (by linarith : 0 < t)]

theorem compact_hull {s : Set (Space d)} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  have aux (m : ℕ) : ∃ C : Set (Space d), IsCompact C ∧ C ⊆ convexHull ℝ s ∧
      ∀ t : Finset (Space d), ↑t ⊆ s → t.card ≤ m → convexHull ℝ (t : Set _) ⊆ C := by
    induction m with
    | zero =>
      refine ⟨∅, isCompact_empty, empty_subset _, fun t _ ht => ?_⟩
      simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
    | succ m ih =>
      obtain ⟨C,hC,hsub,hcover⟩ := ih
      let F : ℝ × Space d × Space d → Space d :=
        fun p => (1-p.1) • p.2.1 + p.1 • p.2.2
      let A := Icc (0:ℝ) 1 ×ˢ s ×ˢ C
      have hc : IsCompact A := isCompact_Icc.prod (hs.prod hC)
      refine ⟨s ∪ F '' A, hs.union (hc.image (by unfold F; fun_prop)),
        union_subset (subset_convexHull _ _) ?_, ?_⟩
      · rintro _ ⟨⟨u,x,y⟩,⟨hu,hx,hy⟩,rfl⟩
        exact convex_convexHull ℝ s (subset_convexHull _ _ hx) (hsub hy)
          (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
      intro t ht hcard
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x t hx _ =>
        rw [Finset.coe_insert] at ht ⊢
        have hxs := ht (mem_insert x _)
        by_cases h : t.Nonempty
        · rw [convexHull_insert (Finset.coe_nonempty.mpr h)]
          intro z hz
          obtain ⟨a,ha,b,hb,hz⟩ := mem_convexJoin.mp hz
          rw [segment_eq_image] at hz
          obtain ⟨u,hu,rfl⟩ := hz
          rw [Finset.card_insert_of_notMem hx] at hcard
          exact Or.inr ⟨(u,a,b),⟨hu, (mem_singleton_iff.mp ha).symm ▸ hxs,
            hcover t ((subset_insert _ _).trans ht) (Nat.le_of_succ_le_succ hcard) hb⟩,rfl⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, insert_empty_eq,
            convexHull_singleton]
          exact singleton_subset_iff.mpr (Or.inl hxs)
  obtain ⟨C,hC,hsub,hcover⟩ := aux (d+1)
  suffices convexHull ℝ s ⊆ C by rwa [Subset.antisymm this hsub]
  rw [convexHull_eq_union]
  refine iUnion_subset fun t => iUnion_subset fun ht => iUnion_subset fun hi =>
    hcover t ht ?_
  have h := hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simpa [Space] using h

lemma transform_tsupport (n : ℕ) {K : Set (Space d)} (hc : IsCompact K)
    (hφ : tsupport φ ⊆ K) :
    tsupport (transform θ φ j n) ⊆ convexHull ℝ (tsupport θ ∪ K) := by
  apply closure_minimal _ (compact_hull (θ.hasCompactSupport.union hc)).isClosed
  intro y hy
  by_contra h
  apply hy
  unfold transform
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  suffices (∫ v, kernel θ φ j t y v) = 0 by simp [this, smul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards with v
  unfold kernel
  by_cases ha : θ (y - t • v) = 0
  · simp [ha, zero_mul, zero_mul]
  by_cases hx : φ (y + (1-t) • v) = 0
  · simp [hx, mul_zero]
  exfalso
  apply h
  have ha' : y - t • v ∈ tsupport θ := subset_tsupport _ ha
  have hx' : y + (1-t) • v ∈ K := hφ (subset_tsupport _ hx)
  convert convex_convexHull ℝ (tsupport θ ∪ K)
    (subset_convexHull _ _ (Or.inl ha')) (subset_convexHull _ _ (Or.inr hx'))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _) using 1
  module

open scoped ContDiff
open Filter
section Integration
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  {μ : Measure A} [IsFiniteMeasureOnCompacts μ] {K : Set A}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma compact_integral_estimate (hK : IsCompact K) (m : ℕ)
    (F : Space d → A → E) (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ m (fun x => ∫ a in K, F x a ∂μ) ∧
    ∀ (x : Space d) (C : ℝ), (∀ a ∈ K, ‖iteratedFDeriv ℝ m (fun z => F z a) x‖ ≤ C) →
    ‖iteratedFDeriv ℝ m (fun z => ∫ a in K, F z a ∂μ) x‖ ≤ C * (μ.restrict K).real univ := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  induction m generalizing E with
  | _ =>
    let D : Space d → A → Space d →L[ℝ] E := fun x a => fderiv ℝ (fun z => F z a) x
    have hd : ContDiff ℝ ∞ (Function.uncurry D) := by
      have h : ContDiff ℝ ∞ (Function.uncurry (fun p : Space d × A => fun z => F z p.2)) :=
        hf.comp (show ContDiff ℝ ∞ (fun q : (Space d × A) × Space d => (q.2,q.1.2)) by fun_prop)
      exact h.fderiv contDiff_fst (by simp)
    have deriv (x : Space d) : HasFDerivAt (fun z => ∫ a in K, F z a ∂μ)
        (∫ a in K, D x a ∂μ) x := by
      obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
        hd.continuous.continuousOn
      have cf (z : Space d) : Continuous (F z) := hf.continuous.comp (continuous_const.prodMk continuous_id)
      have cd : Continuous (D x) := hd.continuous.comp (continuous_const.prodMk continuous_id)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
        (Metric.closedBall_mem_nhds x zero_lt_one)
        (Eventually.of_forall fun z => (cf z).aestronglyMeasurable)
        ((cf x).continuousOn.integrableOn_compact hK) cd.aestronglyMeasurable ?_
        (integrable_const C) ?_
      · filter_upwards [ae_restrict_mem hK.measurableSet] with a ha z hz
        exact hC (z,a) ⟨hz,ha⟩
      · exact Eventually.of_forall fun a z _ =>
          ((hf.comp (show ContDiff ℝ ∞ (fun u : Space d => (u,a)) by fun_prop)).differentiable
            (by simp) z).hasFDerivAt
    first
    | constructor
      · exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (deriv x).continuousAt)
      · intro x C h
        simp only [norm_iteratedFDeriv_zero] at *
        exact norm_integral_le_of_norm_le_const
          ((ae_restrict_mem hK.measurableSet).mono fun a ha => h a ha)
    | rename_i m ih _ _ _
      have eq : fderiv ℝ (fun z => ∫ a in K, F z a ∂μ) = fun x => ∫ a in K, D x a ∂μ :=
        funext fun x => (deriv x).fderiv
      obtain ⟨reg,bnd⟩ := ih D hd
      constructor
      · rw [Nat.cast_succ, contDiff_succ_iff_fderiv, eq]
        exact ⟨fun x => (deriv x).differentiableAt, by simp, reg⟩
      · intro x C h
        rw [← norm_iteratedFDeriv_fderiv, eq]
        apply bnd
        intro a ha
        change ‖iteratedFDeriv ℝ m (fderiv ℝ (fun z => F z a)) x‖ ≤ C
        rw [norm_iteratedFDeriv_fderiv]
        exact h a ha
end Integration

open scoped Pointwise
def params (K : Set (Space d)) := Icc (0:ℝ) 1 ×ˢ (K - tsupport θ)

lemma params_compact {K : Set (Space d)} (h : IsCompact K) :
    IsCompact (params θ K) :=
  isCompact_Icc.prod (by
    change IsCompact (Set.image2 (· - ·) K (tsupport θ))
    rw [← Set.image_prod]
    exact (h.prod θ.hasCompactSupport).image (continuous_fst.sub continuous_snd))

def integrand (n : ℕ) (y : Space d) (p : ℝ × Space d) : ℂ :=
  ((p.1^n : ℝ) : ℂ) * ↑(p.2 j) *
    (θ (y - p.1 • p.2) * φ (y + (1-p.1) • p.2))

lemma integrand_smooth (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (integrand θ φ j n)) := by
  have hθ := θ.contDiff
  have hφ := φ.contDiff
  unfold Function.uncurry integrand
  change ContDiff ℝ ∞ (fun a : Space d × ℝ × Space d => Complex.ofRealCLM (a.2.1^n) * Complex.ofRealCLM ((EuclideanSpace.proj j : Space d →L[ℝ] ℝ) a.2.2) * (θ (a.1 - a.2.1 • a.2.2) * φ (a.1 + (1-a.2.1) • a.2.2)))
  fun_prop

lemma integrand_int (n : ℕ) (y : Space d) {K : Set (Space d)} (h : IsCompact K) :
    IntegrableOn (integrand θ φ j n y) (params θ K) (volume.prod volume) := by
  have hf : Continuous (integrand θ φ j n y) :=
    (integrand_smooth θ φ j n).continuous.comp (continuous_const.prodMk continuous_id)
  exact hf.continuousOn.integrableOn_compact (params_compact θ h)

lemma transform_eq (n : ℕ) {K : Set (Space d)} (h : IsCompact K) (hφ : tsupport φ ⊆ K) :
    transform θ φ j n = fun y =>
      ∫ p in params θ K, integrand θ φ j n y p ∂volume.prod volume := by
  funext y
  have hi := integrand_int θ φ j n y h
  unfold IntegrableOn params at hi
  rw [← Measure.prod_restrict] at hi
  unfold params
  rw [← Measure.prod_restrict, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_smul]
  have hs : Function.support (fun v => t^n • kernel θ φ j t y v) ⊆ K - tsupport θ := by
    intro v hv
    have ha : θ (y - t • v) ≠ 0 := fun he => hv (by simp [kernel, he])
    have hx : φ (y + (1-t) • v) ≠ 0 := fun he => hv (by simp [kernel, he])
    exact ⟨_, hφ (subset_tsupport _ hx), _, subset_tsupport _ ha, by module⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K - tsupport θ)
    (fun v hv => not_not.mp fun hn => hv (hs hn))]
  apply integral_congr_ae
  filter_upwards with v
  simp only [integrand, kernel, Complex.real_smul]
  ring

lemma smooth_transform (n : ℕ) : ContDiff ℝ ∞ (transform θ φ j n) := by
  rw [transform_eq θ φ j n φ.hasCompactSupport Subset.rfl]
  exact contDiff_iff_forall_nat_le.mpr fun m _ =>
    (compact_integral_estimate (μ := volume.prod volume) (params_compact θ φ.hasCompactSupport)
      m _ (integrand_smooth θ φ j n)).1

variable {K : Compacts (Space d)}

lemma deriv_bound (n m : ℕ) (hK : (K : Set (Space d)) ⊆ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : FixedSupport d ℂ K) (y : Space d),
      ‖iteratedFDeriv ℝ m (transform θ (stageInclusion ℂ hK f) j n) y‖ ≤
        C * ((Finset.range (m+1)).sup (frechetSeminorm ℂ K)) f := by
  let A := params θ (K : Set (Space d))
  let μ := (volume.prod volume : Measure (ℝ × Space d))
  let c : ℝ × Space d → ℂ := fun p => ↑(p.1^n) * (↑(p.2 j) : ℂ)
  have hc : Continuous c := by unfold c; fun_prop
  obtain ⟨M,hM⟩ := (params_compact θ K.isCompact).exists_bound_of_continuousOn hc.continuousOn
  let L : Compacts (Space d) := ⟨tsupport θ, θ.hasCompactSupport⟩
  let g : FixedSupport d ℂ L := .of_support_subset θ.contDiff subset_closure
  let a := fun i => (m.choose i : ℝ) * frechetSeminorm ℂ L i g
  have ha (i) : 0 ≤ a i := mul_nonneg (by positivity) (apply_nonneg _ _)
  let S := ∑ i ∈ Finset.range (m+1), a i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => ha i
  refine ⟨|M| * S * (μ.restrict A).real univ, by positivity, ?_⟩
  intro f y
  let P := ((Finset.range (m+1)).sup (frechetSeminorm ℂ K)) f
  have hp : 0 ≤ P := apply_nonneg _ _
  rw [transform_eq θ _ j n K.isCompact f.tsupport_subset, mul_right_comm]
  apply (compact_integral_estimate (μ := μ) (params_compact θ K.isCompact) m _
    (integrand_smooth θ (stageInclusion ℂ hK f) j n)).2
  intro p h
  let u := fun z : Space d => θ (z - p.1 • p.2)
  let w := fun z : Space d => f (z + (1-p.1) • p.2)
  have hu : ContDiff ℝ ∞ u := θ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hw : ContDiff ℝ ∞ w := f.contDiff.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ m (c p • (fun z => u z * w z)) y‖ ≤ |M| * S * P
  rw [iteratedFDeriv_const_smul_apply (((hu.mul hw).of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)).contDiffAt),
    norm_smul, mul_assoc]
  apply mul_le_mul ((hM p h).trans (le_abs_self _)) _ (norm_nonneg _) (abs_nonneg _)
  apply (norm_iteratedFDeriv_mul_le hu hw y (by simp : (m : WithTop ℕ∞) ≤ ∞)).trans
  unfold S
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold u w
  rw [iteratedFDeriv_comp_sub, iteratedFDeriv_comp_add_right]
  have h1 : ‖iteratedFDeriv ℝ i θ (y - p.1 • p.2)‖ ≤ frechetSeminorm ℂ L i g :=
    ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ (f := g)
  have h2 : ‖iteratedFDeriv ℝ (m-i) f (y + (1-p.1) • p.2)‖ ≤ P :=
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
      (Seminorm.le_finset_sup_apply (Finset.mem_range.mpr (by omega)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _) (ha i)

def hull (K : Compacts (Space d)) : Compacts (Space d) :=
  ⟨convexHull ℝ (tsupport θ ∪ (K : Set _)), compact_hull (θ.hasCompactSupport.union K.isCompact)⟩

lemma hull_sub (hb : Convex ℝ (B : Set (Space d))) (hk : (K : Set (Space d)) ⊆ B) :
    (hull θ K : Set (Space d)) ⊆ B :=
  convexHull_min (union_subset θ.tsupport_subset hk) hb

set_option maxHeartbeats 800000 in
def stage (n : ℕ) (hk : (K : Set (Space d)) ⊆ B) :
    FixedSupport d ℂ K →L[ℂ] FixedSupport d ℂ (hull θ K) := by
  refine ContDiffMapSupportedIn.mkCLM ℂ
    (fun f => transform θ (stageInclusion ℂ hk f) j n) ?_ ?_
    (fun f => smooth_transform θ _ j n) ?_ ?_
  · intro f g x
    rw [transform_eq θ _ j n K.isCompact (f+g).tsupport_subset,
        transform_eq θ _ j n K.isCompact f.tsupport_subset,
        transform_eq θ _ j n K.isCompact g.tsupport_subset]
    rw [← integral_add (integrand_int θ (stageInclusion ℂ hk f) j n x K.isCompact)
      (integrand_int θ (stageInclusion ℂ hk g) j n x K.isCompact)]
    apply integral_congr_ae
    filter_upwards with p
    unfold integrand
    rw [show ⇑(stageInclusion ℂ hk (f + g)) = fun z => f z + g z from rfl, mul_add, mul_add]
    rfl
  · intro c f x
    rw [transform_eq θ _ j n K.isCompact (c • f).tsupport_subset,
        transform_eq θ _ j n K.isCompact f.tsupport_subset]
    simp only [← integral_smul]
    apply integral_congr_ae
    filter_upwards with p
    unfold integrand
    rw [show ⇑(stageInclusion ℂ hk (c • f)) = fun z => c • f z from rfl, mul_smul_comm, mul_smul_comm]
    rfl
  · intro f x hx
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hx (transform_tsupport θ _ j n K.isCompact f.tsupport_subset h)
  · intro i _
    obtain ⟨C,hC,h⟩ := deriv_bound θ j n i hk
    exact ⟨Finset.range (i+1), C, hC, fun f x _ => h f x⟩

def testMap (n : ℕ) (hb : Convex ℝ (B : Set (Space d))) :
    TestSpace ℂ B →L[ℂ] TestSpace ℂ B :=
  TestFunction.limitCLM ℂ (fun φ =>
    ⟨transform θ φ j n, smooth_transform θ φ j n,
      (compact_hull (θ.hasCompactSupport.union φ.hasCompactSupport)).of_isClosed_subset
        (isClosed_tsupport _) (transform_tsupport θ φ j n φ.hasCompactSupport Subset.rfl),
      (transform_tsupport θ φ j n φ.hasCompactSupport Subset.rfl).trans
        (convexHull_min (union_subset θ.tsupport_subset φ.tsupport_subset) hb)⟩)
    (fun _ hk => (stageInclusion ℂ (hull_sub θ hb hk)).comp (stage θ j n hk))
    (fun _ _ _ => TestFunction.ext fun _ => rfl)

lemma stage_bound (n : ℕ) (hk : (K : Set (Space d)) ⊆ B) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f,
      coordinateSupSeminorm ℂ (hull θ K) m (stage θ j n hk f) ≤
        C * coordinateSupSeminorm ℂ K m f := by
  choose C hC he using fun i => deriv_bound θ j n i hk
  let R := Finset.range (m+1)
  let D := ∑ i ∈ R, (d:ℝ)^i
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨(∑ i ∈ R, C i) * D, mul_nonneg (Finset.sum_nonneg fun i _ => hC i) hD, ?_⟩
  intro f
  have hf : 0 ≤ coordinateSupSeminorm ℂ K m f := apply_nonneg _ _
  apply (coordinateSup_le_frechet ℂ _ _ _).trans
  rw [mul_assoc]
  have hpos := mul_nonneg (Finset.sum_nonneg (s := R) fun i _ => hC i) (mul_nonneg hD hf)
  apply Seminorm.finset_sup_apply_le hpos
  intro i hi
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ hpos _ _).mpr
  intro x _
  apply (he i f x).trans
  apply mul_le_mul (Finset.single_le_sum (fun j _ => hC j) hi) _ (apply_nonneg _ _)
    (Finset.sum_nonneg fun i _ => hC i)
  apply Seminorm.finset_sup_apply_le (mul_nonneg hD hf)
  intro k hk'
  have hkm : k ≤ m := by simp only [Finset.mem_range] at hi hk'; omega
  apply (frechet_le_coordinateSup ℂ K k f).trans
  apply mul_le_mul (Finset.single_le_sum (fun j _ => pow_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) j)
    (show k ∈ R from Finset.mem_range.mpr (by omega))) _ (apply_nonneg _ _) hD
  apply Seminorm.finset_sup_apply_le hf
  intro l hl
  exact Seminorm.le_finset_sup_apply (Finset.mem_range.mpr (by rw [Finset.mem_range] at hl; omega))

end Homotopy
end JointAnalysis.AN11

noncomputable section
open TopologicalSpace P102.U4 MeasureTheory Set Filter
open scoped Pointwise
namespace JointAnalysis.AN11.Homotopy
open Expected
variable {d : ℕ} {B : Opens (Space d)}
variable (θ φ : TestSpace ℂ B) (j : Fin d)

private lemma swap_time (F : ℝ → Space d → Space d → ℂ)
    (hf : Continuous (fun p : (ℝ × Space d) × Space d => F p.1.1 p.1.2 p.2))
    {K L : Set (Space d)} (hk : IsCompact K) (hl : IsCompact L)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ∀ x v, F t x v ≠ 0 → x ∈ K ∧ v ∈ L) :
    (∫ x, ∫ t in Icc (0:ℝ) 1, ∫ v, F t x v) =
    ∫ t in Icc (0:ℝ) 1, ∫ x, ∫ v, F t x v := by
  let f := fun p : (ℝ × Space d) × Space d => F p.1.1 p.1.2 p.2
  have hi : Integrable f (((volume.restrict (Icc (0:ℝ) 1)).prod volume).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
    apply (integrable_indicator_iff ((measurableSet_Icc.prod MeasurableSet.univ).prod
      MeasurableSet.univ)).mp
    have hc := ((isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).prod hk).prod hl
    refine (integrableOn_iff_integrable_of_support_subset (s := (Icc (0:ℝ) 1 ×ˢ K) ×ˢ L) ?_).mp ?_
    · rintro ⟨⟨t,x⟩,v⟩ h
      have h1 : ((t,x),v) ∈ (Icc (0:ℝ) 1 ×ˢ (univ : Set (Space d))) ×ˢ (univ : Set (Space d)) := by
        by_contra hn
        exact h (indicator_of_notMem hn _)
      have h2 := hs t h1.1.1 x v (fun he => h (by rw [indicator_of_mem h1]; exact he))
      exact ⟨⟨h1.1.1,h2.1⟩,h2.2⟩
    · exact ((hf.continuousOn.integrableOn_compact hc).indicator
        ((measurableSet_Icc.prod MeasurableSet.univ).prod MeasurableSet.univ))
  exact (integral_integral_swap (f := fun t x => ∫ v, F t x v) hi.integral_prod_left).symm

private lemma swap_space (F : Space d → Space d → ℂ)
    (hf : Continuous (Function.uncurry F))
    {K L : Set (Space d)} (hk : IsCompact K) (hl : IsCompact L)
    (hs : ∀ x v, F x v ≠ 0 → x ∈ K ∧ v ∈ L) :
    (∫ x, ∫ v, F x v) = ∫ v, ∫ x, F x v :=
  integral_integral_swap ((integrableOn_iff_integrable_of_support_subset
    (s := K ×ˢ L) (fun p h => hs p.1 p.2 h)).mp (hf.continuousOn.integrableOn_compact (hk.prod hl)))

private lemma inner_swap (F : ℝ → Space d → ℂ)
    (hf : Continuous (Function.uncurry F))
    {K : Set (Space d)} (hk : IsCompact K)
    (hs : ∀ t a, F t a ≠ 0 → a ∈ K) :
    (∫ a, ∫ t in Icc (0:ℝ) 1, F t a) = ∫ t in Icc (0:ℝ) 1, ∫ a, F t a := by
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Icc (0:ℝ) 1)).prod volume) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := univ ×ˢ K)
      (fun p h => ⟨mem_univ _, hs _ _ h⟩)).mp
    unfold IntegrableOn
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict (MeasurableSet.univ.prod hk.measurableSet),
      prod_inter_prod, univ_inter, inter_univ]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod hk)
  exact (integral_integral_swap hi).symm

def paired (n : ℕ) (g : TestSpace ℂ B) (t : ℝ) (x a : Space d) : ℂ :=
  θ a * (t^n • ((↑(x j - a j) : ℂ) * g (a + t • (x-a)))) * φ x

private lemma fixed_pair (n : ℕ) (g : TestSpace ℂ B) (t : ℝ) :
    (∫ y, ∫ v, g y * (t^n • kernel θ φ j t y v)) =
    ∫ x, ∫ a, paired θ φ j n g t x a := by
  let V := tsupport φ - tsupport θ
  have hV : IsCompact V := by
    change IsCompact (image2 (· - ·) (tsupport φ) (tsupport θ))
    rw [← Set.image_prod]
    exact (φ.hasCompactSupport.prod θ.hasCompactSupport).image (continuous_fst.sub continuous_snd)
  have hθ := θ.continuous
  have hφ := φ.continuous
  have hg := g.continuous
  rw [swap_space (fun y v => g y * (t^n • kernel θ φ j t y v)) (by
    unfold Function.uncurry kernel; fun_prop) g.hasCompactSupport hV (by
      intro y v h
      have ha : θ (y - t • v) ≠ 0 := fun he => h (by simp [kernel, he])
      have hx : φ (y + (1-t) • v) ≠ 0 := fun he => h (by simp [kernel, he])
      exact ⟨subset_tsupport _ (fun he => h (by rw [he, zero_mul])),
        _, subset_tsupport _ hx, _, subset_tsupport _ ha, by module⟩)]
  trans ∫ v, ∫ x, paired θ φ j n g t x (x-v)
  · apply integral_congr_ae
    filter_upwards with v
    rw [← integral_sub_right_eq_self _ ((1-t) • v)]
    apply integral_congr_ae
    filter_upwards with x
    have h1 : x - (1-t) • v - t • v = x-v := by module
    have h2 : x - v + t • v = x - (1-t) • v := by module
    simp only [paired, kernel, h1, sub_add_cancel, sub_sub_cancel, h2, PiLp.sub_apply,
      Complex.real_smul]
    ring
  rw [← swap_space (fun x v => paired θ φ j n g t x (x-v)) (by
    unfold Function.uncurry paired; fun_prop) φ.hasCompactSupport hV (by
      intro x v h
      have hx : φ x ≠ 0 := fun he => h (by simp [paired,he])
      have ha : θ (x-v) ≠ 0 := fun he => h (by simp [paired,he])
      exact ⟨subset_tsupport _ hx, _, subset_tsupport _ hx, _, subset_tsupport _ ha, by module⟩)]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    integral_sub_left_eq_self (paired θ φ j n g t x) volume x)

lemma test_pairing (n : ℕ) (g : TestSpace ℂ B) :
    (∫ y, g y * transform θ φ j n y) =
      ∫ x, ∫ a, ∫ t in Icc (0:ℝ) 1, paired θ φ j n g t x a := by
  have hθ := θ.continuous
  have hφ := φ.continuous
  have hg := g.continuous
  let V := tsupport φ - tsupport θ
  have hV : IsCompact V := by
    change IsCompact (image2 (· - ·) (tsupport φ) (tsupport θ))
    rw [← Set.image_prod]
    exact (φ.hasCompactSupport.prod θ.hasCompactSupport).image (continuous_fst.sub continuous_snd)
  unfold transform
  simp_rw [← integral_smul, ← integral_const_mul]
  rw [swap_time (fun t y v => g y * (t^n • kernel θ φ j t y v)) (by
    unfold kernel; fun_prop) g.hasCompactSupport hV (by
      intro t _ y v h
      have ha : θ (y - t • v) ≠ 0 := fun he => h (by simp [kernel, he])
      have hx : φ (y + (1-t) • v) ≠ 0 := fun he => h (by simp [kernel, he])
      exact ⟨subset_tsupport _ (fun he => h (by rw [he, zero_mul])),
        _, subset_tsupport _ hx, _, subset_tsupport _ ha, by module⟩)]
  simp_rw [fixed_pair θ φ j n g]
  rw [← swap_time (paired θ φ j n g) (by unfold paired; fun_prop)
    φ.hasCompactSupport θ.hasCompactSupport (by
      intro t _ x a h
      exact ⟨subset_tsupport _ (fun he => h (by simp [paired,he])),
        subset_tsupport _ (fun he => h (by simp [paired,he]))⟩)]
  apply integral_congr_ae
  filter_upwards with x
  exact (inner_swap (fun t a => paired θ φ j n g t x a) (by
    unfold Function.uncurry paired; fun_prop) θ.hasCompactSupport (by
      intro t a h
      exact subset_tsupport _ (fun he => h (by simp [paired,he])))).symm

lemma smooth_pairing (hb : Convex ℝ (B : Set (Space d))) (n : ℕ)
    (f : SmoothFunctions ℂ B) :
    (∫ y, f.val y * transform θ φ j n y) =
      ∫ x, averagedComponent θ n j f x * φ x := by
  let L := hull θ ⟨tsupport φ, φ.hasCompactSupport⟩
  obtain ⟨χ, _, U, hu, _, hχ⟩ := cutoff d B L (hull_sub θ hb φ.tsupport_subset)
  let g := smoothCutoffProduct (complexifyTest B χ) f
  have hg (y : Space d) (hy : y ∈ L) : g y = f.val y := by
    change f.val y * (↑(χ y) : ℂ) = _
    simp [hχ y (hu hy)]
  trans ∫ y, g y * transform θ φ j n y
  · apply integral_congr_ae
    filter_upwards with y
    by_cases h : transform θ φ j n y = 0
    · simp [h]
    rw [hg y (transform_tsupport θ φ j n φ.hasCompactSupport Subset.rfl (subset_tsupport _ h))]
  rw [test_pairing]
  apply integral_congr_ae
  filter_upwards with x
  unfold averagedComponent
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with a
  rw [← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  unfold paired
  by_cases hx : φ x = 0
  · simp [hx]
  by_cases ha : θ a = 0
  · simp [ha]
  have hy : a + t • (x-a) ∈ L := by
    rw [show a + t • (x-a) = (1-t) • a + t • x by module]
    exact convex_convexHull ℝ (tsupport θ ∪ tsupport φ)
      (subset_convexHull _ _ (Or.inl (subset_tsupport _ ha)))
      (subset_convexHull _ _ (Or.inr (subset_tsupport _ hx)))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  rw [hg _ hy]

lemma properties (n : ℕ) (hb : Convex ℝ (B : Set (Space d))) :
    testTransformProperties θ n j (testMap θ j n hb) := by
  refine ⟨fun ψ y => split_formula θ ψ j n y, ?_, ?_, fun f ψ => smooth_pairing θ ψ j hb n f⟩
  · intro ψ y
    rw [low_eq θ ψ j (by norm_num : (1:ℝ)/2 < 1),
      high_eq θ ψ j (by norm_num : (0:ℝ) < 1/2)]
  · intro K hk
    exact ⟨hull θ K, hull_sub θ hb hk, stage θ j n hk, rfl,
      fun _ => TestFunction.ext fun _ => rfl, stage_bound θ j n hk⟩

end JointAnalysis.AN11.Homotopy

namespace JointAnalysis.AN11
open Homotopy

theorem transposeHomotopy : Expected.transposeHomotopy := by
  intro d B b r _ hB θ _ n
  have hb : Convex ℝ (B : Set (Space d)) := hB.symm ▸ convex_ball b r
  let T := fun j => testMap θ j n hb
  exact ⟨T, transposeForm T, fun j => properties θ j n hb, transposeForm_coeff T,
    transposeForm_weak T⟩

end JointAnalysis.AN11
