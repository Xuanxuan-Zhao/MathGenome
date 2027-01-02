import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.DerivativeTest
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_02
import Mathlib.MeasureTheory.Integral.Prod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_01
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace IndexGeometry.GEO12.Heat.C03_02
open Geometry Sobolev MeasureTheory Set Filter Scale
attribute [local instance] baseMeas
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {E : SmoothBundle M ℂ} {g : RiemannianMetric M}
  {μ : Volume g} {K : ScalarKernel M}

theorem openPositive (hc : Closed M) (μ : Volume g) : μ.ν.μ.IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨a,ha⟩ hz
  let c := openChart hc a
  have h : Measure.map c (μ.ν.μ.restrict c.source) =
      (volume.restrict c.target).withDensity
        (fun y => ENNReal.ofReal (rho μ.d a (c.symm y))) := μ.ν.formula a
  have ac : volume.restrict c.target ≪ Measure.map c (μ.ν.μ.restrict c.source) := by
    rw [h]
    apply withDensity_absolutelyContinuous'
    · exact (ENNReal.continuous_ofReal.comp_continuousOn ((rho_smooth μ.d a).continuousOn.comp c.continuousOn_symm
        c.mapsTo_symm)).aemeasurable c.open_target.measurableSet
    · filter_upwards [ae_restrict_mem c.open_target.measurableSet] with y hy
      exact (ENNReal.ofReal_pos.mpr (rho_pos μ.d a (c.map_target hy))).ne'
  let S := c '' (c.source ∩ U)
  have hs : IsOpen S := c.isOpen_image_source_inter ho
  have sub : S ⊆ c.target := image_subset_iff.mpr (inter_subset_left.trans c.mapsTo)
  have hz' : Measure.map c (μ.ν.μ.restrict c.source) S = 0 := by
    rw [Measure.map_apply_of_aemeasurable
      (c.continuousOn.aemeasurable c.open_source.measurableSet) hs.measurableSet,
      Measure.restrict_apply' c.open_source.measurableSet]
    apply measure_mono_null _ hz
    rintro x ⟨⟨y,hy,hxy⟩,hx⟩
    exact (c.injOn hy.1 hx hxy) ▸ hy.2
  have hh := ac hz'
  rw [Measure.restrict_apply hs.measurableSet, inter_eq_left.mpr sub] at hh
  exact hs.measure_ne_zero volume ⟨c a,a,⟨mem_extChartAt_source a,ha⟩,rfl⟩ hh

theorem kernelNonneg (hc : Closed M) [IsFiniteMeasure μ.ν.μ] (hk : Fundamental μ K)
    {t : ℝ} (ht : 0 < t) (x : M)
    (hp : ∀ f : M → ℝ, Continuous f → (∀ y, 0 ≤ f y) → 0 ≤ evolve μ K f t x) :
    ∀ y, 0 ≤ K t x y := by
  let := hc.1
  let := openPositive hc μ
  have h : Continuous (K t x) := (hk.1 t ht).comp (continuous_const.prodMk continuous_id)
  let f := fun y => max 0 (-K t x y)
  have hf : Continuous f := continuous_const.max h.neg
  have hn := hp f hf (fun _ => le_max_left _ _)
  rw [(hk.2 f hf).2.2 t ht x |>.2] at hn
  intro y
  by_contra! hy
  have pos : 0 < ∫ z, -(K t x z * f z) ∂μ.ν.μ := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := y) (h.mul hf).neg
      ((hk.2 f hf).2.2 t ht x).1.neg
    · intro z
      change 0 ≤ -(K t x z * max 0 (-K t x z))
      rcases le_total 0 (K t x z) with hz|hz
      · simp [max_eq_left (neg_nonpos.mpr hz)]
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hz (le_max_left _ _))
    · exact neg_ne_zero.mpr (mul_ne_zero hy.ne (lt_max_of_lt_right (neg_pos.mpr hy)).ne')
  rw [integral_neg] at pos
  exact (neg_nonpos.mpr hn).not_gt pos

theorem preserveIntegral (hc : Closed M) [IsFiniteMeasure μ.ν.μ]
    (hk : Fundamental μ K) (h : Conservation μ K) : IntegralPreserved μ K := by
  let := hc.1
  intro f hf t ht
  rcases ht.eq_or_lt with rfl|ht
  · rw [show evolve μ K f 0 = f by funext x; simp [evolve]]
    exact ⟨hf,rfl⟩
  have hcont := hk.1 t ht
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hi : Integrable (Function.uncurry (fun x y => K t x y * f y))
      (μ.ν.μ.prod μ.ν.μ) :=
    (hf.comp_snd μ.ν.μ).bdd_mul hcont.aestronglyMeasurable
      (Eventually.of_forall (fun z => hC z (mem_univ _)))
  rw [show evolve μ K f t = fun x => ∫ y, K t x y * f y ∂μ.ν.μ by funext x; simp [evolve, ht.ne']]
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_mul_const, (h.1 t ht y).2.2, one_mul]

theorem conserve [IsFiniteMeasure μ.ν.μ] (hc : Closed M) (hk : Fundamental μ K)
    (hp : ∀ t, 0 < t → ∀ x, ∀ f : M → ℝ, Continuous f → (∀ y, 0 ≤ f y) →
      0 ≤ evolve μ K f t x)
    (hu : ∀ t, 0 < t → ∀ x, evolve μ K (fun _ => 1) t x = 1)
    (hs : ∀ t, 0 < t → ∀ x y, K t x y = K t y x) :
    Conservation μ K ∧ IntegralPreserved μ K := by
  have pos := fun t ht x => kernelNonneg hc hk ht x (hp t ht x)
  have mass (t) (ht : 0 < t) (x) : (∫ y, K t x y ∂μ.ν.μ) = 1 := by
    simpa [evolve, ht.ne'] using hu t ht x
  suffices h : Conservation μ K from ⟨h, preserveIntegral hc hk h⟩
  refine ⟨fun t ht x => ⟨pos t ht x, mass t ht x, ?_⟩, ?_, ?_⟩
  · simp_rw [fun y => hs t ht y x]
    exact mass t ht x
  · intro t ht a
    funext x
    rcases ht.eq_or_lt with rfl|ht
    · simp [evolve]
    simp [evolve, ht.ne', integral_mul_const, mass t ht x]
  · intro f _ t ht hf x
    rcases ht.eq_or_lt with rfl|ht
    · simpa [evolve] using hf x
    simp only [evolve, ite_eq_right ht.ne']
    exact integral_nonneg fun y => mul_nonneg (pos t ht x y) (hf y)


theorem scalarBound (hk : Fundamental μ K) (h : Conservation μ K)
    {f : M → ℝ} {R : ℝ} (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (x : M) : evolve μ K f t x ≤ R := by
  rcases ht.eq_or_lt with rfl|ht
  · simpa [evolve] using hb x
  have ha := (hk.2 (fun _ => R) continuous_const).2.2 t ht x
  rw [h.2.1 t ht.le R] at ha
  simp only [evolve, ite_eq_right ht.ne']
  refine le_trans (integral_mono_of_nonneg ?_ ha.1 ?_) ha.2.ge
  · exact Eventually.of_forall fun y => mul_nonneg ((h.1 t ht x).1 y) (hf y)
  · exact Eventually.of_forall fun y => mul_le_mul_of_nonneg_left (hb y) ((h.1 t ht x).1 y)

theorem supBound {A : Data E} {ν : Volume A.g} (hk : Fundamental ν K)
    (h : Conservation ν K) {u : ℝ → Field E} {c t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ x, Sobolev.length A.h (u t) x ≤ Real.exp (c*t) *
        evolve ν K (Sobolev.length A.h (u 0)) t x)
    {R : ℝ} (hb : ∀ x, Sobolev.length A.h (u 0) x ≤ R) (x : M) :
    Sobolev.length A.h (u t) x ≤ Real.exp (c*t) * R :=
  (hd x).trans (mul_le_mul_of_nonneg_left
    (scalarBound hk h (fun _ => Real.sqrt_nonneg _) hb ht x) (Real.exp_pos _).le)

open C03_01
variable {A : Data E} {u : ℝ → Field E}

theorem lengthContinuous (hu : Classical A u) :
    ContinuousOn (fun z : ℝ × M => Sobolev.length A.h (u z.1) z.2)
      (Ici 0 ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  let S := Ici (0 : ℝ) ×ˢ (univ : Set M)
  have hc (i) : ContinuousWithinAt (fun z : ℝ × M => E.coord x z.2 (u z.1 z.2) i)
      S (t,x) := by
    apply (hu.2 x i (t,x) ⟨ht,E.covers x⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuousAt_snd.preimage_mem_nhds ((E.opened x).mem_nhds (E.covers x)))]
      with z hz h using ⟨hz.1,h⟩
  have hb (i) : E.SectionOn (E.patch x) (basisField E x i) :=
    fun a l => (E.transition a x _ l).mono fun _ h => ⟨h.2,h.1⟩
  have hg (i j) := (A.h.smooth _ (E.opened x) _ _ (hb i) (hb j)).continuousOn.continuousAt
    ((E.opened x).mem_nhds (E.covers x))
  have hv (i) : ContinuousWithinAt (fun z : ℝ × M =>
      A.h.h z.2 (basisField E x i z.2) (u z.1 z.2)) S (t,x) := by
    simp_rw [fun z : ℝ × M => A.h.hermitian z.2 (u z.1 z.2) (basisField E x i z.2),
      fun z : ℝ × M => metricExpansion A x z.2 (u z.1 z.2) (basisField E x i z.2)]
    apply ContinuousWithinAt.star
    exact tendsto_finsetSum _ fun j _ => ((hc j).mul ((hg j i).comp
      (f := fun z : ℝ × M => z.2) (x := (t,x)) continuousAt_snd).continuousWithinAt).tendsto
  change ContinuousWithinAt (fun z : ℝ × M =>
    Real.sqrt (A.h.h z.2 (u z.1 z.2) (u z.1 z.2)).re) S (t,x)
  simp_rw [fun z : ℝ × M => metricExpansion A x z.2 (u z.1 z.2) (u z.1 z.2)]
  apply ContinuousWithinAt.sqrt
  refine Complex.continuous_re.continuousAt.comp_continuousWithinAt (f := fun z : ℝ × M => ∑ i, E.coord x z.2 (u z.1 z.2) i * A.h.h z.2 (basisField E x i z.2) (u z.1 z.2)) ?_
  exact tendsto_finsetSum _ fun i _ => ((hc i).mul (hv i)).tendsto

theorem normDerivative (hu : Solves A u) {t : ℝ} (ht : 0 < t) (x : M)
    (hx : 0 < Sobolev.length A.h (u t) x) :
    HasDerivAt (fun r => Sobolev.length A.h (u r) x)
      (-(A.h.h x (L A (u t) x) (u t x)).re / Sobolev.length A.h (u t) x) t := by
  let v := L A (u t) x
  have aux (w : E.fiber x) : HasDerivAt (fun r => A.h.h x (u r x) w)
      (-A.h.h x v w) t := by
    simp_rw [fun r => metricExpansion A x x (u r x) w, metricExpansion A x x v w,
      ← Finset.sum_neg_distrib, ← neg_mul]
    exact HasDerivAt.fun_sum fun j _ => ((hu t ht).2 x j).mul_const _
  have aux' (w : E.fiber x) : HasDerivAt (fun r => A.h.h x w (u r x))
      (-A.h.h x w v) t := by
    simp_rw [fun r => A.h.hermitian x (u r x) w, A.h.hermitian x v w, ← star_neg]
    exact (aux w).star
  have hd : HasDerivAt (fun r => A.h.h x (u r x) (u r x))
      (-A.h.h x v (u t x) + -A.h.h x (u t x) v) t := by
    rw [funext (fun r => metricExpansion A x x (u r x) (u r x)),
      metricExpansion A x x v (u t x), metricExpansion A x x (u t x) v,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro j _
    rw [← neg_mul, ← mul_neg]
    exact ((hu t ht).2 x j).mul (aux' _)
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  change 0 < Real.sqrt (A.h.h x (u t x) (u t x)).re at hx
  have hh := hr.sqrt (Real.sqrt_pos.mp hx).ne'
  rw [A.h.hermitian x v (u t x)] at hh
  convert! hh using 1
  change -(A.h.h x v (u t x)).re / Real.sqrt (A.h.h x (u t x) (u t x)).re =
    (-A.h.h x v (u t x) + -star (A.h.h x v (u t x))).re /
      (2 * Real.sqrt (A.h.h x (u t x) (u t x)).re)
  simp only [Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re]
  ring

open Topology
theorem minimumPrinciple {w : ℝ → M → ℝ} (hc : Closed M) (c : ℝ)
    (hw : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hi : ∀ x, 0 ≤ w 0 x)
    (hd : ∀ t, 0 < t → ∀ x, w t x < 0 → IsMinOn (w t) univ x →
      ∃ d, HasDerivAt (fun s => w s x) d t ∧ c * w t x ≤ d)
    (T : ℝ) (hT : 0 ≤ T) (y : M) : 0 ≤ w T y := by
  let := hc.1
  by_contra! h
  let p := fun s : ℝ => Real.exp (-(c+1)*s)
  have hp : Continuous p := by unfold p; fun_prop
  have hpos (t) : 0 < p t := Real.exp_pos _
  have hw' := hw.mono (show Icc 0 T ×ˢ univ ⊆ Ici 0 ×ˢ (univ : Set M) from
    fun _ hz => ⟨hz.1.1,trivial⟩)
  obtain ⟨⟨t,x⟩,⟨ht,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(T,y),⟨hT,le_rfl⟩,trivial⟩ ((hp.comp continuous_fst).continuousOn.mul hw')
  have hl (s) (hs : s ∈ Icc 0 T) (z : M) : p t * w t x ≤ p s * w s z :=
    hm (a := (s,z)) ⟨hs,trivial⟩
  have hn := neg_of_mul_neg_right ((hl T ⟨hT,le_rfl⟩ y).trans_lt
    (mul_neg_of_pos_of_neg (hpos T) h)) (hpos t).le
  have ht' := ht.1.lt_of_ne (by rintro rfl; exact hn.not_ge (hi x))
  obtain ⟨d,hder,he⟩ := hd t ht' x hn fun z _ =>
    le_of_mul_le_mul_left (hl t ht z) (hpos t)
  have dp : HasDerivAt p (p t * (-(c+1))) t := by
    simpa [p] using ((hasDerivAt_id' t).const_mul (-(c+1))).exp
  have H : p t * (-(c+1)) * w t x + p t * d ≤ 0 := by
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
      (show t ∉ Iio t by simp)).mp (dp.mul hder).hasDerivWithinAt)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht')]
      with s (hs : s < t) (hs' : 0 < s)
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
      (hl s ⟨hs'.le,hs.le.trans ht.2⟩ x)) (sub_nonpos.mpr hs.le)
  linarith [mul_pos (hpos t) (show 0 < d - (c+1)*w t x by linarith)]

/-- Local spatial estimate sufficient for comparison. It is needed only
where the section is nonzero, so no regularization at its zeros is required. -/
def Contact (A : Data E) : Prop :=
  ∀ (v : Field E), E.SectionOn univ v → ∀ f : M → ℝ, ScalarOn M univ f →
    ∀ a : ℝ, 0 < a → ∀ x, 0 < Sobolev.length A.h v x →
    IsMinOn (fun y => a * f y - Sobolev.length A.h v y) univ x →
    -(A.h.h x (roughLaplacian A.g A.D v x) (v x)).re ≤
      a * laplacian A.g f x * Sobolev.length A.h v x

theorem compareBundle {ν : Volume A.g} (hk : Fundamental ν K)
    (h : Conservation ν K) (hc : Contact A) {c : ℝ} (hl : Lower A c)
    (hu : Classical A u) (t) (ht : 0 ≤ t) (x : M) :
    Sobolev.length A.h (u t) x ≤ Real.exp (c*t) *
        evolve ν K (Sobolev.length A.h (u 0)) t x := by
  let := A.closed.1
  let := Spectrum.finiteDensity A.closed ν.ν
  let f := Sobolev.length A.h (u 0)
  have hf : Continuous f := by
    apply continuousOn_univ.mp
    exact (lengthContinuous hu).comp (f := fun y => (0,y)) (by fun_prop)
      fun _ _ => ⟨mem_Ici.mpr le_rfl,trivial⟩
  let s := evolve ν K f
  have hs := hk.2 f hf
  have hp : ∀ r, 0 ≤ r → ∀ y, 0 ≤ s r y := fun r hr => h.2.2 f
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) r hr (fun _ => Real.sqrt_nonneg _)
  let w := fun r y => Real.exp (c*r) * s r y - Sobolev.length A.h (u r) y
  apply sub_nonneg.mp
  change 0 ≤ w t x
  refine minimumPrinciple (w := w) A.closed c ?_ ?_ ?_ t ht x
  · exact ((show Continuous (fun z : ℝ × M => Real.exp (c*z.1)) by fun_prop).continuousOn.mul
      hs.1).sub (lengthContinuous hu)
  · intro y
    simp [w,s,evolve,f]
  intro r hr y hn hm
  have hn' : 0 < Sobolev.length A.h (u r) y :=
    (mul_nonneg (Real.exp_pos _).le (hp r hr.le y)).trans_lt (sub_neg.mp hn)
  have hg := hc _ (hu.1 r hr).1 _ (hs.2.1 r hr).1 _ (Real.exp_pos (c*r)) y hn' hm
  have de : HasDerivAt (fun z => Real.exp (c*z)) (Real.exp (c*r)*c) r := by
    simpa using ((hasDerivAt_id' r).const_mul c).exp
  refine ⟨_, (de.mul ((hs.2.1 r hr).2 y)).sub (normDerivative hu.1 hr y hn'), ?_⟩
  have he : (A.h.h y (u r y) (u r y)).re = (Sobolev.length A.h (u r) y)^2 :=
    (Real.sq_sqrt (Real.sqrt_pos.mp hn').le).symm
  have hlo := hl y (u r y)
  rw [he] at hlo
  simp only [w, L, A.h.add, Complex.add_re]
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hn']
  unfold s
  linarith

def MinimumLaw (g : RiemannianMetric M) : Prop :=
  ∀ f h : M → ℝ, ScalarOn M univ f → ScalarOn M univ h →
    ∀ x, IsMinOn (fun y => f y - h y) univ x → laplacian g h x ≤ laplacian g f x

theorem scalarCompare (hc : Closed M) (hm : MinimumLaw g)
    {f h : ℝ → M → ℝ} (hf : ScalarSolves g f) (hh : ScalarSolves g h)
    (cf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (ch : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ univ))
    (hi : ∀ x, h 0 x ≤ f 0 x) (t : ℝ) (ht : 0 ≤ t) (x : M) : h t x ≤ f t x := by
  apply sub_nonneg.mp
  refine minimumPrinciple (w := fun r y => f r y - h r y) hc 0 (cf.sub ch)
    (fun y => sub_nonneg.mpr (hi y)) ?_ t ht x
  intro r hr y _ hmin
  exact ⟨_, ((hf r hr).2 y).sub ((hh r hr).2 y), by
    rw [zero_mul]
    exact sub_nonneg.mpr (hm _ _ (hf r hr).1 (hh r hr).1 y hmin)⟩

theorem kernelUnique (hc : Closed M) (hm : MinimumLaw g)
    {J : ScalarKernel M} (hk : Fundamental μ K) (hj : Fundamental μ J)
    {t : ℝ} (ht : 0 < t) (x : M) : K t x = J t x := by
  let := hc.1
  let := Spectrum.finiteDensity hc μ.ν
  let := openPositive hc μ
  let f := fun y => K t x y - J t x y
  have hf : Continuous f :=
    ((hk.1 t ht).comp (continuous_const.prodMk continuous_id)).sub
      ((hj.1 t ht).comp (continuous_const.prodMk continuous_id))
  obtain ⟨ck,sk,ak⟩ := hk.2 f hf
  obtain ⟨cj,sj,aj⟩ := hj.2 f hf
  have he : evolve μ K f t x = evolve μ J f t x :=
    le_antisymm (scalarCompare hc hm sj sk cj ck (by simp [evolve]) t ht.le x)
      (scalarCompare hc hm sk sj ck cj (by simp [evolve]) t ht.le x)
  rw [(ak t ht x).2, (aj t ht x).2] at he
  funext y
  by_contra h
  have hp : 0 < ∫ z, f z * f z ∂μ.ν.μ := by
    exact integral_pos_of_integrable_nonneg_nonzero (x := y) (hf.mul hf)
      ((hf.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun z => mul_self_nonneg _) (mul_self_ne_zero.mpr (sub_ne_zero.mpr h))
  have hzero : (∫ z, f z * f z ∂μ.ν.μ) = 0 := by
    simp only [show ∀ z, f z * f z = K t x z * f z - J t x z * f z from
      fun z => sub_mul _ _ _]
    rw [integral_sub (ak t ht x).1 (aj t ht x).1, he, sub_self]
  exact hp.ne' hzero

theorem scalarReduction (hc : Closed M) (hm : MinimumLaw g)
    (hcst : ∀ a : ℝ, ScalarSolves g (fun _ _ => a))
    (hk : Fundamental μ K) (hs : ∀ t, 0 < t → ∀ x y, K t x y = K t y x) :
    (∃ J, Fundamental μ J) ∧
    ∀ J, Fundamental μ J → Conservation μ J ∧ IntegralPreserved μ J := by
  let := Spectrum.finiteDensity hc μ.ν
  refine ⟨⟨K,hk⟩,fun J hj => conserve hc hj ?_ ?_ ?_⟩
  · intro t ht x f hf hp
    obtain ⟨cf,sf,_⟩ := hj.2 f hf
    exact scalarCompare hc hm sf (hcst 0) cf continuousOn_const
      (by simpa [evolve] using hp) t ht.le x
  · intro t ht x
    obtain ⟨cf,sf,_⟩ := hj.2 (fun _ => 1) continuous_const
    exact le_antisymm (scalarCompare hc hm (hcst 1) sf continuousOn_const cf
      (by simp [evolve]) t ht.le x)
      (scalarCompare hc hm sf (hcst 1) cf continuousOn_const (by simp [evolve]) t ht.le x)
  · intro t ht x y
    rw [kernelUnique hc hm hj hk ht x, kernelUnique hc hm hj hk ht y]
    exact hs t ht x y

theorem constantSolves (g : RiemannianMetric M) (a : ℝ) :
    ScalarSolves g (fun _ _ => a) := by
  intro t _
  refine ⟨contMDiffOn_const,fun x => ?_⟩
  have grad : gradient g (fun _ => a) = 0 := by
    funext y
    have h (v : Tangent M y) : Geometry.d (fun _ => a) y v = 0 := by unfold Geometry.d; rw [mfderiv_const]; rfl
    simp [Geometry.gradient, sharp, h]
  have lap : laplacian g (fun _ => a) x = 0 := by
    unfold laplacian
    rw [grad]
    have z₁ (y : M) (v : Tangent M y) : g.g y 0 v = 0 := by rw [map_zero]; rfl
    have z₂ (y : M) (v : Tangent M y) : g.g y v 0 = 0 := map_zero _
    have hz (Y : TangentField M) : Geometry.d (fun y => g.g y 0 (Y y)) x = 0 := by
      rw [show (fun y => g.g y 0 (Y y)) = fun _ => 0 from funext (fun y => z₁ y _)]
      unfold Geometry.d
      rw [mfderiv_const]
      rfl
    have hz' (Y : TangentField M) : Geometry.d (fun y => g.g y (Y y) 0) x = 0 := by
      rw [show (fun y => g.g y (Y y) 0) = fun _ => 0 from funext (fun y => z₂ y _)]
      unfold Geometry.d
      rw [mfderiv_const]
      rfl
    have hzero (f : M → ℝ) : Geometry.d f x 0 = 0 := map_zero _
    have hk (v w : Tangent M x) : koszul g 0 x v w = 0 := by
      unfold koszul
      dsimp only [Pi.zero_apply]
      rw [hz (Geometry.extend x w), hz' (Geometry.extend x v), hzero]
      simp [bracket, VectorField.mlieBracket_zero_left, VectorField.mlieBracket_zero_right]
    simp [divergence, traceMetric, leviCivita, sharp, hk]
  rw [lap]
  exact hasDerivAt_const t a

open Spectrum
theorem localInitial {v : ℝ → E.sections} {f : E.sections} (hc : Closed M)
    (hv : JointSmooth v) (hi : InitialSmooth v f)
    (p : M) (i : Fin E.rank) (t : ℝ) (ht : 0 ≤ t) (x : M) (hx : x ∈ patch E p) :
    ContinuousAt (fun z : ℝ × M => E.coord p z.2
      ((if 0 < z.1 then v z.1 else f).val z.2) i) (t,x) := by
  let c := openChart hc p
  let G := fun z : ℝ × X M => localEntry (if 0 < z.1 then v z.1 else f) p i z.2
  have hd : c x ∈ domain E p univ := ⟨x,⟨hx,trivial⟩,rfl⟩
  have hG : ContinuousAt G (t,c x) := by
    rcases ht.eq_or_lt with rfl|ht
    · obtain ⟨B,hB,hsub,hcomp⟩ := local_compact_nhds ((domainOpen hc E p).mem_nhds hd)
      have hlim := hi p i B hcomp hsub 0
      rw [Metric.tendstoUniformlyOn_iff] at hlim
      simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,
        (continuousMultilinearCurryFin0 ℝ (X M) ℂ).symm.isometry.dist_eq] at hlim
      have hcont := (localSmooth hc f p i hd).continuousAt
      apply Metric.tendsto_nhds.mpr
      intro ε he
      have hsmall := eventually_nhdsWithin_iff.mp (hlim (ε/2) (half_pos he))
      have hnear := Metric.tendsto_nhds.mp hcont.tendsto (ε/2) (half_pos he)
      filter_upwards [continuousAt_fst.tendsto.eventually hsmall,
        continuousAt_snd.tendsto.eventually hnear, continuousAt_snd.preimage_mem_nhds hB]
        with z hz hz' hzb
      simp only [G,lt_self_iff_false,ite_false]
      split_ifs with hp
      · exact (dist_triangle _ (localEntry f p i z.2) _).trans_lt (by
          rw [dist_comm _ (localEntry f p i z.2)]
          exact add_halves ε ▸ add_lt_add (hz hp z.2 hzb) hz')
      · exact hz'.trans (half_lt_self he)
    · have hh := (hv p i).continuousOn.continuousAt
        ((isOpen_Ioi.prod (domainOpen hc E p)).mem_nhds
          (show (t,c x) ∈ _ from ⟨ht,hd⟩))
      refine hh.congr ?_
      filter_upwards [continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds ht)] with z hz
      simp [G,show 0 < z.1 from hz]
  refine (hG.comp (f := fun q : ℝ × M => (q.1,c q.2)) (x := (t,x))
    (continuousAt_fst.prodMk ((c.continuousAt hx.1).comp continuousAt_snd))).congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (c.open_source.mem_nhds hx.1)] with z hz
  exact congrArg (fun y => E.coord p y ((if 0 < z.1 then v z.1 else f).val y) i)
    (c.left_inv hz)

open scoped _root_.Manifold ContDiff
open HeatCoordinateConnection
def square (A : Data E) (v : Field E) (x : M) := (A.h.h x (v x) (v x)).re

theorem squareSmooth (A : Data E) {v : Field E} (hv : E.SectionOn univ v) :
    ScalarOn M univ (square A v) :=
  Complex.reCLM.contMDiff.comp_contMDiffOn (A.h.smooth _ isOpen_univ v v hv hv)

theorem dPair (A : Data E) {U : Set M} (ho : IsOpen U) {v w : Field E}
    (hv : E.SectionOn U v) (hw : E.SectionOn U w) {x : M} (hx : x ∈ U)
    (l : ℂ →L[ℝ] ℝ) (b : Tangent M x) :
    Geometry.d (fun y => l (A.h.h y (v y) (w y))) x b =
      l (A.h.h x (covD A.D v x b) (w x) + A.h.h x (v x) (covD A.D w x b)) := by
  let F := fun y => A.h.h y (v y) (w y)
  have hf := (A.h.smooth _ ho v w hv hw).contMDiffAt (ho.mem_nhds hx)
  have eq := mfderiv_comp x (g := l) (f := F) l.mdifferentiableAt
    (hf.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,l.hasFDerivAt.fderiv] at eq
  rw [← A.metric _ ho v w hv hw x hx b]
  exact congrArg (fun m => (@id ℝ (m b))) eq

theorem dSquare (A : Data E) {v : Field E} (hv : E.SectionOn univ v)
    (x : M) (b : Tangent M x) :
    Geometry.d (square A v) x b = 2 * (A.h.h x (covD A.D v x b) (v x)).re := by
  have h := dPair A isOpen_univ hv hv (mem_univ x) Complex.reCLM b
  rw [A.h.hermitian x (covD A.D v x b) (v x)] at h
  simpa [two_mul] using! h

theorem dSquareSecond (A : Data E) {v : Field E} (hv : E.SectionOn univ v)
    (x : M) (b : Tangent M x) (j : Fin M.dim) :
    Geometry.d (fun y => Geometry.d (square A v) y (coordField x j y)) x b =
      2 * ((A.h.h x (covD A.D (bundleNabla A.D (coordField x j) v) x b) (v x)).re +
        (A.h.h x (covD A.D v x (basis x j)) (covD A.D v x b)).re) := by
  have hf : VectorFieldOn M (chartDomain x) (coordField x j) := by
    apply ContMDiffOn.congr (SymbolRules.chartFrame x j)
    intro y hy
    rw [coord_eq x j y hy]
  have hs : E.SectionOn (chartDomain x) v :=
    fun a i => (hv a i).mono fun _ hy => ⟨trivial,hy.2⟩
  have ho : IsOpen (chartDomain x) := isOpen_extChartAt_source x
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have hw : E.SectionOn (chartDomain x) (bundleNabla A.D (coordField x j) v) :=
    A.D.smooth _ ho _ _ hs hf
  have he := dPair A ho hw hs hx ((2 : ℝ) • Complex.reCLM) b
  have hh : bundleNabla A.D (coordField x j) v x = covD A.D v x (basis x j) := by
    unfold bundleNabla
    rw [coord_eq x j x hx,HeatCoordinateConnection.center]
  rw [hh] at he
  simp_rw [dSquare A hv]
  exact he

def HessianTrace (g : RiemannianMetric M) (f : M → ℝ) (x : M) :=
  ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j *
    (Geometry.d (fun y => Geometry.d f y (coordField x j y)) x (basis x i) -
      Geometry.d f x (leviCivita g (coordField x j) x (basis x i)))

def gradientEnergy (A : Data E) (v : Field E) (x : M) :=
  ∑ i, ∑ j, (gram A.g x (basis x))⁻¹ i j *
    (A.h.h x (covD A.D v x (basis x i)) (covD A.D v x (basis x j))).re

theorem bochner (A : Data E) {v : Field E} (hv : E.SectionOn univ v) (x : M) :
    HessianTrace A.g (square A v) x = 2 * (gradientEnergy A v x -
      (A.h.h x (roughLaplacian A.g A.D v x) (v x)).re) := by
  let l : E.fiber x →ₗ[ℂ] ℂ :=
    ⟨⟨fun w => A.h.h x w (v x), fun w z => A.h.add x w z (v x)⟩,
      fun c w => A.h.linear x c w (v x)⟩
  change _ = 2 * (gradientEnergy A v x - (l (roughLaplacian A.g A.D v x)).re)
  have cast (r : ℝ) : (RCLike.ofReal r : ℂ) = Complex.ofReal r := rfl
  simp only [HessianTrace,gradientEnergy,roughLaplacian,map_neg,map_sum,map_smul,map_sub,
    smul_eq_mul,Complex.neg_re,Complex.re_sum,cast,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,sub_neg_eq_add,← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dSquareSecond A hv, dSquare A hv]
  rw [A.h.hermitian x (covD A.D v x (basis x i)) (covD A.D v x (basis x j))]
  simp only [Complex.star_def, Complex.conj_re, l,LinearMap.coe_mk,AddHom.coe_mk]
  ring

def form (g : RiemannianMetric M) (x : M) (w : Fin M.dim → ℝ) :=
  ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j * (w i * w j)

theorem radialBound (A : Data E) (v : Field E) (x : M)
    (hx : 0 < Sobolev.length A.h v x) (w : Fin M.dim → ℝ)
    (hw : ∀ i, (A.h.h x (covD A.D v x (basis x i)) (v x)).re =
      Sobolev.length A.h v x * w i) :
    form A.g x w ≤ gradientEnergy A v x := by
  let r := Sobolev.length A.h v x
  let D := fun i => covD A.D v x (basis x i)
  let Z := fun i => D i - ((w i / r : ℝ) : ℂ) • v x
  have hp : 0 < r := hx
  have hsq : (A.h.h x (v x) (v x)).re = r^2 := (Real.sq_sqrt (Real.sqrt_pos.mp hx).le).symm
  have sym (a b : E.fiber x) : (A.h.h x a b).re = (A.h.h x b a).re := by
    rw [A.h.hermitian]; rfl
  have exp (i) (b : E.fiber x) : (A.h.h x (Z i) b).re =
      (A.h.h x (D i) b).re - w i / r * (A.h.h x (v x) b).re := by
    let l : E.fiber x →ₗ[ℂ] ℂ :=
      ⟨⟨fun a => A.h.h x a b, fun a z => A.h.add x a z b⟩,
        fun c a => A.h.linear x c a b⟩
    unfold Z
    rw [show ∀ a z, A.h.h x (a-z) b = A.h.h x a b - A.h.h x z b from
      fun a z => map_sub l a z, A.h.linear]
    simp
  have he (i j) : (A.h.h x (Z i) (Z j)).re =
      (A.h.h x (D i) (D j)).re - w i * w j := by
    rw [exp, sym (D i), sym (v x), exp, exp, sym (D j) (D i), sym (v x) (D i), hsq,
      show (A.h.h x (D j) (v x)).re = r * w j from hw j,
      show (A.h.h x (D i) (v x)).re = r * w i from hw i]
    field_simp
    ring
  have hn := energyNonneg A x Z
  simp_rw [he,mul_sub,Finset.sum_sub_distrib] at hn
  exact sub_nonneg.mp hn

open SymbolRules
theorem chartD (hc : Closed M) {p x : M} (hx : x ∈ chartDomain p)
    {f : M → ℝ} (hf : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ f x) (i : Fin M.dim) :
    Geometry.d f x (coordField p i x) = part p i f x := by
  rw [coord_eq _ _ _ hx,part_eq_mfderiv hc hx hf]
  rfl

theorem centerD (hc : Closed M) (x : M)
    {f : M → ℝ} (hf : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ f x) (i : Fin M.dim) :
    Geometry.d f x (basis x i) = part x i f x := by
  rw [part_eq_mfderiv hc (mem_extChartAt_source x) hf,HeatCoordinateConnection.center]
  rfl

theorem chartDD (hc : Closed M) (x : M) {f : M → ℝ} (hf : ScalarOn M univ f)
    (i j : Fin M.dim) :
    Geometry.d (fun y => Geometry.d f y (coordField x j y)) x (basis x i) =
      fderiv ℝ (fderiv ℝ (f ∘ (chart x).symm)) (chart x x)
        (Pi.single i 1) (Pi.single j 1) := by
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have hs := contMDiffOn_univ.mp hf
  have he : (fun y => Geometry.d f y (coordField x j y)) =ᶠ[𝓝 x] part x j f := by
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
    exact chartD hc hy (hs y) _
  have h₁ : Geometry.d (fun y => Geometry.d f y (coordField x j y)) x (basis x i) =
      Geometry.d (part x j f) x (basis x i) := by
    exact congrArg (fun l => @id ℝ (l (basis x i))) (he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℝ)))
  rw [h₁,centerD hc x (partSmooth hc hx (hs x) j)]
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : X M)
  have eq : part x j f ∘ (chart x).symm =ᶠ[𝓝 (chart x x)]
      L ∘ fderiv ℝ (f ∘ (chart x).symm) := by
    filter_upwards [chartTarget hc hx] with z hz
    change fderiv ℝ (f ∘ (chart x).symm) (chart x ((chart x).symm z)) _ = _
    rw [(chart x).right_inv hz]
    rfl
  have hd := ((inChart hc hx (hs x)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (part x j f ∘ (chart x).symm) (chart x x) _ = _
  rw [eq.fderiv_eq, (L.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]
  rfl

theorem secondMinimum {F : X M → ℝ} {p : X M} (hf : ContDiffAt ℝ ∞ F p)
    (hm : IsLocalMin F p) (w : X M) : 0 ≤ fderiv ℝ (fderiv ℝ F) p w w := by
  let q := fun r : ℝ => p + r • w
  have hq (r : ℝ) : HasDerivAt q w r := by
    simpa only [one_smul] using! (((hasDerivAt_id' r).smul_const w).const_add p)
  have h0 : q 0 = p := by simp [q]
  have ht : Tendsto q (𝓝 0) (𝓝 p) := h0 ▸ (hq 0).continuousAt.tendsto
  have hd : ∀ᶠ r in 𝓝 (0:ℝ), HasDerivAt (F ∘ q) (fderiv ℝ F (q r) w) r := by
    filter_upwards [ht.eventually ((hf.of_le (show 1 ≤ ∞ by simp)).eventually (by norm_num))] with r hr
    exact (hr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r (hq r)
  have hh : DifferentiableAt ℝ (fderiv ℝ F) (q 0) := by
    rw [h0]
    exact (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he := ((hh.hasFDerivAt.comp_hasDerivAt 0 (hq 0)).clm_apply (hasDerivAt_const (0:ℝ) w))
  have hd2 : HasDerivAt (deriv (F ∘ q)) (fderiv ℝ (fderiv ℝ F) p w w) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ (show deriv (F ∘ q) =ᶠ[𝓝 0]
      fun r => fderiv ℝ F (q r) w from hd.mono fun _ h => h.deriv)
    simpa [h0] using he
  have hmin : IsLocalMin (F ∘ q) 0 :=
    IsLocalMin.comp_continuous (by rw [h0]; exact hm) (hq 0).continuousAt
  rw [← hd2.deriv]
  by_contra! h
  have hmax := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero
    hd.self_of_nhds.continuousAt
  have eq : F ∘ q =ᶠ[𝓝 0] fun _ => (F ∘ q) 0 :=
    (hmin.and hmax).mono fun _ hz => le_antisymm hz.2 hz.1
  rw [eq.deriv.deriv_eq] at h
  simp at h

theorem tracePositive (g : RiemannianMetric M) (x : M) (B : X M →L[ℝ] X M →L[ℝ] ℝ)
    (hp : ∀ w, 0 ≤ B w w) :
    0 ≤ ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j * B (Pi.single i 1) (Pi.single j 1) := by
  have hg : (gram g x (basis x)).PosDef :=
    SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
      (g.g x) (g.symm x) (g.positive x) (basis x)
  obtain ⟨m,V,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hg.inv.posSemidef
  rw [hv]
  simp only [Matrix.sum_apply,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,star_trivial,Finset.sum_mul]
  rw [show (∑ i, ∑ j, ∑ k, V k i * V k j * B (Pi.single i 1) (Pi.single j 1)) =
      ∑ k, B (V k) (V k) from ?_]
  · exact Finset.sum_nonneg fun k _ => hp _
  calc
    _ = ∑ i, ∑ k, ∑ j, V k i * V k j * B (Pi.single i 1) (Pi.single j 1) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e : (∑ i, V k i • (Pi.single i 1 : X M)) = V k := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      conv_rhs => rw [← e]
      simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


theorem spatialMin (hc : Closed M) (g : RiemannianMetric M) {f : M → ℝ}
    (hf : ScalarOn M univ f) (x : M) (hm : IsMinOn f univ x) :
    (∀ b, Geometry.d f x b = 0) ∧ 0 ≤ HessianTrace g f x := by
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have hs := contMDiffOn_univ.mp hf x
  have hmin : IsLocalMin (f ∘ (chart x).symm) (chart x x) := by
    filter_upwards with z
    simp only [Function.comp_apply,(chart x).left_inv hx]
    exact hm (mem_univ _)
  have hd : ∀ b, Geometry.d f x b = 0 := by
    have he : (mfderiv M.model 𝓘(ℝ,ℝ) f x).toLinearMap = 0 := by
      apply (basis x).ext
      intro i
      change Geometry.d f x (basis x i) = 0
      rw [centerD hc x hs i]
      exact congrArg (fun l => l (Pi.single i 1)) hmin.fderiv_eq_zero
    exact fun b => DFunLike.congr_fun he b
  refine ⟨hd, ?_⟩
  simp only [HessianTrace,chartDD hc x hf,hd,sub_zero]
  exact tracePositive g x _ (secondMinimum (inChart hc hx hs) hmin)

abbrev SmoothAt (f : M → ℝ) (x : M) := ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ f x

theorem dSub {x : M} {f h : M → ℝ} (hf : SmoothAt f x) (hh : SmoothAt h x)
    (v : Tangent M x) :
    Geometry.d (fun y => f y - h y) x v = Geometry.d f x v - Geometry.d h x v := by
  exact congrArg (fun l => @id ℝ (l v))
    (mfderiv_sub (hf.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)))

theorem dMul (hc : Closed M) {x : M} {f h : M → ℝ} (hf : SmoothAt f x) (hh : SmoothAt h x)
    (v : Tangent M x) :
    Geometry.d (fun y => f y * h y) x v =
      Geometry.d f x v * h x + f x * Geometry.d h x v := by
  let D := fun (a : M → ℝ) => @id (Tangent M x →ₗ[ℝ] ℝ) (mfderiv M.model 𝓘(ℝ,ℝ) a x).toLinearMap
  have eq : D (fun y => f y * h y) = h x • D f + f x • D h := by
    apply (basis x).ext
    intro i
    change Geometry.d (fun y => f y * h y) x (basis x i) =
      h x * Geometry.d f x (basis x i) + f x * Geometry.d h x (basis x i)
    rw [centerD (f := fun y => f y * h y) hc x (hf.mul hh), centerD hc x hf, centerD hc x hh]
    have hx : x ∈ chartDomain x := mem_extChartAt_source x
    let e := chart x
    have h₁ := (inChart hc hx hf).differentiableAt (by simp)
    have h₂ := (inChart hc hx hh).differentiableAt (by simp)
    change fderiv ℝ ((f ∘ e.symm) * (h ∘ e.symm)) (e x) (Pi.single i 1) = _
    rw [(h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv]
    simp [Function.comp_apply,part,add_comm]
  rw [mul_comm (Geometry.d f x v)]
  exact DFunLike.congr_fun eq v

theorem dCoordSmooth (hc : Closed M) (x : M) {f : M → ℝ} (hf : ScalarOn M univ f)
    (j : Fin M.dim) : SmoothAt (fun y => Geometry.d f y (coordField x j y)) x := by
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  apply (partSmooth hc hx (contMDiffOn_univ.mp hf x) j).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
  exact chartD hc hy (contMDiffOn_univ.mp hf y) _

theorem traceSub (hc : Closed M) (g : RiemannianMetric M) {f h : M → ℝ}
    (hf : ScalarOn M univ f) (hh : ScalarOn M univ h) (x : M) :
    HessianTrace g (fun y => f y - h y) x = HessianTrace g f x - HessianTrace g h x := by
  have hd (y : M) (b : Tangent M y) :=
    dSub (contMDiffOn_univ.mp hf y) (contMDiffOn_univ.mp hh y) b
  simp only [HessianTrace,hd,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dSub (dCoordSmooth hc x hf j) (dCoordSmooth hc x hh j)]
  ring

def TraceFormula (g : RiemannianMetric M) : Prop :=
  ∀ f : M → ℝ, ScalarOn M univ f → ∀ x, laplacian g f x = HessianTrace g f x

theorem minLaw (hc : Closed M) (hg : TraceFormula g) : MinimumLaw g := by
  intro f h hf hh x hm
  rw [hg _ hf,hg _ hh,← sub_nonneg,← traceSub hc g hf hh]
  exact (spatialMin hc g (hf.sub hh) x hm).2

theorem dConst (a : ℝ) (x : M) (v : Tangent M x) :
    Geometry.d (fun _ => a) x v = 0 := by
  unfold Geometry.d
  rw [mfderiv_const]
  rfl

theorem affineD (hc : Closed M) (a b : ℝ) {f : M → ℝ} {x : M} (hf : SmoothAt f x)
    (v : Tangent M x) :
    Geometry.d (fun y => a * f y - b) x v = a * Geometry.d f x v := by
  rw [dSub (f := fun y => a * f y) (contMDiffAt_const.mul hf) contMDiffAt_const,
    dMul hc contMDiffAt_const hf,dConst,dConst,zero_mul,zero_add,sub_zero]

theorem affineTrace (hc : Closed M) (g : RiemannianMetric M) (a b : ℝ) {f : M → ℝ}
    (hf : ScalarOn M univ f) (x : M) :
    HessianTrace g (fun y => a * f y - b) x = a * HessianTrace g f x := by
  simp only [HessianTrace,fun y => affineD hc a b (contMDiffOn_univ.mp hf y),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dMul hc contMDiffAt_const (dCoordSmooth hc x hf j),dConst]
  ring

theorem squareTrace (hc : Closed M) (g : RiemannianMetric M) {f : M → ℝ}
    (hf : ScalarOn M univ f) (x : M) :
    HessianTrace g (fun y => f y * f y) x =
      2 * (f x * HessianTrace g f x + form g x (fun i => Geometry.d f x (basis x i))) := by
  have h (y : M) (b : Tangent M y) : Geometry.d (fun z => f z * f z) y b =
      2 * (f y * Geometry.d f y b) := by
    rw [dMul hc (contMDiffOn_univ.mp hf y) (contMDiffOn_univ.mp hf y)]
    ring
  simp only [HessianTrace,h,form,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs := contMDiffOn_univ.mp hf x
  have hd := dCoordSmooth hc x hf j
  rw [dMul (h := fun y => f y * Geometry.d f y (coordField x j y)) hc contMDiffAt_const (hs.mul hd), dConst, dMul hc hs hd,
    coord_eq x j x (mem_extChartAt_source x),HeatCoordinateConnection.center]
  ring

open private metricNonneg from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatSpectrum

theorem contactOfTrace (A : Data E) (hg : TraceFormula A.g) : Contact A := by
  intro v hv f hf a _ x hx hm
  let b := a * f x - Sobolev.length A.h v x
  let q := fun y => a * f y - b
  have hq : ScalarOn M univ q := (contMDiffOn_const.mul hf).sub contMDiffOn_const
  have hqx : q x = Sobolev.length A.h v x := by unfold q b; ring
  have hs (y) : square A v y = Sobolev.length A.h v y ^ 2 :=
    (Real.sq_sqrt (metricNonneg A.h y (v y))).symm
  have hmin : IsMinOn (fun y => q y * q y - square A v y) univ x := by
    intro y hy
    have hy' : Sobolev.length A.h v y ≤ q y := le_sub_comm.mp
      (show b ≤ a * f y - Sobolev.length A.h v y from hm hy)
    change q x * q x - square A v x ≤ q y * q y - square A v y
    rw [hqx,hs,hs,← sq,sub_self,← sq,sub_nonneg]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hy' _
  have hq2 : ScalarOn M univ (fun y => q y * q y) := hq.mul hq
  have hv2 := squareSmooth A hv
  obtain ⟨hd,hl⟩ := spatialMin A.closed A.g
    (f := fun y => q y * q y - square A v y) (hq2.sub hv2) x hmin
  let w := fun i => Geometry.d q x (basis x i)
  have hw (i) : (A.h.h x (covD A.D v x (basis x i)) (v x)).re =
      Sobolev.length A.h v x * w i := by
    have he := hd (basis x i)
    have hq' := contMDiffOn_univ.mp hq x
    rw [dSub (contMDiffOn_univ.mp hq2 x) (contMDiffOn_univ.mp hv2 x),
      dMul A.closed hq' hq',dSquare A hv,hqx] at he
    unfold w
    linarith
  rw [traceSub A.closed A.g hq2 hv2,squareTrace A.closed A.g hq,
    bochner A hv,hqx,affineTrace A.closed A.g a b hf] at hl
  rw [hg f hf x]
  have hb := radialBound A v x hx w hw
  unfold w at hb
  linarith

theorem sharpEval (g : RiemannianMetric M) (x : M) (f : Tangent M x → ℝ)
    (i : Fin M.dim) : g.g x (sharp g x f) (basis x i) = f (basis x i) := by
  let G := gram g x (basis x)
  have hg : G.PosDef := SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
    (g.g x) (g.symm x) (g.positive x) (basis x)
  have he := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
  rw [g.symm]
  simp only [sharp,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (G * G⁻¹) i j * f (basis x j) := by
      simp only [Matrix.mul_apply,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        show G⁻¹ k j * f (basis x j) * G i k = _ by ring
    _ = _ := by simp [he,Matrix.one_apply]

theorem gradientEval (g : RiemannianMetric M) (f : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x (Geometry.gradient g f x) v = Geometry.d f x v := by
  let l := @id (Tangent M x →ₗ[ℝ] ℝ) (mfderiv M.model 𝓘(ℝ,ℝ) f x).toLinearMap
  have h : g.g x (Geometry.gradient g f x) = l :=
    (basis x).ext (sharpEval g x (Geometry.d f x))
  exact DFunLike.congr_fun h v

def coefficients (g : RiemannianMetric M) (f : M → ℝ) (p : M) (k : Fin M.dim) (y : M) :=
  ∑ i, (gram g y (chartBasis p y))⁻¹ k i * Geometry.d f y (chartBasis p y i)

theorem expandGrad (g : RiemannianMetric M) (f : M → ℝ) (p y : M)
    (hy : y ∈ chartDomain p) :
    Geometry.gradient g f y = ∑ k, coefficients g f p k y • coordField p k y := by
  let B := chartBasis p y
  let G := gram g y B
  have hg : G.PosDef := SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
    (g.g y) (g.symm y) (g.positive y) B
  let z := B.equivFun (Geometry.gradient g f y)
  have he (i) : Geometry.d f y (B i) = (G.mulVec z) i := by
    rw [← gradientEval g,g.symm]
    conv_lhs => rhs; rw [← B.sum_repr (Geometry.gradient g f y)]
    simp only [map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,z,
      Module.Basis.equivFun_apply,G,Geometry.gram,Matrix.of_apply,mul_comm]
  refine (B.sum_repr (Geometry.gradient g f y)).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [coord_eq p k y hy]
  have hc : coefficients g f p k y = z k := by
    change (∑ i, G⁻¹ k i * Geometry.d f y (B i)) = _
    simp_rw [he]
    change ((G⁻¹).mulVec (G.mulVec z)) k = _
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul G
      (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),Matrix.one_mulVec]
  rw [hc]
  rfl

theorem coordSmoothField (p : M) (i : Fin M.dim) :
    VectorFieldOn M (chartDomain p) (coordField p i) := by
  apply ContMDiffOn.congr (SymbolRules.chartFrame p i)
  intro y hy
  rw [coord_eq p i y hy]

theorem coeffSmooth (A : Data E) {f : M → ℝ} (hf : ScalarOn M univ f)
    (x : M) (i : Fin M.dim) : SmoothAt (coefficients A.g f x i) x := by
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  apply ContMDiffAt.sum
  intro j _
  have h := (Complex.reCLM.contMDiff.contMDiffAt.comp x (secondSmooth A x ![i,j] x hx)).neg
  have h' : SmoothAt (fun y => (gram A.g y (chartBasis x y))⁻¹ i j) x := by
    simpa [secondCoeff,Function.comp_def] using h
  apply h'.mul
  apply (dCoordSmooth A.closed x hf j).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
  rw [coord_eq _ _ _ hy]

open VectorField
set_option backward.isDefEq.respectTransparency false in
theorem gradBracket (A : Data E) {f : M → ℝ} (hf : ScalarOn M univ f)
    (x : M) (i : Fin M.dim) :
    bracket (coordField x i) (Geometry.gradient A.g f) x =
      ∑ k, Geometry.d (coefficients A.g f x k) x (basis x i) • basis x k := by
  let C := coefficients A.g f x
  let W : Fin M.dim → TangentField M := fun k => C k • coordField x k
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have hh (k) : MDifferentiableAt M.model (M.model.prod 𝓘(ℝ, Model M))
      (fun y => (⟨y,coordField x k y⟩ : TangentBundle M.model M)) x :=
    ((coordSmoothField x k).contMDiffAt ((isOpen_extChartAt_source x).mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hs (s : Finset (Fin M.dim)) :
      MDifferentiableAt M.model (M.model.prod 𝓘(ℝ, Model M))
        (fun y => (⟨y,(∑ k ∈ s, W k) y⟩ : TangentBundle M.model M)) x ∧
      bracket (coordField x i) (∑ k ∈ s, W k) x =
        ∑ k ∈ s, Geometry.d (C k) x (basis x i) • basis x k := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨Bundle.mdifferentiableAt_zeroSection ..,by simp [bracket]⟩
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk,Finset.sum_insert hk]
      have hd := (coeffSmooth A hf x k).mdifferentiableAt (by simp)
      have hw : MDifferentiableAt M.model (M.model.prod 𝓘(ℝ, Model M))
          (fun y => (⟨y,W k y⟩ : TangentBundle M.model M)) x := hd.smul_section (hh k)
      refine ⟨mdifferentiableAt_add_section hw ih.1,?_⟩
      unfold bracket
      rw [mlieBracket_add_right hw ih.1, show W k = C k • coordField x k from rfl,
        mlieBracket_smul_right hd (hh k)]
      have he := bracket_zero A.closed x i k
      unfold bracket at he
      rw [he,smul_zero,add_zero,coord_eq x i x hx,coord_eq x k x hx,
        HeatCoordinateConnection.center,HeatCoordinateConnection.center]
      exact congrArg (_ + ·) ih.2
  have he : Geometry.gradient A.g f =ᶠ[𝓝 x] ∑ k, W k := by
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
    rw [Finset.sum_apply]
    exact expandGrad A.g f x y hy
  exact (EventuallyEq.rfl.mlieBracket_vectorField_eq (I := M.model) he).trans (hs _).2

theorem dSum {ι : Type} (s : Finset ι) {F : ι → M → ℝ} (x : M)
    (h : ∀ i, SmoothAt (F i) x) (v : Tangent M x) :
    Geometry.d (fun y => ∑ i ∈ s, F i y) x v = ∑ i ∈ s, Geometry.d (F i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dConst]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    have hs : SmoothAt (fun y => ∑ j ∈ s, F j y) x := ContMDiffAt.sum fun j _ => h j
    exact congrArg (fun l => @id ℝ (l v))
      (mfderiv_add ((h i).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)))

def metricComponent (g : RiemannianMetric M) (x : M) (i j : Fin M.dim) (y : M) :=
  g.g y (coordField x i y) (coordField x j y)

theorem gradientProduct (A : Data E) {f : M → ℝ} (hf : ScalarOn M univ f)
    (x : M) (i j : Fin M.dim) :
    Geometry.d (fun y => Geometry.d f y (coordField x j y)) x (basis x i) =
      A.g.g x (bracket (coordField x i) (Geometry.gradient A.g f) x) (basis x j) +
      ∑ k, coefficients A.g f x k x * Geometry.d (metricComponent A.g x k j) x (basis x i) := by
  let C := coefficients A.g f x
  let F := fun k y => C k y * metricComponent A.g x k j y
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have hm (k) : SmoothAt (metricComponent A.g x k j) x :=
    (A.g.smooth _ (isOpen_extChartAt_source x) _ _ (coordSmoothField x k)
      (coordSmoothField x j)).contMDiffAt ((isOpen_extChartAt_source x).mem_nhds hx)
  have he : (fun y => Geometry.d f y (coordField x j y)) =ᶠ[𝓝 x] fun y => ∑ k, F k y := by
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
    rw [← gradientEval A.g,expandGrad A.g f x y hy]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have hd : Geometry.d (fun y => Geometry.d f y (coordField x j y)) x (basis x i) =
      Geometry.d (fun y => ∑ k, F k y) x (basis x i) :=
    by exact congrArg (fun l => @id ℝ (l (basis x i))) (he.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℝ)))
  rw [hd,dSum (F := F) _ x (fun k => (coeffSmooth A hf x k).mul (hm k)),gradBracket A hf]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold F C
  rw [dMul A.closed (coeffSmooth A hf x k) (hm k)]
  have eq : metricComponent A.g x k j x = A.g.g x (basis x k) (basis x j) := by
    unfold metricComponent
    rw [coord_eq x k x hx,coord_eq x j x hx,HeatCoordinateConnection.center,
      HeatCoordinateConnection.center]
  rw [eq]

theorem connectionPair (A : Data E) (f : M → ℝ) (x : M) (i j : Fin M.dim) :
    Geometry.d f x (leviCivita A.g (coordField x j) x (basis x i)) =
      ∑ k, coefficients A.g f x k x * koszul A.g (coordField x j) x (basis x i) (basis x k) := by
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  rw [← gradientEval A.g, A.g.symm, expandGrad A.g f x x hx,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul,coord_eq x k x hx,HeatCoordinateConnection.center,
    leviCivita,sharpEval]

theorem coordOrigin (x : M) (i : Fin M.dim) : coordField x i x = basis x i :=
  (coord_eq _ _ _ (mem_extChartAt_source x)).trans (HeatCoordinateConnection.center x i)

theorem connectionEntry (hc : Closed M) (g : RiemannianMetric M) (x : M) (i j k : Fin M.dim) :
    koszul g (coordField x j) x (basis x i) (basis x k) =
      (Geometry.d (metricComponent g x j k) x (basis x i) +
       Geometry.d (metricComponent g x k i) x (basis x j) -
       Geometry.d (metricComponent g x i j) x (basis x k)) / 2 := by
  have e (l : Fin M.dim) : Geometry.extend x (basis x l) = coordField x l := rfl
  simp only [koszul,e,coordOrigin,bracket_zero hc,map_zero,
    sub_zero,add_zero]
  rfl

theorem traceFormula (A : Data E) : TraceFormula A.g := by
  intro f hf x
  unfold laplacian divergence traceMetric HessianTrace
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [connectionPair A f]
  refine (sharpEval A.g x (koszul A.g (Geometry.gradient A.g f) x (basis x i)) j).trans ?_
  let C := coefficients A.g f x
  let Y := Geometry.gradient A.g f
  let m := metricComponent A.g x
  have me (k l) : m k l = m l k := funext fun y => A.g.symm y _ _
  have ev (l : Fin M.dim) : Geometry.extend x (basis x l) = coordField x l := rfl
  have dg : Geometry.d (m i j) x (Y x) =
      ∑ k, C k x * Geometry.d (m i j) x (basis x k) := by
    unfold Y
    rw [expandGrad A.g f x x (mem_extChartAt_source x)]
    unfold Geometry.d
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [coordOrigin,map_smul]; rfl
  have he : (∑ k, C k x * koszul A.g (coordField x j) x (basis x i) (basis x k)) =
      ((∑ k, C k x * Geometry.d (m k j) x (basis x i)) +
       (∑ k, C k x * Geometry.d (m k i) x (basis x j)) -
       Geometry.d (m i j) x (Y x)) / 2 := by
    rw [dg,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [connectionEntry A.closed]
    change C k x * ((Geometry.d (m j k) x _ + Geometry.d (m k i) x _ -
      Geometry.d (m i j) x _) / 2) = _
    rw [me j k]
    ring
  have e₁ : (fun y => A.g.g y (Y y) (coordField x j y)) =
      fun y => Geometry.d f y (coordField x j y) := funext fun _ => gradientEval _ _ _ _
  have e₂ : (fun y => A.g.g y (coordField x i y) (Y y)) =
      fun y => Geometry.d f y (coordField x i y) :=
    funext fun y => (A.g.symm y _ _).trans (gradientEval _ _ _ _)
  have e₃ : bracket Y (coordField x j) x = -bracket (coordField x j) Y x :=
    mlieBracket_swap_apply
  have h₁ := gradientProduct A hf x i j
  have h₂ := gradientProduct A hf x j i
  change koszul A.g Y x (basis x i) (basis x j) = _ - ∑ k, C k x * koszul A.g (coordField x j) x (basis x i) (basis x k)
  rw [he]
  simp only [koszul,ev,e₁,e₂,e₃,bracket_zero A.closed,map_zero,add_zero,map_neg]
  rw [show (fun y => A.g.g y (coordField x j y) (coordField x i y)) = m i j from me j i,
    A.g.symm x (basis x i),A.g.symm x (basis x j)]
  unfold m Y C
  linarith

theorem pointwise {ν : Volume A.g} (hk : Fundamental ν K)
    (h : Conservation ν K) {c : ℝ} (hl : Lower A c)
    (hu : Classical A u) (t) (ht : 0 ≤ t) (x : M) :
    Sobolev.length A.h (u t) x ≤ Real.exp (c*t) *
        evolve ν K (Sobolev.length A.h (u 0)) t x :=
  compareBundle hk h (contactOfTrace A (traceFormula A)) hl hu t ht x

end IndexGeometry.GEO12.Heat.C03_02
end

noncomputable section
namespace IndexGeometry.GEO12.Heat.C03_02
open Geometry Sobolev MeasureTheory Set Filter Scale C03_01 Spectrum Topology
open scoped _root_.Manifold ContDiff
attribute [local instance] baseMeas
local instance borelM (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {E : SmoothBundle M ℂ} {g : RiemannianMetric M}
  {μ : Volume g} {K : ScalarKernel M}

abbrev line (M : Manifold) : SmoothBundle M ℂ where
  rank := 1
  fiber _ := ℂ
  patch _ := univ
  opened _ := isOpen_univ
  covers _ := trivial
  coord _ _ := (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  transition _ _ _ _ := contMDiffOn_const

theorem lineSection {U : Set M} {v : M → ℂ} :
    (line M).SectionOn U v ↔ ScalarOn M U v := by
  constructor
  · intro h x hx
    exact (h x (0 : Fin 1) x ⟨hx,trivial⟩).mono (subset_inter (Subset.refl _) (subset_univ _))
  · intro h a i
    exact h.mono inter_subset_left

def complexD (f : M → ℂ) (x : M) (b : Tangent M x) : ℂ :=
  mfderiv M.model 𝓘(ℝ,ℂ) f x b

theorem complexDmul (hc : Closed M) {x : M} {f h : M → ℂ}
    (hf : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ f x) (hh : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ h x)
    (v : Tangent M x) :
    complexD (fun y => f y * h y) x v =
      complexD f x v * h x + f x * complexD h x v := by
  let D := fun (a : M → ℂ) => @id (Tangent M x →ₗ[ℝ] ℂ) (mfderiv M.model 𝓘(ℝ,ℂ) a x).toLinearMap
  have eq : D (fun y => f y * h y) = h x • D f + f x • D h := by
    apply (basis x).ext
    intro i
    have he (a : M → ℂ) (ha : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ a x) :
        D a (basis x i) = SymbolRules.part x i a x := by
      rw [part_eq_mfderiv hc (mem_extChartAt_source x) ha,HeatCoordinateConnection.center]
      rfl
    change D (f * h) (basis x i) = h x * D f (basis x i) + f x * D h (basis x i)
    rw [he (f * h) (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x hf).clm_apply hh), he _ hf, he _ hh]
    have hx : x ∈ chartDomain x := mem_extChartAt_source x
    let e := chart x
    have h₁ := (SymbolRules.inChart hc hx hf).differentiableAt (by simp)
    have h₂ := (SymbolRules.inChart hc hx hh).differentiableAt (by simp)
    change fderiv ℝ ((f ∘ e.symm) * (h ∘ e.symm)) (e x) (Pi.single i 1) = _
    rw [(h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv]
    simp [Function.comp_apply,SymbolRules.part,add_comm]
  rw [mul_comm (complexD f x v)]
  exact DFunLike.congr_fun eq v

def flat (hc : Closed M) : (line M).Connection where
  D f x := { toFun := complexD f x, map_add' := fun v w => map_add (mfderiv M.model 𝓘(ℝ,ℂ) f x) v w, map_smul' := fun c v => map_smul (mfderiv M.model 𝓘(ℝ,ℂ) f x) c v }
  smooth U ho f X hf hX := by
    apply lineSection.mpr
    intro x hx
    have ht := ((lineSection.mp hf).contMDiffAt (ho.mem_nhds hx)).contMDiffAt_tangentMap
      (X := (⟨x,X x⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
    exact ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ,ℂ)).contMDiffAt.comp _
      (ht.comp x (hX.contMDiffAt (ho.mem_nhds hx)))).contMDiffWithinAt
  locality U ho f h _ _ he x hx := by
    have hh : f =ᶠ[𝓝 x] h := Filter.eventuallyEq_of_mem (ho.mem_nhds hx) he
    apply LinearMap.ext; intro b
    exact congrArg (fun m => @id ℂ (m b)) (hh.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℂ)))
  add U ho f h hf hh x hx := by
    have hd := fun {v : M → ℂ} (hv : (line M).SectionOn U v) =>
      ((lineSection.mp hv).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
    apply LinearMap.ext; intro b
    exact congrArg (fun m => @id ℂ (m b)) (mfderiv_add (hd hf) (hd hh))
  leibniz U ho f s hf hs x hx v :=
    complexDmul hc (hf.contMDiffAt (ho.mem_nhds hx))
      ((lineSection.mp hs).contMDiffAt (ho.mem_nhds hx)) v

def standard : (line M).Metric where
  h _ v w := (v : ℂ) * star (w : ℂ)
  add _ v w z := add_mul _ _ _
  linear _ a v w := mul_assoc _ _ _
  hermitian _ v w := by rw [star_mul,star_star]
  positive _ v hv := by
    change 0 < ((v : ℂ) * star v).re
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hv
  smooth U ho f s hf hs :=
    ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn (lineSection.mp hf)).clm_apply (Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (lineSection.mp hs))

def scalarData (hc : Closed M) (hn : 1 ≤ M.dim) (g : RiemannianMetric M) : Data (line M) where
  closed := hc
  dim := hn
  g := g
  h := standard
  D := flat hc
  V _ := 0
  smooth _ _ _ _ := lineSection.mpr contMDiffOn_const
  symmetric x v w := by change (0 : ℂ) * star w = v * star (0 : ℂ); simp
  metric U ho v w hv hw x hx b := by
    let l := Complex.conjCLE.toContinuousLinearMap
    have hf := (lineSection.mp hv).contMDiffAt (ho.mem_nhds hx)
    have hh := (lineSection.mp hw).contMDiffAt (ho.mem_nhds hx)
    have hd : complexD (fun y => l (w y)) x b = l (complexD w x b) := by
      have eq := mfderiv_comp x (g := l) (f := (show M → ℂ from w)) l.mdifferentiableAt (hh.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv,l.hasFDerivAt.fderiv] at eq
      exact congrArg (fun m => @id ℂ (m b)) eq
    change complexD (fun y => v y * l (w y)) x b =
      complexD v x b * l (w x) + v x * l (complexD w x b)
    rw [complexDmul (h := fun y => l (w y)) hc hf (l.contMDiff.contMDiffAt.comp x hh), hd]

theorem realD {f : M → ℂ} {x : M} (hf : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ f x)
    (v : Tangent M x) :
    Geometry.d (fun y => (f y).re) x v = (complexD f x v).re := by
  have eq := mfderiv_comp x (f := f) (g := Complex.reCLM)
    Complex.reCLM.mdifferentiableAt (hf.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,Complex.reCLM.hasFDerivAt.fderiv] at eq
  exact congrArg (fun m => @id ℝ (m v)) eq

theorem scalarL (hc : Closed M) (hn : 1 ≤ M.dim) (g : RiemannianMetric M)
    {v : M → ℂ} (hv : ScalarOn M univ v) (x : M) :
    (L (scalarData hc hn g) v x : ℂ).re = -laplacian g (fun y => (v y).re) x := by
  have h : ScalarOn M univ (fun y => (v y).re) :=
    Complex.reCLM.contMDiff.comp_contMDiffOn hv
  have ht : TraceFormula g := traceFormula (scalarData hc hn g)
  rw [ht _ h]
  have hs := contMDiffOn_univ.mp hv
  have h₂ (i j : Fin M.dim) :
      Geometry.d (fun y => Geometry.d (fun z => (v z).re) y (coordField x j y)) x (basis x i) =
        (complexD (fun y => complexD v y (coordField x j y)) x (basis x i)).re := by
    simp_rw [fun y => realD (hs y)]
    apply realD
    have ho : IsOpen (chartDomain x) := isOpen_extChartAt_source x
    have hx : x ∈ chartDomain x := mem_extChartAt_source x
    exact (lineSection.mp ((flat hc).smooth _ ho v _ (lineSection.mpr
      (hv.mono (subset_univ _))) (coordSmoothField x j))).contMDiffAt (ho.mem_nhds hx)
  change (-(∑ i, ∑ j, ((gram g x (basis x))⁻¹ i j : ℂ) *
    (complexD (fun y => complexD v y (coordField x j y)) x (basis x i) -
      complexD v x (leviCivita g (coordField x j) x (basis x i)))) + 0).re = _
  simp only [add_zero,Complex.neg_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,HessianTrace,h₂]
  simp_rw [realD (hs x)]

theorem realSolves (hc : Closed M) (hn : 1 ≤ M.dim) (g : RiemannianMetric M)
    {v : ℝ → M → ℂ} (hv : Solves (scalarData hc hn g) v) :
    ScalarSolves g (fun t x => (v t x).re) := by
  intro t ht
  have hf := lineSection.mp (hv t ht).1
  refine ⟨Complex.reCLM.contMDiff.comp_contMDiffOn hf, fun x => ?_⟩
  have hd : HasDerivAt (fun r => v r x) (-L (scalarData hc hn g) (v t) x) t :=
    (hv t ht).2 x (0 : Fin 1)
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt _ (-(L (scalarData hc hn g) (v t) x : ℂ).re) t at hr
  rw [scalarL hc hn g hf,neg_neg] at hr
  exact hr

open private rieszField IsGeometric from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_01
open scoped InnerProductSpace
variable {A : Data E} {ν : Volume A.g}

theorem continuousLength {u : Field E} (hu : ContinuousField u) (A : Data E) :
    Continuous (Sobolev.length A.h u) := by
  have h (x : M) (i) : ContinuousAt (fun y => E.coord x y (u y) i) x :=
    (hu x i).continuousAt ((E.opened x).mem_nhds (E.covers x))
  apply continuous_iff_continuousAt.mpr
  intro x
  have hb (i) : E.SectionOn (E.patch x) (basisField E x i) :=
    fun a l => (E.transition a x _ l).mono fun _ h => ⟨h.2,h.1⟩
  have hg (i j) := (A.h.smooth _ (E.opened x) _ _ (hb i) (hb j)).continuousOn.continuousAt
    ((E.opened x).mem_nhds (E.covers x))
  have hv (i) : ContinuousAt (fun y => A.h.h y (basisField E x i y) (u y)) x := by
    simp_rw [fun y => A.h.hermitian y (u y) (basisField E x i y),
      fun y => metricExpansion A x y (u y) (basisField E x i y)]
    apply ContinuousAt.star
    exact tendsto_finsetSum _ fun j _ => ((h x j).mul (hg j i)).tendsto
  have hh : ContinuousAt (fun y => A.h.h y (u y) (u y)) x := by
    simp_rw [fun y => metricExpansion A x y (u y) (u y)]
    exact tendsto_finsetSum _ fun i _ => ((h x i).mul (hv i)).tendsto
  exact (Complex.continuous_re.continuousAt.comp hh).sqrt

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q : Presentation A ν H} {P : Partition E univ} {ι : Type} (b : HilbertBasis ι ℂ H)
  {φ : ι → E.sections}

theorem continuousRep (W : Resolution Q P)
    (hr : ∀ j, Represents A ν (φ j).val (Q.dist (b j)).val)
    {u : Field E} (hu : ContinuousField u) :
    ∃ y, Represents A ν u (Q.dist y).val := by
  let := A.closed.1
  let := finiteDensity A.closed ν.ν
  have hW (f : E.sections) : Represents A ν f.val (Q.dist (W.j f)).val :=
    smoothRep f ((W.regular _ _).mpr rfl)
  have hj : IsGeometric A ν W.j := fun f v => Q.inner _ _ _ _ (hW f) (hW v)
  have hd : DenseRange W.j := by
    have hs : Submodule.span ℂ (range b) ≤ LinearMap.range W.j := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨φ i,(W.regular _ _).mp (hr i).2.2⟩
    intro x
    have ht : x ∈ (Submodule.span ℂ (range b)).topologicalClosure := by
      rw [b.dense_span]; trivial
    exact closure_mono (show (Submodule.span ℂ (range b) : Set H) ⊆ range W.j from hs) ht
  have hm : MeasSection ν.ν univ u := by
    intro p i
    rw [univ_inter]
    exact (hu p i).aestronglyMeasurable (E.opened p).measurableSet
  have hl : MemLp (Sobolev.length A.h u) 2 ν.ν.μ :=
    (continuousLength hu A).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨y,hy⟩ := rieszField W.j hj hd hm hl
  obtain ⟨w,hw⟩ := (Q.dist y).property.2
  refine ⟨y,hm,by simpa using hl,fun f hf => ?_⟩
  obtain ⟨v,hv⟩ := dualSection A.h f hf
  have he : l2Pair ν.ν A.h univ w v.val = l2Pair ν.ν A.h univ u v.val :=
    (Q.inner y _ _ _ hw (hW v)).symm.trans (hy v)
  rw [hw.2.2 f hf]
  simpa only [l2Pair,regularAction,hv] using he
end

def Formula (A : Data E) (ν : Volume A.g) (J : Kernel E)
    (f : Field E) (u : ℝ → Field E) : Prop :=
  u 0 = f ∧ Solves A u ∧ (∀ t, 0 < t → ∀ x i,
    Integrable (fun y => E.coord x x (J t x y (f y)) i) ν.ν.μ ∧
    E.coord x x (u t x) i = ∫ y, E.coord x x (J t x y (f y)) i ∂ν.ν.μ) ∧
    (∀ a i t, 0 < t → ∀ x ∈ E.patch a,
      ContinuousAt (fun z : ℝ × M => E.coord a z.2 (u z.1 z.2) i) (t,x)) ∧
    (E.SectionOn univ f → Classical A u)

theorem spectralFormula (A : Data E) (ν : Volume A.g) :
    ∃ J : Kernel E, SmoothKernel J ∧
      (∀ t, 0 < t → ∀ x y v w,
        A.h.h x (J t x y v) w = A.h.h y v (J t y x w)) ∧
      ∀ f : Field E, ContinuousField f → ∃ u, Formula A ν J f u := by
  obtain ⟨H,ng,ip,cs,⟨Q⟩⟩ := existsPresentation A ν
  obtain ⟨P⟩ := partition_exists A.closed E
  obtain ⟨W⟩ := exists_resolution Q P
  obtain ⟨⟨a,ha⟩,hb⟩ := exists_basis A
  obtain ⟨ι,co,b,e,φ,hd,hr,_,h⟩ := hb ν P Q
  have hs := h a ha
  obtain ⟨T,ht⟩ := dynamics b e hs.1 (hs.2.1 (M.dim+1) (by omega))
  have hφ := fun j => (hr j).1
  let J := seriesKernel e A hs
  refine ⟨J,(kernelLimit e A hs).1,?_,?_⟩
  · intro t hpos x y v w
    let F (z : M) (u : E.fiber z) : Module.Dual ℂ (E.fiber z) :=
      ⟨⟨fun a => A.h.h z a u,fun a d => A.h.add z a d u⟩,fun c a => A.h.linear z c a u⟩
    have h₁ := kernelWeak e A hs hpos x y v (F x w)
    have h₂ := (kernelWeak e A hs hpos y x w (F y v)).mapL Complex.conjCLE.toContinuousLinearMap
    rw [A.h.hermitian y (J t y x w) v]
    apply h₁.unique
    convert! h₂ using 1
    funext j
    change A.h.h x (term A e φ j t x y v) w = star (A.h.h y (term A e φ j t y x w) v)
    simp only [term,LinearMap.smul_apply,LinearMap.smulRight_apply,LinearMap.coe_mk,
      AddHom.coe_mk,A.h.linear,star_mul,← A.h.hermitian,Complex.star_def,
      Complex.conj_ofReal]
    ring
  intro f hf
  obtain ⟨x,hx⟩ := continuousRep b W hφ hf
  obtain ⟨v,hv,hsol,hrep,hini⟩ := (evolution b e W hd hφ ha hs ht).1 x
  let u := fun t => if 0 < t then (v t).val else f
  have hu (t) (hp : 0 < t) : u t = (v t).val := ite_eq_left hp
  have sol : Solves A u := by
    intro t hp
    rw [hu t hp]
    refine ⟨(hsol t hp).1,fun p i => ((hsol t hp).2 p i).congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioi_mem_nhds hp] with r hr
    rw [hu r hr]
  refine ⟨u,by simp [u],sol,?_,?_,?_⟩
  · intro t hp p i
    rw [hu _ hp]
    have hi := actionIntegrals b e hx hφ hs hp p i
    exact ⟨hi.1,(evalSeries b e W hd hφ ha hs.1 ht hp (hrep t hp) p i).unique hi.2⟩
  · intro p i t hp y hy
    let c := openChart A.closed y
    have hz : c y ∈ domain E y univ :=
      ⟨y,⟨⟨mem_extChartAt_source y,E.covers y⟩,trivial⟩,rfl⟩
    have hj (j) : ContinuousAt (fun z : ℝ × M => E.coord y z.2 (u z.1 z.2) j) (t,y) := by
      have hc := (hv y j).continuousOn.continuousAt
        ((isOpen_Ioi.prod (domainOpen A.closed E y)).mem_nhds
          (show (t,c y) ∈ _ from ⟨hp,hz⟩))
      refine (hc.comp (f := fun z : ℝ × M => (z.1,c z.2)) (x := (t,y))
        (continuousAt_fst.prodMk ((c.continuousAt (mem_extChartAt_source y)).comp continuousAt_snd))).congr ?_
      filter_upwards [(isOpen_Ioi.prod c.open_source).mem_nhds
        (show (t,y) ∈ _ from ⟨hp,mem_extChartAt_source y⟩)] with z h
      rw [hu z.1 h.1]
      exact congrArg (fun r => E.coord y r ((v z.1).val r) j) (c.left_inv h.2)
    have expand (z : ℝ × M) : E.coord p z.2 (u z.1 z.2) i =
        ∑ k, E.coord y z.2 (u z.1 z.2) k * E.coord p z.2 (basisField E y k z.2) i := by
      have he := congrArg (E.coord p z.2)
        ((Module.Basis.ofEquivFun (E.coord y z.2)).sum_repr (u z.1 z.2))
      simpa only [map_sum,map_smul,Module.Basis.coe_ofEquivFun,
        Module.Basis.ofEquivFun_repr_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        using! (congrFun he i).symm
    simp_rw [expand]
    apply tendsto_finsetSum
    intro k _
    have hc := (E.transition p y (Pi.single k 1) i).continuousOn.continuousAt
      (((E.opened p).inter (E.opened y)).mem_nhds ⟨hy,E.covers y⟩)
    exact ((hj k).mul (hc.comp (f := fun z : ℝ × M => z.2) (x := (t,y)) continuousAt_snd)).tendsto
  · intro hsm
    let f' : E.sections := ⟨f,hsm⟩
    have hi := hini f' hx
    refine ⟨sol,?_⟩
    intro p i
    rintro ⟨t,y⟩ ⟨hp,hy⟩
    have he : ∀ t, u t = (if 0 < t then v t else f').val := by
      intro r
      unfold u
      split <;> rfl
    simp_rw [he]
    have expand (z : ℝ × M) : E.coord p z.2 ((if 0 < z.1 then v z.1 else f').val z.2) i =
        ∑ k, E.coord y z.2 ((if 0 < z.1 then v z.1 else f').val z.2) k *
          E.coord p z.2 (basisField E y k z.2) i := by
      have he' := congrArg (E.coord p z.2)
        ((Module.Basis.ofEquivFun (E.coord y z.2)).sum_repr ((if 0 < z.1 then v z.1 else f').val z.2))
      simpa only [map_sum,map_smul,Module.Basis.coe_ofEquivFun,
        Module.Basis.ofEquivFun_repr_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        using! (congrFun he' i).symm
    simp_rw [expand]
    apply ContinuousAt.continuousWithinAt
    apply tendsto_finsetSum
    intro k _
    have hc := (E.transition p y (Pi.single k 1) i).continuousOn.continuousAt
      (((E.opened p).inter (E.opened y)).mem_nhds ⟨hy,E.covers y⟩)
    exact ((localInitial A.closed hv hi y k t hp y ⟨mem_extChartAt_source y,E.covers y⟩).mul
      (hc.comp (f := fun z : ℝ × M => z.2) (x := (t,y)) continuousAt_snd)).tendsto
end IndexGeometry.GEO12.Heat.C03_02
end

noncomputable section
namespace IndexGeometry.GEO12.Heat.C03_02
open Geometry Sobolev MeasureTheory Set Filter Scale C03_01 Spectrum Topology
open scoped _root_.Manifold ContDiff
attribute [local instance] baseMeas borelM
variable {M : Manifold} {E : SmoothBundle M ℂ} {g : RiemannianMetric M}
  {μ : Volume g} {K : ScalarKernel M}

def scalarKernel (J : Kernel (line M)) : ScalarKernel M :=
  fun t x y => (J t x y 1 : ℂ).re

theorem kernelContinuous {J : Kernel (line M)} (hc : Closed M) (hj : SmoothKernel J)
    {t : ℝ} (ht : 0 < t) : Continuous (Function.uncurry (scalarKernel J t)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  let c := openChart hc x
  let d := openChart hc y
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hy : y ∈ d.source := mem_extChartAt_source y
  have H := (hj x y (0 : Fin 1) (0 : Fin 1)).continuousOn.continuousAt
    ((isOpen_Ioi.prod ((domainOpen hc _ x).prod (domainOpen hc _ y))).mem_nhds
      (show (t,c x,d y) ∈ _ from
        ⟨ht,⟨x,⟨⟨hx,trivial⟩,trivial⟩,rfl⟩,⟨y,⟨⟨hy,trivial⟩,trivial⟩,rfl⟩⟩))
  have h' := H.comp (f := fun z : M × M => (t,c z.1,d z.2)) (x := (x,y))
    (continuousAt_const.prodMk (((c.continuousAt hx).comp continuousAt_fst).prodMk
      ((d.continuousAt hy).comp continuousAt_snd)))
  refine (Complex.continuous_re.continuousAt.comp h').congr ?_
  filter_upwards [(c.open_source.prod d.open_source).mem_nhds ⟨hx,hy⟩] with z hz
  have e (p : M) : ((line M).coord y p).symm (Pi.single (0 : Fin 1) 1) = 1 := by
    change (Pi.single (0 : Fin 1) 1 : Fin 1 → ℂ) (default : Fin 1) = 1
    rw [Subsingleton.elim (default : Fin 1) 0,Pi.single_eq_same]
  simp only [Function.comp_apply,entry,e]
  exact congrArg₂ (scalarKernel J t) (c.left_inv hz.1) (d.left_inv hz.2)

def WeakHeat (μ : Volume g) (K : ScalarKernel M) : Prop :=
  (∀ t, 0 < t → Continuous (Function.uncurry (K t))) ∧
  ∀ f : M → ℝ, Continuous f →
    ScalarSolves g (evolve μ K f) ∧
    (∀ t, 0 < t → ScalarActs g μ K t f (evolve μ K f t)) ∧
    (ScalarOn M univ f → ContinuousOn (Function.uncurry (evolve μ K f)) (Ici 0 ×ˢ univ))

theorem weakExistence (hc : Closed M) (hn : 1 ≤ M.dim) (μ : Volume g) :
    ∃ K, WeakHeat μ K ∧ ∀ t, 0 < t → ∀ x y, K t x y = K t y x := by
  let A := scalarData hc hn g
  obtain ⟨J,hj,hs,he⟩ := spectralFormula A μ
  let K := scalarKernel J
  refine ⟨K,⟨fun _ ht => kernelContinuous hc hj ht,?_⟩,?_⟩
  · intro f hf
    let u : M → ℂ := fun y => (f y : ℂ)
    have hu : ContinuousField (E := line M) u := fun _ _ => (Complex.continuous_ofReal.comp hf).continuousOn
    obtain ⟨v,hv,hsol,ha,_,hsm⟩ := he u hu
    have hint (t : ℝ) (ht : 0 < t) (x : M) :
        Integrable (fun y => K t x y * f y) μ.ν.μ ∧
        (v t x : ℂ).re = ∫ y, K t x y * f y ∂μ.ν.μ := by
      have H : Integrable (fun y => (J t x y (u y) : ℂ)) μ.ν.μ ∧
          (v t x : ℂ) = ∫ y, (J t x y (u y) : ℂ) ∂μ.ν.μ := ha t ht x (0 : Fin 1)
      have eq (y : M) : (J t x y (u y) : ℂ).re = K t x y * f y := by
        have h : J t x y (u y) = (f y : ℂ) • J t x y 1 := by
          rw [← map_smul]
          simp [u]
        rw [h]
        change ((f y : ℂ) * (J t x y 1 : ℂ)).re = _
        simp [K,scalarKernel,mul_comm]
      simp_rw [← eq]
      exact ⟨H.1.re,by rw [H.2]; exact (integral_re H.1).symm⟩
    have eq : Set.EqOn (evolve μ K f) (fun t x => (v t x : ℂ).re) (Ici 0) := by
      intro t ht
      funext x
      rcases (show 0 ≤ t from ht).eq_or_lt with rfl|ht
      · simp [evolve,hv,u]
      simpa [evolve,ht.ne'] using (hint t ht x).2.symm
    refine ⟨?_,fun t ht x => ⟨(hint t ht x).1,by simp [evolve,ht.ne']⟩,?_⟩
    · intro t ht
      have H := realSolves hc hn g hsol t ht
      rw [eq (mem_Ici.mpr ht.le)]
      refine ⟨H.1,fun x => (H.2 x).congr_of_eventuallyEq ?_⟩
      filter_upwards [Ici_mem_nhds ht] with r hr
      exact congrFun (eq hr) x
    intro h
    have hu' : (line M).SectionOn univ u :=
      lineSection.mpr (Complex.ofRealCLM.contMDiff.comp_contMDiffOn h)
    intro z hz
    have H := (hsm hu').2 z.2 (0 : Fin 1) z ⟨hz.1,trivial⟩
    refine ContinuousWithinAt.congr (Complex.continuous_re.continuousAt.comp_continuousWithinAt H)
      (fun y hy => congrFun (eq hy.1) y.2) (congrFun (eq hz.1) z.2)
  · intro t ht x y
    have h : (J t x y 1 : ℂ) * star (1 : ℂ) = 1 * star (J t y x 1 : ℂ) :=
      hs t ht x y 1 1
    simpa [K,scalarKernel] using congrArg Complex.re h

theorem weakPositive (hc : Closed M) (hm : MinimumLaw g) (hk : WeakHeat μ K)
    {t : ℝ} (ht : 0 < t) (x : M) : ∀ y, 0 ≤ K t x y := by
  let := hc.1
  let := finiteDensity hc μ.ν
  let := openPositive hc μ
  have h : Continuous (K t x) := (hk.1 t ht).comp (continuous_const.prodMk continuous_id)
  intro y
  by_contra! hy
  have hd : Disjoint {z | 0 ≤ K t x z} {y} :=
    disjoint_singleton_right.mpr (not_le.mpr hy)
  obtain ⟨f,hz,ho,hb⟩ := exists_contMDiffMap_zero_one_of_isClosed M.model
    (n := ⊤) (isClosed_le continuous_const h) isClosed_singleton hd
  obtain ⟨hs,ha,hsm⟩ := hk.2 _ f.contMDiff.continuous
  have hn : 0 ≤ evolve μ K f t x :=
    scalarCompare hc hm hs (constantSolves g 0) (hsm f.contMDiff.contMDiffOn)
      continuousOn_const (fun z => by simpa [evolve] using (hb z).1) t ht.le x
  rw [(ha t ht x).2] at hn
  have hp : 0 < ∫ z, -(K t x z * f z) ∂μ.ν.μ := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := y) (h.mul f.contMDiff.continuous).neg
      (ha t ht x).1.neg
    · intro z
      rcases le_total 0 (K t x z) with h'|h'
      · change 0 ≤ -(K t x z * f z)
        rw [hz h']; simp
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h' (hb z).1)
    · change -(K t x y * f y) ≠ 0
      rw [ho (mem_singleton y)]
      simpa using hy.ne
  rw [integral_neg] at hp
  exact (neg_nonpos.mpr hn).not_gt hp

theorem weakFundamental (hc : Closed M) (hm : MinimumLaw g)
    (hk : WeakHeat μ K) : Fundamental μ K := by
  let := hc.1
  have hu (t) (ht : 0 < t) (x : M) : (∫ y, K t x y ∂μ.ν.μ) = 1 := by
    obtain ⟨hs,ha,hsm⟩ := hk.2 (fun _ => 1) continuous_const
    have hs' := hsm contMDiffOn_const
    have h : evolve μ K (fun _ => 1) t x = 1 :=
      le_antisymm (scalarCompare hc hm (constantSolves g 1) hs continuousOn_const hs'
        (by simp [evolve]) t ht.le x)
        (scalarCompare hc hm hs (constantSolves g 1) hs' continuousOn_const
          (by simp [evolve]) t ht.le x)
    simpa [evolve,ht.ne'] using h
  refine ⟨hk.1,fun f hf => ⟨?_,(hk.2 f hf).1,(hk.2 f hf).2.1⟩⟩
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro U hU
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨q,hq⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const M.model (n := ⊤)
    (t := fun x => Metric.ball (f x) (ε/2)) (fun _ => convex_ball _ _) (fun x => by
      refine ⟨f x,?_⟩
      filter_upwards [hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (x := f x)
        (half_pos hε))] with y hy using (show dist (f x) (f y) < ε / 2 by rw [dist_comm]; exact hy))
  refine ⟨Function.uncurry (evolve μ K q),
    (hk.2 _ q.contMDiff.continuous).2.2 q.contMDiff.contMDiffOn,?_⟩
  rintro ⟨t,x⟩ ⟨ht,_⟩
  apply he
  change dist (evolve μ K f t x) (evolve μ K q t x) < ε
  have hb (y) : dist (f y) (q y) < ε/2 := by rw [dist_comm]; exact hq y
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|ht
  · simpa [evolve] using (hb x).trans (half_lt_self hε)
  have ha := (hk.2 _ hf).2.1 t ht x
  have ha' := (hk.2 _ q.contMDiff.continuous).2.1 t ht x
  rw [dist_eq_norm,ha.2,ha'.2,← integral_sub ha.1 ha'.1]
  have hp := weakPositive hc hm hk ht x
  have hi := ((hk.2 (fun _ => ε/2) continuous_const).2.1 t ht x).1
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)) ?_
  · rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hp y),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hb y).le (hp y)
  · rw [integral_mul_const,hu t ht x,one_mul]
    exact half_lt_self hε

theorem scalarTheorem : scalar := by
  intro M hc hn g μ
  have ht : TraceFormula g := traceFormula (scalarData hc hn g)
  have hm := minLaw hc ht
  obtain ⟨K,hk,hs⟩ := weakExistence hc hn μ
  exact scalarReduction hc hm (constantSolves g) (weakFundamental hc hm hk) hs

open private quad quad_cont scale_sq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatSpectrum

theorem coordEstimate (A : Data E) (p : M) (S : Set M) (hs : IsCompact S)
    (hp : S ⊆ E.patch p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ (v : Field E) (i : Fin E.rank),
      ‖E.coord p x (v x) i‖ ≤ C * Sobolev.length A.h v x := by
  let I := fun x : M => LinearMap.id (R := ℂ) (M := E.fiber x)
  let U := Metric.sphere (0 : Fin E.rank → ℂ) 1
  have hn (q) (hq : q ∈ S ×ˢ U) : 0 < quad A I p q := by
    apply A.h.positive
    change (E.coord p q.1).symm q.2 ≠ 0
    rw [map_ne_zero_iff _ (E.coord p q.1).symm.injective]
    intro h
    have ht := hq.2
    simp [U,h] at ht
  have hcont := (quad_cont A I p (fun _ h => h)).mono
    (show S ×ˢ U ⊆ E.patch p ×ˢ univ from Set.prod_mono hp (subset_univ _))
  obtain ⟨B,hB⟩ := (hs.prod (isCompact_sphere (0 : Fin E.rank → ℂ) 1)).bddAbove_image
    (hcont.sqrt.inv₀ (fun q h => (Real.sqrt_pos.mpr (hn q h)).ne'))
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x hx v i => ?_⟩
  let z := E.coord p x (v x)
  refine (norm_le_pi_norm z i).trans ?_
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hz' := norm_pos_iff.mpr hz
  let q := (x, (‖z‖⁻¹ : ℂ) • z)
  have hq : q ∈ S ×ˢ U := by
    refine ⟨hx,?_⟩
    simp [q,U,norm_smul,inv_mul_cancel₀ hz'.ne']
  have he : Real.sqrt (quad A I p q) = ‖z‖⁻¹ * Sobolev.length A.h v x := by
    simp only [quad,q,I,LinearMap.id_apply,← Complex.ofReal_inv,map_smul,z,
      LinearEquiv.symm_apply_apply,scale_sq,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg _)),Sobolev.length]
    rfl
  have hpos := Real.sqrt_pos.mpr (hn q hq)
  have h : (Real.sqrt (quad A I p q))⁻¹ ≤ max B 1 :=
    (hB (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  rw [inv_le_iff_one_le_mul₀ hpos,he] at h
  calc
    _ = ‖z‖ * 1 := (mul_one _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left h hz'.le).trans_eq (by field_simp)

theorem smoothContinuous {v : Field E} (hv : E.SectionOn univ v) : ContinuousField v :=
  fun a i => (hv a i).continuousOn.mono (fun _ h => ⟨trivial,h⟩)

def times (f : M → ℂ) (v : Field E) : Field E := fun x => f x • v x

theorem timesSection {f : M → ℂ} {v : Field E} (hf : ScalarOn M univ f)
    (hv : E.SectionOn univ v) : E.SectionOn univ (times f v) := by
  intro a i
  simp only [times,map_smul,Pi.smul_apply,smul_eq_mul]
  exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
    (hf.mono inter_subset_left)).clm_apply (hv a i)

theorem timesContinuous {f : M → ℂ} {v : Field E} (hf : Continuous f)
    (hv : ContinuousField v) : ContinuousField (times f v) := by
  intro a i
  simp only [times,map_smul,Pi.smul_apply,smul_eq_mul]
  exact hf.continuousOn.mul (hv a i)

theorem timesLength (A : Data E) (f : M → ℂ) (v : Field E) (x : M) :
    Sobolev.length A.h (times f v) x = ‖f x‖ * Sobolev.length A.h v x := by
  have eq : A.h.h x (f x • v x) (f x • v x) =
      (‖f x‖^2 : ℂ) * A.h.h x (v x) (v x) := by
    rw [A.h.linear,A.h.hermitian x (f x • v x) (v x),A.h.linear,star_mul,
      ← A.h.hermitian,Complex.star_def,← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    ring
  change Real.sqrt (A.h.h x (f x • v x) (f x • v x)).re = _
  rw [eq,← Complex.ofReal_pow,Complex.re_ofReal_mul,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  rfl

variable {A : Data E} {ν : Volume A.g} {J : Kernel E}

theorem formulaSub {f g u v} (hf : Formula A ν J f u) (hg : Formula A ν J g v)
    {w} (hw : Formula A ν J (f - g) w) (t) (ht : 0 ≤ t) : w t = u t - v t := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [hw.1,hf.1,hg.1]
  funext x
  apply (E.coord x x).injective
  funext i
  have h := hf.2.2.1 t ht x i
  have k := hg.2.2.1 t ht x i
  rw [(hw.2.2.1 t ht x i).2]
  simp only [Pi.sub_apply,map_sub,integral_sub h.1 k.1,h.2,k.2]

theorem formulaSum {ι : Type} (s : Finset ι) {f : ι → Field E} {u : ι → ℝ → Field E}
    (h : ∀ j, Formula A ν J (f j) (u j)) {v} (hv : Formula A ν J (∑ j ∈ s, f j) v)
    (t) (ht : 0 ≤ t) : v t = ∑ j ∈ s, u j t := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [hv.1]
    exact Finset.sum_congr rfl fun j _ => (h j).1.symm
  funext x
  apply (E.coord x x).injective
  funext i
  rw [(hv.2.2.1 t ht x i).2]
  simp only [Finset.sum_apply,map_sum]
  rw [integral_finsetSum _ (fun j _ => ((h j).2.2.1 t ht x i).1)]
  exact Finset.sum_congr rfl fun j _ => ((h j).2.2.1 t ht x i).2.symm

def errorSize (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem errors : Tendsto errorSize atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem approximation (hc : Closed M) (f : M → ℂ) (hf : Continuous f) :
    ∃ q : ℕ → M → ℂ, (∀ n, ScalarOn M univ (q n)) ∧
      ∀ n x, dist (q n x) (f x) ≤ errorSize n := by
  let := hc.1
  have h (n : ℕ) : ∃ q : M → ℂ, ScalarOn M univ q ∧ ∀ x, dist (q x) (f x) ≤ errorSize n := by
    have hp : 0 < errorSize n := by unfold errorSize; positivity
    obtain ⟨q,hq⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const M.model (n := ⊤)
      (t := fun x => Metric.ball (f x) (errorSize n)) (fun _ => convex_ball _ _) (fun x => by
        refine ⟨f x,?_⟩
        filter_upwards [hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (x := f x) hp)]
          with y hy using (show dist (f x) (f y) < errorSize n by rw [dist_comm]; exact hy))
    exact ⟨q,q.contMDiff.contMDiffOn,fun x => (Metric.mem_ball.mp (hq x)).le⟩
  choose q hq hq' using h
  exact ⟨q,hq,hq'⟩

def Family (A : Data E) (ν : Volume A.g) (J : Kernel E) :=
  ∀ f : Field E, ContinuousField f → ∃ u, Formula A ν J f u

theorem formulaLimit (hj : Family A ν J) {w : Field E} (hw : E.SectionOn univ w)
    {f : M → ℂ} (hf : Continuous f) {q : ℕ → M → ℂ}
    (hq : ∀ n x, dist (q n x) (f x) ≤ errorSize n)
    {v : ℕ → ℝ → Field E} (hv : ∀ n, Formula A ν J (times (q n) w) (v n))
    {u} (hu : Formula A ν J (times f w) u)
    (t : ℝ) (ht : 0 ≤ t) (p x : M) (i : Fin E.rank) :
    Tendsto (fun n => E.coord p x (v n t x) i) atTop (𝓝 (E.coord p x (u t x) i)) := by
  have hlim (y : M) : Tendsto (fun n => q n y) atTop (𝓝 (f y)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [errors.eventually (gt_mem_nhds he)] with n hn using (hq n y).trans_lt hn
  rcases ht.eq_or_lt with rfl|ht
  · simp only [fun n => (hv n).1,hu.1,times,map_smul,Pi.smul_apply,smul_eq_mul]
    exact (hlim x).mul tendsto_const_nhds
  obtain ⟨r,hr⟩ := hj w (smoothContinuous hw)
  have hcoord (j : Fin E.rank) : Tendsto (fun n => E.coord x x (v n t x) j) atTop
      (𝓝 (E.coord x x (u t x) j)) := by
    let F := fun y => E.coord x x (J t x y (w y)) j
    have hi : Integrable F ν.ν.μ := (hr.2.2.1 t ht x j).1
    let := A.closed.1
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    simp only [fun n => ((hv n).2.2.1 t ht x j).2,(hu.2.2.1 t ht x j).2,
      times,map_smul,Pi.smul_apply,smul_eq_mul]
    apply tendsto_integral_of_dominated_convergence (fun y => (1+B)*‖F y‖)
    · intro n
      have he := ((hv n).2.2.1 t ht x j).1.aestronglyMeasurable
      simpa only [times,map_smul,Pi.smul_apply,smul_eq_mul] using he
    · exact hi.norm.const_mul _
    · intro n
      filter_upwards with y
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have he : errorSize n ≤ 1 := by
        unfold errorSize
        exact div_le_self zero_le_one (by simp)
      exact (norm_le_norm_sub_add (q n y) (f y)).trans
        (add_le_add (by simpa [dist_eq_norm] using (hq n y).trans he) (hB _ trivial))
    · exact Eventually.of_forall fun y => (hlim y).mul tendsto_const_nhds
  let l : (Fin E.rank → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj i).comp ((E.coord p x).toLinearMap.comp (E.coord x x).symm.toLinearMap)
  have h := l.toContinuousLinearMap.continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hcoord)
  simpa only [l,LinearMap.coe_toContinuousLinearMap',Function.comp_def,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearMap.proj_apply] using h

theorem smoothSup (hj : Family A ν J) {v w : Field E}
    (hv : E.SectionOn univ v) (hw : E.SectionOn univ w)
    {u z} (hu : Formula A ν J v u) (hz : Formula A ν J w z)
    {c : ℝ} (hl : Lower A c) {R : ℝ} (hr : ∀ x, Sobolev.length A.h (v-w) x ≤ R)
    (t) (ht : 0 ≤ t) (x : M) :
    Sobolev.length A.h (u t - z t) x ≤ Real.exp (c*t) * R := by
  have hsm : E.SectionOn univ (v-w) := E.sections.sub_mem hv hw
  obtain ⟨r,hr'⟩ := hj _ (smoothContinuous hsm)
  obtain ⟨⟨K,hk⟩,hp⟩ := scalarTheorem A.closed A.dim A.g ν
  have hc := (hp K hk).1
  rw [← formulaSub hu hz hr' t ht]
  exact supBound hk hc ht (pointwise hk hc hl (hr'.2.2.2.2 hsm) t ht)
    (by rw [hr'.1]; exact hr) x

theorem timesClassical (hj : Family A ν J) {c : ℝ} (hc : 0 ≤ c) (hl : Lower A c)
    {w : Field E} (hw : E.SectionOn univ w) {f : M → ℂ} (hf : Continuous f)
    {u} (hu : Formula A ν J (times f w) u) : Classical A u := by
  let := A.closed.1
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuousLength (smoothContinuous hw) A).continuousOn
  obtain ⟨q,hq,herr⟩ := approximation A.closed f hf
  have hs (n) := timesSection (hq n) hw
  choose v hv using fun n => hj _ (smoothContinuous (hs n))
  have limit := formulaLimit hj hw hf herr hv hu
  refine ⟨hu.2.1,?_⟩
  intro p i
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|ht
  · obtain ⟨S,hS,hi,hp⟩ := exists_compact_subset (E.opened p) hx
    obtain ⟨C,hC,hcoord⟩ := coordEstimate A p S hS hp
    let D := Icc (0:ℝ) 1 ×ˢ S
    let F := fun n (z : ℝ × M) => E.coord p z.2 (v n z.1 z.2) i
    let G := fun z : ℝ × M => E.coord p z.2 (u z.1 z.2) i
    have hca : UniformCauchySeqOn F atTop D := by
      apply Metric.uniformCauchySeqOn_iff.mpr
      intro ε he
      have hlim : Tendsto (fun n => C * (Real.exp c * (errorSize n * B))) atTop (𝓝 0) := by
        simpa using (((errors.mul_const B).const_mul (Real.exp c)).const_mul C)
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos he)))
      refine ⟨N,fun m hm n hn => ?_⟩
      rintro ⟨s,y⟩ ⟨hsy,hy⟩
      have hb (z) : Sobolev.length A.h (times (q m) w - times (q n) w) z ≤
          (errorSize m + errorSize n) * B := by
        have eq : times (q m) w - times (q n) w = times (q m - q n) w :=
          funext fun a => (sub_smul _ _ _).symm
        rw [eq,timesLength,Pi.sub_apply,← dist_eq_norm]
        have hd := (dist_triangle (q m z) (f z) (q n z)).trans
          (add_le_add (herr m z) ((dist_comm (f z) (q n z)).le.trans (herr n z)))
        exact mul_le_mul hd ((le_abs_self _).trans (hB z trivial))
          (Real.sqrt_nonneg _) ((dist_nonneg).trans hd)
      have bound := smoothSup hj (hs m) (hs n) (hv m) (hv n) hl hb s hsy.1 y
      have hR : 0 ≤ (errorSize m + errorSize n) * B :=
        (Real.sqrt_nonneg _).trans (hb y)
      have hex : Real.exp (c*s) ≤ Real.exp c :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right hc hsy.2)
      have H := (hcoord y hy (v m s - v n s) i).trans
        (mul_le_mul_of_nonneg_left (bound.trans
          (mul_le_mul_of_nonneg_right hex hR)) hC.le)
      simp only [Pi.sub_apply,map_sub,← dist_eq_norm] at H
      exact H.trans_lt (by linarith [hN m hm,hN n hn])
    have hU : TendstoUniformlyOn F G atTop D :=
      hca.tendstoUniformlyOn_of_tendsto (fun z hz => limit _ hz.1.1 _ _ _)
    have hcont := hU.continuousOn (Eventually.frequently (Eventually.of_forall
      (fun n => (((hv n).2.2.2.2 (hs n)).2 p i).mono (fun _ hz => ⟨hz.1.1,hp hz.2⟩))))
    apply (hcont (0,x) ⟨⟨le_rfl,zero_le_one⟩,interior_subset hi⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isOpen_Iio.prod isOpen_interior).mem_nhds
        (show ((0:ℝ),x) ∈ Iio 1 ×ˢ interior S from ⟨mem_Iio.mpr zero_lt_one,hi⟩))] with z hz hz'
    exact ⟨⟨hz.1,(show z.1 < 1 from hz'.1).le⟩,interior_subset hz'.2⟩
  · exact (hu.2.2.2.1 p i t ht x hx).continuousWithinAt

def Extends (A : Data E) (ν : Volume A.g) (J : Kernel E) (v : Field E) : Prop :=
  ContinuousField v ∧ ∀ u, Formula A ν J v u → Classical A u

theorem extendsSum (hj : Family A ν J) {ι : Type} (s : Finset ι) {v : ι → Field E}
    (hv : ∀ j, Extends A ν J (v j)) : Extends A ν J (∑ j ∈ s, v j) := by
  choose u hu using fun j => hj (v j) (hv j).1
  constructor
  · intro a i
    simp only [Finset.sum_apply,map_sum]
    exact continuousOn_finsetSum _ (fun j _ => (hv j).1 a i)
  intro w hw
  refine ⟨hw.2.1,fun a i => ?_⟩
  have hc := continuousOn_finsetSum s (fun j _ => ((hv j).2 (u j) (hu j)).2 a i)
  apply hc.congr
  intro z hz
  dsimp only
  rw [formulaSum s hu hw _ hz.1]
  simp only [Finset.sum_apply,map_sum]

theorem cutExtends (hj : Family A ν J) {c : ℝ} (hc : 0 ≤ c) (hl : Lower A c)
    {v : Field E} (hv : ContinuousField v) (P : Partition E univ) (j : Fin P.count) :
    Extends A ν J (fun x => (P.cut j x : ℂ) • v x) := by
  let := A.closed.1
  let p := P.center j
  let S := tsupport (P.cut j)
  have sub : S ⊆ E.patch p := fun _ hy => (P.subordinate j hy).2
  obtain ⟨χ,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model (n := ⊤)
    (E.opened p).isClosed_compl (isClosed_tsupport (P.cut j))
    (disjoint_left.mpr fun _ hx hy => hx (sub hy))
  let F := fun (i : Fin E.rank) (y : M) => (P.cut j y : ℂ) * E.coord p y (v y) i
  let W := fun (i : Fin E.rank) (y : M) => (χ y : ℂ) • basisField E p i y
  have hF (i) : Continuous (F i) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ S
    · exact (Complex.continuous_ofReal.continuousAt.comp
        (contMDiffOn_univ.mp (P.smooth j)).continuous.continuousAt).mul
        ((hv p i).continuousAt ((E.opened p).mem_nhds (sub hy)))
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [F,show P.cut j z = 0 from hz]
  have hW (i) : E.SectionOn univ (W i) := by
    intro a l y hy
    by_cases h : y ∈ E.patch p
    · have htr := (E.transition a p (Pi.single i 1) l).contMDiffAt
        (((E.opened a).inter (E.opened p)).mem_nhds ⟨hy.2,h⟩)
      have hχ := Complex.ofRealCLM.contMDiff.comp χ.contMDiff
      simp only [W,map_smul,Pi.smul_apply,smul_eq_mul]
      exact (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp hχ).contMDiffAt.clm_apply htr).contMDiffWithinAt
    · apply ContMDiffAt.contMDiffWithinAt
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet (show y ∈ (E.patch p)ᶜ from h))]
        with z hz
      simp [W,hz]
  have eq : (fun x => (P.cut j x : ℂ) • v x) = ∑ i, times (F i) (W i) := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : y ∈ S
    · have ho : χ y = 1 := hone.self_of_nhdsSet y hy
      have he := (Module.Basis.ofEquivFun (E.coord p y)).sum_repr (v y)
      simp only [Module.Basis.coe_ofEquivFun,Module.Basis.ofEquivFun_repr_apply] at he
      simp only [times,F,W,ho,Complex.ofReal_one,one_smul,mul_smul,← Finset.smul_sum]
      exact congrArg (fun w => (P.cut j y : ℂ) • w) he.symm
    · simp [times,F,image_eq_zero_of_notMem_tsupport hy]
  rw [eq]
  apply extendsSum hj
  intro i
  exact ⟨timesContinuous (hF i) (smoothContinuous (hW i)),
    fun _ hu => timesClassical hj hc hl (hW i) (hF i) hu⟩

theorem dominationTheorem : domination := by
  intro M E A ν K hk c hc hl
  have h := ((scalarTheorem A.closed A.dim A.g ν).2 K hk).1
  refine ⟨fun _ hu => pointwise hk h hl hu,?_,fun _ hu R hb t ht =>
    supBound hk h ht (pointwise hk h hl hu t ht) hb⟩
  intro f hf
  obtain ⟨J,_,_,hj⟩ := spectralFormula A ν
  obtain ⟨u,hu⟩ := hj f hf
  obtain ⟨P⟩ := partition_exists A.closed E
  have ext := extendsSum hj Finset.univ (fun j => cutExtends hj hc hl hf P j)
  have eq : (∑ j, fun x => (P.cut j x : ℂ) • f x) = f := by
    funext x
    rw [Finset.sum_apply,← Finset.sum_smul,← Complex.ofReal_sum,P.unity x trivial,
      Complex.ofReal_one,one_smul]
  rw [eq] at ext
  exact ⟨u,ext.2 u hu,hu.1⟩

end IndexGeometry.GEO12.Heat.C03_02
end
