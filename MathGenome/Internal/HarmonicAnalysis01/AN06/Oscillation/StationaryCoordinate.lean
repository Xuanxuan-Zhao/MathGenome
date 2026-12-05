import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.StationaryCoordinate
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

namespace AN06.Oscillation

noncomputable section

private def linePoint (a t u : ℝ) : ℝ := a + u * (t - a)

private lemma linePoint_mem {V : Set ℝ} (hV : Convex ℝ V) {a t u : ℝ}
    (ha : a ∈ V) (ht : t ∈ V) (hu : u ∈ Icc (0 : ℝ) 1) :
    linePoint a t u ∈ V := by
  have h := hV ha ht (show 0 ≤ 1-u by linarith [hu.2]) hu.1
    (show (1-u)+u = 1 by ring)
  convert h using 1
  simp only [linePoint, smul_eq_mul]
  ring

private def segmentIntegral (a : ℝ) (w f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, w u * f (linePoint a t u)

private lemma continuousOn_linePoint_comp {V : Set ℝ} (hV : Convex ℝ V)
    {a t : ℝ} (ha : a ∈ V) (ht : t ∈ V) {f : ℝ → ℝ}
    (hf : ContinuousOn f V) :
    ContinuousOn (fun u => f (linePoint a t u)) (uIcc (0 : ℝ) 1) := by
  apply hf.comp (show Continuous (linePoint a t) by unfold linePoint; fun_prop).continuousOn
  intro u hu
  exact linePoint_mem hV ha ht (by simpa only [uIcc_of_le zero_le_one] using hu)

/-- Differentiate the segment average using a uniform bound on a compact neighborhood. -/
private lemma hasDerivAt_segmentIntegral {V : Set ℝ} (hV : IsOpen V)
    (hconv : Convex ℝ V) {a x : ℝ} (ha : a ∈ V) (hx : x ∈ V)
    {w f : ℝ → ℝ} (hw : Continuous w) (hf : ContDiffOn ℝ ∞ f V) :
    HasDerivAt (segmentIntegral a w f)
      (segmentIntegral a (fun u => w u * u) (deriv f) x) x := by
  have hf' := hf.deriv_of_isOpen hV (m := ∞) le_rfl
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  let B := Metric.closedBall x (r / 2)
  have hBV : B ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hBn : B ∈ 𝓝 x := Metric.closedBall_mem_nhds x (by linarith)
  let F' (t u : ℝ) := (w u * u) * deriv f (linePoint a t u)
  have hcont (t : ℝ) (ht : t ∈ V) :
      ContinuousOn (fun u => w u * f (linePoint a t u)) (uIcc (0 : ℝ) 1) :=
    hw.continuousOn.mul (continuousOn_linePoint_comp hconv ha ht hf.continuousOn)
  have hcont' :
      ContinuousOn (F' x) (uIcc (0 : ℝ) 1) :=
    (hw.mul continuous_id).continuousOn.mul
      (continuousOn_linePoint_comp hconv ha hx hf'.continuousOn)
  have hcompact : IsCompact (B ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x _).prod isCompact_Icc
  have hpoint : Continuous (fun p : ℝ × ℝ => linePoint a p.1 p.2) := by
    unfold linePoint
    fun_prop
  have hnorm : ContinuousOn (fun p : ℝ × ℝ => ‖F' p.1 p.2‖) (B ×ˢ Icc (0 : ℝ) 1) :=
    (((hw.comp continuous_snd).mul continuous_snd).continuousOn.mul
      (hf'.continuousOn.comp hpoint.continuousOn
        (fun _ hp => linePoint_mem hconv ha (hBV hp.1) hp.2))).norm
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hnorm
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := 1) (F' := F') (bound := fun _ => M) hBn
      ?_ (hcont x hx).intervalIntegrable
      ((hcont'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      ?_ (intervalIntegrable_const (c := M)) ?_).2
  · filter_upwards [hV.mem_nhds hx] with t ht
    exact ((hcont t ht).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun u hu t ht =>
      hM ⟨(t,u), ⟨ht, by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hu⟩, rfl⟩
  · refine Eventually.of_forall fun u hu t ht => ?_
    have hu' : u ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hu
    have hp := linePoint_mem hconv ha (hBV ht) hu'
    have hlin : HasDerivAt (fun t => linePoint a t u) u t := by
      simpa [linePoint] using (((hasDerivAt_id t).sub_const a).const_mul u).const_add a
    have hd := ((hf.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasDerivAt
    simpa [F', mul_left_comm, mul_comm, mul_assoc] using
      (hd.comp t hlin).const_mul (w u)

private lemma contDiffOn_segmentIntegral {V : Set ℝ} (hV : IsOpen V)
    (hconv : Convex ℝ V) {a : ℝ} (ha : a ∈ V)
    {w f : ℝ → ℝ} (hw : Continuous w) (hf : ContDiffOn ℝ ∞ f V) :
    ContDiffOn ℝ ∞ (segmentIntegral a w f) V := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f w with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasDerivAt_segmentIntegral hV hconv ha hx hw hf).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hV]
    refine ⟨fun x hx => (hasDerivAt_segmentIntegral hV hconv ha hx hw hf).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    apply (ih (hw.mul continuous_id) (hf.deriv_of_isOpen hV (m := ∞) le_rfl)).congr
    exact fun x hx => (hasDerivAt_segmentIntegral hV hconv ha hx hw hf).deriv

private lemma segmentIntegral_deriv_mul {V : Set ℝ} (hV : IsOpen V)
    (hconv : Convex ℝ V) {a t : ℝ} (ha : a ∈ V) (ht : t ∈ V)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f V) :
    (t - a) * segmentIntegral a (fun _ => 1) (deriv f) t = f t - f a := by
  have hcont := continuousOn_linePoint_comp hconv ha ht
    (hf.deriv_of_isOpen hV (m := ∞) le_rfl).continuousOn
  have hderiv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => f (linePoint a t u))
        (deriv f (linePoint a t u) * (t - a)) u := by
    have hp := linePoint_mem hconv ha ht (by simpa only [uIcc_of_le zero_le_one] using hu)
    have hlin : HasDerivAt (fun v => linePoint a t v) (t - a) u := by
      simpa only [linePoint, id_eq, one_mul] using
        ((hasDerivAt_id u).mul_const (t - a)).const_add a
    exact ((hf.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasDerivAt.comp u hlin
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.mul continuousOn_const).intervalIntegrable
  simpa [segmentIntegral, intervalIntegral.integral_mul_const, linePoint, mul_comm] using h

/-- Integrating the derivative along the segment twice gives the smooth quadratic factor. -/
private lemma quadratic_factor {V : Set ℝ} (hV : IsOpen V) (hconv : Convex ℝ V)
    {a : ℝ} (ha : a ∈ V) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (hcrit : deriv f a = 0) :
    ∃ q : ℝ → ℝ, ContDiffOn ℝ ∞ q V ∧ q a = deriv (deriv f) a / 2 ∧
      ∀ t ∈ V, f t = f a + (t - a)^2 * q t := by
  let A := segmentIntegral a (fun _ => 1) (deriv f)
  have hf' := hf.deriv_of_isOpen hV (m := ∞) le_rfl
  have hA : ContDiffOn ℝ ∞ A V :=
    contDiffOn_segmentIntegral hV hconv ha continuous_const hf'
  have hA0 : A a = 0 := by simp [A, segmentIntegral, linePoint, hcrit]
  refine ⟨segmentIntegral a (fun _ => 1) (deriv A),
    contDiffOn_segmentIntegral hV hconv ha continuous_const
      (hA.deriv_of_isOpen hV (m := ∞) le_rfl), ?_, ?_⟩
  · have h := (hasDerivAt_segmentIntegral hV hconv ha ha (w := fun _ => 1) continuous_const hf').deriv
    have hcenter : segmentIntegral a (fun _ => 1) (deriv A) a = deriv A a := by
      simp [segmentIntegral, linePoint, intervalIntegral.integral_const]
    rw [hcenter]
    change deriv (segmentIntegral a (fun _ => 1) (deriv f)) a = _
    rw [h]
    simp [segmentIntegral, linePoint, intervalIntegral.integral_mul_const, integral_id]
    ring
  · intro t ht
    have h₁ := segmentIntegral_deriv_mul hV hconv ha ht hf
    have h₂ := segmentIntegral_deriv_mul hV hconv ha ht hA
    change (t - a) * A t = f t - f a at h₁
    rw [hA0, sub_zero] at h₂
    rw [sq, mul_assoc, h₂, h₁]
    ring

private lemma exists_increasing_chart {W : Set ℝ} (hW : IsOpen W) {t₀ : ℝ}
    (ht₀ : t₀ ∈ W) {y : ℝ → ℝ} (hy : ContDiffOn ℝ ∞ y W)
    (hd₀ : 0 < deriv y t₀) :
    ∃ (a b : ℝ) (z : ℝ → ℝ),
      t₀ ∈ Ioo a b ∧ Ioo a b ⊆ W ∧
      MapsTo y (Ioo a b) (Ioo (y a) (y b)) ∧ MapsTo z (Ioo (y a) (y b)) (Ioo a b) ∧
      LeftInvOn z y (Ioo a b) ∧ RightInvOn z y (Ioo (y a) (y b)) ∧
      ContDiffOn ℝ ∞ z (Ioo (y a) (y b)) ∧ (∀ t ∈ Ioo a b, 0 < deriv y t) := by
  have hyAt (t : ℝ) (ht : t ∈ W) : ContDiffAt ℝ ∞ y t := hy.contDiffAt (hW.mem_nhds ht)
  have hd (t : ℝ) (ht : t ∈ W) : HasDerivAt y (deriv y t) t :=
    ((hyAt t ht).differentiableAt (by simp)).hasDerivAt
  let e := (hyAt t₀ ht₀).toOpenPartialHomeomorph y
    ((hd t₀ ht₀).hasFDerivAt_equiv hd₀.ne') (by simp)
  have hsource : t₀ ∈ e.source :=
    (hyAt t₀ ht₀).mem_toOpenPartialHomeomorph_source
      ((hd t₀ ht₀).hasFDerivAt_equiv hd₀.ne') (by simp)
  have hpos : ∀ᶠ t in 𝓝 t₀, 0 < deriv y t :=
    continuousAt_const.eventually_lt
      ((hy.continuousOn_deriv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds ht₀)) hd₀
  have hnear : (W ∩ e.source) ∩ {t | 0 < deriv y t} ∈ 𝓝 t₀ :=
    inter_mem (inter_mem (hW.mem_nhds ht₀) (e.open_source.mem_nhds hsource)) hpos
  obtain ⟨a, b, _, hn, hab⟩ := exists_Icc_mem_subset_of_mem_nhds hnear
  have ht : t₀ ∈ Ioo a b := by
    simpa only [interior_Icc] using mem_interior_iff_mem_nhds.mpr hn
  have hsub (t : ℝ) (ht : t ∈ Ioo a b) := hab (Ioo_subset_Icc_self ht)
  have hycont : ContinuousOn y (Icc a b) := hy.continuousOn.mono fun _ ht => (hab ht).1.1
  have hymono : StrictMonoOn y (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hycont
      (fun _ ht => (hab (interior_subset ht)).2)
  have himage : y '' Ioo a b = Ioo (y a) (y b) :=
    hycont.image_Ioo_of_strictMonoOn (ht.1.trans ht.2).le hymono
  have hlo : LeftInvOn e.symm y (Ioo a b) := fun t ht => e.left_inv (hsub t ht).1.2
  have hmap : MapsTo y (Ioo a b) (Ioo (y a) (y b)) := fun t ht =>
    himage ▸ mem_image_of_mem y ht
  have hpre (r : ℝ) (hr : r ∈ Ioo (y a) (y b)) : ∃ t ∈ Ioo a b, y t = r :=
    show r ∈ y '' Ioo a b from himage.symm ▸ hr
  refine ⟨a, b, e.symm, ht, fun t ht => (hsub t ht).1.1, hmap, ?_, hlo, ?_, ?_,
    fun t ht => (hsub t ht).2⟩
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := hpre r hr
    rwa [hlo ht]
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := hpre r hr
    rw [hlo ht]
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := hpre r hr
    have htarget : y t ∈ e.target := e.map_source (hsub t ht).1.2
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm_deriv (f₀' := deriv y t) (hsub t ht).2.ne' htarget
    · change HasDerivAt y (deriv y t) (e.symm (y t))
      rw [hlo ht]
      exact hd t (hsub t ht).1.1
    · change ContDiffAt ℝ ∞ y (e.symm (y t))
      rw [hlo ht]
      exact hyAt t (hsub t ht).1.1

private lemma exists_quadratic_coordinate {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ}
    (ht₀ : t₀ ∈ U) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ U)
    (hcrit : deriv φ t₀ = 0) (hnondeg : deriv (deriv φ) t₀ ≠ 0) :
    let D := deriv (deriv φ) t₀
    let s := Real.sign D
    ∃ (W : Set ℝ) (y : ℝ → ℝ),
      IsOpen W ∧ t₀ ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ y W ∧
      y t₀ = 0 ∧ deriv y t₀ = Real.sqrt |D| ∧
      ∀ t ∈ W, φ t = φ t₀ + s * y t ^ 2 / 2 := by
  let D := deriv (deriv φ) t₀
  let s := Real.sign D
  have hs_sq : s ^ 2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero D hnondeg with h | h
    · change s = -1 at h
      norm_num [h]
    · change s = 1 at h
      rw [h, one_pow]
  have hsD : s * D = |D| := by
    rcases hnondeg.lt_or_gt with h | h
    · change D < 0 at h
      simp [s, Real.sign_of_neg h, abs_of_neg h]
    · change 0 < D at h
      simp [s, Real.sign_of_pos h, abs_of_pos h]
  obtain ⟨l, r, htV, hVU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds ht₀)
  obtain ⟨q, hq, hq0, hfactor⟩ :=
    quadratic_factor isOpen_Ioo (convex_Ioo l r) htV (hφ.mono hVU) hcrit
  let k (t : ℝ) := 2 * s * q t
  have hk : ContDiffOn ℝ ∞ k (Ioo l r) := contDiffOn_const.mul hq
  have hk0 : k t₀ = |D| := by
    change 2 * s * q t₀ = |D|
    calc
      _ = s * D := by rw [hq0]; change 2 * s * (D / 2) = s * D; ring
      _ = _ := hsD
  have hkpos : ∀ᶠ t in 𝓝 t₀, 0 < k t :=
    continuousAt_const.eventually_lt (hk.continuousOn.continuousAt (isOpen_Ioo.mem_nhds htV))
      (hk0.symm ▸ abs_pos.mpr hnondeg)
  have hnear : Ioo l r ∩ {t | 0 < k t} ∈ 𝓝 t₀ := inter_mem (isOpen_Ioo.mem_nhds htV) hkpos
  obtain ⟨l', r', htW, hW⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  let y (t : ℝ) := (t - t₀) * Real.sqrt (k t)
  have hsqrt : ContDiffOn ℝ ∞ (fun t => Real.sqrt (k t)) (Ioo l' r') :=
    (hk.mono fun _ ht => (hW ht).1).sqrt fun _ ht => (hW ht).2.ne'
  have hy : ContDiffOn ℝ ∞ y (Ioo l' r') :=
    ((contDiff_id.sub contDiff_const).contDiffOn).mul hsqrt
  refine ⟨Ioo l' r', y, isOpen_Ioo, htW, fun _ ht => hVU (hW ht).1, hy,
    by simp [y], ?_, ?_⟩
  · have hd := ((hsqrt.contDiffAt (isOpen_Ioo.mem_nhds htW)).differentiableAt (by simp)).hasDerivAt
    have h := ((hasDerivAt_id t₀).sub_const t₀).mul hd
    change deriv ((fun t : ℝ => t - t₀) * fun t => Real.sqrt (k t)) t₀ = Real.sqrt |D|
    simpa [hk0] using h.deriv
  · intro t ht
    have hsq : y t ^ 2 = (t - t₀) ^ 2 * k t := by
      simp [y, mul_pow, Real.sq_sqrt (hW ht).2.le]
    rw [hfactor t (hW ht).1, hsq]
    change φ t₀ + (t - t₀)^2 * q t = φ t₀ + s * ((t-t₀)^2 * (2*s*q t)) / 2
    calc
      _ = φ t₀ + s ^ 2 * ((t - t₀)^2 * q t) := by rw [hs_sq, one_mul]
      _ = _ := by ring

/-- Smoothness on an open set containing the topological support implies global smoothness. -/
private lemma contDiff_of_tsupport_subset {J : Set ℝ} {w : ℝ → ℂ}
    (hJ : IsOpen J) (hw : ContDiffOn ℝ ∞ w J) (hsupp : tsupport w ⊆ J) :
    ContDiff ℝ ∞ w := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r ∈ J
  · exact hw.contDiffAt (hJ.mem_nhds hr)
  · have hr' : r ∈ (tsupport w)ᶜ := fun h => hr (hsupp h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hr'] with p hp
    exact image_eq_zero_of_notMem_tsupport hp

private lemma transform_amplitude {U : Set ℝ} {a b c d t₀ : ℝ} {φ y z : ℝ → ℝ}
    (hU : Ioo a b ⊆ U) (ht₀ : t₀ ∈ Ioo a b)
    (hyMap : MapsTo y (Ioo a b) (Ioo c d)) (hzMap : MapsTo z (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn z y (Ioo a b)) (hright : RightInvOn z y (Ioo c d))
    (hy : ContDiffOn ℝ ∞ y (Ioo a b)) (hz : ContDiffOn ℝ ∞ z (Ioo c d))
    (hy₀ : y t₀ = 0) (hypos : ∀ t ∈ Ioo a b, 0 < deriv y t)
    {s : ℝ} (hphase : ∀ t ∈ Ioo a b, φ t = φ t₀ + s * y t ^ 2 / 2)
    (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) (hvcompact : HasCompactSupport v)
    (hvsupp : tsupport v ⊆ Ioo a b) :
    ∃ w : ℝ → ℂ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ioo c d ∧
      w = (Ioo c d).indicator (fun r => Complex.ofReal (deriv z r) * v (z r)) ∧
      w 0 = v t₀ / Complex.ofReal (deriv y t₀) ∧
      ∀ lam : ℝ,
        (∫ t in U, Complex.exp (Complex.I * Complex.ofReal (lam * φ t)) * v t) =
          Complex.exp (Complex.I * Complex.ofReal (lam * φ t₀)) *
            (∫ r : ℝ, Complex.exp (Complex.I * Complex.ofReal (lam * (s * r ^ 2 / 2))) * w r) := by
  let J := Ioo c d
  let u (r : ℝ) := Complex.ofReal (deriv z r) * v (z r)
  let w := J.indicator u
  let K := y '' tsupport v
  have hK : IsCompact K := hvcompact.image_of_continuousOn (hy.continuousOn.mono hvsupp)
  have hKJ : K ⊆ J := image_subset_iff.mpr (hyMap.mono hvsupp Subset.rfl)
  have hz' (r : ℝ) (hr : r ∈ J) : HasDerivAt z (deriv y (z r))⁻¹ r := by
    have h := ((hy.contDiffAt (isOpen_Ioo.mem_nhds (hzMap hr))).differentiableAt
      (by simp)).hasDerivAt
    exact h.of_local_left_inverse (hz.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hr))
      (hypos (z r) (hzMap hr)).ne'
      (by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with _ hq
        exact hright hq)
  have hwK : tsupport w ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro r hr
    have hrJ : r ∈ J := by
      by_contra hn
      exact hr (indicator_of_notMem hn u)
    have hrv : z r ∈ tsupport v := by
      by_contra hn
      apply hr
      rw [show w r = u r from indicator_of_mem hrJ u]
      simp [u, image_eq_zero_of_notMem_tsupport hn]
    exact ⟨z r, hrv, hright hrJ⟩
  have hwu : ContDiffOn ℝ ∞ u J := by
    have hdz := hz.deriv_of_isOpen isOpen_Ioo (m := ∞) le_rfl
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hdz).mul (hv.comp_contDiffOn hz)
  have hw : ContDiff ℝ ∞ w :=
    contDiff_of_tsupport_subset isOpen_Ioo
      (hwu.congr fun _ hr => indicator_of_mem hr u) (hwK.trans hKJ)
  have h0 : (0 : ℝ) ∈ J := hy₀ ▸ hyMap ht₀
  have hz0 : z 0 = t₀ := hy₀ ▸ hleft ht₀
  refine ⟨w, hw, hK.of_isClosed_subset isClosed_closure hwK, hwK.trans hKJ, rfl, ?_, ?_⟩
  · rw [show w 0 = u 0 from indicator_of_mem h0 u]
    dsimp only [u]
    rw [(hz' 0 h0).deriv, hz0, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  · intro lam
    let F (t : ℝ) := Complex.exp (Complex.I * Complex.ofReal (lam * φ t)) * v t
    let C := Complex.exp (Complex.I * Complex.ofReal (lam * φ t₀))
    let G (r : ℝ) := Complex.exp (Complex.I * Complex.ofReal (lam * (s * r ^ 2 / 2))) * w r
    have hvzero (A : Set ℝ) (hA : tsupport v ⊆ A) (t : ℝ) (ht : t ∉ A) : F t = 0 := by
      simp [F, image_eq_zero_of_notMem_tsupport (fun h => ht (hA h))]
    have hzimage : z '' J = Ioo a b := by
      refine subset_antisymm (image_subset_iff.mpr hzMap) ?_
      exact fun t ht => ⟨y t, hyMap ht, hleft ht⟩
    have hzderiv (r : ℝ) (hr : r ∈ J) : HasDerivAt z (deriv z r) r :=
      (hz' r hr).deriv ▸ hz' r hr
    change (∫ t in U, F t) = C * ∫ r, G r
    calc
      (∫ t in U, F t) = ∫ t in Ioo a b, F t := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hvzero U (hvsupp.trans hU)),
          setIntegral_eq_integral_of_forall_compl_eq_zero (hvzero (Ioo a b) hvsupp)]
      _ = ∫ r in J, |deriv z r| • F (z r) := by
        rw [← hzimage]
        exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun r hr => (hzderiv r hr).hasDerivWithinAt) hright.injOn F
      _ = ∫ r in J, C * G r := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        have hpos : 0 < deriv z r := by
          rw [(hz' r hr).deriv]
          exact inv_pos.mpr (hypos (z r) (hzMap hr))
        have hexp : Complex.exp (Complex.I * Complex.ofReal (lam * φ (z r))) =
            C * Complex.exp (Complex.I * Complex.ofReal (lam * (s * r ^ 2 / 2))) := by
          rw [hphase (z r) (hzMap hr), hright hr]
          dsimp only [C]
          rw [← Complex.exp_add, mul_add, Complex.ofReal_add, mul_add]
        simp only [abs_of_pos hpos, Complex.real_smul, F, G, hexp,
          show w r = u r from indicator_of_mem hr u, u]
        ring
      _ = C * ∫ r, G r := by
        rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro r hr
        simp [G, w, indicator_of_notMem hr]

/-- A smooth orientation-preserving coordinate reduces a nondegenerate stationary point
to the signed quadratic phase and transports each localized amplitude. -/
theorem stationaryCoordinate : Specs.AN06.Oscillation.StationaryCoordinate := by
  intro U φ t₀ hU ht₀ hφ hcrit hnondeg
  dsimp only
  obtain ⟨W, y, hW, htW, hWU, hy, hy₀, hdy₀, hphase⟩ :=
    exists_quadratic_coordinate hU ht₀ hφ hcrit hnondeg
  have hpos : 0 < deriv y t₀ := by
    rw [hdy₀]
    exact Real.sqrt_pos.2 (abs_pos.mpr hnondeg)
  obtain ⟨a, b, z, ht, hsub, hmap, hzmap, hleft, hright, hz, hdy⟩ :=
    exists_increasing_chart hW htW hy hpos
  have h0 : (0 : ℝ) ∈ Ioo (y a) (y b) := hy₀ ▸ hmap ht
  refine ⟨a, b, y a, y b, y, z, ht, hsub.trans hWU, h0, hmap, hzmap, hleft, hright,
    hy.mono hsub, hz, hy₀, hdy₀, hdy, fun t ht => hphase t (hsub ht), ?_⟩
  intro v hv hvcompact hvsupp
  rw [← hdy₀]
  exact transform_amplitude (hsub.trans hWU) ht hmap hzmap hleft hright (hy.mono hsub) hz
    hy₀ hdy (fun t ht => hphase t (hsub ht)) v hv hvcompact hvsupp

end

end AN06.Oscillation
