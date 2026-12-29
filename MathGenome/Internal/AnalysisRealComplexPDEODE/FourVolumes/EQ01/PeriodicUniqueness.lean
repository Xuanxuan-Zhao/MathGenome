import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PeriodicUniqueness
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace FourVolumes.EQ01.PeriodicUniqueness
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}

private abbrev P := 2 * π
private theorem pos : 0 < P := by unfold P; positivity
private instance : Fact (0 < P) := ⟨pos⟩

private def K (n : ℤ) (x : ℝ) : ℂ := fourier (-n) (x : AddCircle P)
private def r (n : ℤ) : ℂ := -2 * π * Complex.I * n / (P : ℂ)

private theorem kc (n : ℤ) : Continuous (K n) :=
  (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' P)

private def A (n : ℤ) (f : ℝ → ℂ) := ∫ x in (0:ℝ)..P, K n x * f x

private theorem parts (n : ℤ) {f g : ℝ → ℂ} (hp : Function.Periodic f P)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    A n g = -r n * A n f := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hk : K n P = K n 0 := by simp [K, AddCircle.coe_period]
  have he : f P = f 0 := by simpa using hp 0
  unfold A
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u' := fun x => r n * K n x) (kc n).continuousOn hf.continuousOn
    (fun x _ => hasDerivAt_fourier_neg P n x) (fun x _ => hd x)
    ((continuous_const.mul (kc n)).intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    hk, he, sub_self, zero_sub]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, neg_mul]

private theorem complete {f : ℝ → ℂ} (hp : Function.Periodic f P) (hf : Continuous f)
    (hz : ∀ n, A n f = 0) (x : ℝ) : f x = 0 := by
  obtain ⟨C,hC⟩ := isCompact_Icc (a := (0:ℝ)) (b := P) |>.exists_bound_of_continuousOn hf.continuousOn
  have hm : MemLp f 2 (volume.restrict (Ioc 0 P)) :=
    MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => hC y (Ioc_subset_Icc_self hy))
  have h0 : ∀ n, fourierCoeffOn pos f n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    rw [sub_zero]
    simp only [smul_eq_mul]
    change (1 / P : ℝ) • A n f = 0
    rw [hz, smul_zero]
  have h := tsum_sq_fourierCoeffOn pos hm
  simp [h0] at h
  obtain ⟨y,hy,e⟩ := hp.exists_mem_Ico₀ pos x
  rw [e]
  by_contra hn
  have hpos := intervalIntegral.integral_pos pos (hf.norm.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨y,Ico_subset_Icc_self hy, pow_pos (norm_pos_iff.mpr hn) _⟩
  exact hpos.ne' h

variable (L : E →L[ℝ] ℂ) (n : ℤ) {u w z : ℝ → ℝ → E}

private def B (u : ℝ → ℝ → E) (t : ℝ) := A n (L ∘ u t)

private theorem spatial {f g : ℝ → E} (h : Slice f g) (hg : Continuous g) :
    A n (L ∘ g) = -(r n ^ 2) * A n (L ∘ f) := by
  obtain ⟨hp,d,hd,he⟩ := h
  have dp : Function.Periodic d P := by
    intro x
    have hx := (hd (x + P)).comp_add_const x P
    simp_rw [show ∀ y, f (y + P) = f y from hp] at hx
    exact hx.unique (hd x)
  have dc : Continuous d := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  have h1 := parts n (f := L ∘ f) (g := L ∘ d) (fun x => congrArg L (hp x))
    (fun x => L.hasFDerivAt.comp_hasDerivAt x (hd x)) (L.continuous.comp dc)
  have h2 := parts n (f := L ∘ d) (g := fun x => -L (g x)) (fun x => congrArg L (dp x))
    (fun x => by simpa only [map_neg] using L.hasFDerivAt.comp_hasDerivAt x (he x))
    (L.continuous.comp hg).neg
  rw [h1] at h2
  unfold A at *
  simp only [mul_neg, intervalIntegral.integral_neg] at h2
  simp only [Function.comp_apply] at *
  linear_combination -h2

omit [NormedSpace ℝ E] in
private theorem row {s : Set ℝ} {F : ℝ → ℝ → E}
    (h : ContinuousOn F.uncurry (s ×ˢ univ)) {t : ℝ} (ht : t ∈ s) : Continuous (F t) :=
  h.comp_continuous (f := fun x => (t,x)) (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,mem_univ _⟩)

private def W (u : ℝ → ℝ → E) (t x : ℝ) := K n x * L (u t x)

private theorem wc {s : Set ℝ} (h : ContinuousOn u.uncurry (s ×ˢ univ)) :
    ContinuousOn (W L n u).uncurry (s ×ˢ univ) :=
  ((kc n).comp continuous_snd).continuousOn.mul (L.continuous.comp_continuousOn h)

private theorem bounded {a b : ℝ} {F : ℝ → ℝ → ℂ}
    (h : ContinuousOn F.uncurry (Icc a b ×ˢ univ)) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioc 0 P), ∀ t ∈ Icc a b, ‖F t x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0:ℝ)) (b := P))).exists_bound_of_continuousOn
    (h.mono (prod_mono Subset.rfl (subset_univ _)))
  exact ⟨C,(ae_restrict_mem measurableSet_Ioc).mono fun x hx t ht =>
    hC (t,x) ⟨ht,Ioc_subset_Icc_self hx⟩⟩

private theorem beq (u : ℝ → ℝ → E) :
    B L n u = fun t => ∫ x in Ioc 0 P, W L n u t x := by
  funext t
  unfold B A
  rw [intervalIntegral.integral_of_le pos.le]
  rfl

private theorem traceB (hu : TraceZero T u) {b : ℝ} (hb : b < T) :
    ContinuousOn (B L n u) (Icc 0 b) ∧ B L n u 0 = 0 := by
  have hc := wc L n (hu.1.mono (prod_mono (Icc_subset_Ico_right hb) Subset.rfl))
  obtain ⟨C,hC⟩ := bounded hc
  rw [beq]
  constructor
  · intro t ht
    apply continuousWithinAt_of_dominated (bound := fun _ => C)
    · exact eventually_mem_nhdsWithin.mono fun s hs => (row hc hs).aestronglyMeasurable
    · exact eventually_mem_nhdsWithin.mono fun s hs => hC.mono fun x hx => hx s hs
    · exact integrable_const _
    · exact Eventually.of_forall fun x =>
        (hc.comp (f := fun s => (s,x)) (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs => ⟨hs,mem_univ _⟩)) t ht
  · simp [W,hu.2]

private theorem diffB (hu : ContinuousOn u.uncurry (Ioo 0 T ×ˢ univ))
    (hw : Vertical T u w) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (B L n u) (B L n w t) t := by
  obtain ⟨a,b,_,hab,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  have hc := wc L n hu
  have hd := wc L n hw.1
  obtain ⟨C,hC⟩ := bounded (hd.mono (prod_mono hs Subset.rfl))
  rw [beq, beq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := W L n u) (F' := W L n w) (bound := fun _ => C) hab
    (Eventually.mono hab fun s h => (row hc (hs h)).aestronglyMeasurable)
    ((row hc ht).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (row hd ht).aestronglyMeasurable hC (integrable_const _) ?_).2
  exact Eventually.of_forall fun x s h =>
    (L.hasFDerivAt.comp_hasDerivAt s (hw.2 s (hs h) x)).const_mul (K n x)

private theorem ode {b : ℝ} (hb : 0 < b) (c : ℂ) (f : ℝ → ℂ)
    (hc : ContinuousOn f (Icc 0 b)) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt f (c * f t) t) : f b = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t : ℝ => Complex.exp (-c * t) * f t) (f' := fun _ => (0 : ℂ))
    hb.le (ContinuousOn.mul (by fun_prop) hc)
    (fun t ht => by
      convert (((hasDerivAt_id' t).ofReal_comp.const_mul (-c)).cexp.mul (hd t ht)) using 1
      push_cast
      ring) (intervalIntegrable_const)
  simpa [h0, Complex.exp_ne_zero] using h

private theorem separate {f : ℝ → E} (hp : Function.Periodic f P) (hf : Continuous f)
    (hz : ∀ (L : E →L[ℝ] ℂ) (n : ℤ), A n (L ∘ f) = 0) (x : ℝ) : f x = 0 := by
  obtain ⟨g,_,hg⟩ := exists_dual_vector'' ℝ (f x)
  let M := Complex.ofRealCLM.comp g
  have h := complete (f := M ∘ f) (fun y => congrArg M (hp y))
    (M.continuous.comp hf) (hz M) x
  change (g (f x) : ℂ) = 0 at h
  simpa [hg] using h

omit [NormedSpace ℝ E] in
private theorem interior (h : TraceZero T u) :
    ContinuousOn u.uncurry (Ioo 0 T ×ˢ univ) :=
  h.1.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)

theorem heat : Spec.heat := by
  intro E _ _ T _ u w hu hw hs b hb
  apply separate (hs b hb).1 (row (interior hu) hb)
  intro L n
  obtain ⟨hc,h0⟩ := traceB L n hu hb.2
  apply ode hb.1 (-(r n ^ 2)) (B L n u) hc h0
  intro t ht
  have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hb.2⟩
  have h := diffB L n (interior hu) hw ht'
  rw [show B L n w t = -(r n ^ 2) * B L n u t from
    spatial L n (hs t ht') (row hw.1 ht')] at h
  exact h

theorem laplace : Spec.laplace := by
  intro E _ _ T _ u w z hu hw huw hwz hs b hb
  apply separate (hs b hb).1 (row (interior hu) hb)
  intro L n
  let c := Complex.I * r n
  have ce : c ^ 2 = -(r n ^ 2) := by simp [c,mul_pow,Complex.I_sq]
  have aux : ∀ a ∈ Ioo 0 T, B L n w a - c * B L n u a = 0 := by
    intro a ha
    obtain ⟨hc,h0⟩ := traceB L n hu ha.2
    obtain ⟨hc',h0'⟩ := traceB L n hw ha.2
    apply ode ha.1 (-c) (fun t => B L n w t - c * B L n u t)
      (hc'.sub (continuousOn_const.mul hc)) (by simp [h0,h0'])
    intro t ht
    have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans ha.2⟩
    have he : B L n z t = -(r n ^ 2) * B L n u t :=
      spatial L n (hs t ht') (row hwz.1 ht')
    convert (diffB L n huw.1 hwz ht').sub ((diffB L n (interior hu) huw ht').const_mul c) using 1
    rw [he, ← ce]
    ring
  obtain ⟨hc,h0⟩ := traceB L n hu hb.2
  apply ode hb.1 c (B L n u) hc h0
  intro t ht
  have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hb.2⟩
  rw [← sub_eq_zero.mp (aux t ht')]
  exact diffB L n (interior hu) huw ht'

end FourVolumes.EQ01.PeriodicUniqueness
