import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.Backprojection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.OffsetFilter
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open MeasureTheory Complex JointExpansions.AN19 Filter Metric Set
open scoped ENNReal Topology
namespace JointExpansions.AN16.C05_04
variable {n : ℕ} (f : SchwartzMap (E n) ℂ)

private lemma major (m k : ℕ) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ w s r, ‖kernel f m k w s r‖ ≤ B r := by
  obtain ⟨g,hg⟩ := (FourierScale.schwartz f).1
  have hb : ∃ C : ℝ, ∀ ξ, (1 + ‖ξ‖)^(k+m+2) * ‖g ξ‖ ≤ C := by
    refine ⟨2^(k+m+2) * (Finset.Iic (k+m+2,0)).sup (fun p => SchwartzMap.seminorm ℂ p.1 p.2) g, fun ξ => ?_⟩
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k+m+2,0))
        (le_refl (k+m+2)) (le_refl 0) g ξ
  obtain ⟨C,hC⟩ := hb
  refine ⟨_, (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := (2 : ℕ))
    (by simp)).const_mul C, fun w s r => ?_⟩
  simp only [kernel, ← hg, norm_mul, norm_pow, norm_I, one_mul, norm_real,
    Real.norm_eq_abs, abs_abs, norm_exp, mul_re, I_re, I_im, ofReal_im, zero_mul,
    mul_zero, sub_zero, Real.exp_zero, Real.rpow_neg (by positivity : 0 ≤ 1 + |r|),
    Real.rpow_natCast]
  have h := hC (r • w.val)
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, pow_add] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_assoc, ← pow_add, mul_right_comm]
  apply le_trans _ h
  gcongr
  linarith

private lemma ki (m k : ℕ) (w : Direction n) (s : ℝ) :
    Integrable (kernel f m k w s) := by
  obtain ⟨B,hB,h⟩ := major f m k
  have hc := (FourierScale.l1 f f.integrable).1
  have he : Continuous (kernel f m k w s) := by unfold kernel; fun_prop
  exact hB.mono' he.aestronglyMeasurable (Eventually.of_forall (h w s))

private abbrev A := 2 * (Real.pi : ℂ)

private def inv (m k : ℕ) (w : Direction n) (s : ℝ) :=
  A⁻¹ * ∫ r, kernel f m k w s r

private lemma diff (m k : ℕ) (w : Direction n) (s : ℝ) :
    HasDerivAt (inv f m k w) (inv f m (k+1) w s) s := by
  obtain ⟨B,hB,h⟩ := major f m (k+1)
  refine HasDerivAt.const_mul A⁻¹ (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel f m k w) (F' := kernel f m (k+1) w) (x₀ := s) univ_mem
    (.of_forall fun t => (ki f m k w t).aestronglyMeasurable)
    (ki f m k w s) (ki f m (k+1) w s).aestronglyMeasurable
    (.of_forall fun r t _ => h w t r) hB ?_).2
  filter_upwards [] with r t _
  unfold kernel
  convert (((((hasDerivAt_id' t).mul_const r).ofReal_comp).const_mul I).cexp.mul_const
    ((I * ↑r)^k * (↑(|r|^m) * AN19.fourier f (r • w.val)))) using 1
  simp only [one_mul, pow_succ]
  ring

private lemma iterate (m k : ℕ) (w : Direction n) :
    iteratedDeriv k (inv f m 0 w) = inv f m k w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun s => (diff f m k w s).deriv

private lemma filt (hn : 2 ≤ n) (w : Direction n) :
    filtered f w = inv f (n-1) 0 w := by
  have he : OffsetFilter.Expected.fiberFourier (R f w) =
      fun r : ℝ => AN19.fourier f (r • w.val) := by
    funext r
    simpa [OffsetFilter.Expected.fiberFourier, offsetVolume, Real.inner_apply, mul_comm]
      using C05_02.slice hn f w r
  funext s
  simp only [filtered, OffsetFilter.Expected.filteredIntegral, he,
    OffsetFilter.Expected.fiberInverse, OffsetFilter.Expected.weighted, Module.finrank_self,
    inv, kernel, pow_zero, one_mul, Real.norm_eq_abs, Real.rpow_natCast, pow_one,
    Real.inner_apply, A]

theorem offset : Expected.offset := by
  intro n hn f k
  have e (w : Direction n) : iteratedDeriv k (filtered f w) = inv f (n-1) k w := by
    rw [filt f hn, iterate]
  refine ⟨major f _ _, fun w s => ⟨ki f _ _ w s, congrFun (e w) s⟩, ?_⟩
  obtain ⟨B,hB,h⟩ := major f (n-1) k
  refine ⟨‖A⁻¹‖ * ∫ r, B r,fun w s => ?_⟩
  rw [e, inv, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hB
    (Eventually.of_forall (h w s))) (norm_nonneg _)

open private joint regular decay from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.Backprojection

private lemma realInv (u g : ℝ → ℂ) (hi : Integrable u) (hc : Continuous u)
    (hg : Integrable g) (hs : ∀ r : ℝ, (∫ s : ℝ, exp (-I * ↑(s*r)) * u s) = g r)
    (s : ℝ) : u s = A⁻¹ * ∫ r : ℝ, exp (I * ↑(s*r)) * g r := by
  let e : E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
  have hF : AN19.fourier (u ∘ e) = g ∘ e :=
    funext fun ξ => (FourierScale.realCoordinates u ξ).1.trans (hs (ξ 0))
  have hG : Integrable (AN19.fourier (u ∘ e)) := by
    rw [hF]
    exact he.integrable_comp_of_integrable hg
  have hi' := (FourierScale.l1 (n := 1) (u ∘ e) (he.integrable_comp_of_integrable hi)).2.2.2 hG
  obtain ⟨x,rfl⟩ := e.surjective s
  have hx : Continuous (u ∘ e) :=
    hc.comp (show Continuous (fun x : E 1 => x 0) by fun_prop)
  have h := hi'.2 x hx.continuousAt
  rw [hF] at h
  refine h.trans ((FourierScale.realCoordinates g x).2.trans ?_)
  change _ = A⁻¹ * ∫ r : ℝ, exp (I * ↑(x 0 * r)) * g r
  simp only [mul_comm (x 0)]

private lemma sectionData {u : Direction n → ℝ → ℂ} (hr : uniformSchwartzHyperplane u)
    (w : Direction n) : Continuous (u w) ∧ Integrable (u w) := by
  have hc : Continuous (u w) :=
    (joint (regular hr)).comp (show Continuous (fun s : ℝ => (w,s)) by fun_prop)
  obtain ⟨C,hC⟩ := decay hr 2
  have hi : Integrable (u w) := by
    refine ((integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := (2 : ℕ))
      (by simp)).const_mul C).mono' hc.aestronglyMeasurable ?_
    filter_upwards [] with s
    simp only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖s‖), Real.rpow_natCast, ← div_eq_mul_inv]
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hC w s
  exact ⟨hc,hi⟩

private lemma unfiltered (hn : 2 ≤ n) (w : Direction n) :
    R f w = inv f 0 0 w := by
  have hr := (C05_01.uniformData hn f).1
  obtain ⟨hc,hi⟩ := sectionData hr w
  let g := fun r : ℝ => AN19.fourier f (r • w.val)
  have hg : Integrable g := by
    have he : g = kernel f 0 0 w 0 := by funext r; simp [g,kernel]
    rw [he]
    exact ki f 0 0 w 0
  funext s
  simpa only [inv,kernel,pow_zero,ofReal_one,one_mul,g] using
    realInv (R f w) g hi hc hg (C05_02.slice hn f w) s

theorem odd : Expected.odd := by
  intro n hn ho f w s
  rw [filt f hn, unfiltered f hn, iterate]
  obtain ⟨j,rfl⟩ := ho
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  unfold inv
  rw [← mul_assoc, mul_comm _ A⁻¹, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with r
  simp only [kernel,pow_zero,one_mul, (even_two_mul j).pow_abs, ofReal_one,ofReal_pow,mul_pow,pow_mul I,I_sq]
  have h : (-1 : ℂ)^j * (-1)^j = 1 := by rw [← mul_pow]; simp
  linear_combination -exp (I * ↑(s*r)) * (r : ℂ)^(2*j) * AN19.fourier f (r • w.val) * h

private def ray (p : Direction n × ℝ) := p.2 • p.1.val
private def weight (p : Direction n × ℝ) := ENNReal.ofReal (|p.2|^(n-1))

private lemma double [NeZero n] :
    MeasurePreserving (@ray n) (((surfaceMeasure n).prod volume).withDensity weight)
      (volume + volume) := by
  have hm : Measurable (@ray n) := by unfold ray; fun_prop
  have hw : Measurable (@weight n) := by unfold weight; fun_prop
  have := (PolarVolume.sphere n).1
  have : Nontrivial (E n) := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ (E n) by simpa [E] using Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨hm, ?_⟩
  ext s hs
  let F := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hs
  have hR : Measurable (fun p : Direction n × ℝ => F (ray p)) := hF.comp hm
  rw [← show (∫⁻ x, F x ∂Measure.map ray (((surfaceMeasure n).prod volume).withDensity weight)) =
    Measure.map ray (((surfaceMeasure n).prod volume).withDensity weight) s by simp [F,hs],
    lintegral_map hF hm, lintegral_withDensity_eq_lintegral_mul _ hw hR,
    lintegral_prod _ (hw.mul hR).aemeasurable]
  refine (PolarVolume.signedPolar n (fun w r => F (r • w.val)) (hF.comp hm)).trans ?_
  have he (x : ({0}ᶜ : Set (E n))) :
      ‖x.val‖ • (homeomorphUnitSphereProd (E n) x).1.val = x.val := by
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    simp [smul_inv_smul₀ (norm_ne_zero_iff.mpr (show x.val ≠ 0 from x.property))]
  simp only [neg_smul, smul_neg, neg_neg, he, euclideanVolume]
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => F x + F x),
    restrict_compl_singleton, lintegral_add_left hF]
  simp [F,hs]

private lemma polar [NeZero n] (g : E n → ℂ) (hg : Integrable g) :
    let G := fun w : Direction n => fun r : ℝ => ↑(|r|^(n-1)) * g (r • w.val)
    Integrable (fun w => ∫ r, G w r) (surfaceMeasure n) ∧
      (∫ w, ∫ r, G w r ∂volume ∂surfaceMeasure n) = 2 * ∫ ξ, g ξ := by
  have := (PolarVolume.sphere n).1
  have hw : Measurable (@weight n) := by unfold weight; fun_prop
  have ht : ∀ᵐ p ∂((surfaceMeasure n).prod volume), weight p < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have h := double (n := n)
  have hi := (integrable_withDensity_iff_integrable_smul' hw ht).mp
    (h.integrable_comp_of_integrable (hg.add_measure hg))
  have hm := (hg.add_measure hg).aestronglyMeasurable
  have he : (∫ p, (weight p).toReal • g (ray p) ∂(surfaceMeasure n).prod volume) =
      2 * ∫ ξ, g ξ := by
    rw [← integral_withDensity_eq_integral_toReal_smul hw ht, two_mul, ← integral_add_measure hg hg]
    rw [← h.map_eq] at hm ⊢
    exact (integral_map h.measurable.aemeasurable hm).symm
  simp only [Function.comp_def] at hi
  rw [integral_prod _ hi] at he
  have eq (p : Direction n × ℝ) : (weight p).toReal = |p.2|^(n-1) :=
    ENNReal.toReal_ofReal (by positivity)
  simpa only [Function.comp_apply,eq,ray,Complex.real_smul] using And.intro hi.integral_prod_left he

open scoped LineDeriv
open private fourier_mul from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale

private lemma derivatives (l : List (Fin n)) :
    ∃ g : SchwartzMap (E n) ℂ, partials l f = ⇑g ∧
      (∀ ξ, AN19.fourier g ξ = symbol l ξ * AN19.fourier f ξ) ∧
      ∀ (c : ℂ), partials l (fun y => c * f y) = fun y => c * g y := by
  induction l with
  | nil => exact ⟨f,rfl,by simp [symbol],fun c => rfl⟩
  | cons j l ih =>
    obtain ⟨g,hg,hF,hc⟩ := ih
    let v := EuclideanSpace.single j (1 : ℝ)
    refine ⟨∂_{v} g, by rw [partials,hg]; rfl, fun ξ => ?_, fun c => ?_⟩
    · have h := (FourierScale.schwartz g).2.2.2.2.1 j ξ
      unfold D at h
      rw [fourier_mul,hF] at h
      change -I * AN19.fourier (∂_{v} g : SchwartzMap (E n) ℂ) ξ = _ at h
      simp only [symbol,List.map_cons,List.prod_cons] at h ⊢
      calc
        _ = I * (-I * AN19.fourier (∂_{v} g : SchwartzMap (E n) ℂ) ξ) := by rw [← mul_assoc]; simp
        _ = _ := by rw [h]; ring
    · rw [partials,hc]
      funext x
      rw [fderiv_const_mul g.differentiableAt]
      rfl

private lemma reconstruct [NeZero n] (x : E n) :
    let G := fun (w : Direction n) (r : ℝ) => kernel f (n-1) 0 w (dot x w.val) r
    Integrable (fun w => ∫ r, G w r) (surfaceMeasure n) ∧
      (∫ w, ∫ r, G w r ∂volume ∂surfaceMeasure n) = 2 * A^n * f x := by
  let g := fun ξ : E n => exp (I * ↑(dot x ξ)) * AN19.fourier f ξ
  obtain ⟨u,hu⟩ := (FourierScale.schwartz f).1
  have hi : Integrable g := by
    have hc : Continuous g := by
      unfold g dot
      rw [← hu]
      exact Continuous.mul (by fun_prop) u.continuous
    refine (show Integrable u from u.integrable).norm.mono' hc.aestronglyMeasurable ?_
    filter_upwards [] with ξ
    simp [g, ← hu, norm_exp]
  have h := polar g hi
  have he (w : Direction n) (r : ℝ) :
      ↑(|r|^(n-1)) * g (r • w.val) = kernel f (n-1) 0 w (dot x w.val) r := by
    simp only [g,kernel,dot,real_inner_smul_right,pow_zero,one_mul]
    rw [mul_comm r]; ring
  dsimp only at h ⊢
  simp_rw [he] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hx := congrFun (FourierScale.schwartz f).2.2.1 x
  change (A^n)⁻¹ * (∫ ξ, g ξ) = f x at hx
  have ha : A ≠ 0 := by simp [A,Real.pi_ne_zero]
  rw [← hx, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero n ha)]

private abbrev coeff (n : ℕ) := 2 * A^(n-1)

private lemma scale (hn : 2 ≤ n) (x : E n) :
    Integrable (fun w : Direction n => filtered f w (dot x w.val)) (surfaceMeasure n) ∧
    backprojection (filtered f) x = coeff n * f x := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨hi,he⟩ := reconstruct f x
  unfold backprojection
  simp_rw [filt f hn, inv]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  have ha : A ≠ 0 := by simp [A,Real.pi_ne_zero]
  have hp : A^n = A^(n-1) * A := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [hp]
  unfold coeff
  field_simp

theorem inverse : Expected.inverse := by
  intro n hn f x
  let : NeZero n := ⟨by omega⟩
  have hc : coeff n ≠ 0 := by simp [coeff,A,Real.pi_ne_zero]
  have hb : backprojection (filtered f) = fun y => coeff n * f y :=
    funext fun y => (scale f hn y).2
  refine ⟨(scale f hn x).1, ?_, fun l => ?_⟩
  · rw [hb]
    exact (inv_mul_cancel_left₀ hc _).symm
  obtain ⟨g,hg,hF,hd⟩ := derivatives f l
  have hk (w : Direction n) (r : ℝ) :
      symbol l (r • w.val) * kernel f (n-1) 0 w (dot x w.val) r =
      kernel g (n-1) 0 w (dot x w.val) r := by
    simp only [kernel,hF]
    ring
  dsimp only
  simp_rw [hk]
  rw [hb,hd,hg]
  refine ⟨fun w => ki g _ _ w _, (reconstruct g x).1, ?_, (inv_mul_cancel_left₀ hc _).symm⟩
  dsimp only
  rw [← (scale g hn x).2, backprojection]
  simp_rw [filt g hn, inv, integral_const_mul]

theorem planar : Expected.planar := by
  intro f x
  convert (inverse (n := 2) (by decide) f x).2.1 using 1
  norm_num
  left
  ring

end JointExpansions.AN16.C05_04
