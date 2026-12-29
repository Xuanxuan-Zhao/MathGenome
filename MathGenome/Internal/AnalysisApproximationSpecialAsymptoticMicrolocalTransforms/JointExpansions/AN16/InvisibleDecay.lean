import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Module
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.InvisibleDecay
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MixedDataNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ModulatedNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 Metric Set
open scoped ContDiff Topology
namespace JointExpansions.AN16.InvisibleDecay
open private shift from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ModulatedNorm
variable {n : ℕ}

private lemma sep (a : Direction n → ℂ) (ν : Direction n)
    (hp : ν ∉ tsupport a) (hm : -ν ∉ tsupport a) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ tsupport a, ∀ σ t : ℝ,
      c * (|σ| + |t|) ≤ ‖σ • w.val - t • ν.val‖ := by
  let F := fun z : Direction n × ℝ =>
    ‖z.2 • z.1.val - (1 - |z.2|) • ν.val‖
  have hk : IsCompact (tsupport a ×ˢ Icc (-1 : ℝ) 1) :=
    (isClosed_tsupport _).isCompact.prod isCompact_Icc
  have hpos : ∀ z ∈ tsupport a ×ˢ Icc (-1 : ℝ) 1, 0 < F z := by
    rintro ⟨w,s⟩ ⟨hw,hs⟩
    apply norm_pos_iff.mpr
    intro he
    have he' : s • w.val = (1 - |s|) • ν.val := sub_eq_zero.mp he
    have hh := congrArg norm he'
    simp only [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one,
      abs_of_nonneg (sub_nonneg.mpr (abs_le.mpr hs))] at hh
    rw [← hh] at he'
    rcases le_or_gt 0 s with h|h
    · rw [abs_of_nonneg h] at he' hh
      have e : w = ν := Subtype.ext (smul_right_injective (E n) (show s ≠ 0 by linarith) he')
      exact hp (e ▸ hw)
    · rw [abs_of_neg h, neg_smul, ← smul_neg] at he'
      have e : w = -ν := Subtype.ext (smul_right_injective (E n) h.ne he')
      exact hm (e ▸ hw)
  obtain ⟨c,hc,b⟩ := hk.exists_forall_le' (f := F) (by unfold F; fun_prop) hpos
  have aux (w : Direction n) (hw : w ∈ tsupport a) (σ t : ℝ) (ht : 0 ≤ t) :
      c * (|σ| + t) ≤ ‖σ • w.val - t • ν.val‖ := by
    let r := |σ| + t
    rcases (show 0 ≤ r by unfold r; positivity).eq_or_lt with h|h
    · change c * r ≤ _
      rw [← h, mul_zero]
      exact norm_nonneg _
    have hs : |σ / r| ≤ 1 := by
      rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
      exact le_add_of_nonneg_right ht
    have hb := mul_le_mul_of_nonneg_right (b (w,σ/r) ⟨hw,abs_le.mp hs⟩) h.le
    change c * r ≤ ‖(σ/r) • w.val - (1 - |σ/r|) • ν.val‖ * r at hb
    rw [mul_comm ‖_‖ r, ← Real.norm_of_nonneg h.le, ← norm_smul r] at hb
    simp only [Real.norm_of_nonneg h.le, smul_sub, smul_smul, abs_div, abs_of_pos h,
      mul_div_cancel₀ _ h.ne', mul_sub, mul_one, show r - |σ| = t by unfold r; ring] at hb
    exact hb
  refine ⟨c,hc,fun w hw σ t => ?_⟩
  rcases le_or_gt 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact aux w hw σ t ht
  · have ha := aux w hw (-σ) (-t) (by linarith)
    rw [abs_neg, neg_smul, neg_smul, neg_sub_neg, norm_sub_rev] at ha
    rwa [abs_of_neg ht]

theorem separation : Expected.separation := by
  intro n a ν hp hm
  obtain ⟨c,hc,b⟩ := sep a ν hp hm
  exact ⟨c,hc,fun w hw σ t ht => by simpa [abs_of_pos (show 0 < t by linarith)] using b w hw σ t⟩

open private pull uniform from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FrameIntegrals

private lemma sliceMasked (hn : 2 ≤ n) (a : Direction n → ℂ) (ν : Direction n)
    (φ : E n → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (t : ℝ) (w : Direction n) (σ : ℝ) :
    (∫ p : ℝ, Complex.exp (-Complex.I * ((p * σ : ℝ) : ℂ)) *
      masked a ν φ t w p ∂offsetVolume) =
      a w * fourier φ (σ • w.val - t • ν.val) := by
  let f := fun x => Complex.exp (Complex.I * (dot x (t • ν.val) : ℂ)) * φ x
  have hf : ContDiff ℝ ∞ f := by
    have he : ContDiff ℝ ∞ (fun x => (dot x (t • ν.val) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)
    unfold f
    fun_prop
  have hk : HasCompactSupport f := hc.mul_left
  have h := C05_02.slice hn (hk.toSchwartzMap hf) w σ
  change (∫ p : ℝ, _ * R f w p ∂offsetVolume) = fourier f _ at h
  unfold f at h
  rw [shift] at h
  simp only [masked, mul_left_comm _ (a w), integral_const_mul, h]

private lemma shiftedRapid (a : Direction n → ℂ) (ν c : Direction n)
    (hp : ν ∉ tsupport a) (hm : -ν ∉ tsupport a)
    (K : Set (perp c)) (hk : IsCompact K) (ha : MapsTo (angularParam c) K (tsupport a))
    (g : SchwartzMap (E n) ℂ) :
    offsetSchwartzOn K (fun p : perp c × ℝ × ℝ =>
      g (p.2.1 • (angularParam c p.1).val - p.2.2 • ν.val)) := by
  let G := fun p : perp c × ℝ × ℝ =>
    p.2.1 • (angularParam c p.1).val - p.2.2 • ν.val
  have hd : ContDiff ℝ ∞ (fun x => (angularParam c x).val) :=
    (contDiff_stereoInvFunAux (v := c.val)).comp (perp c).subtypeL.contDiff
  have hG : ContDiff ℝ ∞ G := by
    exact (contDiff_snd.fst.smul (hd.comp contDiff_fst)).sub
      (contDiff_snd.snd.smul contDiff_const)
  refine pull hk G g ?_ (fun _ _ _ => hG.contDiffAt) (fun _ _ _ => (g.smooth ⊤).contDiffAt) ?_
  · rintro ⟨x,u,v⟩ ⟨s,t⟩ r
    simp only [G, Prod.mk_add_mk, Prod.smul_mk, add_zero, smul_eq_mul]
    module
  obtain ⟨d,hd',hb⟩ := sep a ν hp hm
  intro i N
  obtain ⟨C,hCp,hC⟩ := g.decay (N) i
  obtain ⟨D,hDp,hD⟩ := g.decay 0 i
  refine ⟨(1 + d⁻¹)^N * (C+D), ?_⟩
  rintro x hx ⟨s,t⟩
  let y := G (x,s,t)
  have he : d * ‖(s,t)‖ ≤ ‖y‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))) hd'.le).trans (hb _ (ha hx) s t)
  have hu : 1 + ‖(s,t)‖ ≤ (1 + d⁻¹) * max ‖y‖ 1 := by
    rw [add_mul, one_mul]
    exact add_le_add (le_max_right ..) ((le_inv_mul_iff₀ hd').mpr (he.trans (le_max_left ..)))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu N) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 1 ‖y‖ with h|h
  · rw [max_eq_left h]
    exact (hC y).trans (le_add_of_nonneg_right hDp.le)
  · rw [max_eq_right h, one_pow, one_mul]
    exact (show ‖iteratedFDeriv ℝ i g y‖ ≤ D by simpa using hD y).trans (le_add_of_nonneg_left hCp.le)

private lemma localSchwartz {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (b : A → ℂ) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (f : A × B → ℂ) (hf : ContDiff ℝ ∞ f) (hr : offsetSchwartzOn (tsupport b) f) :
    ∃ g : SchwartzMap (A × B) ℂ, ∀ p, g p = b p.1 * f p := by
  let u : A × B → ℂ := b ∘ Prod.fst
  have hu : ContDiff ℝ ∞ u := hb.comp contDiff_fst
  refine ⟨⟨fun p => u p * f p, hu.mul hf, ?_⟩,fun _ => rfl⟩
  intro L k
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport b) from hk).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  have bd (i : ℕ) : ∃ C : ℝ, ∀ x ∈ tsupport b, ∀ y : B, ‖iteratedFDeriv ℝ i u (x,y)‖ ≤ C := by
    obtain ⟨C,hC⟩ := (show IsCompact (tsupport b) from hk).exists_bound_of_continuousOn
      (f := fun x => iteratedFDeriv ℝ i u (x,0)) ((hu.continuous_iteratedFDeriv
        (by simp)).comp (continuous_id.prodMk continuous_const)).continuousOn
    refine ⟨C, fun x hx y => ?_⟩
    have e : (fun z : A × B => u (z + (0,y))) = u := by ext; simp [u]
    have eq := congrArg (fun v => iteratedFDeriv ℝ i v (x,0)) e
    rw [iteratedFDeriv_comp_add_right] at eq
    simp only [Prod.mk_add_mk, add_zero, zero_add] at eq
    rw [eq]
    exact hC x hx
  choose C hC using bd
  choose D hD using fun i => hr.2 i L
  refine ⟨∑ i ∈ Finset.range (k+1), (1+|R|)^L * k.choose i * |C i| * |D (k-i)|, ?_⟩
  rintro ⟨x,y⟩
  by_cases hx : x ∈ tsupport b
  · have hxy : ‖(x,y)‖ ≤ (1+|R|)*(1+‖y‖) := by
      rw [Prod.norm_def]
      have hh : ‖x‖ ≤ |R| := (hR x hx).trans (le_abs_self _)
      apply max_le <;> nlinarith [abs_nonneg R, norm_nonneg y, mul_nonneg (abs_nonneg R) (norm_nonneg y)]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxy L)
      (norm_iteratedFDeriv_mul_le hu hf (x,y) (n := k) (by simp)) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_pow, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ = (1+|R|)^L * k.choose i * ‖iteratedFDeriv ℝ i u (x,y)‖ *
          ((1+‖y‖)^L * ‖iteratedFDeriv ℝ (k-i) f (x,y)‖) := by ring
      _ ≤ _ := by
        have h1 := (hC i x hx y).trans (le_abs_self _)
        have h2 := (hD (k-i) x hx y).trans (le_abs_self _)
        gcongr
  · have he : (fun p => u p * f p) =ᶠ[𝓝 (x,y)] 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hx)] with p hp
      change b p.1 = 0 at hp
      simp [u,hp]
    have hz : (x,y) ∉ tsupport (fun p => u p * f p) := notMem_tsupport_iff_eventuallyEq.mpr he
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_iteratedFDeriv_subset k h)), norm_zero, mul_zero]
    positivity

variable {ι : Type} [Fintype ι]

private lemma compactChart (c : Direction n) {s : Set (Direction n)} (hs : IsClosed s)
    (hc : c ∉ s) : IsCompact (angularParam c ⁻¹' s) := by
  let e := stereographic (norm_eq_of_mem_sphere c)
  have hS : s ⊆ e.source := fun x hx (he : x = c) => hc (he ▸ hx)
  have he : angularParam c ⁻¹' s = e '' s := by
    ext x
    constructor
    · exact fun hx => ⟨e.symm x,hx,e.right_inv (Set.mem_univ x)⟩
    · rintro ⟨y,hy,rfl⟩
      change e.symm (e y) ∈ s
      rwa [e.left_inv (hS hy)]
  rw [he]
  exact hs.isCompact.image_of_continuousOn (e.continuousOn.mono hS)

def transform {A : Type} (f : A → ℝ → ℂ) (x : A) (σ : ℝ) :=
  ∫ p : ℝ, Complex.exp (-Complex.I * ((p * σ : ℝ) : ℂ)) * f x p

def chartData (P : AngularPartition n ι) (i : ι) (a : Direction n → ℂ)
    (ν : Direction n) (φ : E n → ℂ) (t : ℝ) :=
  hyperplaneChart (fun w p => (P.weight i w : ℂ) * masked a ν φ t w p) (P.pole i)

theorem chartTransform (hn : 2 ≤ n) (P : AngularPartition n ι) (i : ι)
    (a : Direction n → ℂ) (ha : ∀ c, ContDiff ℝ ∞ (a ∘ angularParam c))
    (ν : Direction n) (hp : ν ∉ tsupport a) (hm : -ν ∉ tsupport a)
    (φ : E n → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ g : SchwartzMap (perp (P.pole i) × ℝ × ℝ) ℂ, ∀ x σ t,
      g (x,σ,t) = transform (Function.curry (chartData P i a ν φ t)) x σ := by
  let c := P.pole i
  let b := fun x => (P.weight i (angularParam c x) : ℂ) * a (angularParam c x)
  have hb : ContDiff ℝ ∞ b := (Complex.ofRealCLM.contDiff.comp (P.smooth i c)).mul (ha c)
  have hcont : Continuous (angularParam c) := continuous_stereoInvFun (norm_eq_of_mem_sphere c)
  have hsub : tsupport b ⊆ angularParam c ⁻¹' tsupport (P.weight i) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage hcont)
    intro x hx
    apply subset_closure
    intro h
    exact hx (by simp [b,show P.weight i (angularParam c x) = 0 from h])
  have hk : HasCompactSupport b :=
    (compactChart c (isClosed_tsupport _) (P.avoids i)).of_isClosed_subset
      (isClosed_tsupport _) hsub
  have hmap : MapsTo (angularParam c) (tsupport b) (tsupport a) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage hcont)
    intro x hx
    apply subset_closure
    intro h
    exact hx (by simp [b,show a (angularParam c x) = 0 from h])
  obtain ⟨f,hf⟩ := (FourierScale.schwartz (hc.toSchwartzMap hs)).1
  change ⇑f = fourier φ at hf
  have hr := shiftedRapid a ν c hp hm _ hk hmap f
  have hd : ContDiff ℝ ∞ (fun x => (angularParam c x).val) :=
    (contDiff_stereoInvFunAux (v := c.val)).comp (perp c).subtypeL.contDiff
  obtain ⟨g,hg⟩ := localSchwartz b hb hk _ ((f.smooth ⊤).comp
    ((contDiff_snd.fst.smul (hd.comp contDiff_fst)).sub
      (contDiff_snd.snd.smul contDiff_const))) hr
  refine ⟨g,fun x σ t => ?_⟩
  rw [hg,hf]
  simp only [transform, Function.curry, chartData, hyperplaneChart, b, c,
    mul_left_comm _ (P.weight i _ : ℂ), integral_const_mul, mul_assoc]
  exact congrArg (fun z => (P.weight i (angularParam c x) : ℂ) * z)
    (sliceMasked hn a ν φ hs hc t (angularParam c x) σ).symm

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

private lemma transDeriv (f : A × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (x : A) (v : A × ℝ) (σ : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ p : ℝ, Complex.exp (-Complex.I * ((p * σ : ℝ) : ℂ)) *
      f ((x,p) + r • v)) (transform (fun y p => fderiv ℝ f (y,p) v) x σ) 0 := by
  let e := fun p : ℝ => Complex.exp (-Complex.I * ((p * σ : ℝ) : ℂ))
  let F := fun (r p : ℝ) => e p * f ((x,p) + r • v)
  let D := fun (r p : ℝ) => e p * fderiv ℝ f ((x,p) + r • v) v
  have he : Continuous e := by unfold e; fun_prop
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hD : Continuous (Function.uncurry D) := by unfold D Function.uncurry; fun_prop
  have hh : IsCompact (tsupport f) := hk
  let I := closedBall (0 : ℝ) 1
  have hi : IsCompact I := isCompact_closedBall _ _
  let K := (fun z : (A × ℝ) × ℝ => z.1.2 - z.2 * v.2) '' (tsupport f ×ˢ I)
  have hK : IsCompact K := (hh.prod hi).image (by fun_prop)
  have out (p : ℝ) (hp : p ∉ K) (r : ℝ) (hr : r ∈ I) : (x,p) + r • v ∉ tsupport f := by
    intro h
    exact hp ⟨(_,r),⟨h,hr⟩,by simp⟩
  obtain ⟨C,hC⟩ := (hi.prod hK).exists_bound_of_continuousOn hD.continuousOn
  have h0 : (0 : ℝ) ∈ I := mem_closedBall_self zero_le_one
  have hF : ∀ r, Continuous (F r) := by
    intro r
    have := hf.continuous
    unfold F
    fun_prop
  have hint : Integrable (F 0) := (hF 0).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun p hp => by
      unfold F
      rw [image_eq_zero_of_notMem_tsupport (out p hp 0 h0), mul_zero])
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (x₀ := (0 : ℝ)) (s := I)
    (bound := K.indicator (fun _ => C)) (closedBall_mem_nhds _ zero_lt_one)
    (Filter.Eventually.of_forall fun r => (hF r).aestronglyMeasurable) hint
    (show Continuous (D 0) from hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p r hr => by
      by_cases hp : p ∈ K
      · rw [indicator_of_mem hp]
        exact hC (r,p) ⟨hr,hp⟩
      · rw [indicator_of_notMem hp]
        have hz : (x,p) + r • v ∉ tsupport (fderiv ℝ f) :=
          fun h => out p hp r hr (tsupport_fderiv_subset ℝ h)
        simp [D,image_eq_zero_of_notMem_tsupport hz])
    ((integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne))
    (Filter.Eventually.of_forall fun p r _ => by
      have hpath : HasDerivAt (fun t : ℝ => (x,p) + t • v) v r := by
        simpa using ((hasDerivAt_id' r).smul_const v).const_add (x,p)
      exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hpath).const_mul (e p)))
  simpa only [D,zero_smul,add_zero] using! h.2

private lemma transformStep (f : ℝ → A × ℝ → ℂ)
    (hs : ∀ t, ContDiff ℝ ∞ (f t)) (hk : ∀ t, HasCompactSupport (f t))
    (g : SchwartzMap (A × ℝ × ℝ) ℂ)
    (hg : ∀ x σ t, g (x,σ,t) = transform (Function.curry (f t)) x σ)
    (v : A × ℝ) :
    ∃ G : SchwartzMap (A × ℝ × ℝ) ℂ, ∀ x σ t,
      G (x,σ,t) = transform (fun y p => fderiv ℝ (f t) (y,p) v) x σ := by
  let L : A × ℝ × ℝ →L[ℝ] ℂ := (Complex.I * (v.2 : ℂ)) •
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ A (ℝ × ℝ))))
  let w : A × ℝ × ℝ := (v.1,0,0)
  refine ⟨SchwartzMap.smulLeftCLM ℂ L g + LineDeriv.lineDerivOp w g, fun x σ t => ?_⟩
  let z := (x,σ,t)
  let a := L z
  have path : HasDerivAt (fun r : ℝ => z + r • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  have phase : HasDerivAt (fun r : ℝ => Complex.exp (r * a)) a 0 := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_id' (0 : ℝ))).mul_const a).cexp
  have h := phase.mul ((g.hasFDerivAt _).comp_hasDerivAt 0 path)
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,zero_smul,add_zero,one_mul] at h
  have eq : (fun r : ℝ => Complex.exp (r * a) * g (z + r • w)) =
      (fun r : ℝ => ∫ p : ℝ, Complex.exp (-Complex.I * ((p * σ : ℝ) : ℂ)) *
        f t ((x,p) + r • v)) := by
    funext r
    simp only [z,w,Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,hg,transform,
      Function.curry,← integral_const_mul]
    rw [← integral_add_right_eq_self _ (r * v.2)]
    apply integral_congr_ae
    filter_upwards with p
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    simp [a,L,z]
    ring
  change HasDerivAt (fun r : ℝ => Complex.exp (r * a) * g (z + r • w)) _ 0 at h
  simp only [Function.comp_apply,zero_smul,add_zero] at h
  rw [eq] at h
  rw [SchwartzMap.add_apply, SchwartzMap.smulLeftCLM_apply_apply L.hasTemperateGrowth,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact h.unique (transDeriv _ (hs t) (hk t) x v σ)

private lemma transformAll (f : ℝ → A × ℝ → ℂ)
    (hs : ∀ t, ContDiff ℝ ∞ (f t)) (hk : ∀ t, HasCompactSupport (f t))
    (g : SchwartzMap (A × ℝ × ℝ) ℂ)
    (hg : ∀ x σ t, g (x,σ,t) = transform (Function.curry (f t)) x σ)
    {k : ℕ} (v : Fin k → A × ℝ) :
    let d := fun t z => iteratedFDeriv ℝ k (f t) z v
    (∀ t, ContDiff ℝ ∞ (d t)) ∧ (∀ t, HasCompactSupport (d t)) ∧
    ∃ G : SchwartzMap (A × ℝ × ℝ) ℂ, ∀ x σ t,
      G (x,σ,t) = transform (Function.curry (d t)) x σ := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    exact ⟨hs,hk,g,hg⟩
  | succ k ih =>
    obtain ⟨hd,hc,G,hG⟩ := ih (Fin.tail v)
    let d := fun t z => iteratedFDeriv ℝ k (f t) z (Fin.tail v)
    have eq : (fun t z => iteratedFDeriv ℝ (k+1) (f t) z v) =
        fun t z => fderiv ℝ (d t) z (v 0) := by
      funext t z
      exact DifferentiableAt.iteratedFDeriv_succ_apply_left'
        ((hs t).differentiable_iteratedFDeriv (m := k) (by exact_mod_cast (WithTop.coe_lt_top k)) z)
    simp only [congrFun eq]
    exact ⟨fun t => ((hd t).fderiv_right (by simp)).clm_apply contDiff_const,
      fun t => ((hc t).fderiv ℝ).comp_left (g := fun l : A × ℝ →L[ℝ] ℂ => l (v 0)) rfl,
      transformStep d hd hc G hG (v 0)⟩

end

private lemma smoothChart {g : Direction n → ℝ → ℂ} (hg : smoothHyperplaneData g)
    (c : Direction n) : ContDiff ℝ ∞ (hyperplaneChart g c) := by
  obtain ⟨T,U,cover,H⟩ := hg
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x,p⟩
  let w := angularParam c x
  obtain ⟨d,hd,hw⟩ := cover w
  obtain ⟨ho,_,hn,hs⟩ := H d hd
  have hne : w ≠ d := fun h => hn (Eq.mp (congrArg (· ∈ closure (U d)) h) (subset_closure hw))
  let e := stereographic (norm_eq_of_mem_sphere d)
  let V := fun z : perp c × ℝ => (e (angularParam c z.1), z.2)
  have he : w ∈ e.source := hne
  have hin : innerSL ℝ d.val w.val ≠ 1 :=
    fun h => hne (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
      (norm_eq_of_mem_sphere d) (norm_eq_of_mem_sphere w)).mp h).symm)
  have hv : ContDiffAt ℝ ∞ V (x,p) := by
    have ha : ContDiff ℝ ∞ (fun x => (angularParam c x).val) :=
      (contDiff_stereoInvFunAux (v := c.val)).comp (perp c).subtypeL.contDiff
    exact ((contDiffOn_stereoToFun (v := d.val)).contDiffAt
      ((isOpen_ne_fun (innerSL ℝ d.val).continuous continuous_const).mem_nhds hin)
      |>.comp (x,p) (ha.comp contDiff_fst).contDiffAt).prodMk contDiffAt_snd
  have hx : e w ∈ angularParam d ⁻¹' closure (U d) := by
    change e.symm (e w) ∈ closure (U d)
    rw [e.left_inv he]
    exact subset_closure hw
  apply ((hs _ hx p).comp (x,p) hv).congr_of_eventuallyEq
  have ha : Continuous (angularParam c) := continuous_stereoInvFun (norm_eq_of_mem_sphere c)
  filter_upwards [(ha.comp continuous_fst).continuousAt.eventually (e.open_source.eventually_mem he)]
    with z hz
  change g _ _ = g (e.symm (e _)) _
  change angularParam c z.1 ∈ e.source at hz
  rw [e.left_inv hz]

open private splitNorm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01

private lemma chartRegular (hn : 2 ≤ n) (P : AngularPartition n ι) (i : ι)
    (a : Direction n → ℂ) (ha : ∀ c, ContDiff ℝ ∞ (a ∘ angularParam c))
    (ν : Direction n) (φ : E n → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (t : ℝ) :
    ContDiff ℝ ∞ (chartData P i a ν φ t) ∧ HasCompactSupport (chartData P i a ν φ t) := by
  let c := P.pole i
  let f := fun x => Complex.exp (Complex.I * (dot x (t • ν.val) : ℂ)) * φ x
  have hf : ContDiff ℝ ∞ f := by
    have he : ContDiff ℝ ∞ (fun x => (dot x (t • ν.val) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)
    unfold f
    fun_prop
  have hk : HasCompactSupport f := hc.mul_left
  constructor
  · have hr : smoothHyperplaneData (R f) := by
      obtain ⟨T,U,h,H⟩ := (C05_01.uniformData hn (hk.toSchwartzMap hf)).1
      exact ⟨T,U,h,fun d hd =>
        ⟨(H d hd).1,(H d hd).2.1,(H d hd).2.2.1,(H d hd).2.2.2.1⟩⟩
    exact ((Complex.ofRealCLM.contDiff.comp (P.smooth i c)).comp contDiff_fst).mul
      (((ha c).comp contDiff_fst).mul (smoothChart hr c))
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport f) from hk).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  apply HasCompactSupport.intro ((compactChart c (isClosed_tsupport _) (P.avoids i)).prod
    (isCompact_closedBall (0 : ℝ) r))
  rintro ⟨x,p⟩ h
  let w := angularParam c x
  change (P.weight i w : ℂ) * (a w * R f w p) = 0
  by_cases hw : w ∈ tsupport (P.weight i)
  · have he : ∀ y : perp w, f (p • w.val + y.val) = 0 := by
      intro y
      apply image_eq_zero_of_notMem_tsupport
      intro hy
      apply h
      refine ⟨hw,?_⟩
      rw [mem_closedBall,dist_zero_right]
      exact (le_max_left ..).trans ((splitNorm w p y).trans (hr _ hy))
    simp [R,he]
  · simp [image_eq_zero_of_notMem_tsupport hw]

private lemma rapidBound {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : SchwartzMap (A × ℝ × ℝ) ℂ) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x σ (t : ℝ), 1 ≤ t →
      ‖G (x,σ,t)‖ ≤ C / (1 + |σ| + t)^L := by
  obtain ⟨C,hC,h⟩ := G.decay L 0
  refine ⟨3^L*C,by positivity,fun x σ t ht => ?_⟩
  have hl : 1 + |σ| + t ≤ 3 * ‖(x,σ,t)‖ := by
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t)]
    have h₁ := (le_max_left |σ| t).trans (le_max_right ‖x‖ _)
    have h₂ := (le_max_right |σ| t).trans (le_max_right ‖x‖ _)
    linarith
  rw [le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl L) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using h (x,σ,t)) (by positivity)

private lemma finiteBound {I : Type} [Finite I] (p : I → ℝ → Prop)
    (h : ∀ i, ∃ C, p i C) (mono : ∀ i C D, C ≤ D → p i C → p i D) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, p i C := by
  choose c hc using h
  obtain ⟨d,hd⟩ := (finite_range c).bddAbove
  exact ⟨max 1 d,by positivity,fun i => mono i _ _ ((hd (mem_range_self i)).trans
    (le_max_right ..)) (hc i)⟩

private abbrev Idx (P : AngularPartition n ι) (M : ℕ) :=
  Σ i : ι, Σ k : Fin (M+1), Fin k.val → Fin (Module.finrank ℝ (perp (P.pole i)) + 1)

private def part (P : AngularPartition n ι) {M : ℕ} (j : Idx P M)
    (g : Direction n → ℝ → ℂ) := localizedPartial P g j.1 j.2.2

private lemma allBounds (hn : 2 ≤ n) (P : AngularPartition n ι)
    (a : Direction n → ℂ) (ha : ∀ c, ContDiff ℝ ∞ (a ∘ angularParam c))
    (ν : Direction n) (hp : ν ∉ tsupport a) (hm : -ν ∉ tsupport a)
    (φ : E n → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (M L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : Idx P M, ∀ t : ℝ, 1 ≤ t → ∀ w,
      let f := fun p => part P j (masked a ν φ t) (w,p)
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ σ, ‖transform (fun _ : Unit => f) () σ‖ ≤ C / (1 + |σ| + t)^L := by
  apply finiteBound
  · rintro ⟨i,k,b⟩
    have H := chartRegular hn P i a ha ν φ hs hc
    obtain ⟨g,hg⟩ := chartTransform hn P i a ha ν hp hm φ hs hc
    obtain ⟨hd,hk,G,hG⟩ := transformAll _ (fun t => (H t).1) (fun t => (H t).2) g hg
      (chartAxis (P.pole i) ∘ b)
    obtain ⟨C,hC,hb⟩ := rapidBound G L
    refine ⟨C,fun t ht w => ?_⟩
    by_cases hw : w = P.pole i
    · simp only [part,localizedPartial,hw,if_true]
      exact ⟨contDiff_const,HasCompactSupport.intro isCompact_empty (fun _ _ => rfl),fun σ => by
        simp [transform]; positivity⟩
    simp only [part,localizedPartial,if_neg hw]
    let x := stereographic (norm_eq_of_mem_sphere (P.pole i)) w
    refine ⟨(hd t).comp (contDiff_const.prodMk contDiff_id),?_,fun σ => ?_⟩
    · apply HasCompactSupport.intro ((hk t).image continuous_snd)
      intro p h
      exact image_eq_zero_of_notMem_tsupport (f := fun z => iteratedFDeriv ℝ k.val
        (chartData P i a ν φ t) z (chartAxis (P.pole i) ∘ b)) (x := (x,p)) (fun h' => h ⟨(x,p),h',rfl⟩)
    · have hh := hb x σ t ht
      rw [hG] at hh
      exact hh
  · intro j C D h H t ht w
    exact ⟨(H t ht w).1,(H t ht w).2.1,fun σ => ((H t ht w).2.2 σ).trans
      (div_le_div_of_nonneg_right h (by positivity))⟩

theorem partialDecay : Expected.partialDecay := by
  intro n hn ι _ P a ha ν hp hm φ hs hc M L
  obtain ⟨C,hC,h⟩ := allBounds hn P a ha ν hp hm φ hs hc M L
  refine ⟨C,hC,fun t ht i k hk b w σ => ?_⟩
  exact ((h ⟨i,⟨k,by omega⟩,b⟩ t ht w).2.2 σ).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hC.le
      (one_le_pow₀ (by simp))) (by positivity))

open scoped FourierTransform

private def env (y : ℝ) := (1 + ‖y‖) ^ (-(2 : ℝ))

private lemma plBound (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    {C t : ℝ} (hC : 0 < C) (ht : 1 ≤ t) (N : ℕ)
    (hb : ∀ σ, ‖transform (fun _ : Unit => f) () σ‖ ≤ C / (1 + |σ| + t)^(N+1)) :
    (∫ p, ‖f p‖ ^ 2) ≤ (C / t^N)^2 * ∫ y, env y := by
  let g := hk.toSchwartzMap hs
  have hi : Integrable env := integrable_one_add_norm (by simp)
  change (∫ p, ‖g p‖ ^ 2) ≤ _
  rw [← SchwartzMap.integral_norm_sq_fourier, ← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul _)
  filter_upwards with y
  have eq : 𝓕 g y = transform (fun _ : Unit => f) () (2 * Real.pi * y) := by
    rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with p
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  have hπ : |y| ≤ |2 * Real.pi * y| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have hv : t ^ N * (1 + ‖y‖) ≤ (1 + |2 * Real.pi * y| + t) ^ (N+1) := by
    rw [pow_succ, Real.norm_eq_abs]
    gcongr ?_ ^ N * ?_ <;> linarith [abs_nonneg (2 * Real.pi * y)]
  have hy : ‖𝓕 g y‖ ≤ C / t^N / (1+‖y‖) := by
    rw [eq, div_div]
    exact (hb _).trans (div_le_div_of_nonneg_left hC.le (by positivity) hv)
  rw [env, Real.rpow_neg (by positivity),Real.rpow_two,← div_eq_mul_inv,← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2

private def energy (f : Direction n × ℝ → ℂ) :=
  ∫ z, ‖f z‖^2 ∂(surfaceMeasure n).prod offsetVolume

private def terms (P : AngularPartition n ι) (M : ℕ) : ℝ := by
  classical
  exact ∑ i : ι, ∑ k ∈ Finset.range (M+1),
    ∑ b : Fin k → Fin (Module.finrank ℝ (perp (P.pole i)) + 1) with Monotone b, (1 : ℝ)

private lemma aggregate (P : AngularPartition n ι) (M : ℕ) (g : Direction n → ℝ → ℂ)
    {B : ℝ} (h : ∀ j : Idx P M, energy (part P j g) ≤ B) :
    mixedDataNorm P M g ≤ Real.sqrt (terms P M * B) := by
  classical
  unfold mixedDataNorm terms
  apply Real.sqrt_le_sqrt
  simp only [Finset.sum_mul,one_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro b _
  exact h ⟨i,⟨k,Finset.mem_range.mp hk⟩,b⟩

theorem decay : Expected.decay := by
  intro n hn ι _ P a ha ν hp hm φ hs hc M N
  obtain ⟨C,hC,h⟩ := allBounds hn P a ha ν hp hm φ hs hc M (N+1)
  haveI : NeZero n := ⟨by omega⟩
  haveI : IsFiniteMeasure (surfaceMeasure n) := by
    unfold surfaceMeasure euclideanVolume
    infer_instance
  haveI : SFinite offsetVolume := by unfold offsetVolume; infer_instance
  let A := (surfaceMeasure n).real univ * ∫ y, env y
  refine ⟨(Real.sqrt (terms P M * A) + 1) * C,by positivity,fun t ht => ?_⟩
  have hA : 0 ≤ A := mul_nonneg measureReal_nonneg (integral_nonneg fun y => by unfold env; positivity)
  have hb (j : Idx P M) : energy (part P j (masked a ν φ t)) ≤ A * (C/t^N)^2 := by
    let f := part P j (masked a ν φ t)
    unfold energy
    by_cases hi : Integrable (fun z => ‖f z‖^2) ((surfaceMeasure n).prod offsetVolume)
    · rw [integral_prod _ hi]
      let D := (C/t^N)^2 * ∫ y, env y
      have he : A * (C/t^N)^2 = ∫ _ : Direction n, D ∂surfaceMeasure n := by
        rw [integral_const,smul_eq_mul]
        unfold A D
        ring
      rw [he]
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
        integral_nonneg fun _ => sq_nonneg _) (integrable_const D)
      filter_upwards with w
      obtain ⟨h₁,h₂,h₃⟩ := h j t ht w
      exact plBound _ h₁ h₂ hC ht N h₃
    · rw [integral_undef hi]
      positivity
  refine (aggregate P M _ hb).trans ?_
  rw [← mul_assoc,Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    mul_div_assoc]
  gcongr
  linarith

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℂ}
open JointExpansions.AN19

private lemma smoothPartials (hf : ContDiff ℝ ∞ f) (ds : List V) :
    ContDiff ℝ ∞ (partials ds f) := by
  induction ds with
  | nil => exact hf
  | cons v ds ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private lemma permPartials (hf : ContDiff ℝ ∞ f) {u v : List V} (h : u.Perm v) :
    partials u f = partials v f := by
  induction h with
  | nil => rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cons i _ ih =>
    funext x
    change fderiv ℝ (partials _ f) x i = fderiv ℝ (partials _ f) x i
    rw [ih]
  | swap i j ds =>
    funext x
    have hd := smoothPartials hf ds
    have he := (hd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    change fderiv ℝ (fun y => fderiv ℝ (partials ds f) y i) x j =
      fderiv ℝ (fun y => fderiv ℝ (partials ds f) y j) x i
    rw [fderiv_clm_apply he (differentiableAt_const i),
        fderiv_clm_apply he (differentiableAt_const j)]
    simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add]
    exact hd.contDiffAt.isSymmSndFDerivAt (by simp) j i

private lemma axesPartials (hf : ContDiff ℝ ∞ f) {k : ℕ} (v : Fin k → V) :
    (fun x => iteratedFDeriv ℝ k f x v) = partials (List.ofFn v) f := by
  induction k with
  | zero => simp [partials,iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [List.ofFn_succ]
    funext x
    rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
      (hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast (WithTop.coe_lt_top k)) x),
      ih (Fin.tail v)]
    rfl
end

private abbrev Axis (c : Direction n) := Fin (Module.finrank ℝ (perp c) + 1)

private def coord (c : Direction n) (v : perp c × ℝ) : Axis c → ℝ :=
  Fin.cases v.2 (fun i => (stdOrthonormalBasis ℝ (perp c)).repr v.1 i)

private lemma reconstruct (c : Direction n) (v : perp c × ℝ) :
    ∑ j, coord c v j • chartAxis c j = v := by
  rw [Fin.sum_univ_succ]
  ext <;> simp [coord,chartAxis, Prod.fst_sum, Prod.snd_sum, OrthonormalBasis.sum_repr]

private lemma coordBound (c : Direction n) (v : perp c × ℝ) (i : Axis c) :
    ‖coord c v i‖ ≤ ‖v‖ := by
  cases i using Fin.cases with
  | zero => exact le_max_right ‖v.1‖ ‖v.2‖
  | succ i =>
    have h := PiLp.norm_apply_le ((stdOrthonormalBasis ℝ (perp c)).repr v.1) i
    rw [LinearIsometryEquiv.norm_map] at h
    exact h.trans (le_max_left ‖v.1‖ ‖v.2‖)

private lemma opBound (c : Direction n) {k : ℕ}
    (F : (perp c × ℝ) [×k]→L[ℝ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ b : Fin k → Axis c, ‖F (chartAxis c ∘ b)‖ ≤ B) :
    ‖F‖ ≤ Fintype.card (Fin k → Axis c) * B := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have eq := F.map_sum (α := fun _ => Axis c) (fun i j => coord c (m i) j • chartAxis c j)
  simp only [reconstruct] at eq
  rw [eq]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro b _
  rw [F.map_smul_univ (fun i => coord c (m i) (b i)) (fun i => chartAxis c (b i)),norm_smul,
    norm_prod,mul_comm]
  refine mul_le_mul (h b) ?_ (by positivity) hB
  gcongr with i
  exact coordBound c (m i) (b i)

private def piece (P : AngularPartition n ι) (i : ι) (g : Direction n → ℝ → ℂ) :=
  fun w p => (P.weight i w : ℂ) * g w p

private lemma smoothPiece (P : AngularPartition n ι) (i : ι) {g : Direction n → ℝ → ℂ}
    (hg : smoothHyperplaneData g) (c : Direction n) :
    ContDiff ℝ ∞ (hyperplaneChart (piece P i g) c) :=
  ((Complex.ofRealCLM.contDiff.comp (P.smooth i c)).comp contDiff_fst).mul (smoothChart hg c)

private lemma chartZero (c : Direction n) (x : perp c) (p : ℝ)
    (g : Direction n → ℝ → ℂ) (h : (angularParam c x,p) ∉ tsupport (Function.uncurry g))
    (k : ℕ) : iteratedFDeriv ℝ k (hyperplaneChart g c) (x,p) = 0 := by
  have ha : Continuous (angularParam c) := continuous_stereoInvFun (norm_eq_of_mem_sphere c)
  have hh : Continuous (fun z : perp c × ℝ => (angularParam c z.1,z.2)) :=
    (ha.comp continuous_fst).prodMk continuous_snd
  have hn : (x,p) ∉ tsupport (hyperplaneChart g c) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hh.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h)] with z hz
    exact hz
  exact image_eq_zero_of_notMem_tsupport (fun hz => hn (tsupport_iteratedFDeriv_subset k hz))

private lemma pieceSupport (P : AngularPartition n ι) (i : ι) (g : Direction n → ℝ → ℂ)
    {z : Direction n × ℝ} (h : z ∈ tsupport (Function.uncurry (piece P i g))) :
    z.1 ∈ tsupport (P.weight i) ∧ z ∈ tsupport (Function.uncurry g) := by
  have hsub : tsupport (Function.uncurry (piece P i g)) ⊆
      Prod.fst ⁻¹' tsupport (P.weight i) ∩ tsupport (Function.uncurry g) := by
    apply closure_minimal _ (((isClosed_tsupport _).preimage continuous_fst).inter (isClosed_tsupport _))
    intro y hy
    exact ⟨subset_closure (show P.weight i y.1 ≠ 0 from fun he =>
      hy (by simp [Function.uncurry,piece,he])),
      subset_closure (show g y.1 y.2 ≠ 0 from fun he =>
        hy (by simp [Function.uncurry,piece,he]))⟩
  exact hsub h

private lemma partZero (P : AngularPartition n ι) (i : ι) (g : Direction n → ℝ → ℂ)
    {k : ℕ} (b : Fin k → Axis (P.pole i)) {z : Direction n × ℝ}
    (hz : z ∉ tsupport (Function.uncurry (piece P i g))) :
    localizedPartial P g i b z = 0 := by
  unfold localizedPartial
  dsimp only
  split
  · rfl
  rename_i h
  let c := P.pole i
  let e := stereographic (norm_eq_of_mem_sphere c)
  have he : z.1 ∈ e.source := h
  have ho : (angularParam c (e z.1),z.2) ∉ tsupport (Function.uncurry (piece P i g)) := by
    change (e.symm (e z.1),z.2) ∉ _
    rwa [e.left_inv he]
  exact DFunLike.congr_fun (chartZero c _ _ _ ho k) _

private lemma partInt (P : AngularPartition n ι) (i : ι) {g : Direction n → ℝ → ℂ}
    (hg : smoothHyperplaneData g) (hc : uniformCompactHyperplane g)
    {k : ℕ} (b : Fin k → Axis (P.pole i)) :
    Integrable (fun z => ‖localizedPartial P g i b z‖^2) ((surfaceMeasure n).prod offsetVolume) := by
  haveI : IsFiniteMeasure (surfaceMeasure n) := by
    unfold surfaceMeasure euclideanVolume
    infer_instance
  haveI : IsLocallyFiniteMeasure offsetVolume := by unfold offsetVolume; infer_instance
  have hcont : Continuous (localizedPartial P g i b) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport (Function.uncurry (piece P i g))
    · let c := P.pole i
      let e := stereographic (norm_eq_of_mem_sphere c)
      have he : z.1 ∈ e.source := fun (h : z.1 = c) =>
        P.avoids i (Eq.mp (congrArg (· ∈ tsupport (P.weight i)) h) (pieceSupport P i g hz).1)
      have ha := (smoothPartials (smoothPiece P i hg c)
        (List.ofFn (chartAxis c ∘ b))).continuous
      rw [← axesPartials (smoothPiece P i hg c)] at ha
      apply (ha.continuousAt.comp (x := z)
        (((e.continuousAt he).comp continuousAt_fst).prodMk_nhds continuousAt_snd)).congr
      filter_upwards [continuousAt_fst.eventually (e.open_source.eventually_mem he)] with y hy
      simp only [localizedPartial,if_neg (show y.1 ≠ P.pole i from hy)]
      rfl
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [((isClosed_tsupport _).isOpen_compl.mem_nhds hz)] with y hy
      exact (partZero P i g b hy).symm
  apply (hcont.norm.pow 2).integrable_of_hasCompactSupport
  obtain ⟨r,_,hr⟩ := hc
  apply HasCompactSupport.intro (isCompact_univ.prod (isCompact_closedBall (0 : ℝ) r))
  intro z hz
  have h : r < |z.2| := by simpa [mem_closedBall,Real.norm_eq_abs] using hz
  have ho : z ∉ tsupport (Function.uncurry g) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact hr _ _ hy
  change ‖localizedPartial P g i b z‖^2 = 0
  rw [partZero P i g b (fun h => ho (pieceSupport P i g h).2)]
  simp

private def density (P : AngularPartition n ι) (M : ℕ) (g : Direction n → ℝ → ℂ)
    (z : Direction n × ℝ) : ℝ := by
  classical
  exact ∑ i : ι, ∑ k ∈ Finset.range (M+1),
    ∑ b : Fin k → Axis (P.pole i) with Monotone b, ‖localizedPartial P g i b z‖^2

private lemma denInt (P : AngularPartition n ι) (M : ℕ) {g : Direction n → ℝ → ℂ}
    (hg : smoothHyperplaneData g) (hc : uniformCompactHyperplane g) :
    Integrable (density P M g) ((surfaceMeasure n).prod offsetVolume) ∧
    Real.sqrt (∫ z, density P M g z ∂(surfaceMeasure n).prod offsetVolume) =
      mixedDataNorm P M g := by
  classical
  unfold density mixedDataNorm
  constructor
  · exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
      integrable_finsetSum _ (fun b _ => partInt P i hg hc b)))
  · congr 1
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
      integrable_finsetSum _ (fun b _ => partInt P i hg hc b)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun b _ => partInt P i hg hc b))]
    apply Finset.sum_congr rfl
    intro k _
    exact integral_finsetSum _ (fun b _ => partInt P i hg hc b)

private lemma jetControl (P : AngularPartition n ι) (i : ι) (M : ℕ)
    {g : Direction n → ℝ → ℂ} (hg : smoothHyperplaneData g) (z : Direction n × ℝ)
    (hz : z.1 ≠ P.pole i) (k : ℕ) (hk : k ≤ M) :
    ‖iteratedFDeriv ℝ k (hyperplaneChart (piece P i g) (P.pole i))
      (stereographic (norm_eq_of_mem_sphere (P.pole i)) z.1,z.2)‖ ≤
    Fintype.card (Fin k → Axis (P.pole i)) * Real.sqrt (density P M g z) := by
  classical
  apply opBound _ _ (Real.sqrt_nonneg _)
  intro b
  let c := P.pole i
  let v := chartAxis c ∘ b
  have hs := smoothPiece P i hg c
  have he := permPartials hs ((Tuple.sort b).ofFn_comp_perm v)
  rw [← axesPartials hs,← axesPartials hs] at he
  have hh : ‖localizedPartial P g i (b ∘ Tuple.sort b) z‖^2 ≤ density P M g z := by
    unfold density
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (show k < M+1 by omega)))
    exact Finset.single_le_sum (f := fun b => ‖localizedPartial P g i b z‖^2) (a := b ∘ Tuple.sort b) (fun _ _ => sq_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Tuple.monotone_sort b⟩)
  simp only [localizedPartial,if_neg hz] at hh
  have h := Real.le_sqrt_of_sq_le hh
  rw [← congrFun he (stereographic (norm_eq_of_mem_sphere c) z.1,z.2)]
  exact h

open private chain from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FrameIntegrals

private def transition (c d : Direction n) (z : perp c × ℝ) : perp d × ℝ :=
  (stereographic (norm_eq_of_mem_sphere d) (angularParam c z.1),z.2)

private lemma transitionSmooth (c d : Direction n) (x : perp c) (p : ℝ)
    (hne : angularParam c x ≠ d) : ContDiffAt ℝ ∞ (transition c d) (x,p) := by
  let w := angularParam c x
  have hin : innerSL ℝ d.val w.val ≠ 1 :=
    fun h => hne (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
      (norm_eq_of_mem_sphere d) (norm_eq_of_mem_sphere w)).mp h).symm)
  have ha : ContDiff ℝ ∞ (fun x => (angularParam c x).val) :=
    (contDiff_stereoInvFunAux (v := c.val)).comp (perp c).subtypeL.contDiff
  exact ((contDiffOn_stereoToFun (v := d.val)).contDiffAt
    ((isOpen_ne_fun (innerSL ℝ d.val).continuous continuous_const).mem_nhds hin)
    |>.comp (x,p) (ha.comp contDiff_fst).contDiffAt).prodMk contDiffAt_snd

private lemma transitionBound (c d : Direction n) (K : Set (perp c)) (hk : IsCompact K)
    (hd : ∀ x ∈ K, angularParam c x ≠ d) (M : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ K, ∀ p : ℝ, ∀ i : ℕ, 1 ≤ i → i ≤ M →
      ‖iteratedFDeriv ℝ i (transition c d) (x,p)‖ ≤ D^i := by
  let V := transition c d
  have bd (i : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i V (x,0)‖ ≤ C := by
    apply hk.exists_bound_of_continuousOn (f := fun x => iteratedFDeriv ℝ i V (x,0))
    intro x hx
    exact (((transitionSmooth c d x 0 (hd x hx)).continuousAt_iteratedFDeriv (by simp)).comp (f := fun z : perp c => (z,(0 : ℝ))) (x := x)
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  obtain ⟨D,hD,hb⟩ := uniform bd (fun _ _ _ h h' x hx => (h' x hx).trans h) M
  refine ⟨D,hD,fun x hx p i hi hi' => ?_⟩
  have he : (fun z => V (z + (0,p))) = V + fun _ => (0,p) := by
    funext z
    simp [V,transition]
  have he' := congrArg (fun f => iteratedFDeriv ℝ i f (x,0)) he
  rw [iteratedFDeriv_comp_add_right, iteratedFDeriv_add_apply
    ((transitionSmooth c d x 0 (hd x hx)).of_le (m := i) (by simp)) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega)] at he'
  simp only [Prod.mk_add_mk, add_zero, zero_add, Pi.zero_apply] at he'
  rw [he']
  exact (hb i hi' x hx).trans (le_self_pow₀ hD (by omega))

private lemma rechart (P : AngularPartition n ι) (i : ι) (M : ℕ) (c : Direction n)
    (K : Set (perp c)) (hk : IsCompact K) (k : ℕ) (hkM : k ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, smoothHyperplaneData g → ∀ x ∈ K, ∀ p : ℝ,
      ‖iteratedFDeriv ℝ k (hyperplaneChart (piece P i g) c) (x,p)‖ ≤
        C * Real.sqrt (density P M g (angularParam c x,p)) := by
  let d := P.pole i
  let e := stereographic (norm_eq_of_mem_sphere d)
  have ha : Continuous (angularParam c) := continuous_stereoInvFun (norm_eq_of_mem_sphere c)
  let S := K ∩ angularParam c ⁻¹' tsupport (P.weight i)
  have hS : IsCompact S := hk.inter_right ((isClosed_tsupport _).preimage ha)
  have hn : ∀ x ∈ S, angularParam c x ≠ d := by
    intro x hx h
    apply P.avoids i
    exact Eq.mp (congrArg (· ∈ tsupport (P.weight i)) h) hx.2
  obtain ⟨D,hD,hb⟩ := transitionBound c d S hS hn M
  obtain ⟨B,hB,hb'⟩ := uniform (P := fun j C => (Fintype.card (Fin j → Axis d) : ℝ) ≤ C)
    (fun j => ⟨_,le_rfl⟩) (fun _ _ _ h h' => h'.trans h) M
  refine ⟨k.factorial * B * D^k,by positivity,fun g hg x hx p => ?_⟩
  by_cases hs : x ∈ S
  · have he : angularParam c x ∈ e.source := hn x hs
    have eq : hyperplaneChart (piece P i g) c =ᶠ[𝓝 (x,p)]
        hyperplaneChart (piece P i g) d ∘ transition c d := by
      filter_upwards [(ha.comp continuous_fst).continuousAt.eventually (e.open_source.eventually_mem he)]
        with z hz
      change angularParam c z.1 ∈ e.source at hz
      change _ = piece P i g (e.symm (e (angularParam c z.1))) z.2
      rw [e.left_inv hz]
      rfl
    rw [(eq.iteratedFDeriv ℝ k).self_of_nhds]
    let r := Real.sqrt (density P M g (angularParam c x,p))
    have h := chain (n := k) (C := B*r) (M := D)
      (smoothPiece P i hg d).contDiffAt (transitionSmooth c d x p (hn x hs))
      (fun j hj => (jetControl P i M hg (angularParam c x,p) (hn x hs) j (hj.trans hkM)).trans
        (mul_le_mul_of_nonneg_right (hb' j (hj.trans hkM)) (Real.sqrt_nonneg _)))
      (fun j hj h' => hb x hs p j hj (h'.trans hkM))
    exact h.trans (by unfold r; exact le_of_eq (by ring))
  · have ho : (angularParam c x,p) ∉ tsupport (Function.uncurry (piece P i g)) :=
      fun h => hs ⟨hx,(pieceSupport P i g h).1⟩
    rw [chartZero _ _ _ _ ho,norm_zero]
    positivity

private lemma sumChart (Q : AngularPartition n ι) (M : ℕ) (c : Direction n)
    (K : Set (perp c)) (hk : IsCompact K) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, smoothHyperplaneData g → ∀ x ∈ K, ∀ p : ℝ, k ≤ M →
      ‖iteratedFDeriv ℝ k (hyperplaneChart g c) (x,p)‖ ≤
        C * Real.sqrt (density Q M g (angularParam c x,p)) := by
  classical
  by_cases h : k ≤ M
  · choose C hC hh using fun i => rechart Q i M c K hk k h
    refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i),fun g hg x hx p _ => ?_⟩
    have he : hyperplaneChart g c = ∑ i, hyperplaneChart (piece Q i g) c := by
      funext z
      simp only [Finset.sum_apply,hyperplaneChart,piece,← Finset.sum_mul,← Complex.ofReal_sum,
        Q.total,Complex.ofReal_one,one_mul]
    rw [he,iteratedFDeriv_sum_apply (fun i _ =>
      ((smoothPiece Q i hg c).of_le (m := k) (by simp)).contDiffAt),Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hh i g hg x hx p)
  · exact ⟨0,le_rfl,fun _ _ _ _ _ h' => (h h').elim⟩

variable {κ : Type} [Fintype κ]

private lemma localEstimate (P : AngularPartition n ι) (Q : AngularPartition n κ)
    (M : ℕ) (j : Idx P M) :
    ∃ C : ℝ, ∀ g, smoothHyperplaneData g → ∀ z,
      ‖part P j g z‖ ≤ C * Real.sqrt (density Q M g z) := by
  rcases j with ⟨i,k,b⟩
  let c := P.pole i
  let K := angularParam c ⁻¹' tsupport (P.weight i)
  have hk : IsCompact K := compactChart c (isClosed_tsupport _) (P.avoids i)
  let u := fun z : perp c × ℝ => (P.weight i (angularParam c z.1) : ℂ)
  have hu : ContDiff ℝ ∞ u := (Complex.ofRealCLM.contDiff.comp (P.smooth i c)).comp contDiff_fst
  have bd (l : ℕ) : ∃ D : ℝ, ∀ x ∈ K, ∀ p : ℝ, ‖iteratedFDeriv ℝ l u (x,p)‖ ≤ D := by
    obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn
      (f := fun x => iteratedFDeriv ℝ l u (x,0)) ((hu.continuous_iteratedFDeriv
        (by simp)).comp (continuous_id.prodMk continuous_const)).continuousOn
    refine ⟨D,fun x hx p => ?_⟩
    have e : (fun z : perp c × ℝ => u (z + (0,p))) = u := by ext; simp [u]
    have eq := congrArg (fun v => iteratedFDeriv ℝ l v (x,0)) e
    rw [iteratedFDeriv_comp_add_right] at eq
    simp only [Prod.mk_add_mk, add_zero, zero_add] at eq
    rw [eq]
    exact hD x hx
  choose D hD using bd
  choose C hC h using sumChart Q M c K hk
  let A := ∑ l ∈ Finset.range (k.val+1), (k.val.choose l : ℝ) * |D l| * C (k.val-l)
  let B := ∏ m, ‖chartAxis c (b m)‖
  refine ⟨|A| * B,fun g hg z => ?_⟩
  by_cases hz : z ∈ tsupport (Function.uncurry (piece P i g))
  · have hw := (pieceSupport P i g hz).1
    have hn : z.1 ≠ P.pole i := by
      intro he
      rw [he] at hw
      exact P.avoids i hw
    let e := stereographic (norm_eq_of_mem_sphere c)
    let x := e z.1
    have he : angularParam c x = z.1 := e.left_inv hn
    have hx : x ∈ K := by change angularParam c x ∈ tsupport (P.weight i); rwa [he]
    let r := Real.sqrt (density Q M g z)
    have hb : ‖iteratedFDeriv ℝ k.val (hyperplaneChart (piece P i g) c) (x,z.2)‖ ≤ A * r := by
      apply (norm_iteratedFDeriv_mul_le hu (smoothChart hg c) (x,z.2) (n := k.val) (by simp)).trans
      unfold A
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro l _
      rw [mul_assoc _ (C _) r]
      have hh := h (k.val-l) g hg x hx z.2 (by omega)
      rw [he, Prod.mk.eta] at hh
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hD l x hx z.2).trans (le_abs_self _))
        (by positivity)) hh (norm_nonneg _) (by positivity)
    simp only [part,localizedPartial,if_neg hn]
    have hb' := hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
    rw [mul_right_comm]
    exact ContinuousMultilinearMap.le_of_opNorm_le hb' (chartAxis c ∘ b)
  · change ‖localizedPartial P g i b z‖ ≤ _
    rw [partZero P i g b hz,norm_zero]
    unfold B
    positivity

theorem equivalent : Expected.equivalent := by
  intro n hn ι κ _ _ P Q M
  classical
  obtain ⟨C,hC,h⟩ := finiteBound
    (fun j : Idx P M => fun D : ℝ => ∀ g, smoothHyperplaneData g → ∀ z,
      ‖part P j g z‖ ≤ D * Real.sqrt (density Q M g z))
    (localEstimate P Q M) (fun j _ _ h h' g hg z =>
      (h' g hg z).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)))
  refine ⟨Real.sqrt (terms P M * C^2) + 1,by positivity,fun g hg hc => ?_⟩
  obtain ⟨hi,he⟩ := denInt Q M hg hc
  letI μ := (surfaceMeasure n).prod offsetVolume
  have hd : ∀ z, 0 ≤ density Q M g z := by intro z; unfold density; positivity
  have hb (j : Idx P M) : energy (part P j g) ≤ C^2 * ∫ z, density Q M g z ∂μ := by
    unfold energy
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hi.const_mul _)
    filter_upwards with z
    have hh := pow_le_pow_left₀ (norm_nonneg _) (h j g hg z) 2
    rwa [mul_pow, Real.sq_sqrt (hd z)] at hh
  apply (aggregate P M g hb).trans
  rw [← mul_assoc, Real.sqrt_mul' _ (integral_nonneg hd),← he]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)

end JointExpansions.AN16.InvisibleDecay
