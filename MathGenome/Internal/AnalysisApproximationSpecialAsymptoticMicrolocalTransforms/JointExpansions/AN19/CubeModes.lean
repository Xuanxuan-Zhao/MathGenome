import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CubeEmbedding
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CubeModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open MeasureTheory Filter AN06.Fourier
open scoped Topology ContDiff ComplexConjugate
namespace JointExpansions.AN19.Spectral.CubeModes
open CubeEmbedding TorusEmbedding
variable {n : ℕ} {p : FormData n} {a b : Fin n → ℝ} {t : ℝ}

theorem mem (hb : IsCompact (closure p.region)) {f : E n → ℂ} (hf : Continuous f) :
    MemLp f 2 (cellMeasure p) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact ((hf.norm.pow 2).continuousOn.integrableOn_compact (μ := volume) hb).mono_set subset_closure

theorem lim (hm : MeasurableSet p.region) (hb : IsCompact (closure p.region))
    (u : Space p) (v : ℕ → Space p) (f : E n → ℂ) (g : ℕ → E n → ℂ) (D : ℝ)
    (hu : ∀ᵐ x ∂cellMeasure p, u x = f x)
    (hv : ∀ m, ∀ᵐ x ∂cellMeasure p, v m x = g m x)
    (hf : Continuous f)
    (h3 : ∀ m x, x ∈ p.region → ‖g m x‖ ≤ ‖f x‖ + D)
    (h4 : ∀ x ∈ p.region, ∀ᶠ m in atTop, g m x = f x) :
    Tendsto v atTop (𝓝 u) := by
  have : IsFiniteMeasure (cellMeasure p) :=
    ⟨by
      rw [cellMeasure, Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt (hb.measure_lt_top (μ := volume))⟩
  obtain ⟨K,hK⟩ := hb.exists_bound_of_continuousOn hf.continuousOn
  let w := fun m => v m - u
  have e (m) : ∀ᵐ x ∂cellMeasure p, w m x = g m x - f x := by
    filter_upwards [Lp.coeFn_sub (v m) u,hu,hv m] with x h h1 h2
    simpa [w,h1,h2] using h
  have H : Tendsto (fun m => inner ℂ (w m) (w m)) atTop (𝓝 (0 : ℂ)) := by
    simp only [L2.inner_def]
    rw [← integral_zero (G := ℂ) (μ := cellMeasure p)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (K + D + K)^2)
    · exact fun m => (L2.integrable_inner (𝕜 := ℂ) (w m) (w m)).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      filter_upwards [ae_restrict_mem (μ := euclideanVolume n) hm,e m] with x hx he
      rw [he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      have hk := hK x (subset_closure hx)
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add ((h3 m x hx).trans (add_le_add_left hk _)) hk)) _
    · filter_upwards [ae_restrict_mem (μ := euclideanVolume n) hm, ae_all_iff.mpr e] with x hx he
      exact tendsto_const_nhds.congr' ((h4 x hx).mono fun m h => by simp [he m,h])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def,inner_self_eq_norm_sq_to_K,w] using H.norm.sqrt

/-- Remove the face cutoffs successively, taking a limit in the full jet space at each step. -/
theorem approximate {ι : Type} [Fintype ι] (A : ι → E n → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (A i)) (hp : ∀ x, x ∈ p.region ↔ ∀ i, 0 < A i x)
    (hb : IsCompact (closure p.region)) {φ : E n → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hc : ∀ i j, Controlled (A i) j φ p.region)
    {u : Space p} {g : Grad p} (hu : ∀ᵐ x ∂cellMeasure p, u x = φ x)
    (hg : ∀ j, ∀ᵐ x ∂cellMeasure p, g j x = partialDeriv j φ x) :
    zeroBoundary p u g := by
  classical
  have hm : MeasurableSet p.region := by
    rw [show p.region = ⋂ i, {x | 0 < A i x} by ext; simp [hp]]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (ha i).continuous.measurable
  suffices ∀ s : Finset ι, ∀ f : E n → ℂ, ContDiff ℝ ∞ f →
      (∀ i j, Controlled (A i) j f p.region) →
      (∀ i, i ∉ s → tsupport f ⊆ {x | 0 < A i x}) →
      ∀ w : Jet p, (∀ᵐ x ∂cellMeasure p, w.1 x = f x) →
        (∀ j, ∀ᵐ x ∂cellMeasure p, w.2 j x = partialDeriv j f x) → zeroBoundary p w.1 w.2 from
    this Finset.univ φ hf hc (by simp) (u,g) hu hg
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f h1 _ h3 w hw hr
    have h : tsupport f ⊆ p.region := fun x hx => (hp x).mpr fun i => h3 i (by simp) hx
    exact subset_closure ⟨f,⟨h1,hb.of_isClosed_subset (isClosed_tsupport _) (h.trans subset_closure),h⟩,hw,hr⟩
  | @insert i s hi ih =>
    intro f h1 h2 h3 w hw hr
    let F (m : ℕ) := cutoff (A i) m • f
    have sm (m) : ContDiff ℝ ∞ (F m) := (cutoff_smooth (ha i) m).smul h1
    let U (m) := (mem hb (sm m).continuous).toLp _
    let G (m) (j) := (mem hb (partial_cont (sm m) j)).toLp _
    have hs (x) (hx : x ∈ p.region) := (hp x).mp hx i
    have ev (x) (hx : x ∈ p.region) : ∀ᶠ m in atTop, F m =ᶠ[𝓝 x] f :=
      (cutoff_eventually (ha i).continuous (hs x hx)).mono fun m he =>
        he.mono fun y hy => by simp [F,hy]
    have l : Tendsto U atTop (𝓝 w.1) :=
      lim hm hb _ _ f F 0 hw (fun _ => MemLp.coeFn_toLp _) h1.continuous
        (fun m x _ => by simpa [F] using cutoff_le (A i) m f x)
        (fun x hx => (ev x hx).mono fun _ he => he.eq_of_nhds)
    have r : Tendsto G atTop (𝓝 w.2) := by
      apply tendsto_pi_nhds.mpr
      intro j
      obtain ⟨D,hD⟩ := cutoff_bound (ha i) h1 (h2 i j) hs
      exact lim hm hb _ _ _ (fun m => partialDeriv j (F m)) D (hr j)
        (fun _ => MemLp.coeFn_toLp _) (partial_cont h1 j) hD
        (fun x hx => (ev x hx).mono fun _ he => by unfold partialDeriv; rw [he.fderiv_eq])
    apply isClosed_closure.mem_of_tendsto (l.prodMk_nhds r)
    refine Eventually.of_forall fun m => ih (F m) (sm m) ?_ ?_ (U m,G m)
      (mem hb (sm m).continuous).coeFn_toLp (fun j => (mem hb (partial_cont (sm m) j)).coeFn_toLp)
    · intro k j
      obtain ⟨C,hC,H⟩ := h2 k j
      exact ⟨C,hC,fun x hx => (mul_le_mul_of_nonneg_left
        (cutoff_le _ _ _ x) (norm_nonneg _)).trans (H x hx)⟩
    · intro k hk
      by_cases e : k = i
      · subst k
        exact (tsupport_smul_subset_left (cutoff (A i) m) f).trans (cutoff_support (ha i).continuous m)
      exact (tsupport_smul_subset_right (cutoff (A i) m) f).trans (h3 k (by simp [e,hk]))

theorem vanish_approx (hp : p.region = rect a b)
    {φ : E n → ℂ} (hf : ContDiff ℝ ∞ φ)
    (h0 : ∀ j (x : E n), x j = a j → φ x = 0)
    (h1 : ∀ j (x : E n), x j = b j → φ x = 0)
    {u : Space p} {g : Grad p} (hu : ∀ᵐ x ∂cellMeasure p, u x = φ x)
    (hg : ∀ j, ∀ᵐ x ∂cellMeasure p, g j x = partialDeriv j φ x) :
    zeroBoundary p u g := by
  let A (i : Fin n × Bool) (x : E n) := if i.2 then b i.1 - x i.1 else x i.1 - a i.1
  have hb : IsCompact (closure p.region) := hp.symm ▸ rect_compact a b
  refine approximate A ?_ ?_ hb hf ?_ hu hg
  · rintro ⟨i,d⟩
    cases d <;> simp [A] <;> fun_prop
  · intro x
    rw [hp]
    simp [rect,A,Prod.forall,Bool.forall_bool]
  · rintro ⟨i,d⟩ j
    let P : E n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    have he (x : E n) : ‖fderiv ℝ (A (i,d)) x (axis j)‖ = ‖axis j i‖ := by
      cases d
      · rw [show fderiv ℝ (A (i,false)) x = P from (P.hasFDerivAt.sub_const (a i)).fderiv]
        rfl
      · rw [show fderiv ℝ (A (i,true)) x = -P from (P.hasFDerivAt.const_sub (b i)).fderiv]
        simp [P]
    by_cases e : i = j
    · subst i
      cases d
      · obtain ⟨C,hC,H⟩ := face_bound hf hb j _ (h0 j)
        refine ⟨C,hC,fun x hx => ?_⟩
        have lt := ((show x ∈ rect a b from hp ▸ hx) j).1
        rw [he]; simpa [axis, A, abs_of_pos (sub_pos.mpr lt)] using H x hx
      · obtain ⟨C,hC,H⟩ := face_bound hf hb j _ (h1 j)
        refine ⟨C,hC,fun x hx => ?_⟩
        have lt := ((show x ∈ rect a b from hp ▸ hx) j).2
        rw [he]; simpa [axis, A, abs_of_neg (sub_neg.mpr lt)] using H x hx
    · exact ⟨0, le_rfl, fun x _ => by rw [he]; simp [axis,e]⟩

def trig (d : Bool) (x : ℝ) : ℂ := ((if d then Real.sin else Real.cos) x : ℝ)

def rest (a : Fin n → ℝ) (t : ℝ) (d : Bool) (k : Fin n → ℕ) (j : Fin n) (x : E n) :=
  ∏ i ∈ Finset.univ.erase j, trig d (Real.pi * k i / t * (x i - a i))

@[local fun_prop] theorem castSmooth : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
theorem smooth_mode' (a : Fin n → ℝ) (t : ℝ) (d : Bool) (k : Fin n → ℕ) :
    ContDiff ℝ ∞ (mode a t d k) := by
  unfold mode; cases d <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> fun_prop

theorem coord_diff {d : Bool} {k : Fin n → ℕ} {j : Fin n} {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : E n) {y : ℂ} (hy : HasDerivAt f y (x j)) :
    partialDeriv j (fun z => f (z j) * rest a t d k j z) x = y * rest a t d k j x := by
  have H : DifferentiableAt ℝ (fun z : E n => f (z j) * rest a t d k j z) x := by
    have h := hf.differentiable (by simp)
    cases d <;> simp only [rest,trig, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop
  unfold partialDeriv
  rw [← H.lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  change HasDerivAt (fun s : ℝ => f ((x + s • axis j) j) * rest a t d k j (x + s • axis j)) _ 0
  have e (s : ℝ) : rest a t d k j (x + s • axis j) = rest a t d k j x := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [axis,(Finset.mem_erase.mp hi).1]
  simp only [e, show ∀ s : ℝ, (x + s • axis j) j = x j + s by simp [axis]]
  simpa [Function.comp_def] using ((show HasDerivAt f y (x j + (0 : ℝ)) by simpa using hy).scomp
    (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (x j))).mul_const (rest a t d k j x)


def rate (d : Bool) (r : ℝ) : ℝ := if d then r else -r

theorem trig_deriv (d : Bool) (r c z : ℝ) :
    HasDerivAt (fun y => trig d (r * (y - c)))
      ((rate d r : ℂ) * trig (!d) (r * (z - c))) z := by
  have H := ((hasDerivAt_id' z).sub_const c).const_mul r
  cases d
  · simpa [trig,rate,mul_comm] using H.cos.ofReal_comp
  · simpa [trig,rate,mul_comm] using H.sin.ofReal_comp

variable {d : Bool} {k : Fin n → ℕ}

theorem factor (j : Fin n) : mode a t d k = fun x =>
    trig d (Real.pi * k j / t * (x j - a j)) * rest a t d k j x := by
  funext x
  exact (Finset.mul_prod_erase _ (fun i => trig d (Real.pi * k i / t * (x i - a i)))
    (Finset.mem_univ j)).symm

theorem first (j : Fin n) : partialDeriv j (mode a t d k) = fun x =>
    ((rate d (Real.pi * k j / t) : ℂ) * trig (!d) (Real.pi * k j / t * (x j - a j))) *
      rest a t d k j x := by
  rw [factor j]
  funext x
  exact coord_diff (by cases d <;> simp only [trig, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop) x (trig_deriv d _ _ _)

theorem second (j : Fin n) (x : E n) :
    partialDeriv j (partialDeriv j (mode a t d k)) x =
      -((Real.pi * k j / t : ℝ) : ℂ)^2 * mode a t d k x := by
  rw [first, factor j]
  let r := Real.pi * k j / t
  have H := (trig_deriv (!d) r (a j) (x j)).const_mul (rate d r : ℂ)
  rw [coord_diff (by cases d <;> simp only [trig, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop) x H]
  cases d <;> simp [r,rate] <;> ring

theorem first_smooth (j : Fin n) : ContDiff ℝ ∞ (partialDeriv j (mode a t d k)) := by
  rw [first]
  cases d <;> simp only [rest,trig, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

theorem edge (ht : 0 < t) {j : Fin n} {x : E n}
    (hx : x j = a j ∨ x j = a j + t) (m : ℕ) :
    trig true (Real.pi * m / t * (x j - a j)) = 0 := by
  rcases hx with h|h
  · simp [h,trig]
  rw [h,add_sub_cancel_left,div_mul_cancel₀ _ ht.ne',mul_comm]
  simp only [trig,ite_true,Real.sin_nat_mul_pi,Complex.ofReal_zero]

theorem real_mode (x : E n) : conj (mode a t d k x) = mode a t d k x := by
  simp only [mode,map_prod,Complex.conj_ofReal]

theorem real_first (j : Fin n) (x : E n) :
    conj (partialDeriv j (mode a t d k) x) = partialDeriv j (mode a t d k) x := by
  rw [first]
  simp only [rest,trig,map_prod,map_mul,Complex.conj_ofReal]

/-- Coordinate identities distinguish modes even within a repeated eigenspace. -/
theorem by_parts (ht : 0 < t) (hp : p.region = rect a (fun i => a i + t))
    (hd : p.bc = if d then .dirichlet else .neumann)
    {u : Space p} {g : Grad p} (hu : ∀ᵐ x ∂cellMeasure p, u x = mode a t d k x)
    (hg : ∀ j, ∀ᵐ x ∂cellMeasure p, g j x = partialDeriv j (mode a t d k) x)
    {w : Space p} {r : Grad p} (hw : formJet p w r) (j : Fin n) :
    inner ℂ (r j) (g j) = ((Real.pi * k j / t : ℝ) : ℂ)^2 * inner ℂ w u := by
  let S := {z : Jet p | inner ℂ (g j) (z.2 j) =
    ((Real.pi * k j / t : ℝ) : ℂ)^2 * inner ℂ u z.1}
  have aux (z : Jet p) (H : Identity z j (partialDeriv j (mode a t d k))) : z ∈ S := by
    change inner ℂ (g j) (z.2 j) = _
    rw [L2.inner_def,L2.inner_def,← integral_const_mul]
    refine Eq.trans (integral_congr_ae ?_) (H.trans ?_)
    · filter_upwards [hg j] with x h
      simp only [h,RCLike.inner_apply,real_first]
    · rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hu] with x h
      rw [second,h,RCLike.inner_apply,real_mode]
      ring
  have H : (w,r) ∈ S := by
    cases d
    · apply aux
      have h : (w,r) ∈ interiorGraph p := by
        intro φ hφ i
        exact hw.1 φ (by simpa [hd] using hφ) i
      apply test_rect hp h (first_smooth j)
      · intro x hx
        simp only [first,Bool.not_false,edge ht (Or.inl hx) (k j),mul_zero,zero_mul]
      · intro x hx
        simp only [first,Bool.not_false,edge ht (Or.inr hx) (k j),mul_zero,zero_mul]
    · have hc : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
      refine closure_minimal ?_ hc (hw.2 (by simpa using hd))
      rintro z ⟨φ,hφ,hz,hr⟩
      apply aux
      unfold Identity
      refine Eq.trans (integral_congr_ae ?_) ((parts hφ.1 (first_smooth (a := a) (t := t) (d := true) (k := k) j) (.inl hφ) j).trans ?_)
      · filter_upwards [hr j] with x h
        rw [h]
      · congr 1
        apply integral_congr_ae
        filter_upwards [hz] with x h
        rw [h]
  change inner ℂ (g j) (r j) = _ at H
  simpa only [inner_conj_symm,map_mul,map_pow,Complex.conj_ofReal] using
    congrArg (conj : ℂ → ℂ) H

theorem jet (ht : 0 < t) (hp : p.region = rect a (fun i => a i + t))
    (hd : p.bc = if d then .dirichlet else .neumann)
    {u : Space p} {g : Grad p} (hu : ∀ᵐ x ∂cellMeasure p, u x = mode a t d k x)
    (hg : ∀ j, ∀ᵐ x ∂cellMeasure p, g j x = partialDeriv j (mode a t d k) x) :
    formJet p u g := by
  have hf := smooth_mode' a t d k
  constructor
  · intro φ hφ j
    have h : interiorTest p φ := by cases d <;> simpa [hd] using hφ
    refine Eq.trans (integral_congr_ae ?_) ((parts hf h.1 (.inr h) j).trans ?_)
    · filter_upwards [hg j] with x hx
      rw [hx]
    · congr 1
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
  · intro h
    cases d
    · simp [hd] at h
    · apply vanish_approx hp hf _ _ hu hg
      · intro j x hx
        simp only [factor j,edge ht (Or.inl hx) (k j),zero_mul]
      · intro j x hx
        simp only [factor j,edge ht (Or.inr hx) (k j),zero_mul]

theorem ne_zero (ht : 0 < t) (hp : p.region = rect a (fun i => a i + t))
    (k : Index n d) {u : Space p} (hu : ∀ᵐ x ∂cellMeasure p, u x = mode a t d k.val x) :
    u ≠ 0 := by
  intro h
  subst u
  have ho : IsOpen p.region := by
    rw [hp, show rect a (fun i => a i + t) = ⋂ i, {x : E n | a i < x i ∧ x i < a i + t}
      by ext; simp [rect]]
    apply isOpen_iInter_of_finite
    intro i
    have h : Continuous (fun x : E n => x i) := by fun_prop
    exact (isOpen_lt (continuous_const (y := a i)) h).inter (isOpen_lt h (continuous_const (y := a i + t)))
  have he : mode a t d k.val =ᵐ[(volume : Measure (E n)).restrict p.region] (fun _ => 0) := by
    filter_upwards [hu,Lp.coeFn_zero ℂ 2 (cellMeasure p)] with x hx hz
    exact hx.symm.trans hz
  let x : E n := WithLp.toLp 2 fun i => a i + t / (4 * (k.val i + 1 : ℝ))
  have hx : x ∈ p.region := by
    rw [hp]
    intro i
    have h0 : (0 : ℝ) ≤ k.val i := by positivity
    simp only [x,lt_add_iff_pos_right,add_lt_add_iff_left]
    exact ⟨by positivity,div_lt_self ht (by linarith)⟩
  have hz := Measure.eqOn_open_of_ae_eq he ho (smooth_mode' a t d k.val).continuous.continuousOn
    continuous_const.continuousOn hx
  refine (Finset.prod_ne_zero_iff.mpr ?_) hz
  intro i _
  have h0 : (0 : ℝ) ≤ k.val i := by positivity
  have h1 : 0 ≤ Real.pi * k.val i / t * (x i - a i) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ((hp ▸ hx : x ∈ rect a (fun i => a i + t)) i).1.le)
  have h2 : Real.pi * k.val i / t * (x i - a i) < Real.pi / 2 := by
    simp only [x,add_sub_cancel_left]
    field_simp
    nlinarith [Real.pi_pos]
  apply Complex.ofReal_ne_zero.mpr
  split
  · rename_i hd
    have hk : (0 : ℝ) < k.val i := by exact_mod_cast k.property hd i
    apply (Real.sin_pos_of_pos_of_lt_pi _ (h2.trans (by linarith [Real.pi_pos]))).ne'
    simp only [x,add_sub_cancel_left]
    positivity
  · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h2⟩).ne'


def parity (d : Bool) (s : Fin 2) : ℂ := if s = 0 then 1 else if d then -1 else 1

def coeff (d : Bool) (z : ℤ) : ℂ :=
  if d then (if z < 0 then -2 else 2) * Complex.I else 2

theorem pair (ht : 0 < t) (d : Bool) (z : ℤ) (y : ℝ) :
    (∑ s : Fin 2, parity d s *
      Complex.exp (Complex.I * ↑(2 * Real.pi * z / (2*t) *
        (if s = 0 then y else 2*t-y)))) =
      coeff d z * trig d (Real.pi * z.natAbs / t * y) := by
  let w := Real.pi * z / t * y
  have h : 2 * Real.pi * z / (2*t) * y = w := by unfold w; ring
  have e : Complex.I * ↑(2 * Real.pi * z / (2*t) * (2*t-y)) =
      (z : ℂ) * (2 * ↑Real.pi * Complex.I) + (-(w : ℂ)) * Complex.I := by
    unfold w
    push_cast
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  rw [Fin.sum_univ_two]
  simp only [parity,ite_true,one_ne_zero,ite_false,h,e,Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I,one_mul]
  rw [mul_comm Complex.I,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  cases d
  · simp only [coeff,trig,Bool.false_eq_true,ite_false]
    have he : Real.cos (Real.pi * z.natAbs / t * y) = Real.cos w := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      rcases le_total z 0 with h|h
      · rw [abs_of_nonpos (by exact_mod_cast h : (z : ℝ) ≤ 0),mul_neg,neg_div,neg_mul,Real.cos_neg]
      · rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ z)]
    rw [he,Complex.ofReal_cos]
    ring
  · simp only [coeff,trig,ite_true,Nat.cast_natAbs,Int.cast_abs]
    split
    · rename_i hz
      rw [abs_of_neg (by exact_mod_cast hz : (z : ℝ) < 0),mul_neg,neg_div,neg_mul _ y,Real.sin_neg,
        Complex.ofReal_neg,Complex.ofReal_sin]
      unfold w
      ring
    · rename_i hz
      rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hz : (0 : ℝ) ≤ z),Complex.ofReal_sin]
      unfold w
      ring

def orientation (d : Bool) (s : Tiles n) : ℂ := ∏ i, parity d (s i)

theorem wave_sum (ht : 0 < t) (d : Bool) (z : Frequency n) (x : E n) :
    (∑ s : Tiles n, orientation d s * wave (2*t) z (unfoldTile a t s x)) =
      (∏ i, coeff d (z i)) * mode a t d (fun i => (z i).natAbs) x := by
  let F (i : Fin n) (s : Fin 2) := parity d s * Complex.exp (Complex.I *
    ↑(2 * Real.pi * z i / (2*t) * (if s = 0 then x i - a i else 2*t-(x i - a i))))
  calc
    _ = ∑ s : Tiles n, ∏ i, F i (s i) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [F,Finset.prod_mul_distrib,orientation,wave,Complex.ofReal_sum,Finset.mul_sum,
        Complex.exp_sum,Periodic.freq,tile_coord]
    _ = ∏ i, ∑ s, F i s := (Fintype.prod_sum F).symm
    _ = _ := by
      simp only [F,pair ht,Finset.prod_mul_distrib]
      rfl

/-- Reflect a vector orthogonal to all modes with the prescribed parity. Each Fourier
coefficient of the extension reduces to one mode integral or vanishes by oddness. -/
theorem dense (hn : 1 ≤ n) (ht : 0 < t) (hp : p.region = rect a (fun i => a i + t))
    (u : Index n d → Space p)
    (hu : ∀ k, ∀ᵐ x ∂cellMeasure p, u k x = mode a t d k.val x) :
    Dense (Submodule.span ℂ (Set.range u) : Set (Space p)) := by
  rw [dense_iff_closure_eq]
  change (↑(Submodule.span ℂ (Set.range u)).topologicalClosure : Set (Space p)) = _
  suffices H : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤ by rw [H]; rfl
  rw [Submodule.topologicalClosure_eq_top_iff,eq_bot_iff]
  intro w hw
  have van (k : Fin n → ℕ) : (∫ x, w x * mode a t d k x ∂cellMeasure p) = 0 := by
    by_cases h : d = true → ∀ i, 0 < k i
    · let l : Index n d := ⟨k,h⟩
      have H := (Submodule.mem_orthogonal _ _).mp hw (u l)
        (Submodule.subset_span (Set.mem_range_self l))
      rw [L2.inner_def] at H
      refine Eq.trans (integral_congr_ae ?_) H
      filter_upwards [hu l] with x hx
      rw [hx,RCLike.inner_apply,real_mode]
    · push Not at h
      obtain ⟨hd,i,hi⟩ := h
      have he : mode a t d k = 0 := by
        funext x
        rw [factor i]
        simp [hd,trig,Nat.eq_zero_of_le_zero hi]
      simp [he]
  let P := torus hn (2*t) 1 (by positivity) zero_lt_one (fun _ => 0) continuous_const
    (fun _ _ => rfl)
  obtain ⟨R,_,hR⟩ := reflectedSplit hn ht hp
  let W : Space P := R.symm (fun s => orientation d s • w)
  have zero (z : Frequency n) : (∫ x, W x * wave (2*t) z x ∂cellMeasure P) = 0 := by
    rw [hR W _ (wave_smooth _ _).continuous]
    have e (s) : ∀ᵐ x ∂cellMeasure p, R W s x = orientation d s * w x := by
      unfold W
      rw [LinearEquiv.apply_symm_apply]
      exact Lp.coeFn_smul _ _
    refine Eq.trans (integral_congr_ae (g := fun x =>
      (∏ i, coeff d (z i)) * (w x * mode a t d (fun i => (z i).natAbs) x)) ?_) ?_
    · filter_upwards [ae_all_iff.mpr e] with x hx
      rw [mul_left_comm,← wave_sum ht,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [hx]
      ring
    · rw [integral_const_mul,van,mul_zero]
  obtain ⟨B,⟨⟨c,_,hc⟩,_⟩,_⟩ := TorusEmbedding.embedding hn (2*t) 1 (by positivity)
    zero_lt_one (fun _ => 0) continuous_const (fun _ _ => rfl)
  have hW : W = 0 := by
    apply B.repr.injective
    ext1
    funext z
    simp only [HilbertBasis.repr_apply_apply,inner_zero_right,L2.inner_def]
    refine Eq.trans (integral_congr_ae (g := fun x => (c : ℂ) * (W x * wave (2*t) (-z) x)) ?_) ?_
    · filter_upwards [hc z] with x hx
      simp [hx,RCLike.inner_apply,wave_neg]
      ring
    · rw [integral_const_mul,zero,mul_zero]
  have he := congrArg (fun v => R v (0 : Tiles n)) hW
  simp [W,orientation,parity] at he
  exact he

theorem basis : Expected.basis := by
  intro n hn L h hL hh M hM c d v t a Q
  have ht : 0 < t := by unfold t; positivity
  have hp : Q.region = rect a (fun i => a i + t) := by
    ext x
    simp only [Q,cube,rect,a,t,Set.mem_ofPred_eq,add_mul,one_mul]
  have hd : Q.bc = if d then .dirichlet else .neumann := rfl
  have hb : IsCompact (closure Q.region) := hp.symm ▸ rect_compact _ _
  let u (k : Index n d) : Space Q :=
    (mem hb (smooth_mode' a t d k.val).continuous).toLp _
  let g (k : Index n d) : Grad Q := fun j =>
    (mem hb (partial_cont (smooth_mode' a t d k.val) j)).toLp _
  have hu (k : Index n d) : ∀ᵐ x ∂cellMeasure Q, u k x = mode a t d k.val x :=
    (mem hb (smooth_mode' a t d k.val).continuous).coeFn_toLp
  have hg (k : Index n d) (j) : ∀ᵐ x ∂cellMeasure Q, g k j x = partialDeriv j (mode a t d k.val) x :=
    (mem hb (partial_cont (smooth_mode' a t d k.val) j)).coeFn_toLp
  have hj (k) := jet ht hp hd (hu k) (hg k)
  refine ⟨u,hu,fun k => ne_zero ht hp k (hu k),?_,dense hn ht hp u hu,?_⟩
  · intro k l hkl
    obtain ⟨j,hj'⟩ : ∃ j, k.val j ≠ l.val j := by
      by_contra! h
      exact hkl (Subtype.ext (funext h))
    have H := by_parts ht hp hd (hu k) (hg k) (hj l) j
    have G := congrArg (conj : ℂ → ℂ) (by_parts ht hp hd (hu l) (hg l) (hj k) j)
    simp only [inner_conj_symm,map_mul,map_pow,Complex.conj_ofReal] at G
    apply (mul_eq_mul_right_iff.mp (H.symm.trans G)).resolve_left
    intro e
    apply hj'
    have e' : (Real.pi * k.val j / t)^2 = (Real.pi * l.val j / t)^2 := by
      exact_mod_cast e
    have e'' := (sq_eq_sq₀ (by positivity) (by positivity)).mp e'
    exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero ((div_left_inj' ht.ne').mp e'')
  · intro k
    refine ⟨g k,hj k,?_⟩
    intro w r hw
    have hv (x) : Q.potential x = v := rfl
    rw [pairing_eq _ _ _ _ (by
      simp only [hv]
      exact (L2.integrable_inner (𝕜 := ℂ) w (u k)).const_mul _)]
    simp only [by_parts ht hp hd (hu k) (hg k) hw,hv,integral_const_mul,← L2.inner_def,
      hermitian,inner_smul_right,← Finset.sum_mul,eigenvalue,show Q.h = h by rfl]
    push_cast
    simp only [mul_pow,div_eq_mul_inv,
      ← Finset.mul_sum,← Finset.sum_mul]
    ring

end JointExpansions.AN19.Spectral.CubeModes
