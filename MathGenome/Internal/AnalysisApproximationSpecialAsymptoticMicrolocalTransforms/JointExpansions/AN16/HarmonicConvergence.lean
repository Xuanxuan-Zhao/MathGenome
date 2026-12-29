import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HarmonicConvergence
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.HarmonicBasis
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.PSeries
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter JointExpansions.AN19
open scoped ContDiff Topology
namespace JointExpansions.AN16
open SphereCalculus
open private spin spin_frame expand_vec e from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SphereCalculus
namespace HarmonicConvergence

variable {d : ℕ} {U K : Set (E d)}
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

def Normal {X : Type} (s : Set X) (a : ℕ → X → B) :=
  ∃ b : ℕ → ℝ, Summable b ∧ ∀ l x, x ∈ s → ‖a l x‖ ≤ b l

omit [NormedSpace ℝ B] [CompleteSpace B] in
lemma normalSum {X ι : Type} (s : Set X) (t : Finset ι) (a : ι → ℕ → X → B)
    (h : ∀ i, Normal s (a i)) :
    Normal s (fun l x => ∑ i ∈ t, a i l x) := by
  unfold Normal at h
  choose b hb hle using h
  refine ⟨fun l => ∑ i ∈ t, b i l, summable_sum fun i _ => hb i, fun l x hx =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hle i l x hx)⟩

def Bounds (U : Set (E d)) (a : ℕ → E d → B) :=
  ∀ k : ℕ, ∀ K ⊆ U, IsCompact K → Normal K (fun l => iteratedFDeriv ℝ k (a l))

lemma diffSum (ho : IsOpen U) (a : ℕ → E d → B) (A : E d → B)
    (ha : ∀ l, ContDiffOn ℝ ∞ (a l) U) (hb : Bounds U a)
    (hs : ∀ x ∈ U, HasSum (fun l => a l x) (A x)) (x) (hx : x ∈ U) :
    DifferentiableAt ℝ A x ∧ HasSum (fun l => fderiv ℝ (a l) x) (fderiv ℝ A x) := by
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨b,hb',hle⟩ := hb 1 _ hrU (isCompact_closedBall x r)
  have hd (l) (y) (hy : y ∈ Metric.ball x r) : ‖fderiv ℝ (a l) y‖ ≤ b l := by
    simpa using hle l y (Metric.ball_subset_closedBall hy)
  have h := hasFDerivAt_of_tendstoUniformlyOn (g := A) (f := fun t : Finset ℕ => fun y => ∑ i ∈ t, a i y) Metric.isOpen_ball
    (tendstoUniformlyOn_tsum hb' hd)
    (fun (t : Finset ℕ) y hy => HasFDerivAt.fun_sum (u := t) fun i _ =>
      (((ha i).differentiableOn (by simp)).differentiableAt
        (ho.mem_nhds (hrU (Metric.ball_subset_closedBall hy)))).hasFDerivAt)
    (fun y hy => (hs y (hrU (Metric.ball_subset_closedBall hy))))
    (Metric.mem_ball_self hr)
  exact ⟨h.differentiableAt, by rw [h.fderiv]; exact (Summable.of_norm_bounded hb' (fun l => hd l x (Metric.mem_ball_self hr))).hasSum⟩

lemma smoothSum (ho : IsOpen U) (a : ℕ → E d → B) (A : E d → B)
    (ha : ∀ l, ContDiffOn ℝ ∞ (a l) U) (hb : Bounds U a)
    (hs : ∀ x ∈ U, HasSum (fun l => a l x) (A x)) (k : ℕ) :
    ContDiffOn ℝ k A U ∧ ∀ x ∈ U, HasSum (fun l => iteratedFDeriv ℝ k (a l) x)
      (iteratedFDeriv ℝ k A x) := by
  induction k generalizing B with
  | zero =>
    have hd := diffSum ho a A ha hb hs
    simp only [Nat.cast_zero, contDiffOn_zero, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ⟨fun x hx => (hd x hx).1.continuousAt.continuousWithinAt, fun x hx =>
      (continuousMultilinearCurryFin0 ℝ (E d) B).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (hs x hx)⟩
  | succ k ih =>
    have hd := diffSum ho a A ha hb hs
    have hb' : Bounds U (fun l => fderiv ℝ (a l)) := by
      intro n K hK hc
      obtain ⟨b,hb',hle⟩ := hb (n+1) K hK hc
      exact ⟨b,hb',fun l x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hle l x hx⟩
    have h := ih (fun l => fderiv ℝ (a l)) (fderiv ℝ A)
      (fun l => (ha l).fderiv_of_isOpen ho (by simp)) hb' (fun x hx => (hd x hx).2)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨⟨fun x hx => (hd x hx).1.differentiableWithinAt, by simp, h.1⟩, fun x hx => ?_⟩
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ k (E d) B).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (h.2 x hx)

lemma frame (x : Direction 3) (v : E 3) (hv : inner ℝ x.val v = 0) :
    ∑ j, inner ℝ (spin j x.val) v • spin j x.val = v := by
  have aux (w : E 3) : inner ℝ w v = ∑ i, v i * w i := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp_rw [aux, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, spin_frame, smul_sub, ← mul_smul]
  rw [Finset.sum_sub_distrib, expand_vec, ← Finset.sum_smul, ← aux, hv, zero_smul, sub_zero]

def coeff (p : E d → E 3) (j : Fin 3) (x : E d) : E d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((innerSL ℝ (spin j (p x))).comp (fderiv ℝ p x))

lemma coeffSmooth (ho : IsOpen U) {p : E d → E 3} (hp : ContDiffOn ℝ ∞ p U) (j : Fin 3) :
    ContDiffOn ℝ ∞ (coeff p j) U := by
  let L : E 3 →ₗ[ℝ] E 3 :=
    { toFun := spin j
      map_add' := by intros; simp [spin]
      map_smul' := by intros; simp [spin] }
  have hl := L.toContinuousLinearMap.contDiff.comp_contDiffOn hp
  exact contDiffOn_const.clm_comp (((innerSL ℝ).contDiff.comp_contDiffOn hl).clm_comp
    (hp.fderiv_of_isOpen ho (by simp)))

lemma expandDiff (ho : IsOpen U) {p : E d → E 3} (hp : ContDiffOn ℝ ∞ p U)
    (hn : ∀ x ∈ U, ‖p x‖ = 1) {g : Direction 3 → ℂ}
    (hg : ContDiffOn ℝ ∞ (radialExtension g) {0}ᶜ) (x) (hx : x ∈ U) :
    fderiv ℝ (radialExtension g ∘ p) x =
      ∑ j, radialExtension (rotationDeriv j g) (p x) • coeff p j x := by
  let z : Direction 3 := ⟨p x, mem_sphere_zero_iff_norm.mpr (hn x hx)⟩
  have dp := (hp.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx)
  have dg := (hg.differentiableOn (by simp)).differentiableAt
    (isOpen_compl_singleton.mem_nhds (show p x ≠ 0 from norm_ne_zero_iff.mp (by rw [hn x hx]; norm_num)))
  ext1 v
  have he : (fun y => inner ℝ (p y) (p y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simp [hn y hy]
  have ht := congrArg (fun L : E d →L[ℝ] ℝ => L v) (he.fderiv_eq (𝕜 := ℝ))
  simp only [fderiv_inner_apply ℝ dp dp, fderiv_const_apply, zero_apply] at ht
  rw [real_inner_comm (p x)] at ht
  have hv : inner ℝ z.val (fderiv ℝ p x v) = 0 := by change inner ℝ (p x) _ = 0; linarith
  rw [fderiv_comp x dg dp, ContinuousLinearMap.comp_apply, ← frame z _ hv, map_sum,
    sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, show p x = z.val from rfl, radial_val]
  change _ = rotationDeriv j g z * ↑(inner ℝ (spin j z.val) (fderiv ℝ p x v))
  rw [Complex.real_smul, mul_comm]
  rfl

lemma normalSmul (ho : IsOpen U) (hK : K ⊆ U) (hc : IsCompact K)
    (a : ℕ → E d → ℂ) (c : E d → E d →L[ℝ] ℂ)
    (ha : ∀ l, ContDiffOn ℝ ∞ (a l) U) (hs : ContDiffOn ℝ ∞ c U)
    (n : ℕ) (hb : ∀ i ≤ n, Normal K (fun l => iteratedFDeriv ℝ i (a l))) :
    Normal K (fun l => iteratedFDeriv ℝ n (fun y => a l y • c y)) := by
  unfold Normal at hb
  choose! b hsum hle using hb
  have hbound (i : ℕ) := hc.exists_bound_of_continuousOn
    ((hs.continuousOn_iteratedFDerivWithin (m := n-i) (by simp) ho.uniqueDiffOn).mono hK)
  choose C hC using hbound
  refine ⟨fun l => ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * b i l * C i,
    summable_sum fun i hi => ((hsum i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).mul_left
      (n.choose i : ℝ)).mul_right _, fun l x hx => ?_⟩
  dsimp only
  rw [← iteratedFDerivWithin_of_isOpen n ho (hK hx)]
  refine (norm_iteratedFDerivWithin_smul_le (ha l) hs ho.uniqueDiffOn (hK hx)
    (by simp : (n : WithTop ℕ∞) ≤ ∞)).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [iteratedFDerivWithin_of_isOpen i ho (hK hx)]
  have hi' := hle i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) l x hx
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi' (by positivity)) (hC i x hx)
    (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans hi'))

abbrev rot (js : List (Fin 3)) (g : Direction 3 → ℂ) := js.foldr rotationDeriv g

lemma rotSmooth {g : Direction 3 → ℂ} (hg : ContDiffOn ℝ ∞ (radialExtension g) {0}ᶜ)
    (js : List (Fin 3)) : ContDiffOn ℝ ∞ (radialExtension (rot js g)) {0}ᶜ := by
  induction js with
  | nil => exact hg
  | cons j js ih => exact rotation_smooth j _ ih

variable {f : ℕ → Direction 3 → ℂ}

lemma unitBounds (ho : IsOpen U) {p : E d → E 3} (hp : ContDiffOn ℝ ∞ p U)
    (hn : ∀ x ∈ U, ‖p x‖ = 1)
    (hf : ∀ l, ContDiffOn ℝ ∞ (radialExtension (f l)) {0}ᶜ)
    (hb : ∀ js, Normal univ (fun l => rot js (f l))) (js : List (Fin 3)) :
    Bounds U (fun l => radialExtension (rot js (f l)) ∘ p) := by
  have hm : MapsTo p U {0}ᶜ := fun x hx => norm_ne_zero_iff.mp (by rw [hn x hx]; norm_num)
  let a := fun js l => radialExtension (rot js (f l)) ∘ p
  have ha (w) (l) : ContDiffOn ℝ ∞ (a w l) U := (rotSmooth (hf l) w).comp hp hm
  intro n K hK hc
  induction n using Nat.strong_induction_on generalizing js with
  | h n ih =>
    cases n with
    | zero =>
      obtain ⟨b,hb',hle⟩ := hb js
      refine ⟨b,hb',fun l x hx => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      let z : Direction 3 := ⟨p x, mem_sphere_zero_iff_norm.mpr (hn x (hK hx))⟩
      change ‖radialExtension (rot js (f l)) z.val‖ ≤ b l
      rw [radial_val]
      exact hle l z trivial
    | succ n =>
      let t := fun j l y => a (j :: js) l y • coeff p j y
      have ht (j l) : ContDiffOn ℝ ∞ (t j l) U :=
        (ha (j :: js) l).smul (coeffSmooth ho hp j)
      obtain ⟨b,hs,hle⟩ := normalSum K Finset.univ
        (fun j l => iteratedFDeriv ℝ n (t j l)) (fun j =>
          normalSmul ho hK hc _ _ (ha (j :: js)) (coeffSmooth ho hp j) n
            (fun i hi => ih i (Nat.lt_succ_of_le hi) (j :: js)))
      refine ⟨b,hs,fun l x hx => ?_⟩
      have he : fderiv ℝ (a js l) =ᶠ[𝓝 x] fun y => ∑ j, t j l y := by
        filter_upwards [ho.mem_nhds (hK hx)] with y hy
        exact expandDiff ho hp hn (rotSmooth (hf l) js) y hy
      change ‖iteratedFDeriv ℝ (n+1) (a js l) x‖ ≤ b l
      rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ n).self_of_nhds,
        iteratedFDeriv_fun_sum_apply (f := fun j => t j l)
          (fun j _ => ((ht j l).of_le (by simp)).contDiffAt (ho.mem_nhds (hK hx)))]
      exact hle l x hx

lemma chartBounds (ho : IsOpen U) {q : E d → E 3} (hq : ContDiffOn ℝ ∞ q U)
    (hn : ∀ x ∈ U, q x ≠ 0)
    (hf : ∀ l, ContDiffOn ℝ ∞ (radialExtension (f l)) {0}ᶜ)
    (hb : ∀ js, Normal univ (fun l => rot js (f l))) (js : List (Fin 3)) :
    Bounds U (fun l => radialExtension (rot js (f l)) ∘ q) := by
  let p := NormedSpace.normalize ∘ q
  have hp : ContDiffOn ℝ ∞ p U := (hq.norm ℝ hn |>.inv fun x hx =>
    norm_ne_zero_iff.mpr (hn x hx)).smul hq
  have he (g : Direction 3 → ℂ) : radialExtension g ∘ q = radialExtension g ∘ p := by
    funext x
    by_cases h : q x = 0
    · simp [p,h]
    let z : Direction 3 := ⟨p x, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize h)⟩
    change radialExtension g (q x) = radialExtension g z.val
    rw [radial_val, radialExtension, dite_eq_left h]
    rfl
  simp_rw [he]
  exact unitBounds ho hp (fun x hx => NormedSpace.norm_normalize (hn x hx)) hf hb js

lemma radialHasSum {F : Direction 3 → ℂ} (hs : ∀ x, HasSum (fun l => f l x) (F x))
    (x : E 3) (hx : x ≠ 0) :
    HasSum (fun l => radialExtension (f l) x) (radialExtension F x) := by
  simp only [radialExtension, dite_eq_left hx]
  exact hs _

lemma rotationSum {F : Direction 3 → ℂ} (hs : ∀ x, HasSum (fun l => f l x) (F x))
    (hf : ∀ l, ContDiffOn ℝ ∞ (radialExtension (f l)) {0}ᶜ)
    (hb : ∀ js, Normal univ (fun l => rot js (f l))) (js : List (Fin 3)) :
    ∀ x, HasSum (fun l => rot js (f l) x) (rot js F x) := by
  induction js with
  | nil => exact hs
  | cons j js ih =>
    intro x
    have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.property]; norm_num)
    have h := diffSum (U := {0}ᶜ) isOpen_compl_singleton
      (fun l => radialExtension (rot js (f l))) (radialExtension (rot js F))
      (fun l => rotSmooth (hf l) js)
      (chartBounds isOpen_compl_singleton (q := id) contDiffOn_id (fun _ h => h) hf hb js)
      (fun y hy => radialHasSum (f := fun l => rot js (f l)) ih y hy) x.val hx
    exact (ContinuousLinearMap.apply ℝ ℂ (rotationField j x)).hasSum h.2

lemma rapidNormal (u : ℕ → SphereL2) (hf : ∀ l, f l ∈ sphericalHarmonics l)
    (hu : ∀ l, ⇑(u l) =ᵐ[sphereAreaProb] f l)
    (hr : ∀ N : ℕ, ∃ C : ℝ, ∀ l : ℕ, ((l : ℝ) + 1)^N * ‖u l‖ ≤ C)
    (js : List (Fin 3)) : Normal univ (fun l => rot js (f l)) := by
  obtain ⟨C,hC⟩ := hr (js.length + 1 + 2)
  have h : Summable (fun l : ℕ => (((l : ℝ) + 1)^2)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  refine ⟨_, h.mul_left C, fun l x _ => (HarmonicBasis.estimate l _ (hf l) _ (hu l) js x).trans ?_⟩
  have h1 : Real.sqrt (2*(l : ℝ)+1) ≤ l+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h2 : Real.sqrt ((l : ℝ)*(l+1)) ≤ l+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  calc
    _ ≤ ((l : ℝ)+1) * (l+1 : ℝ)^js.length * ‖u l‖ := by gcongr
    _ ≤ C * (((l : ℝ)+1)^2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      convert hC l using 1
      rw [pow_add, pow_succ]
      ring

end HarmonicConvergence

open HarmonicConvergence

theorem harmonicConvergence : Expected.harmonicConvergence := by
  intro f u hf hu hr
  have hb := rapidNormal u hf hu hr
  have hs (l) := harmonic_smooth l _ (hf l)
  let a : ℕ → C(Direction 3, ℂ) := fun l => ⟨f l, HarmonicBasis.cont (hf l)⟩
  have ha : Summable a := by
    obtain ⟨b,hb',hle⟩ := hb []
    exact .of_norm_bounded hb'.abs fun l => (ContinuousMap.norm_le _ (abs_nonneg (b l))).mpr
      fun x => (hle l x trivial).trans (le_abs_self _)
  let F := ∑' l, a l
  have hF (x : Direction 3) : HasSum (fun l => f l x) (F x) :=
    (ContinuousMap.evalCLM ℂ x).hasSum ha.hasSum
  let _ : IsProbabilityMeasure sphereAreaProb := SphereCalculus.area.2
  let T : C(Direction 3, ℂ) →L[ℂ] SphereL2 := ContinuousMap.toLp 2 sphereAreaProb ℂ
  have he : u = fun l => T (a l) := by
    funext l
    exact Lp.ext ((hu l).trans (ContinuousMap.coeFn_toLp (μ := sphereAreaProb)
      (p := 2) (𝕜 := ℂ) (a l)).symm)
  refine ⟨F, T F, he.symm ▸ T.hasSum ha.hasSum, ContinuousMap.coeFn_toLp (μ := sphereAreaProb)
    (p := 2) (𝕜 := ℂ) F, ?_, ?_, ?_⟩
  · apply contDiffOn_infty.mpr
    intro k
    exact (smoothSum (U := {0}ᶜ) isOpen_compl_singleton (fun l => radialExtension (f l))
      (radialExtension F) hs
      (chartBounds isOpen_compl_singleton (q := id) contDiffOn_id (fun _ h => h) hs hb [])
      (fun x hx => radialHasSum hF x hx) k).1
  · intro js
    obtain ⟨b,hb',hle⟩ := hb js
    exact ⟨⟨b,hb',fun l x => hle l x trivial⟩, rotationSum hF hs hb js⟩
  · intro d q U ho hq hn k
    have hc : Bounds U (fun l => radialExtension (f l) ∘ q) := chartBounds ho hq hn hs hb []
    exact ⟨hc k, (smoothSum ho _ (radialExtension F ∘ q)
      (fun l => (hs l).comp hq hn) hc (fun x hx => radialHasSum hF _ (hn x hx)) k).2⟩

end JointExpansions.AN16
