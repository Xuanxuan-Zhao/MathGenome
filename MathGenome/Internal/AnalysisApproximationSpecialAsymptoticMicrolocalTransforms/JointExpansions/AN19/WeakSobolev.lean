import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeakSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory P102.Specs.U3.TemperedFourier
open scoped FourierTransform
namespace JointExpansions.AN19.WeakSobolev
open SobolevCore
open private W W_apply w cancel synth transform recover member inj coord coord_eq norm_eq pos R from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private pullCLE pull_ae from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
variable {n : ℕ}

private def T (k : ℕ) (u : Tempered n) : Tempered n :=
  (fourierDual u).comp (W k)

private lemma repr (k : ℕ) (u : Tempered n) (g : Hilbert n) :
    T k u = R n g ↔ synth k g = u := by
  have hc (s : ℝ) (φ : SchwartzTests n) : W (-s) (W s φ) = φ := by
    ext x
    rw [W_apply, W_apply, ← mul_assoc, cancel, one_mul]
  constructor
  · intro h
    apply Function.LeftInverse.injective (f := @fourierDual n) (g := @inverseFourierDual n)
      (fun v => ((TemperedTransform.dual n).2.2 v).1)
    ext φ
    rw [transform, ← h]
    change fourierDual u (W k (W (-(k : ℝ)) φ)) = _
    rw [show W (n := n) k (W (-(k : ℝ)) φ) = φ by simpa using hc (-(k : ℝ)) φ]
  · rintro rfl
    ext φ
    change fourierDual (synth k g) (W k φ) = _
    rw [transform, hc]
    rfl

private def M (c : ℂ) : Option (Fin n) → SchwartzTests n → SchwartzTests n
  | none, φ => W (-1) φ
  | some j, φ => c • W (-1) (P102.U3.coordinateMul j φ)

private def m (c : ℂ) : Option (Fin n) → E n → ℂ
  | none, x => (rho x : ℂ)⁻¹
  | some j, x => c * (rho x : ℂ)⁻¹ * x j

private lemma M_apply (c : ℂ) (i : Option (Fin n)) (φ : SchwartzTests n) (x : E n) :
    M c i φ x = m c i x * φ x := by
  cases i <;> simp [M, m, W_apply, w, Real.rpow_neg_one, P102.U3.coordinateMul_apply,
    mul_assoc]

open Complex (I)
private lemma down (k : ℕ) (u : Tempered n) (i : Option (Fin n)) (φ : SchwartzTests n) :
    T k (step i u) φ = T (k+1) u (M I i φ) := by
  have hh (x : E n) : w ((k+1 : ℕ) : ℝ) x * (rho x : ℂ)⁻¹ = w k x := by
    have hp : 0 < rho x := by unfold rho; positivity
    simp [w, Real.rpow_add hp, hp.ne']
  cases i with
  | none =>
    change fourierDual u (W k φ) = fourierDual u (W _ _)
    apply congrArg (fourierDual u)
    ext x
    rw [W_apply, W_apply, M_apply, m, ← mul_assoc, hh]
  | some j =>
    change fourierDual (derivative_value j u) (W k φ) = fourierDual u (W _ _)
    rw [show fourierDual (derivative_value j u) = I • multiply_value j (fourierDual u)
      from (TemperedTransform.identities [j] u).1]
    change I • fourierDual u (P102.U3.coordinateMul j (W k φ)) = _
    rw [← map_smul]
    apply congrArg (fourierDual u)
    ext x
    simp only [smul_apply, smul_eq_mul, P102.U3.coordinateMul_apply,
      W_apply, M_apply, m]
    rw [← hh]
    ring

private lemma reconstruct (φ : SchwartzTests n) :
    ∑ i : Option (Fin n), M I i (M (-I) i φ) = φ := by
  ext x
  have hp : 0 < rho x := by unfold rho; positivity
  have he : (rho x : ℂ)^2 = 1 + ∑ j : Fin n, (x j : ℂ)^2 := by
    have h : rho x ^ 2 = 1 + ∑ j : Fin n, (x j)^2 := by
      rw [rho, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    exact_mod_cast h
  rw [sum_apply, Fintype.sum_option]
  simp only [M_apply, m]
  have aux (j : Fin n) :
      I * (rho x : ℂ)⁻¹ * x j * (-I * (rho x : ℂ)⁻¹ * x j * φ x) =
      (x j : ℂ)^2 * ((rho x : ℂ)⁻¹ ^ 2 * φ x) := by
    ring_nf
    simp [Complex.I_sq]
  simp_rw [aux]
  rw [← Finset.sum_mul, show (∑ j, (x j : ℂ)^2) = (rho x : ℂ)^2 - 1 by rw [he]; ring]
  have hn : (rho x : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

private lemma contract (c : ℂ) (hc : ‖c‖ = 1) (i : Option (Fin n)) (g : Hilbert n) :
    ∃ f : Hilbert n, ‖f‖ ≤ ‖g‖ ∧ ∀ φ : SchwartzTests n, R n f φ = R n g (M c i φ) := by
  have hp (x : E n) : 0 < rho x := by unfold rho; positivity
  have hm : Continuous (m c i) := by
    have hr : Continuous (fun x : E n => (rho x : ℂ)⁻¹) :=
      Continuous.inv₀ (by unfold rho; fun_prop) (fun x => by exact_mod_cast (hp x).ne')
    cases i
    · exact hr
    · exact (continuous_const.mul hr).mul (by fun_prop)
  have hb (x : E n) : ‖m c i x‖ ≤ 1 := by
    have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)
    change rho x ^ 2 = _ at h
    cases i with
    | none =>
      rw [m, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hp x).le]
      exact inv_le_one_of_one_le₀ (by nlinarith [hp x, sq_nonneg ‖x‖])
    | some j =>
      rw [m, norm_mul, norm_mul, hc, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hp x).le, Complex.norm_real, inv_mul_le_iff₀ (hp x), mul_one]
      exact (PiLp.norm_apply_le x j).trans (by nlinarith [hp x])
  have hl (x : E n) : ‖m c i x * g x‖ ≤ ‖g x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  have hf : MemLp (fun x => m c i x * g x) 2 volume :=
    (Lp.memLp g).of_le (hm.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable) (Filter.Eventually.of_forall hl)
  refine ⟨hf.toLp _, Lp.norm_le_norm_of_ae_le ?_, fun φ => ?_⟩
  · filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    exact hl x
  · rw [R, Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    simp only [hx, M_apply, smul_eq_mul]
    ring

private def U (n : ℕ) : Hilbert n ≃L[ℂ] Hilbert n :=
  (Lp.fourierTransformₗᵢ (E n) ℂ).toContinuousLinearEquiv.trans (pullCLE n)

private lemma base (f : Hilbert n) : T 0 (regularLp_value f) = R n (U n f) := by
  obtain ⟨_,g,_,hg,_,he,_⟩ := TemperedTransform.l2 f
  have hu : U n f = g := by
    apply Lp.ext
    exact (pull_ae (inv_ne_zero (by positivity : (0:ℝ) < 2 * Real.pi).ne') (𝓕 f)).trans hg.symm
  rw [hu]
  ext φ
  change fourierDual (regularLp_value f) (W (↑(0:ℕ)) φ) = _
  rw [he, show W (↑(0:ℕ)) φ = φ by ext x; simp [W_apply,w]]
  rfl

private lemma forward (k : ℕ) (u : Tempered n) (g : Hilbert n)
    (h : T k u = R n g) : ∃ r, weakSum k u r := by
  induction k generalizing u g with
  | zero =>
    let f := (U n).symm g
    have e := base f
    rw [show U n f = g from (U n).apply_symm_apply g] at e
    exact ⟨‖f‖, by rw [weakSum]; exact ⟨f, ((repr _ _ _).mp h).symm.trans
      ((repr _ _ _).mp e), rfl⟩⟩
  | succ k ih =>
    have aux (i : Option (Fin n)) : ∃ r, weakSum k (step i u) r := by
      obtain ⟨f,_,hf⟩ := contract I Complex.norm_I i g
      apply ih _ f
      ext φ
      rw [down, h]
      exact (hf φ).symm
    choose a ha using aux
    exact ⟨∑ i, a i, by rw [weakSum]; exact ⟨a,ha,rfl⟩⟩

private lemma combine (k : ℕ) (u : Tempered n) (g : Option (Fin n) → Hilbert n)
    (h : ∀ i, T k (step i u) = R n (g i)) :
    ∃ f : Hilbert n, T (k+1) u = R n f ∧ ‖f‖ ≤ ∑ i, ‖g i‖ ∧ ∀ i, ‖g i‖ ≤ ‖f‖ := by
  choose a ha ea using fun i => contract (-I) (by simp) i (g i)
  let f := ∑ i, a i
  have he : T (k+1) u = R n f := by
    ext φ
    have eq := congrArg (T (k+1) u) (reconstruct φ)
    rw [map_sum] at eq
    let L : Hilbert n →ₗ[ℂ] ℂ := {
      toFun := fun b => R n b φ
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro c x; rw [map_smul]; rfl }
    change T (k+1) u φ = L (∑ i, a i)
    rw [← eq, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    refine Eq.trans ?_ (ea i φ).symm
    exact ((down k u i (M (-I) i φ)).symm.trans (congrArg (fun t : Tempered n => t (M (-I) i φ)) (h i)))
  refine ⟨f, he, (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ha i), ?_⟩
  intro i
  obtain ⟨b,hb,eb⟩ := contract I Complex.norm_I i f
  have ht : T k (step i u) = R n b := by
    ext φ
    rw [down, he]
    exact (eb φ).symm
  have e : g i = b := inj k (((repr _ _ _).mp (h i)).trans ((repr _ _ _).mp ht).symm)
  rwa [e]

private lemma backward (n k : ℕ) : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ (u : Tempered n) (r : ℝ), weakSum k u r →
      ∃ g : Hilbert n, T k u = R n g ∧ ‖g‖ ≤ A * r ∧ r ≤ B * ‖g‖ := by
  induction k with
  | zero =>
    refine ⟨‖(U n).toContinuousLinearMap‖ + 1, ‖(U n).symm.toContinuousLinearMap‖ + 1,
      by positivity, by positivity, ?_⟩
    intro u r hr
    rw [weakSum] at hr
    obtain ⟨f,rfl,rfl⟩ := hr
    refine ⟨U n f, base f, ?_, ?_⟩
    · exact ((U n).toContinuousLinearMap.le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · calc
        ‖f‖ = ‖(U n).symm (U n f)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
        _ ≤ _ := ((U n).symm.toContinuousLinearMap.le_opNorm (U n f)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  | succ k ih =>
    obtain ⟨A,B,hA,hB,h⟩ := ih
    refine ⟨A, (n+1 : ℝ) * B, hA, by positivity, ?_⟩
    intro u r hr
    rw [weakSum] at hr
    obtain ⟨a,ha,rfl⟩ := hr
    choose g hg hl hu using fun i => h _ _ (ha i)
    obtain ⟨f,hf,hs,hi⟩ := combine k u g hg
    refine ⟨f,hf,?_,?_⟩
    · rw [Finset.mul_sum]
      exact hs.trans (Finset.sum_le_sum fun i _ => hl i)
    · calc
        _ ≤ ∑ _i : Option (Fin n), B * ‖f‖ := Finset.sum_le_sum fun i _ =>
          (hu i).trans (mul_le_mul_of_nonneg_left (hi i) hB.le)
        _ = _ := by simp [mul_assoc]

private lemma normalized (k : ℕ) (u : SobolevSpace n k) (g : Hilbert n)
    (h : T k u.val = R n g) : sobolevNorm u = factor n * ‖g‖ := by
  obtain ⟨f,hf⟩ := u.property
  have e : (hf.1.toLp _ : Hilbert n) = g :=
    inj k ((recover hf).trans ((repr _ _ _).mp h).symm)
  rw [norm_eq, coord_eq (u := u) hf, e]
  exact (norm_smul (factor n) g).trans (by rw [Real.norm_of_nonneg (pos n).le])

theorem equivalence : Expected.equivalence := by
  intro n k
  obtain ⟨A,B,hA,hB,h⟩ := backward n k
  have hp := pos n
  refine ⟨factor n * A, B / factor n, by positivity, by positivity, fun u => ⟨⟨?_,?_⟩,?_⟩⟩
  · rintro ⟨f,hf⟩
    exact forward k u (hf.1.toLp _) ((repr _ _ _).mpr (recover hf))
  · rintro ⟨r,hr⟩
    obtain ⟨g,hg,_⟩ := h u r hr
    rw [← (repr _ _ _).mp hg]
    exact member k g
  · intro hu r hr
    obtain ⟨g,hg,hl,hr'⟩ := h u r hr
    rw [normalized k ⟨u,hu⟩ g hg, mul_assoc, ← mul_assoc (B / factor n),
      div_mul_cancel₀ _ hp.ne']
    exact ⟨mul_le_mul_of_nonneg_left hl hp.le, hr'⟩

end JointExpansions.AN19.WeakSobolev
