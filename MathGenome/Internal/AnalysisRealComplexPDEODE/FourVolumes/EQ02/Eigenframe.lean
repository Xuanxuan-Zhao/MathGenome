import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Eigenframe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
open Filter Set Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
noncomputable section
namespace FourVolumes.EQ02.Eigenframe
variable {n : ℕ}

private lemma kernel (A P : Mat n) (μ : Vec n) (hp : IsUnit P)
    (hm : Function.Injective μ) (ha : A * P = P * diagonal μ)
    (H : Mat n) (c : Vec n)
    (he : A * H - (H * diagonal μ + P * diagonal c) = 0)
    (hd : diag (P⁻¹ * H) = 0) : H = 0 ∧ c = 0 := by
  have hi : P⁻¹ * P = 1 := nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hp)
  have hj : P * P⁻¹ = 1 := mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hp)
  have hA : P⁻¹ * A = diagonal μ * P⁻¹ := by
    calc
      _ = P⁻¹ * (A * P) * P⁻¹ := by rw [mul_assoc, mul_assoc, hj, mul_one]
      _ = _ := by rw [ha, ← mul_assoc, hi, one_mul]
  have h := congrArg (P⁻¹ * ·) (sub_eq_zero.mp he)
  simp only [mul_add, ← mul_assoc, hi, one_mul, hA] at h
  rw [mul_assoc] at h
  have hc : c = 0 := by
    funext i
    have e := congrArg (fun B : Mat n => B i i) h
    have d : (P⁻¹ * H) i i = 0 := congrFun hd i
    simpa [mul_diagonal, diagonal_mul, d, eq_comm] using e
  have hz : P⁻¹ * H = 0 := by
    ext i j
    by_cases e : i = j
    · subst j
      exact congrFun hd i
    have b := congrArg (fun B : Mat n => B i j) h
    simp only [Matrix.add_apply, diagonal_apply_ne _ e, add_zero, diagonal_mul, mul_diagonal] at b
    rw [mul_comm _ (μ j)] at b
    exact (mul_eq_zero.mp (show (μ i - μ j) * (P⁻¹ * H) i j = 0 by
      rw [sub_mul, b, sub_self])).resolve_left (sub_ne_zero.mpr (hm.ne e))
  exact ⟨by simpa [← mul_assoc, hj] using congrArg (P * ·) hz, hc⟩

private lemma solve {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : E × F → F) (p : F) (hf : ContDiff ℝ ω f)
    (hk : ∀ (h : F), HasDerivAt (fun t : ℝ => f (0, p + t • h)) 0 0 → h = 0) :
    ∃ g : E → F, g 0 = p ∧ ContDiffAt ℝ ω g 0 ∧ ∀ᶠ x in 𝓝 0, f (x,g x) = f (0,p) := by
  let := FiniteDimensional.complete ℝ E
  let := FiniteDimensional.complete ℝ F
  have d := hf.contDiffAt (x := ((0 : E),p))
  let D := fderiv ℝ f (0,p) ∘L ContinuousLinearMap.inr ℝ E F
  have hinj : Function.Injective D.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    apply hk
    have l : HasDerivAt (fun t : ℝ => ((0 : E),p + t • h)) (0,h) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (0 : E)).prodMk
        (((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add p)
    have df : HasFDerivAt f (fderiv ℝ f (0,p)) (0,p + (0 : ℝ) • h) := by
      simpa using (d.differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ f (0,p) (0,h) = 0 at hh
    rw [← hh]
    exact df.comp_hasDerivAt 0 l
  have inv : D.IsInvertible :=
    ⟨(LinearEquiv.ofBijective D.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, rfl⟩
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨_, d.implicitFunction_apply_self pn inv, d.contDiffAt_implicitFunction pn inv,
    d.eventually_apply_implicitFunction pn inv⟩

private def dg : Mat n →L[ℝ] Vec n := (diagLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
private def dl : Vec n →L[ℝ] Mat n := (diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap

private def eqn (A P : Mat n) (x : Mat n × Mat n × Vec n) : Mat n × Vec n :=
  ((A + x.1) * x.2.1 - x.2.1 * dl x.2.2, dg (P⁻¹ * x.2.1))

private lemma smooth (A P : Mat n) : ContDiff ℝ ω (eqn A P) := by
  unfold eqn
  fun_prop

private lemma line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p h : E) :
    HasDerivAt (fun t : ℝ => p + t • h) h 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add p

private lemma regular (A P : Mat n) (μ : Vec n) (hp : IsUnit P)
    (hm : Function.Injective μ) (ha : A * P = P * diagonal μ)
    (h : Mat n × Vec n)
    (hz : HasDerivAt (fun t : ℝ => eqn A P (0, (P,μ) + t • h)) 0 0) : h = 0 := by
  obtain ⟨H,c⟩ := h
  have d := line P H
  have e := (dl (n := n)).hasFDerivAt.comp_hasDerivAt 0 (line μ c)
  have b := (dg (n := n)).hasFDerivAt.comp_hasDerivAt 0 (d.const_mul P⁻¹)
  have v := ((d.const_mul (A + 0)).sub (d.mul e)).prodMk b
  have q := v.unique hz
  simp only [Function.comp_apply, zero_smul, add_zero, Prod.mk_eq_zero] at q
  exact Prod.ext (kernel A P μ hp hm ha H c q.1 q.2).1
    (kernel A P μ hp hm ha H c q.1 q.2).2

private lemma localBound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiffAt ℝ ω f 0) :
    ∀ᶠ x in 𝓝 0, derivativeNorm f x ≤ derivativeNorm f 0 + 1 := by
  exact ((hf.continuousAt_fderiv (by simp)).norm.eventually
    (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h

private lemma chain {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {V : ℝ → E} {t C : ℝ}
    (hf : ContDiffAt ℝ ∞ f (V t)) (hv : ContDiffAt ℝ 1 V t)
    (hb : derivativeNorm f (V t) ≤ C) :
    ‖deriv (f ∘ V) t‖ ≤ C * ‖deriv V t‖ := by
  rw [((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hv.differentiableAt (by simp)).hasDerivAt).deriv]
  exact ((fderiv ℝ f (V t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

private lemma inverseBound (P : Mat n) (hp : IsUnit P) :
    ∀ᶠ Q in 𝓝 P, IsUnit Q ∧ ‖Q⁻¹‖ ≤ ‖P⁻¹‖ + 1 := by
  have det : P.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det P).mp hp)
  have inv : ContinuousAt Inv.inv P := continuousAt_matrix_inv P (by
    simp only [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ det)
  have d : ContinuousAt (fun Q : Mat n => Q.det) P := continuous_id.matrix_det.continuousAt
  filter_upwards [d.eventually_ne det, inv.norm.eventually (gt_mem_nhds (lt_add_one _))]
    with Q h k
  exact ⟨(isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr h), le_of_lt k⟩

private lemma eigenEquation (A P : Mat n) (μ : Vec n)
    (he : ∀ j, Module.End.HasEigenvector (Matrix.toLin' A) (μ j) (P.col j)) :
    A * P = P * diagonal μ := by
  ext i j
  rw [mul_diagonal, mul_comm]
  exact congrFun (he j).apply_eq_smul i

theorem exists_frame : statement := by
  intro n A P μ hm he
  have hp : IsUnit P := linearIndependent_col_iff_isUnit.mp
    (Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) μ hm P.col he)
  have ha := eigenEquation A P μ he
  obtain ⟨g, g0, hg, eq⟩ := solve (eqn A P) (P, μ) (smooth A P) (regular A P μ hp hm ha)
  let S := fun W => (g W).1
  let L := fun W => (g W).2
  have s0 : S 0 = P := congrArg Prod.fst g0
  have l0 : L 0 = μ := congrArg Prod.snd g0
  have ts : Tendsto S (𝓝 0) (𝓝 P) := s0 ▸ hg.fst.continuousAt.tendsto
  have tl : Tendsto L (𝓝 0) (𝓝 μ) := l0 ▸ hg.snd.continuousAt.tendsto
  let C := max 1 (max (‖P⁻¹‖ + 1) (max (derivativeNorm S 0 + 1) (derivativeNorm L 0 + 1)))
  have ci : ‖P⁻¹‖ + 1 ≤ C := le_max_of_le_right (le_max_left _ _)
  have cs : derivativeNorm S 0 + 1 ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have cl : derivativeNorm L 0 + 1 ≤ C :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨hp, S, L, C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), s0, l0, ?_⟩
  suffices h : ∀ᶠ W in 𝓝 (0 : Mat n),
        ContDiffAt ℝ ∞ S W ∧ ContDiffAt ℝ ∞ L W ∧
        (A + W) * S W = S W * diagonal (L W) ∧
        diag (P⁻¹ * S W) = 1 ∧ IsUnit (S W) ∧
        ‖(S W)⁻¹‖ ≤ C ∧ derivativeNorm S W ≤ C ∧ derivativeNorm L W ≤ C by
    refine ⟨h, ?_⟩
    intro a V hv ht
    refine ⟨ts.comp ht, tl.comp ht, ?_⟩
    filter_upwards [ht.eventually h, eventually_gt_atTop a] with t hW hat
    obtain ⟨ds, dl', e, _, u, b, k, _⟩ := hW
    have dv := hv.contDiffAt (Ici_mem_nhds hat)
    exact ⟨(ds.of_le (by simp)).comp t dv, (dl'.of_le (by simp)).comp t dv,
      u, b, e, chain ds dv k⟩
  filter_upwards [hg.eventually (by simp), eq, ts.eventually (inverseBound P hp),
    localBound S hg.fst, localBound L hg.snd] with W hw ew iw sw lw
  refine ⟨hw.fst.of_le (by simp), hw.snd.of_le (by simp), ?_, ?_, iw.1,
    iw.2.trans ci, sw.trans cs, lw.trans cl⟩
  · apply sub_eq_zero.mp
    have e : (A + W) * S W - S W * diagonal (L W) = (A + 0) * P - P * diagonal μ :=
      congrArg Prod.fst ew
    rw [e, add_zero, ha, sub_self]
  · have e : diag (P⁻¹ * S W) = diag (P⁻¹ * P) := congrArg Prod.snd ew
    rw [e, nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hp), diag_one]

end FourVolumes.EQ02.Eigenframe
