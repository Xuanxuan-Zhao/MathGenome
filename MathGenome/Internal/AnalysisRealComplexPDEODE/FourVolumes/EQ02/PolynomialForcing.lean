import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.PolynomialForcing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Polynomial.Basic
open Polynomial
open scoped ContDiff
noncomputable section
namespace FourVolumes.EQ02.Resonance

theorem action : actionSpec := by
  intro L f
  have hd (j : ℕ) : ((D ^ j) f).val = iteratedDeriv j f.val := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, iteratedDeriv_succ, ← ih]
      rfl
  conv_lhs => rw [L.as_sum_support_C_mul_X_pow, map_sum, LinearMap.sum_apply]
  change smooth.subtype _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, ← hd]
  rfl

private theorem intertwine {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (A : Module.End ℂ V) (B : Module.End ℂ W)
    (T : V →ₗ[ℂ] W) (h : ∀ v, B (T v) = T (A v)) (p : ℂ[X]) (v : V) :
    aeval B p (T v) = T (aeval A p v) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact (T.map_smul a v).symm
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a) X, mul_assoc, map_mul (aeval B), map_mul (aeval A),
      aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply, ih, h]

private def E (z : ℂ) : Module.End ℂ smooth where
  toFun f := ⟨wave z f.val, by
    have hf : ContDiff ℝ ∞ f.val := f.property
    change ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (z * t) * f.val t)
    have hr : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.mul hr).cexp.mul hf⟩
  map_add' f g := by
    apply Subtype.ext
    funext t
    exact mul_add (Complex.exp (z * t)) (f.val t) (g.val t)
  map_smul' a f := by
    apply Subtype.ext
    funext t
    change Complex.exp (z * t) * (a * f.val t) = a * (Complex.exp (z * t) * f.val t)
    ring

private theorem shift (L : ℂ[X]) (z : ℂ) (f : smooth) :
    aeval D L (E z f) = E z (aeval D (L.comp (X + C z)) f) := by
  rw [aeval_comp, map_add, aeval_X, aeval_C]
  apply intertwine
  intro v
  apply Subtype.ext
  funext t
  have hv : ContDiff ℝ ∞ v.val := v.property
  have he : HasDerivAt (fun x : ℝ => Complex.exp (z * x)) (Complex.exp (z * t) * z) t := by
    simpa using ((hasDerivAt_id' (t : ℂ)).const_mul z).cexp.comp_ofReal
  change deriv (wave z v.val) t = Complex.exp (z * t) * (deriv v.val t + z * v.val t)
  refine (he.mul (hv.differentiable (by simp) t).hasDerivAt).deriv.trans ?_
  ring

private theorem factor (L : ℂ[X]) (hL : L.Monic) (z : ℂ) :
    ∃ R : ℂ[X], L.comp (X + C z) = X ^ L.rootMultiplicity z * R ∧ R.eval 0 ≠ 0 := by
  obtain ⟨Q, hQ, hn⟩ := L.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hL.ne_zero z
  refine ⟨Q.comp (X + C z), ?_, ?_⟩
  · conv_lhs => rw [hQ]
    simp [mul_comp, pow_comp, sub_comp]
  · simpa [eval_comp] using (show Q.eval z ≠ 0 from mt dvd_iff_isRoot.mpr hn)

theorem conjugation : conjugationSpec := by
  intro L hL _ z
  obtain ⟨R, hr, hn⟩ := factor L hL z
  refine ⟨R, hr, hn, fun f => ⟨E z f, rfl, ?_⟩⟩
  rw [shift, hr, map_mul, map_pow, aeval_X]
  rfl

private theorem op_le (R P : ℂ[X]) : (op R P).degree ≤ P.degree := by
  unfold op
  induction R using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    change (a • P).degree ≤ _
    exact degree_smul_le _ _
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact (degree_add_le _ _).trans (max_le hp hq)
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a) X, mul_assoc, map_mul,
      aeval_X, Module.End.mul_apply]
    exact degree_derivative_le.trans ih

private theorem op_degree (R : ℂ[X]) (hn : R.eval 0 ≠ 0) (P : ℂ[X]) :
    (op R P).degree = P.degree := by
  by_cases hp : P = 0
  · simp [hp]
  have ha : R.coeff 0 ≠ 0 := by simpa [coeff_zero_eq_eval_zero] using hn
  unfold op
  rw [← R.divX_mul_X_add, map_add, LinearMap.add_apply, map_mul, aeval_X,
    Module.End.mul_apply, aeval_C]
  change (op R.divX (derivative P) + R.coeff 0 • P).degree = _
  rw [smul_eq_C_mul, degree_add_eq_right_of_degree_lt, degree_C_mul ha]
  rw [degree_C_mul ha]
  exact (op_le _ _).trans_lt (degree_derivative_lt hp)

private theorem op_inj (R : ℂ[X]) (hn : R.eval 0 ≠ 0) : Function.Injective (op R) := by
  intro p q h
  apply sub_eq_zero.mp
  apply degree_eq_bot.mp
  rw [← op_degree R hn, map_sub, h, sub_self, degree_zero]

theorem filtration : filtrationSpec := by
  intro R hn d
  have h (P : ℂ[X]) (hp : P.degree ≤ d) := (op_le R P).trans hp
  refine ⟨h, ?_⟩
  let T := (op R).restrict (p := degreeLE ℂ d) (fun P hP =>
    mem_degreeLE.mpr (h P (mem_degreeLE.mp hP)))
  have : FiniteDimensional ℂ (degreeLE ℂ d) := by
    rw [← degreeLT_succ_eq_degreeLE]
    exact (degreeLTEquiv ℂ (d+1)).symm.finiteDimensional
  have hi : Function.Injective T := fun _ _ he =>
    Subtype.ext (op_inj R hn (congrArg Subtype.val he))
  intro P hp
  obtain ⟨H,hH⟩ := LinearMap.injective_iff_surjective.mp hi ⟨P, mem_degreeLE.mpr hp⟩
  have he : op R H.val = P := congrArg Subtype.val hH
  exact ⟨H.val, ⟨mem_degreeLE.mp H.property, he⟩, fun _ hf => op_inj R hn (hf.2.trans he.symm)⟩

private def poly : ℂ[X] →ₗ[ℂ] smooth where
  toFun P := ⟨fun t => P.eval (t : ℂ), by
    have hp : ContDiff ℂ ∞ (fun x : ℂ => P.eval x) := by
      simpa using (P.contDiff_aeval (𝕜 := ℂ) ∞)
    exact (hp.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff⟩
  map_add' P Q := by
    apply Subtype.ext
    funext t
    exact eval_add
  map_smul' a P := by
    apply Subtype.ext
    funext t
    exact eval_smul _ _ _

private def M (z : ℂ) := (E z).comp poly

private theorem mode_op (L : ℂ[X]) (z : ℂ) (P : ℂ[X]) :
    aeval D L (M z P) = M z (op (L.comp (X + C z)) P) := by
  unfold M
  rw [LinearMap.comp_apply, shift, LinearMap.comp_apply]
  congr 1
  apply intertwine
  intro Q
  apply Subtype.ext
  funext x
  exact (Q.hasDerivAt (x : ℂ)).comp_ofReal.deriv

private theorem integrate (m : ℕ) (H : ℂ[X]) :
    ∃ Q : ℂ[X], Q.degree ≤ H.degree ∧ derivative^[m] (Q * X ^ m) = H := by
  by_cases hh : H = 0
  · subst H
    refine ⟨0, le_rfl, ?_⟩
    rw [zero_mul, ← Module.End.pow_apply, map_zero]
  let d := H.natDegree + 1
  let a : Fin d → ℂ := fun i => H.coeff i / ((i.val + m).descFactorial m : ℂ)
  let Q := (degreeLTEquiv ℂ d).symm a
  have hq : Q.val.degree ≤ H.degree := by
    rw [degree_eq_natDegree hh]
    exact mem_degreeLE.mp (by rw [← degreeLT_succ_eq_degreeLE]; exact Q.property)
  refine ⟨Q.val, hq, ?_⟩
  ext i
  rw [coeff_iterate_derivative, coeff_mul_X_pow, nsmul_eq_mul]
  by_cases hi : i < d
  · have ha : Q.val.coeff i = a ⟨i,hi⟩ :=
      congrFun ((degreeLTEquiv ℂ d).apply_symm_apply a) ⟨i,hi⟩
    rw [ha]
    have hn : ((i + m).descFactorial m : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.le_add_left m i)).ne'
    exact mul_div_cancel₀ _ hn
  · have hi' : H.degree < (i : WithBot ℕ) := by
      rw [degree_eq_natDegree hh]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_le (le_of_not_gt hi))
    rw [coeff_eq_zero_of_degree_lt (hq.trans_lt hi'), coeff_eq_zero_of_degree_lt hi', mul_zero]

theorem forcing : forcingSpec := by
  intro L hL _ z P
  obtain ⟨R, hr, hn⟩ := factor L hL z
  obtain ⟨H, ⟨_, he⟩, _⟩ := (filtration R hn P.natDegree).2 P degree_le_natDegree
  obtain ⟨Q, hq, hint⟩ := integrate (L.rootMultiplicity z) H
  have hd : H.degree = P.degree := (op_degree R hn H).symm.trans (congrArg degree he)
  refine ⟨Q, M z (Q * X ^ L.rootMultiplicity z), hq.trans_eq hd, ?_, ?_⟩
  · funext t
    change Complex.exp (z * t) * eval (t : ℂ) (Q * X ^ L.rootMultiplicity z) = _
    rw [eval_mul, eval_pow, eval_X]
    ring
  · rw [mode_op, hr, mul_comm (X ^ _)]
    unfold op
    rw [map_mul (aeval (derivative (R := ℂ))), map_pow (aeval (derivative (R := ℂ))), aeval_X, Module.End.mul_apply, Module.End.pow_apply, hint]
    exact congrArg (fun p => (M z p).val) he

private theorem kill (L : ℂ[X]) (z : ℂ) (m : ℕ) (hd : (X - C z)^m ∣ L)
    (P : ℂ[X]) (hp : P.degree < m) : aeval D L (M z P) = 0 := by
  obtain ⟨R,rfl⟩ := hd
  rw [mode_op, mul_comm, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
  unfold op
  rw [map_mul, map_pow, aeval_X, Module.End.mul_apply, Module.End.pow_apply,
    iterate_derivative_eq_zero_of_degree_lt hp, map_zero, map_zero]

theorem homogeneous : homogeneousSpec := by
  intro L _ _ z j hj
  refine ⟨M z (X ^ j), rfl, kill L z _ (pow_rootMultiplicity_dvd L z) _ ?_⟩
  rw [degree_X_pow]
  exact WithBot.coe_lt_coe.mpr hj

private theorem local_zero (U : Set ℝ) (hu : IsOpen U) (f : smooth)
    (hf : ∀ t ∈ U, f.val t = 0) (A : ℂ[X]) :
    ∀ t ∈ U, (aeval D A f).val t = 0 := by
  induction A using Polynomial.induction_on with
  | C a =>
    intro t ht
    rw [aeval_C]
    change a * f.val t = 0
    rw [hf t ht, mul_zero]
  | add p q hp hq =>
    intro t ht
    rw [map_add, LinearMap.add_apply]
    exact (congrArg₂ (· + ·) (hp t ht) (hq t ht)).trans (zero_add _)
  | monomial n a ih =>
    intro t ht
    rw [pow_succ', ← mul_assoc, mul_comm (C a) X, mul_assoc, map_mul, aeval_X,
      Module.End.mul_apply]
    have he : (aeval D (C a * X ^ n) f).val =ᶠ[nhds t] (fun _ => (0 : ℂ)) :=
      Filter.eventuallyEq_of_mem (hu.mem_nhds ht) ih
    exact he.deriv_eq.trans (deriv_const _ _)

private theorem detect (U : Set ℝ) (hu : IsOpen U) (hU : U.Nonempty)
    (A : ℂ[X]) (z : ℂ) (ha : A.eval z ≠ 0) (P : ℂ[X])
    (h : ∀ t ∈ U, (aeval D A (M z P)).val t = 0) : P = 0 := by
  have hn : (A.comp (X + C z)).eval 0 ≠ 0 := by simpa [eval_comp] using ha
  apply op_inj _ hn
  rw [map_zero]
  apply eq_of_infinite_eval_eq
  obtain ⟨x,hx⟩ := hU
  apply ((infinite_of_mem_nhds x (hu.mem_nhds hx)).image Complex.ofReal_injective.injOn).mono
  rintro _ ⟨t,ht,rfl⟩
  specialize h t ht
  rw [mode_op] at h
  change Complex.exp (z * t) * _ = 0 at h
  rw [Set.mem_ofPred_eq, eval_zero]
  exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)

theorem independence : independenceSpec := by
  classical
  intro L _ _ I hI
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let Z := ↥L.roots.toFinset
  let m := fun z : Z => L.rootMultiplicity z.val
  let P := fun z : Z => (degreeLTEquiv ℂ (m z)).symm (fun j => c ⟨z,j⟩)
  let F := fun z : Z => M z.val (P z).val
  have hf : ∀ t ∈ interior I, (∑ z : Z, F z).val t = 0 := by
    intro t ht
    have he := congrFun hc ⟨t, interior_subset ht⟩
    rw [Fintype.sum_sigma] at he
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    change smooth.subtype (∑ z : Z, F z) t = 0
    rw [map_sum, Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro z _
    change Complex.exp (z.val * t) * (P z).val.eval (t : ℂ) = _
    rw [eval_eq_sum_degreeLTEquiv (P z).property, Finset.mul_sum]
    have hc' : degreeLTEquiv ℂ (m z) (P z) = fun j => c ⟨z,j⟩ :=
      LinearEquiv.apply_symm_apply _ _
    rw [hc']
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [mode, wave, eval_pow, eval_X]
    ring
  rintro ⟨z,j⟩
  let B := fun w : Z => (X - C w.val) ^ m w
  let A := ∏ w ∈ Finset.univ.erase z, B w
  have ha : A.eval z.val ≠ 0 := by
    unfold A
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro w hw
    unfold B
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he =>
      (Finset.mem_erase.mp hw).1 (Subtype.ext he.symm)))
  have hz : (P z).val = 0 := by
    apply detect _ isOpen_interior hI A z.val ha
    intro t ht
    have he := local_zero _ isOpen_interior _ hf A t ht
    rw [map_sum, Finset.sum_eq_single z] at he
    · exact he
    · intro w _ hw
      exact kill A w.val (m w) (Finset.dvd_prod_of_mem B
        (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)) _ (mem_degreeLT.mp (P w).property)
    · simp
  have he : degreeLTEquiv ℂ (m z) (P z) = fun j => c ⟨z,j⟩ :=
    LinearEquiv.apply_symm_apply _ _
  have hp : P z = 0 := Subtype.ext hz
  rw [hp, map_zero] at he
  exact congrFun he.symm j
end FourVolumes.EQ02.Resonance
