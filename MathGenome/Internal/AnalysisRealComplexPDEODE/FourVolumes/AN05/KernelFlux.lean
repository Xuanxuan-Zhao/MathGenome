import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.GCongr
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.KernelFlux
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FormCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace FourVolumes.AN05.KernelFlux
open FormCalculus
variable {n : ℕ}

def Q (w : Cn n) : ℂ := ∑ j, w j * conj (w j)

lemma length_sq (w : Cn n) : euclideanLength w ^ 2 = ∑ j, ‖w j‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma qeq (w : Cn n) : Q w = (euclideanLength w : ℂ)^2 := by
  rw [← Complex.ofReal_pow, length_sq]
  simp [Q, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma length_bound (w : Cn n) : ‖w‖ ≤ euclideanLength w := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro j
  exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun k => ‖w k‖^2)
    (fun k _ => sq_nonneg _) (mem_univ j))

lemma length_pos {w : Cn n} (h : w ≠ 0) : 0 < euclideanLength w :=
  lt_of_lt_of_le (norm_pos_iff.mpr h) (length_bound w)

lemma sigma_pos (hn : 0 < n) : 0 < bmSigma n := by
  let : NeZero n := ⟨hn.ne'⟩
  unfold bmSigma bmAngular
  exact ENNReal.toReal_pos ((Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)).ne') (measure_ne_top _ _)

lemma expand (z x : Cn n) (A B : Finset (Fin n)) :
    bmKernel z A B x =
    ∑ j, 2 * signedZBar j (volumeForm n) A B * conj ((x-z) j) /
      ((bmSigma n : ℂ) * Q (x-z)^n) := by
  simp only [bmKernel, complexContract, formContract,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_mul, Complex.conj_I,
    mul_sum, ← sum_add_distrib, ← sum_div, qeq, pow_mul, euclideanDist]
  congr 1
  apply sum_congr rfl
  intro j _
  ring_nf
  simp [Complex.I_sq]
  ring

theorem bmDegree : Expected.bmDegree := by
  intro n _ z A B h
  by_contra bad
  apply h
  funext x
  change bmKernel z A B x = 0
  rw [expand]
  apply sum_eq_zero
  intro j _
  suffices signedZBar j (volumeForm n) A B = 0 by simp [this]
  by_cases hj : j ∈ B
  · simp [signedZBar, hj]
  have no : ¬ (A = univ ∧ insert j B = univ) := by
    rintro ⟨rfl, e⟩
    have eq := congrArg Finset.card e
    rw [card_insert_of_notMem hj, card_univ, Fintype.card_fin] at eq
    exact bad ⟨by simp, by omega⟩
  simp [signedZBar, hj, volumeForm, basisForm, no]

lemma erasedZ (hn : 0 < n) (z : Cn n) (A B : Finset (Fin n)) (j : Fin n) :
    bmKernel z (A.erase j) B = 0 := by
  by_contra h
  have e := (bmDegree hn z _ _ h).1
  have eq : A.erase j = univ := eq_univ_of_card _ (by simpa using e)
  exact notMem_erase j A (by rw [eq]; simp)

lemma erasedBar (z : Cn n) (A B : Finset (Fin n)) (j : Fin n) (hj : j ∈ B) :
    bmKernel z A (B.erase j) = fun x =>
      2 * (((-1 : ℂ)^A.card * rankSign j B) * volumeForm n A B) * conj ((x-z) j) /
        ((bmSigma n : ℂ) * Q (x-z)^n) := by
  funext x
  rw [expand, sum_eq_single j]
  · simp only [signedZBar, notMem_erase, ite_false, insert_erase hj, pow_add,
      smul_eq_mul, rankSign, filter_erase, erase_eq_of_notMem, mem_filter, lt_self_iff_false, and_false, not_false_eq_true]
  · intro k _ hk
    have ne : insert k (B.erase j) ≠ univ := by
      intro e
      have h : j ∈ insert k (B.erase j) := by rw [e]; simp
      simp [Ne.symm hk] at h
    simp [signedZBar, volumeForm, basisForm, ne]
  · simp

theorem bmMass : Expected.bmMass := by
  intro n hn r hr
  have hs := sigma_pos hn
  rw [integral_const, smul_eq_mul]
  change bmSigma n * _ = _
  field_simp

lemma vol_zero (A B : Finset (Fin n)) {j : Fin n} (h : j ∉ B) :
    volumeForm n A B = 0 := by
  have hb : B ≠ univ := fun e => h (by rw [e]; simp)
  simp [volumeForm, basisForm, hb]

theorem bmTrace : Expected.bmTrace := by
  intro n hn z x r hr he
  funext A B
  change euclideanLength (x-z) = r at he
  have eq : Q (x-z) = (r : ℂ)^2 := by rw [qeq, he]
  unfold normalWedge
  rw [Finset.sum_apply, Finset.sum_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  trans ∑ j, ((x-z) j * conj ((x-z) j)) *
    (volumeForm n A B / ((r : ℂ) * bmSigma n * Q (x-z)^n))
  · apply sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, createZ, createBar, erasedZ hn,
      Pi.zero_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_inv]
    by_cases hj : j ∈ B
    · rw [if_pos hj, erasedBar z A B j hj]
      have sq := squareSign A.card j B
      simp only [div_eq_mul_inv, mul_inv_rev]
      conv_rhs => rw [← one_mul (volumeForm n A B), ← sq]
      by_cases hja : j ∈ A <;> simp only [hja, ↓reduceIte, mul_zero, zero_add] <;> ring
    · simp [hj, vol_zero A B hj]
  · rw [← sum_mul, ← Q, eq, ← pow_mul]
    have hs : (bmSigma n : ℂ) ≠ 0 := by exact_mod_cast (sigma_pos hn).ne'
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [show (r : ℂ)^(2*n) = (r : ℂ)^(2*n-1) * r by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp

lemma path (x z : Cn n) (j k : Fin n) (a : ℂ) :
    HasDerivAt (fun t : ℝ => (x + t • (Pi.single j a : Cn n) - z) k)
      ((Pi.single j a : Cn n) k) 0 ∧
    HasDerivAt (fun t : ℝ => conj ((x + t • (Pi.single j a : Cn n) - z) k))
      (conj ((Pi.single j a : Cn n) k)) 0 := by
  have ht := (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, map_sub,
    map_add, map_mul, Complex.conj_ofReal]
  constructor
  · simpa using (((ht.mul_const ((Pi.single j a : Cn n) k)).const_add (x k)).sub_const (z k))
  · simpa using (((ht.mul_const (conj ((Pi.single j a : Cn n) k))).const_add (conj (x k))).sub_const
      (conj (z k)))

lemma qpath (x z : Cn n) (j : Fin n) (a : ℂ) :
    HasDerivAt (fun t : ℝ => Q (x + t • (Pi.single j a : Cn n) - z))
      (a * conj ((x-z) j) + (x-z) j * conj a) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) (fun k _ =>
    (path x z j k a).1.fun_mul (path x z j k a).2)
  convert h using 1
  · rfl
  rw [sum_eq_single j]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

def coeff (z : Cn n) (j : Fin n) (c : ℂ) (x : Cn n) :=
  c * conj ((x-z) j) / ((bmSigma n : ℂ) * Q (x-z)^n)

lemma lineCoeff (hn : 0 < n) (z x : Cn n) (hx : x ≠ z) (j : Fin n) (c a : ℂ) :
    lineDeriv ℝ (coeff z j c) x (Pi.single j a) =
    (c * conj a * Q (x-z) - c * conj ((x-z) j) * n *
      (a * conj ((x-z) j) + (x-z) j * conj a)) /
        ((bmSigma n : ℂ) * Q (x-z)^n * Q (x-z)) := by
  have hs : (bmSigma n : ℂ) ≠ 0 := by exact_mod_cast (sigma_pos hn).ne'
  have hq : Q (x-z) ≠ 0 := by
    rw [qeq]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (length_pos (sub_ne_zero.mpr hx)).ne')
  have h := (((path x z j j a).2.const_mul c).fun_div
    (((qpath x z j a).fun_pow n).const_mul (bmSigma n : ℂ))
    (by simpa using mul_ne_zero hs (pow_ne_zero n hq))).deriv
  unfold lineDeriv coeff
  rw [h]
  simp only [zero_smul, add_zero, Pi.single_eq_same]
  rw [show Q (x-z)^n = Q (x-z)^(n-1) * Q (x-z) by
    rw [← pow_succ, Nat.sub_add_cancel hn]]
  field_simp

lemma barCoeff (hn : 0 < n) (z x : Cn n) (hx : x ≠ z) (j : Fin n) (c : ℂ) :
    partialZBar j (coeff z j c) x =
    c * (Q (x-z) - n * ((x-z) j * conj ((x-z) j))) /
      ((bmSigma n : ℂ) * Q (x-z)^n * Q (x-z)) := by
  unfold partialZBar partialX partialY
  rw [lineCoeff hn z x hx, lineCoeff hn z x hx, map_one, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem bmClosed : Expected.bmClosed := by
  intro n hn z x hx A B
  have hz : formDel (bmKernel z) A B x = 0 := by
    unfold formDel formDerivative
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    apply sum_eq_zero
    intro j _
    rw [createZ]
    by_cases hj : j ∈ A
    · rw [if_pos hj]
      simp [erasedZ hn, partialZ, partialX, partialY, lineDeriv]
    · rw [if_neg hj]; rfl
  suffices hb : formDelBar (bmKernel z) A B x = 0 by
    exact ⟨hb, by rw [formD_split, Pi.add_apply, Pi.add_apply, Pi.add_apply, hz, hb, add_zero]⟩
  unfold formDelBar formDerivative
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  trans ∑ j, 2 * volumeForm n A B * (Q (x-z) - n * ((x-z) j * conj ((x-z) j))) /
      ((bmSigma n : ℂ) * Q (x-z)^n * Q (x-z))
  · apply sum_congr rfl
    intro j _
    rw [createBar]
    by_cases hj : j ∈ B
    · rw [if_pos hj, Pi.smul_apply, smul_eq_mul, erasedBar z A B j hj]
      erw [barCoeff hn z x hx j (2 * (((-1 : ℂ)^A.card * rankSign j B) * volumeForm n A B))]
      conv_rhs => rw [← one_mul (volumeForm n A B), ← squareSign A.card j B]
      ring
    · simp [hj, vol_zero A B hj]
  · rw [← sum_div, ← mul_sum, sum_sub_distrib, ← mul_sum]
    simp [Q]

def bound (n : ℕ) := 2 * (‖volumeForm n‖ + 1) / bmSigma n

lemma bound_pos (hn : 0 < n) : 0 < bound n := by
  have hs := sigma_pos hn
  unfold bound
  positivity

lemma estimate (hn : 0 < n) (z : Cn n) (A B : Finset (Fin n)) (x : Cn n) (hx : x ≠ z) :
    ‖bmKernel z A B x‖ ≤ bound n / euclideanDist x z ^ (2*n-1) := by
  have hr := length_pos (sub_ne_zero.mpr hx)
  have hs := sigma_pos hn
  unfold euclideanDist
  by_cases he : bmKernel z A B = 0
  · rw [he, Pi.zero_apply, norm_zero]
    exact div_nonneg (bound_pos hn).le (by positivity)
  obtain ⟨j,hj⟩ : ∃ j : Fin n, j ∉ B := by
    by_contra! h
    have e := (bmDegree hn z A B he).2
    rw [show B = univ from eq_univ_of_forall h, card_univ, Fintype.card_fin] at e
    omega
  have hk := erasedBar z A (insert j B) j (mem_insert_self _ _)
  rw [erase_insert hj] at hk
  simp only [hk, qeq]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, rankSign, one_pow,
    one_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    abs_of_pos hr, Complex.norm_two, ← pow_mul]
  have hv : ‖volumeForm n A (insert j B)‖ ≤ ‖volumeForm n‖ + 1 :=
    (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hw := (norm_le_pi_norm (x-z) j).trans (length_bound _)
  calc
    _ ≤ 2 * (‖volumeForm n‖ + 1) * euclideanLength (x-z) /
        (bmSigma n * euclideanLength (x-z)^(2*n)) := by gcongr
    _ = _ := by
      unfold bound
      rw [show euclideanLength (x-z)^(2*n) =
        euclideanLength (x-z)^(2*n-1) * euclideanLength (x-z) by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp

lemma measurableKernel (z : Cn n) (A B : Finset (Fin n)) :
    Measurable (bmKernel z A B) := by
  rw [funext (fun x => expand z x A B)]
  unfold Q
  fun_prop

theorem bmEstimate : Expected.bmEstimate := by
  intro n hn
  refine ⟨bound n, bound_pos hn, ?_⟩
  intro z A B
  refine ⟨?_, estimate hn z A B⟩
  have dim : Module.finrank ℝ (Cn n) = n * 2 := by
    simp [Cn, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  unfold lebesgueVolume
  have e : Measure.map (Homeomorph.addRight z) volume = (volume : Measure (Cn n)) :=
    map_add_right_eq_self _ _
  rw [← e, locallyIntegrable_map_homeomorph]
  apply locallyIntegrable_of_norm_le_rpow (C := bound n) (α := ((2*n-1 : ℕ) : ℝ))
    (by omega) (by exact_mod_cast (show 2*n-1 < Module.finrank ℝ (Cn n) by omega))
  · let : NeZero n := ⟨hn.ne'⟩
    filter_upwards [Measure.ae_ne (volume : Measure (Cn n)) 0] with w hw
    change ‖bmKernel z A B (w+z)‖ ≤ _
    have h := estimate hn z A B (w+z) (by simpa using hw)
    rw [euclideanDist, add_sub_cancel_right] at h
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
    exact h.trans (div_le_div_of_nonneg_left (bound_pos hn).le
      (pow_pos (norm_pos_iff.mpr hw) _) (pow_le_pow_left₀ (norm_nonneg _) (length_bound w) _))
  · exact ((measurableKernel z A B).comp (Homeomorph.addRight z).measurable).aestronglyMeasurable

abbrev bmKernel {n : ℕ} (z : Cn n) := FourVolumes.AN05.bmKernel z
end FourVolumes.AN05.KernelFlux
