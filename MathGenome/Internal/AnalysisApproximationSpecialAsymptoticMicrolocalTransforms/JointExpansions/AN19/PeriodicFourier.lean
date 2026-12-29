import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PeriodicFourier
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open MeasureTheory AN06.Fourier Complex
open scoped ENNReal ComplexConjugate
namespace JointExpansions.AN19.Periodic
variable (L : ℝ) (q : ℕ) [Fact (0 < L)]

theorem phase (k : Frequency q) (x : Fin q → ℝ) :
    mode L q k (fun j => (x j : AddCircle L)) =
      exp (I * ↑(∑ j, freq L q k j * x j)) := by
  rw [mode_formula]
  congr 1
  unfold freq
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem basis : Expected.basis := by
  intro L q h
  refine ⟨phase L q, orthonormal_modeL2 L q, fun f => ⟨hasSum_torusFourierSeries L q f, ?_⟩⟩
  rw [vol, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg h.out.le q), smul_eq_mul]
  have he : (∫ x, ‖f x‖ ^ 2 ∂haar L q) = ‖f‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (L2.inner_def f f).symm
  rw [he]
  exact (hasSum_sq_torusFourierCoefficient L q f).mul_left _

theorem angle : Expected.angle := by
  intro q h k x
  rw [phase]
  have hf (j : Fin q) : freq (2 * Real.pi) q k j = k j := by
    unfold freq
    have hp := Real.pi_pos
    field_simp
  simp_rw [hf]

theorem shift_mode (j : Fin q) (k : Frequency q) (t : ℝ) :
    shift L q j t (modeL2 L q k) =
      exp (I * (freq L q k j : ℂ) * t) • modeL2 L q k := by
  let a : Fin q → ℝ := fun i => if i = j then t else 0
  let y : Torus L q := fun i => (a i : AddCircle L)
  have hy : mode L q k y = exp (I * (freq L q k j : ℂ) * t) := by
    rw [show y = (fun i => (a i : AddCircle L)) from rfl, phase]
    simp [a, mul_ite, mul_assoc]
  rw [← hy]
  have hm := measurePreserving_add_left (haar L q) y
  have he : (modeL2 L q k : Torus L q → ℂ) =ᵐ[haar L q] (mode L q k) :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (haar L q) (mode L q k)
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (modeL2 L q k) hm,
    Lp.coeFn_smul (mode L q k y) (modeL2 L q k), he,
    hm.quasiMeasurePreserving.ae_eq_comp he] with x h1 h2 h3 h4
  exact h1.trans (h4.trans (by
    rw [h2, Pi.smul_apply, h3, smul_eq_mul]
    change (∏ i, _root_.fourier (k i) (y i + x i)) =
      (∏ i, _root_.fourier (k i) (y i)) * ∏ i, _root_.fourier (k i) (x i)
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
      Finset.prod_mul_distrib]))

theorem deriv_mode (j : Fin q) (k : Frequency q) :
    HasDerivAt (fun t => shift L q j t (modeL2 L q k))
      ((I * (freq L q k j : ℂ)) • modeL2 L q k) 0 := by
  simp_rw [shift_mode]
  simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul
    (I * (freq L q k j : ℂ))).cexp.smul_const (modeL2 L q k))

theorem coeff_inner (u : Space L q) (k : Frequency q) :
    coefficient L q u k = inner ℂ (modeL2 L q k) u := by
  rw [← torusFourierBasis_repr, HilbertBasis.repr_apply_apply, torusFourierBasis_apply]

theorem shift_zero (j : Fin q) (u : Space L q) : shift L q j 0 u = u := by
  apply Lp.ext
  have hm := measurePreserving_add_left (haar L q)
    (fun i : Fin q => ((if i = j then 0 else 0 : ℝ) : AddCircle L))
  refine (Lp.coeFn_compMeasurePreserving u hm).trans ?_
  filter_upwards with x
  change u (_ + x) = u x
  congr 1
  ext i
  simp

theorem test_coeff (j : Fin q) (φ ψ : Space L q)
    (h : HasDerivAt (fun t => shift L q j t φ) ψ 0) (k : Frequency q) :
    inner ℂ (modeL2 L q k) ψ =
      I * (freq L q k j : ℂ) * inner ℂ (modeL2 L q k) φ := by
  have hd := (deriv_mode L q j k).inner ℂ h
  simp only [LinearIsometry.inner_map_map, shift_zero, inner_smul_left, map_mul,
    conj_I, conj_ofReal, neg_mul] at hd
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using hd.unique (hasDerivAt_const _ _)

theorem weak : Expected.weak := by
  intro L q hL j f g
  simp_rw [coeff_inner]
  constructor
  · intro h k
    rw [h _ _ (deriv_mode L q j k), inner_smul_left]
    simp
  · intro h φ ψ hd
    have H := (torusFourierBasis L q).hasSum_inner_mul_inner φ g
    have G := ((torusFourierBasis L q).hasSum_inner_mul_inner ψ f).neg
    apply H.unique
    refine G.congr_fun ?_
    intro k
    simp only [torusFourierBasis_apply]
    rw [← inner_conj_symm (𝕜 := ℂ) ψ _, test_coeff L q j φ ψ hd, h]
    simp only [map_mul, conj_I, conj_ofReal, inner_conj_symm, neg_mul, neg_neg]
    ring

private def term (n : ℕ) (f : Space L q) (k : Frequency q) :=
  weight L q k ^ n * (L ^ q * ‖coefficient L q f k‖ ^ 2)

omit [Fact (0 < L)] in
private theorem weight_one (k : Frequency q) : 1 ≤ weight L q k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem term_nonneg (n : ℕ) (f : Space L q) (k : Frequency q) :
    0 ≤ term L q n f k := by
  have hL : 0 < L := Fact.out
  have hw := weight_one L q k
  unfold term
  positivity

private theorem term_succ (n : ℕ) (f : Space L q) (k : Frequency q) :
    term L q (n+1) f k = term L q n f k +
      ∑ j, freq L q k j ^ 2 * term L q n f k := by
  unfold term
  rw [pow_succ, ← Finset.sum_mul]
  unfold weight
  ring

private theorem term_deriv (n : ℕ) (f g : Space L q) (j : Fin q) (h : Weak L q j f g)
    (k : Frequency q) :
    term L q n g k = freq L q k j ^ 2 * term L q n f k := by
  unfold term
  rw [(weak L q j f g).mp h k]
  simp only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem synthesize (a : Frequency q → ℂ) (ha : Summable fun k => ‖a k‖ ^ 2) :
    ∃ g : Space L q, ∀ k, coefficient L q g k = a k := by
  have hm : Memℓp a 2 := by
    apply (memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ha
  let v : lp (fun _ : Frequency q => ℂ) 2 := ⟨a, hm⟩
  refine ⟨(torusFourierBasis L q).repr.symm v, fun k => ?_⟩
  rw [← torusFourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]

private theorem sum_step (n : ℕ) (f : Space L q) (g : Fin q → Space L q)
    (b : ℝ) (c : Fin q → ℝ) (hf : HasSum (term L q n f) b)
    (hg : ∀ j, Weak L q j f (g j) ∧ HasSum (term L q n (g j)) (c j)) :
    HasSum (term L q (n+1) f) (b + ∑ j, c j) := by
  refine (hf.add (hasSum_sum (f := fun j => term L q n (g j))
    (a := c) (s := Finset.univ) fun j _ => (hg j).2)).congr_fun ?_
  intro k
  rw [term_succ]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (term_deriv L q n f _ j (hg j).1 k).symm

private theorem get_partial (n : ℕ) (f : Space L q)
    (hs : Summable (term L q (n+1) f)) (j : Fin q) :
    ∃ g : Space L q, Weak L q j f g ∧ Summable (term L q n g) := by
  have hL : 0 < L := Fact.out
  have hp : 0 < L ^ q := pow_pos hL _
  have ht : Summable (fun k => freq L q k j ^ 2 * term L q n f k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _)
      (term_nonneg L q n f k)) (fun k => ?_) hs
    rw [term_succ]
    exact le_trans (Finset.single_le_sum (f := fun i => freq L q k i ^ 2 * term L q n f k)
      (fun i _ => mul_nonneg (sq_nonneg _) (term_nonneg L q n f k)) (Finset.mem_univ j))
      (le_add_of_nonneg_left (term_nonneg L q n f k))
  let a := fun k => I * (freq L q k j : ℂ) * coefficient L q f k
  have ha : Summable (fun k => ‖a k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (ht.mul_left (L ^ q)⁻¹)
    rw [← div_eq_inv_mul, le_div_iff₀ hp]
    simp only [a, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold term
    calc
      _ = freq L q k j ^ 2 * (1 * (L ^ q * ‖coefficient L q f k‖ ^ 2)) := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ (weight_one L q k)
  obtain ⟨g, hg⟩ := synthesize L q a ha
  have hw := (weak L q j f g).mpr hg
  exact ⟨g, hw, ht.congr fun k => (term_deriv L q n f g j hw k).symm⟩

theorem energy : Expected.energy := by
  intro L q hL n
  change ∀ f a, Energy L q n f a ↔ HasSum (term L q n f) a
  induction n with
  | zero =>
    intro f a
    have hs : HasSum (term L q 0 f) (L ^ q * ‖f‖ ^ 2) := by
      refine ((hasSum_sq_torusFourierCoefficient L q f).mul_left (L ^ q)).congr_fun ?_
      intro k
      simp only [term, pow_zero, one_mul]
    rw [Energy]
    exact ⟨fun h => h ▸ hs, fun h => hs.unique h⟩
  | succ n ih =>
    intro f a
    rw [Energy]
    constructor
    · rintro ⟨g, b, c, hb, hc, rfl⟩
      exact sum_step L q n f g b c ((ih _ _).mp hb)
        fun j => ⟨(hc j).1, (ih _ _).mp (hc j).2⟩
    · intro h
      have hf : Summable (term L q n f) := by
        refine Summable.of_nonneg_of_le (term_nonneg L q n f) (fun k => ?_) h.summable
        rw [term_succ]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (sq_nonneg _) (term_nonneg L q n f k))
      choose g hg using get_partial L q n f h.summable
      refine ⟨g, _, fun j => ∑' k, term L q n (g j) k, (ih _ _).mpr hf.hasSum,
        fun j => ⟨(hg j).1, (ih _ _).mpr (hg j).2.hasSum⟩, ?_⟩
      exact (sum_step L q n f g _ _ hf.hasSum
        fun j => ⟨(hg j).1, (hg j).2.hasSum⟩).unique h

end JointExpansions.AN19.Periodic
