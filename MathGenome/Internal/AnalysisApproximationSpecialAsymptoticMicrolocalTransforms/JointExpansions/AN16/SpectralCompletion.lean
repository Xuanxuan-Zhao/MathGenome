import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SpectralCompletion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.D01_03
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16
set_option maxHeartbeats 800000

lemma spectralWeight_pos (s : ℝ) (l : ℕ) : 0 < spectralWeight s l := by
  unfold spectralWeight
  positivity

private lemma scale_ne (s : ℝ) (l : ℕ) : (Real.sqrt (spectralWeight s l) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (spectralWeight_pos s l)).ne'

lemma spectral_recover (s : ℝ) (l : ℕ) (u : SpectralSpace s) :
    (Real.sqrt (spectralWeight s l) : ℂ) • spectralCoeff s l u = u l :=
  smul_inv_smul₀ (scale_ne s l) (u l)

lemma spectral_ext (s : ℝ) {u v : SpectralSpace s}
    (h : ∀ l, spectralCoeff s l u = spectralCoeff s l v) : u = v := by
  apply lp.ext
  funext l
  exact (spectral_recover s l u).symm.trans (by rw [h l, spectral_recover])

private lemma scaled_sq (s : ℝ) (l : ℕ) (x : harmonicL2 l) :
    ‖(Real.sqrt (spectralWeight s l) : ℂ) • x‖ ^ 2 = spectralWeight s l * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (spectralWeight_pos s l).le]

private lemma lp_sq (u : SpectralSpace 0) :
    HasSum (fun l => ‖u l‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num) u

lemma spectral_norm (s : ℝ) (u : SpectralSpace s) :
    HasSum (fun l => spectralWeight s l * ‖spectralCoeff s l u‖ ^ 2) (‖u‖ ^ 2) := by
  simp_rw [← scaled_sq, spectral_recover]
  exact lp_sq u

theorem spectralCompletion : Expected.spectralCompletion := by
  intro s
  have (l : ℕ) : CompleteSpace (harmonicL2 l) := by
    have := HarmonicBasis.finite l
    exact FiniteDimensional.complete ℂ _
  refine ⟨inferInstance, spectral_norm s, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      let v : ∀ l, harmonicL2 l := fun l => (Real.sqrt (spectralWeight s l) : ℂ) • f l
      have hv : Memℓp v 2 := by
        apply memℓp_gen
        simp_rw [← scaled_sq] at hf
        simpa [v] using hf
      have he : ∀ l, spectralCoeff s l ⟨v,hv⟩ = f l := fun l =>
        inv_smul_smul₀ (scale_ne s l) (f l)
      exact ⟨⟨v,hv⟩, he, fun u hu => spectral_ext s fun l => (hu l).trans (he l).symm⟩
    · rintro ⟨u, hu, _⟩
      simpa only [hu] using (spectral_norm s u).summable
  · intro u
    apply mem_closure_of_tendsto (lp.hasSum_single (by simp) u)
    filter_upwards with t
    apply t.finite_toSet.subset
    intro l hl
    by_contra hn
    apply hl
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    change (Real.sqrt (spectralWeight s l) : ℂ)⁻¹ •
      lp.single (E := fun j => harmonicL2 j) 2 i (u i) l = 0
    rw [lp.single_apply_ne _ _ _ (show l ≠ i from fun e => hn (e.symm ▸ hi)), smul_zero]

open private scale_eval from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.HarmonicAlgebra
open MvPolynomial in
lemma harmonic_antipode (l : ℕ) (f : Direction 3 → ℂ) (hf : f ∈ sphericalHarmonics l)
    (x : Direction 3) : f (sphereAntipode x) = (-1 : ℂ)^l * f x := by
  obtain ⟨p, hp, rfl⟩ := hf
  have h := scale_eval (mem_homogeneousSubmodule _ _ |>.mp hp.1)
    (-1) (fun i => (x.val i : ℂ))
  change eval (fun i => ((-x.val) i : ℂ)) p = (-1 : ℂ)^l * eval (fun i => (x.val i : ℂ)) p
  simpa using h

private def signed (u : SpectralSpace 0) : SpectralSpace 0 :=
  ⟨fun l => (-1 : ℂ)^l • u l, by
    apply memℓp_gen
    simpa [norm_smul] using (lp_sq u).summable⟩

def spectralAntipode (s : ℝ) : SpectralSpace s →ₗᵢ[ℂ] SpectralSpace s where
  toFun := signed
  map_add' u v := lp.ext (funext fun l => smul_add ((-1 : ℂ)^l) (u l) (v l))
  map_smul' c u := lp.ext (funext fun l => smul_comm ((-1 : ℂ)^l) c (u l))
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply (lp_sq (signed u)).unique
    simpa [signed, norm_smul] using lp_sq u

lemma spectralAntipode_coeff (s : ℝ) (u : SpectralSpace s) (l : ℕ) :
    spectralCoeff s l (spectralAntipode s u) = (-1 : ℂ)^l • spectralCoeff s l u :=
  smul_comm (Real.sqrt (spectralWeight s l) : ℂ)⁻¹ ((-1 : ℂ)^l) (u l)

private lemma coeff_zero {l : ℕ} {x : harmonicL2 l} (h : -x = x) : x = 0 := by
  have hz : (2 : ℂ) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem spectralParity : Expected.spectralParity := by
  refine ⟨harmonic_antipode, fun s => ⟨spectralAntipode s, spectralAntipode_coeff s,
    ?_, isClosed_eq (spectralAntipode s).continuous continuous_id,
    isClosed_eq (spectralAntipode s).continuous continuous_id.neg, ?_, ?_⟩⟩
  · intro u l f hf hu
    rw [spectralAntipode_coeff]
    refine (Lp.coeFn_smul ((-1 : ℂ)^l) (spectralCoeff s l u).val).trans ?_
    filter_upwards [hu] with x hx
    rw [Pi.smul_apply, hx, smul_eq_mul, Function.comp_apply, harmonic_antipode l f hf]
  · intro u
    constructor
    · intro h l hl
      have e := spectralAntipode_coeff s u l
      rw [h, hl.neg_one_pow, neg_smul (1 : ℂ) (spectralCoeff s l u), one_smul] at e
      exact coeff_zero e.symm
    · intro h
      apply spectral_ext s
      intro l
      rw [spectralAntipode_coeff]
      rcases Nat.even_or_odd l with he|ho
      · rw [he.neg_one_pow, one_smul]
      · rw [h l ho, smul_zero]
  · intro u
    constructor
    · intro h l hl
      have e := spectralAntipode_coeff s u l
      rw [h, map_neg, hl.neg_one_pow, one_smul] at e
      exact coeff_zero e
    · intro h
      apply spectral_ext s
      intro l
      rw [spectralAntipode_coeff, map_neg]
      rcases Nat.even_or_odd l with he|ho
      · rw [h l he, smul_zero, neg_zero]
      · rw [ho.neg_one_pow, neg_smul (1 : ℂ) (spectralCoeff s l u), one_smul]

end JointExpansions.AN16
