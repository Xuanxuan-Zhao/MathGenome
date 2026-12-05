import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.ApproximateUnits
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PositiveConvolution
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.BochnerBound
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.Characters
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.SpectralRadius
import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Batteries.Tactic.OpenPrivate

/-! The uniform bound on the Bochner functional on the Fourier image of (L^1(G)). -/

noncomputable section

open Filter Function MeasureTheory Set WithLp
open scoped CompactlySupported ComplexConjugate ENNReal Pointwise Topology

namespace FourierAN06.LCA

open ExpandedFA.BanachAlgebra
open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1)
open Specs.FourierAN06.LCA.ApproximateUnits (IdentityNeighborhoods NormalizedKernel)

universe u

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

omit [T2Space G] in
private theorem convolutionIntegral_congr {f f' g g' : G → ℂ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') (x : G) :
    convolutionIntegral μ f g x = convolutionIntegral μ f' g' x := by
  have hpres : MeasurePreserving (fun y : G => y⁻¹ * x) μ μ :=
    (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
  apply integral_congr_ae
  filter_upwards [hf, hg.comp_tendsto hpres.quasiMeasurePreserving.tendsto_ae] with y hy hz
  exact congrArg₂ (· * ·) hy hz

private theorem involutionL1_convolution (f g : L1 μ) :
    involutionL1 μ (convolution μ f g) =
      convolution μ (involutionL1 μ f) (involutionL1 μ g) := by
  apply Lp.ext
  have h := (convolution_ae μ f g).comp_tendsto
    (Measure.measurePreserving_inv μ).quasiMeasurePreserving.tendsto_ae
  filter_upwards [involutionL1_ae μ (convolution μ f g), h,
    convolution_ae μ (involutionL1 μ f) (involutionL1 μ g)] with x hx hfx hstar
  rw [hx, hstar]
  change conj (convolution μ f g x⁻¹) =
    convolutionIntegral μ (involutionL1 μ f) (involutionL1 μ g) x
  rw [show convolution μ f g x⁻¹ = convolutionIntegral μ f g x⁻¹ from hfx,
    convolutionIntegral_congr μ (involutionL1_ae μ f) (involutionL1_ae μ g)]
  change conj (∫ y, f y * g (y⁻¹ * x⁻¹) ∂μ) =
    ∫ y, conj (f y⁻¹) * conj (g ((y⁻¹ * x)⁻¹)) ∂μ
  rw [← integral_conj, ← integral_inv_eq_self _ μ]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp [mul_comm]

open private kernelL1 kernelL1_ae norm_weighted_sub_le eventually_div_subsets
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.ApproximateUnits

private theorem positiveFunctional_square_bound (b : G → ℂ)
    (hc : Continuous b) (hb : IsPositiveDefinite b) (f : L1 μ) :
    ‖positiveFunctional μ b f‖ ^ 2 ≤
      (positiveFunctional μ b (convolution μ f (involutionL1 μ f))).re * (b 1).re := by
  obtain ⟨Λ, hΛ, _⟩ := positiveFunctional_continuousLinear μ b hc hb
  obtain ⟨v, k, hk, happrox, _, _⟩ :=
    ApproximateUnits.exists_approximateUnits (G := G) μ
  let I := IdentityNeighborhoods G
  let U (V : I) : L1 μ := kernelL1 μ (v V)
  let K (V : I) : L1 μ := kernelL1 μ (k V)
  have hU (V : I) : involutionL1 μ (U V) =ᵐ[μ] involution (v V) := by
    refine (involutionL1_ae μ (U V)).trans ?_
    exact ((kernelL1_ae μ (v V)).comp_tendsto
      (Measure.measurePreserving_inv μ).quasiMeasurePreserving.tendsto_ae).fun_comp conj
  have hK (V : I) : convolution μ (U V) (involutionL1 μ (U V)) = K V := by
    apply Lp.ext
    filter_upwards [convolution_ae μ (U V) (involutionL1 μ (U V)),
      kernelL1_ae μ (k V)] with x hconv hx
    rw [hconv, hx, convolutionIntegral_congr μ (kernelL1_ae μ (v V)) (hU V),
      (hk V).2.2.2.2]
    rfl
  have hleft : Tendsto (fun V => convolution μ f (involutionL1 μ (U V))) atBot (𝓝 f) := by
    have h := (happrox (p := 1) (by norm_num) f).2.2
    convert h using 1
    funext V
    change convolution μ f (involutionL1 μ (U V)) =
      ApproximateUnits.kernelAverage μ (involution (v V)) f
    rw [ApproximateUnits.kernelAverage_one_eq_convolution μ _ _ _ (hU V)]
    exact GroupAlgebraCharacters.convolution_comm μ _ _
  -- Each normalized square kernel is eventually supported where b is close to b(1).
  have hright : Tendsto (fun V => positiveFunctional μ b (K V)) atBot (𝓝 (b 1)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hcont : Continuous (fun x => ‖b x⁻¹ - b 1‖) :=
      ((hc.comp continuous_inv).sub continuous_const).norm
    have hnhds : {x | ‖b x⁻¹ - b 1‖ < ε / 2} ∈ 𝓝 (1 : G) :=
      (isOpen_lt hcont continuous_const).mem_nhds (by simp [show 0 < ε / 2 by positivity])
    filter_upwards [eventually_div_subsets hnhds] with V hV
    have heq : positiveFunctional μ b (K V) = ∫ x, k V x • b x⁻¹ ∂μ := by
      apply integral_congr_ae
      filter_upwards [kernelL1_ae μ (k V)] with x hx
      change K V x * b x⁻¹ = k V x * b x⁻¹
      rw [hx]
    have hint : Integrable (fun x => k V x • b x⁻¹) μ := by
      apply Continuous.integrable_of_hasCompactSupport ((k V).continuous.smul (hc.comp continuous_inv))
      exact (k V).hasCompactSupport.smul_right
    rw [dist_eq_norm, heq]
    exact (norm_weighted_sub_le μ (k V) (hk V).2.2.1 hint (b 1)
      (fun x hx => (hV ((hk V).2.2.2.1 hx)).le)).trans_lt (half_lt_self hε)
  have hl : Tendsto (fun V => ‖positiveFunctional μ b (convolution μ f
      (involutionL1 μ (U V)))‖ ^ 2) atBot (𝓝 (‖positiveFunctional μ b f‖ ^ 2)) := by
    simpa only [Function.comp_def, ← hΛ] using ((Λ.continuous.tendsto f).comp hleft).norm.pow 2
  have hr : Tendsto (fun V => (positiveFunctional μ b (convolution μ f (involutionL1 μ f))).re *
      (positiveFunctional μ b (convolution μ (U V) (involutionL1 μ (U V)))).re)
      atBot (𝓝 ((positiveFunctional μ b (convolution μ f (involutionL1 μ f))).re * (b 1).re)) := by
    simpa only [Function.comp_def, hK] using ((Complex.continuous_re.tendsto (b 1)).comp hright).const_mul
      (positiveFunctional μ b (convolution μ f (involutionL1 μ f))).re
  let := ApproximateUnits.identityNeighborhoods_atBot_neBot G
  exact le_of_tendsto_of_tendsto' hl hr (fun V => positiveConvolution_cauchySchwarz μ b hc hb f (U V))

section Unitization

local instance : NonUnitalNormedCommRing (L1 μ) :=
  GroupAlgebraCharacters.convolutionCommRing μ

local instance : IsScalarTower ℂ (L1 μ) (L1 μ) :=
  GroupAlgebraCharacters.convolutionScalarTower μ

local instance : SMulCommClass ℂ (L1 μ) (L1 μ) :=
  GroupAlgebraCharacters.convolutionSMulComm μ

private abbrev ConvolutionUnitization := WithLp 1 (Unitization ℂ (L1 μ))

local instance : NormedCommRing (ConvolutionUnitization μ) :=
  { (inferInstance : NormedRing (WithLp 1 (Unitization ℂ (L1 μ)))) with
    mul_comm := fun a b => (WithLp.equiv 1 (Unitization ℂ (L1 μ))).injective
      (mul_comm (ofLp a) (ofLp b)) }

private abbrev convolutionInr (a : L1 μ) : ConvolutionUnitization μ :=
  toLp 1 (a : Unitization ℂ (L1 μ))

private theorem convolutionInr_mul (a b : L1 μ) :
    convolutionInr μ (a * b) = convolutionInr μ a * convolutionInr μ b :=
  congrArg (toLp 1) (Unitization.inr_mul ℂ a b)

private def fourierNonUnitalAlgHom (χ : PontryaginDual G) : L1 μ →ₙₐ[ℂ] ℂ where
  toFun := fun a => fourier μ a χ
  map_zero' := (GroupAlgebraCharacters.fourierLinearMap μ χ).map_zero
  map_add' := (GroupAlgebraCharacters.fourierLinearMap μ χ).map_add
  map_smul' := (GroupAlgebraCharacters.fourierLinearMap μ χ).map_smul
  map_mul' := fourier_convolution μ χ

private abbrev fourierUnitization (χ : PontryaginDual G) :
    Unitization ℂ (L1 μ) →ₐ[ℂ] ℂ :=
  Unitization.lift (fourierNonUnitalAlgHom μ χ)

private theorem fourierUnitization_inr (χ : PontryaginDual G) (a : L1 μ) :
    fourierUnitization μ χ (a : Unitization ℂ (L1 μ)) = fourier μ a χ := by
  change algebraMap ℂ ℂ (0 : ℂ) + fourier μ a χ = _
  simp

private theorem unitization_character_classification
    (φ : Unitization ℂ (L1 μ) →ₐ[ℂ] ℂ) :
    φ = Unitization.fstHom ℂ (L1 μ) ∨ ∃ χ : PontryaginDual G, φ = fourierUnitization μ χ := by
  let L := φ.toLinearMap.comp (Unitization.inrHom ℂ ℂ (L1 μ))
  have hL (a : L1 μ) : L a = φ (a : Unitization ℂ (L1 μ)) := rfl
  by_cases hzero : L = 0
  · left
    apply Unitization.algHom_ext''
    intro a
    change φ (a : Unitization ℂ (L1 μ)) = 0
    rw [← hL, hzero, LinearMap.zero_apply]
  · right
    have hmul (a b : L1 μ) : L (convolution μ a b) = L a * L b := by
      change φ ((a * b : L1 μ) : Unitization ℂ (L1 μ)) = φ a * φ b
      rw [Unitization.inr_mul, map_mul]
    obtain ⟨⟨χ, hχ, _⟩, _⟩ := character_classification μ L hzero hmul
    exact ⟨χ, Unitization.algHom_ext'' fun a =>
      (hL a).symm.trans ((hχ a).trans (fourierUnitization_inr μ χ a).symm)⟩

private theorem unitization_spectrum (a : L1 μ) :
    spectrum ℂ (convolutionInr μ a) = {0} ∪ Set.range (fourier μ a) := by
  let e := WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := L1 μ) ℂ
  have hs := Characters.spectrum_characters (ConvolutionUnitization μ) (convolutionInr μ a)
  change spectrum ℂ (convolutionInr μ a) = _ at hs
  ext z
  constructor
  · intro hz
    obtain ⟨χ, hχ⟩ := hs ▸ hz
    let φ := (Characters.characterAlgHom χ).comp e.symm.toAlgHom
    have hφ : φ (a : Unitization ℂ (L1 μ)) = z := hχ
    rcases unitization_character_classification μ φ with h | ⟨γ, h⟩
    · left
      simpa [h] using hφ.symm
    · right
      exact ⟨γ, (fourierUnitization_inr μ γ a).symm.trans (h ▸ hφ)⟩
  · rintro (hz | ⟨χ, rfl⟩)
    · have h := AlgHom.apply_mem_spectrum ((Unitization.fstHom ℂ (L1 μ)).comp e.toAlgHom)
        (convolutionInr μ a)
      change (0 : ℂ) ∈ spectrum ℂ (convolutionInr μ a) at h
      simpa using (Set.mem_singleton_iff.mp hz) ▸ h
    · have h := AlgHom.apply_mem_spectrum ((fourierUnitization μ χ).comp e.toAlgHom)
        (convolutionInr μ a)
      change fourierUnitization μ χ (a : Unitization ℂ (L1 μ)) ∈ _ at h
      simpa only [fourierUnitization_inr] using h

private theorem convolutionUnitization_banach :
    Specs.ExpandedFA.BanachAlgebra.Conventions.IsUnitalBanachAlgebraValue
      (ConvolutionUnitization μ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

omit [μ.IsHaarMeasure] [μ.Regular] in
private theorem fourierNorm_le_sup (f : L1 μ) (χ : PontryaginDual G) :
    ‖fourier μ f χ‖ ≤ ⨆ γ : PontryaginDual G, ‖fourier μ f γ‖ :=
  le_ciSup ⟨‖f‖, fun _ ⟨γ, hγ⟩ => hγ ▸ GroupAlgebraCharacters.fourier_norm_le μ γ f⟩ χ

private theorem spectralRadius_convolution_square (f : L1 μ) :
    algebraSpectralRadius ℂ (ConvolutionUnitization μ)
        (convolutionInr μ (convolution μ f (involutionL1 μ f))) =
      (⨆ χ : PontryaginDual G, ‖fourier μ f χ‖) ^ 2 := by
  let a := convolution μ f (involutionL1 μ f)
  let r := algebraSpectralRadius ℂ (ConvolutionUnitization μ) (convolutionInr μ a)
  let M := ⨆ χ : PontryaginDual G, ‖fourier μ f χ‖
  have hnorm (χ : PontryaginDual G) : ‖fourier μ a χ‖ = ‖fourier μ f χ‖ ^ 2 := by
    rw [show a = convolution μ f (involutionL1 μ f) from rfl, fourier_convolution,
      fourier_involution, norm_mul, Complex.norm_conj, ← sq]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (fourierNorm_le_sup μ f 1)
  obtain ⟨⟨z, hz, heq⟩, hr, hr0, _⟩ :=
    algebraSpectralRadius_maximum (ConvolutionUnitization μ) (convolutionUnitization_banach μ)
      (convolutionInr μ a)
  change r = M ^ 2
  change ‖z‖ = r at heq
  apply le_antisymm
  · change z ∈ spectrum ℂ (convolutionInr μ a) at hz
    rw [unitization_spectrum] at hz
    rw [← heq]
    rcases hz with hz | ⟨γ, rfl⟩
    · simpa [Set.mem_singleton_iff.mp hz] using sq_nonneg M
    · exact (hnorm γ).le.trans (pow_le_pow_left₀ (norm_nonneg _) (fourierNorm_le_sup μ f γ) 2)
  · have hroot : M ≤ √r := ciSup_le fun χ => by
      apply Real.le_sqrt_of_sq_le
      rw [← hnorm]
      apply hr
      change fourier μ a χ ∈ spectrum ℂ (convolutionInr μ a)
      rw [unitization_spectrum]
      exact Or.inr ⟨χ, rfl⟩
    exact (pow_le_pow_left₀ hM0 hroot 2).trans_eq (Real.sq_sqrt hr0)

/-- Bochner's positive functional is continuous in the uniform Fourier norm. -/
theorem positiveFunctional_fourier_bound (b : G → ℂ)
    (hc : Continuous b) (hb : IsPositiveDefinite b) (f : L1 μ) :
    ‖positiveFunctional μ b f‖ ≤ (b 1).re * ⨆ χ : PontryaginDual G, ‖fourier μ f χ‖ := by
  let c := (b 1).re
  -- For c > 0, Q is the modulus of the normalized functional.
  let Q (g : L1 μ) := ‖positiveFunctional μ b g‖ / c
  let M := ⨆ χ : PontryaginDual G, ‖fourier μ f χ‖
  change ‖positiveFunctional μ b f‖ ≤ c * M
  obtain ⟨Λ, hΛ, hΛnorm⟩ := positiveFunctional_continuousLinear μ b hc hb
  have hnorm (g : L1 μ) : ‖positiveFunctional μ b g‖ ≤ c * ‖g‖ :=
    (hΛ g ▸ Λ.le_opNorm g).trans (mul_le_mul_of_nonneg_right hΛnorm (norm_nonneg _))
  have hc0 : 0 ≤ c := (positiveDefinite_properties b hb).2.1
  rcases hc0.eq_or_lt with hz | hcpos
  · simpa [← hz] using hnorm f
  have hQ (g : L1 μ) : Q g ≤ ‖g‖ :=
    (div_le_iff₀ hcpos).2 (by simpa only [mul_comm ‖g‖ c] using hnorm g)
  have hsq (g : L1 μ) : Q g ^ 2 ≤ Q (g * involutionL1 μ g) := by
    have hs := positiveFunctional_square_bound μ b hc hb g
    let z := positiveFunctional μ b (g * involutionL1 μ g)
    change ‖positiveFunctional μ b g‖ ^ 2 ≤ z.re * c at hs
    change (‖positiveFunctional μ b g‖ / c) ^ 2 ≤ ‖z‖ / c
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcpos) hcpos]
    calc
      _ ≤ z.re * c * c := mul_le_mul_of_nonneg_right hs hc0
      _ = z.re * c ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (sq_nonneg _)
  let a : L1 μ := f * involutionL1 μ f
  -- Repeated squaring stays in the original algebra and preserves self-adjointness.
  let p : ℕ → L1 μ := fun n => Nat.rec a (fun _ g => g * g) n
  have hp_succ (n : ℕ) : p (n + 1) = p n * p n := rfl
  have hself (n : ℕ) : involutionL1 μ (p n) = p n := by
    induction n with
    | zero =>
      change involutionL1 μ (convolution μ f (involutionL1 μ f)) =
        convolution μ f (involutionL1 μ f)
      rw [involutionL1_convolution, involutionL1_involutive μ f]
      exact GroupAlgebraCharacters.convolution_comm μ _ _
    | succ n ih =>
      rw [hp_succ]
      change involutionL1 μ (convolution μ (p n) (p n)) = convolution μ (p n) (p n)
      rw [involutionL1_convolution, ih]
  have hpowers (n : ℕ) : (Q f ^ 2) ^ (2 ^ n : ℕ) ≤ Q (p n) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_one]
      exact hsq f
    | succ n ih =>
      rw [pow_succ (2 : ℕ) n, pow_mul, hp_succ]
      exact (pow_le_pow_left₀ (pow_nonneg (sq_nonneg _) _) ih 2).trans
        (by simpa only [hself n] using hsq (p n))
  have hinr (n : ℕ) : convolutionInr μ (p n) = convolutionInr μ a ^ (2 ^ n : ℕ) := by
    induction n with
    | zero => simp only [pow_zero, pow_one]; rfl
    | succ n ih =>
      rw [hp_succ, convolutionInr_mul, ih, pow_succ (2 : ℕ) n, pow_mul, pow_two]
  have hroot (n : ℕ) : Q f ^ 2 ≤ ‖convolutionInr μ a ^ (2 ^ n : ℕ)‖ ^ (1 / ↑(2 ^ n : ℕ) : ℝ) := by
    have hn : (2 : ℕ) ^ n ≠ 0 := pow_ne_zero _ (by decide)
    have hh := Real.rpow_le_rpow (pow_nonneg (sq_nonneg (Q f)) (2 ^ n))
      ((hpowers n).trans (hQ (p n))) (by positivity : 0 ≤ 1 / (↑(2 ^ n : ℕ) : ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast (sq_nonneg (Q f)) hn] at hh
    simpa only [one_div, ← hinr n, WithLp.unitization_norm_inr] using hh
  have hindex : Tendsto (fun n : ℕ => 2 ^ n - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun m => (eventually_ge_atTop m).mono fun n hn => ?_
    have h := Nat.lt_two_pow_self (n := n)
    omega
  have hlim := (algebraSpectralRadius_root_limit (ConvolutionUnitization μ)
    (convolutionUnitization_banach μ) (convolutionInr μ a)).comp hindex
  have hlim' : Tendsto (fun n : ℕ => ‖convolutionInr μ a ^ (2 ^ n : ℕ)‖ ^
      (1 / ↑(2 ^ n : ℕ) : ℝ)) atTop (𝓝 (M ^ 2)) := by
    have hindex' (n : ℕ) : 2 ^ n - 1 + 1 = (2 ^ n : ℕ) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) n))
    have hr : algebraSpectralRadius ℂ (ConvolutionUnitization μ) (convolutionInr μ a) = M ^ 2 :=
      spectralRadius_convolution_square μ f
    rw [← hr]
    simpa only [Function.comp_def, hindex'] using hlim
  have hM : 0 ≤ M := (norm_nonneg _).trans (fourierNorm_le_sup μ f 1)
  have hle : Q f ≤ M := le_of_sq_le_sq (ge_of_tendsto' hlim' hroot) hM
  exact (div_le_iff₀ hcpos).mp hle |>.trans_eq (mul_comm M c)

end Unitization

end FourierAN06.LCA
