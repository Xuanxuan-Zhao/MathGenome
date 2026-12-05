import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.AbelianConvolution
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.ConvolutionData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.Haar
import Mathlib.Analysis.Convolution

/-! The L¹ convolution algebra of a second-countable locally compact abelian group. -/
namespace AN06.Groups.AbelianConvolution

open MeasureTheory
open MeasureTheory.Measure
open AN06.Groups.ConvolutionData (convolution involution)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)

universe u

noncomputable def convolutionL1 :
    Specs.AN06.Groups.AbelianConvolution.ConvolutionL1Type.{u} :=
  Specs.AN06.Groups.AbelianConvolution.convolutionL1Value

noncomputable def involutionL1 :
    Specs.AN06.Groups.AbelianConvolution.InvolutionL1Type.{u} :=
  Specs.AN06.Groups.AbelianConvolution.involutionL1Value

section MeasurableGroup

variable {G : Type u} [CommGroup G] [MeasurableSpace G]

local instance additiveMeasurableSpace : MeasurableSpace (Additive G) :=
  ‹MeasurableSpace G›

local instance additiveMeasurableAdd₂ [MeasurableMul₂ G] : MeasurableAdd₂ (Additive G) :=
  ⟨measurable_mul (M := G)⟩

local instance additiveMeasurableNeg [MeasurableInv G] : MeasurableNeg (Additive G) :=
  ⟨measurable_inv (G := G)⟩

local instance additiveSFinite (μ : Measure G) [SFinite μ] :
    @SFinite (Additive G) additiveMeasurableSpace μ :=
  ‹SFinite μ›

local instance additiveIsAddRightInvariant (μ : Measure G) [IsMulRightInvariant μ] :
    @IsAddRightInvariant (Additive G) additiveMeasurableSpace inferInstance μ :=
  ⟨fun a => map_mul_right_eq_self μ a.toMul⟩

local instance additiveIsAddLeftInvariant (μ : Measure G) [IsMulLeftInvariant μ] :
    @IsAddLeftInvariant (Additive G) additiveMeasurableSpace inferInstance μ :=
  ⟨fun a => map_mul_left_eq_self μ a.toMul⟩

local instance additiveIsNegInvariant (μ : Measure G) [IsInvInvariant μ] :
    @IsNegInvariant (Additive G) additiveMeasurableSpace inferInstance μ :=
  ⟨map_inv_eq_self μ⟩

private noncomputable abbrev complexMul : ℂ →L[ℂ] ℂ →L[ℂ] ℂ :=
  ContinuousLinearMap.mul ℂ ℂ

private noncomputable abbrev realMul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.mul ℝ ℝ

/-- On the additive tag the kernel is `x - y`, which is `y⁻¹ * x` in the abelian group. -/
private theorem convolution_eq_additive (μ : Measure G) (f g : G → ℂ) :
    convolution μ f g = MeasureTheory.convolution
      (G := Additive G) f g complexMul μ := by
  funext x
  change (∫ y, f y * g (y⁻¹ * x) ∂μ) = ∫ y, f y * g (x / y) ∂μ
  simp only [div_eq_mul_inv, mul_comm x]

variable {μ : Measure G}

private theorem convolution_smul_left (c : ℂ) (f g : G → ℂ) :
    convolution μ (c • f) g = c • convolution μ f g := by
  simp only [convolution_eq_additive]
  exact MeasureTheory.smul_convolution (G := Additive G) (L := complexMul)

section Inversion

variable [MeasurableInv G] [IsInvInvariant μ]

theorem integrable_involution {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (involution f) μ := by
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp
    hf.comp_inv

theorem involution_congr {f g : G → ℂ} (h : f =ᵐ[μ] g) :
    involution f =ᵐ[μ] involution g := by
  exact (h.comp_tendsto (measurePreserving_inv μ).quasiMeasurePreserving.tendsto_ae).fun_comp star

theorem coe_involutionL1 (f : Lp ℂ 1 μ) :
    (involutionL1 μ f : G → ℂ) =ᵐ[μ] involution f := by
  have h := memLp_one_iff_integrable.mpr (integrable_involution (L1.integrable_coeFn f))
  change MemLp (Specs.AN06.Groups.ConvolutionData.involutionValue f) 1 μ at h
  rw [involutionL1, Specs.AN06.Groups.AbelianConvolution.involutionL1Value, dite_eq_left h]
  exact h.coeFn_toLp

private theorem involutionL1_add (f g : Lp ℂ 1 μ) :
    involutionL1 μ (f + g) = involutionL1 μ f + involutionL1 μ g := by
  apply Lp.ext
  calc
    (involutionL1 μ (f + g) : G → ℂ) =ᵐ[μ] involution ((f : G → ℂ) + g) :=
      (coe_involutionL1 _).trans (involution_congr (Lp.coeFn_add f g))
    _ =ᵐ[μ] involution f + involution g := by
      filter_upwards [] with x
      exact star_add (f x⁻¹) (g x⁻¹)
    _ =ᵐ[μ] (↑(involutionL1 μ f + involutionL1 μ g) : G → ℂ) :=
      ((Lp.coeFn_add _ _).trans ((coe_involutionL1 f).add (coe_involutionL1 g))).symm

private theorem involutionL1_smul (c : ℂ) (f : Lp ℂ 1 μ) :
    involutionL1 μ (c • f) = star c • involutionL1 μ f := by
  apply Lp.ext
  calc
    (involutionL1 μ (c • f) : G → ℂ) =ᵐ[μ] involution (c • (f : G → ℂ)) :=
      (coe_involutionL1 _).trans (involution_congr (Lp.coeFn_smul c f))
    _ =ᵐ[μ] star c • involution f := by
      filter_upwards [] with x
      exact star_smul c (f x⁻¹)
    _ =ᵐ[μ] (↑(star c • involutionL1 μ f) : G → ℂ) :=
      ((Lp.coeFn_smul _ _).trans ((coe_involutionL1 f).const_smul (star c))).symm

private theorem involutionL1_involution (f : Lp ℂ 1 μ) : involutionL1 μ (involutionL1 μ f) = f := by
  apply Lp.ext
  refine (coe_involutionL1 _).trans ((involution_congr (coe_involutionL1 f)).trans ?_)
  filter_upwards [] with x
  change star (star (f (x⁻¹)⁻¹)) = f x
  rw [star_star, inv_inv]

private theorem norm_involutionL1 (f : Lp ℂ 1 μ) : ‖involutionL1 μ f‖ = ‖f‖ := by
  simp only [L1.norm_eq_integral_norm]
  have he : (fun x => ‖involutionL1 μ f x‖) =ᵐ[μ] fun x => ‖involution f x‖ :=
    (coe_involutionL1 f).fun_comp norm
  rw [integral_congr_ae he]
  change (∫ x, ‖star (f x⁻¹)‖ ∂μ) = ∫ x, ‖f x‖ ∂μ
  simp only [norm_star]
  exact integral_inv_eq_self (fun x => ‖f x‖) μ

end Inversion

variable [MeasurableMul₂ G] [MeasurableInv G]
  [SFinite μ] [IsMulRightInvariant μ]

theorem integrable_sections {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => f y * g (y⁻¹ * x)) μ := by
  have h := Integrable.ae_convolution_exists (G := Additive G) complexMul hf hg
  change ∀ᵐ x ∂μ, Integrable (fun y => f y * g (x / y)) μ at h
  simpa only [div_eq_mul_inv, mul_comm] using h

theorem integrable_convolution {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (convolution μ f g) μ := by
  rw [convolution_eq_additive]
  exact Integrable.integrable_convolution (G := Additive G) complexMul hf hg

theorem convolution_congr {f f' g g' : G → ℂ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    convolution μ f g = convolution μ f' g' := by
  simp only [convolution_eq_additive]
  exact MeasureTheory.convolution_congr (G := Additive G) complexMul hf hg

private theorem convolution_assoc_ae {f g k : G → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hk : Integrable k μ) :
    convolution μ (convolution μ f g) k =ᵐ[μ] convolution μ f (convolution μ g k) := by
  -- The iterated convolution of the norms supplies the absolute integrability for Fubini.
  have hgk := Integrable.ae_convolution_exists (G := Additive G) realMul hg.norm hk.norm
  have hgi := Integrable.integrable_convolution (G := Additive G) realMul hg.norm hk.norm
  have hfgk := Integrable.ae_convolution_exists (G := Additive G) realMul hf.norm hgi
  filter_upwards [hfgk] with x hx
  rw [convolution_eq_additive μ (convolution μ f g) k,
    convolution_eq_additive μ f (convolution μ g k),
    convolution_eq_additive μ f g, convolution_eq_additive μ g k]
  exact MeasureTheory.convolution_assoc (G := Additive G)
    complexMul complexMul complexMul complexMul
    (fun a b c => mul_assoc a b c) hf.aestronglyMeasurable hg.aestronglyMeasurable
    hk.aestronglyMeasurable
    (Integrable.ae_convolution_exists (G := Additive G) complexMul hf hg) hgk hx

private theorem integral_norm_convolution_le {f g : G → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, ‖convolution μ f g x‖ ∂μ) ≤ (∫ x, ‖f x‖ ∂μ) * (∫ x, ‖g x‖ ∂μ) := by
  let H : G → ℝ := MeasureTheory.convolution (G := Additive G)
    (fun x => ‖f x‖) (fun x => ‖g x‖) realMul μ
  calc
    (∫ x, ‖convolution μ f g x‖ ∂μ) ≤ ∫ x, H x ∂μ := by
      refine integral_mono (integrable_convolution hf hg).norm
        (Integrable.integrable_convolution (G := Additive G) realMul hf.norm hg.norm) ?_
      intro x
      change ‖∫ y, f y * g (y⁻¹ * x) ∂μ‖ ≤ ∫ y, ‖f y‖ * ‖g (x / y)‖ ∂μ
      simpa only [norm_mul, div_eq_mul_inv, mul_comm x] using
        (norm_integral_le_integral_norm (fun y => f y * g (y⁻¹ * x)) (μ := μ))
    _ = (∫ x, ‖f x‖ ∂μ) * (∫ x, ‖g x‖ ∂μ) :=
      MeasureTheory.integral_convolution (G := Additive G) realMul hf.norm hg.norm

private theorem convolution_add_left_ae {f g k : G → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hk : Integrable k μ) :
    convolution μ (f + g) k =ᵐ[μ] convolution μ f k + convolution μ g k := by
  filter_upwards [integrable_sections hf hk, integrable_sections hg hk] with x h₁ h₂
  change (∫ y, (f y + g y) * k (y⁻¹ * x) ∂μ) =
    (∫ y, f y * k (y⁻¹ * x) ∂μ) + ∫ y, g y * k (y⁻¹ * x) ∂μ
  simp only [add_mul, integral_add h₁ h₂]

theorem coe_convolutionL1 (f g : Lp ℂ 1 μ) :
    (convolutionL1 μ f g : G → ℂ) =ᵐ[μ] convolution μ f g := by
  have h := memLp_one_iff_integrable.mpr
    (integrable_convolution (L1.integrable_coeFn f) (L1.integrable_coeFn g))
  change MemLp (Specs.AN06.Groups.ConvolutionData.convolutionValue μ f g) 1 μ at h
  rw [convolutionL1, Specs.AN06.Groups.AbelianConvolution.convolutionL1Value, dite_eq_left h]
  exact h.coeFn_toLp

private theorem convolutionL1_assoc (f g k : Lp ℂ 1 μ) :
    convolutionL1 μ (convolutionL1 μ f g) k = convolutionL1 μ f (convolutionL1 μ g k) := by
  apply Lp.ext
  calc
    (convolutionL1 μ (convolutionL1 μ f g) k : G → ℂ)
        =ᵐ[μ] convolution μ (convolution μ f g) k :=
      (coe_convolutionL1 _ _).trans (Filter.EventuallyEq.of_eq
        (convolution_congr (coe_convolutionL1 f g) Filter.EventuallyEq.rfl))
    _ =ᵐ[μ] convolution μ f (convolution μ g k) :=
      convolution_assoc_ae (L1.integrable_coeFn f) (L1.integrable_coeFn g) (L1.integrable_coeFn k)
    _ =ᵐ[μ] (convolutionL1 μ f (convolutionL1 μ g k) : G → ℂ) :=
      ((coe_convolutionL1 _ _).trans (Filter.EventuallyEq.of_eq
        (convolution_congr Filter.EventuallyEq.rfl (coe_convolutionL1 g k)))).symm

private theorem convolutionL1_add_left (f g k : Lp ℂ 1 μ) :
    convolutionL1 μ (f + g) k = convolutionL1 μ f k + convolutionL1 μ g k := by
  apply Lp.ext
  calc
    (convolutionL1 μ (f + g) k : G → ℂ) =ᵐ[μ] convolution μ ((f : G → ℂ) + g) k :=
      (coe_convolutionL1 _ _).trans (Filter.EventuallyEq.of_eq
        (convolution_congr (Lp.coeFn_add f g) Filter.EventuallyEq.rfl))
    _ =ᵐ[μ] convolution μ f k + convolution μ g k :=
      convolution_add_left_ae (L1.integrable_coeFn f) (L1.integrable_coeFn g) (L1.integrable_coeFn k)
    _ =ᵐ[μ] (↑(convolutionL1 μ f k + convolutionL1 μ g k) : G → ℂ) :=
      ((Lp.coeFn_add _ _).trans ((coe_convolutionL1 f k).add (coe_convolutionL1 g k))).symm

private theorem convolutionL1_smul_left (c : ℂ) (f g : Lp ℂ 1 μ) :
    convolutionL1 μ (c • f) g = c • convolutionL1 μ f g := by
  apply Lp.ext
  calc
    (convolutionL1 μ (c • f) g : G → ℂ) =ᵐ[μ] convolution μ (c • (f : G → ℂ)) g :=
      (coe_convolutionL1 _ _).trans (Filter.EventuallyEq.of_eq
        (convolution_congr (Lp.coeFn_smul c f) Filter.EventuallyEq.rfl))
    _ =ᵐ[μ] c • convolution μ f g := Filter.EventuallyEq.of_eq (convolution_smul_left c f g)
    _ =ᵐ[μ] (↑(c • convolutionL1 μ f g) : G → ℂ) :=
      ((Lp.coeFn_smul _ _).trans ((coe_convolutionL1 f g).const_smul c)).symm

private theorem norm_convolutionL1_le (f g : Lp ℂ 1 μ) :
    ‖convolutionL1 μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  simp only [L1.norm_eq_integral_norm]
  have he : (fun x => ‖convolutionL1 μ f g x‖) =ᵐ[μ] fun x => ‖convolution μ f g x‖ :=
    (coe_convolutionL1 f g).fun_comp norm
  rw [integral_congr_ae he]
  exact integral_norm_convolution_le (L1.integrable_coeFn f) (L1.integrable_coeFn g)

variable [IsMulLeftInvariant μ] [IsInvInvariant μ]

omit [SFinite μ] [IsMulRightInvariant μ] in
private theorem convolution_comm (f g : G → ℂ) : convolution μ f g = convolution μ g f := by
  simp only [convolution_eq_additive]
  refine MeasureTheory.convolution_symm _ ?_
  exact ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => mul_comm b a

omit [SFinite μ] [IsMulRightInvariant μ] in
private theorem involution_convolution (f g : G → ℂ) :
    involution (convolution μ f g) = convolution μ (involution g) (involution f) := by
  rw [convolution_comm (involution g) (involution f)]
  funext x
  change star (∫ y, f y * g (y⁻¹ * x⁻¹) ∂μ) =
    ∫ y, star (f y⁻¹) * star (g (y⁻¹ * x)⁻¹) ∂μ
  calc
    _ = ∫ y, star (f y * g (y⁻¹ * x⁻¹)) ∂μ :=
      (integral_conj (f := fun y => f y * g (y⁻¹ * x⁻¹))).symm
    _ = ∫ y, star (f y⁻¹ * g ((y⁻¹)⁻¹ * x⁻¹)) ∂μ :=
      (integral_inv_eq_self (fun y => star (f y * g (y⁻¹ * x⁻¹))) μ).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [inv_inv, mul_inv_rev, star_mul, mul_comm]

private theorem convolutionL1_comm (f g : Lp ℂ 1 μ) :
    convolutionL1 μ f g = convolutionL1 μ g f := by
  apply Lp.ext
  exact (coe_convolutionL1 f g).trans
    ((Filter.EventuallyEq.of_eq (convolution_comm f g)).trans (coe_convolutionL1 g f).symm)

private theorem involutionL1_convolution (f g : Lp ℂ 1 μ) :
    involutionL1 μ (convolutionL1 μ f g) = convolutionL1 μ (involutionL1 μ g) (involutionL1 μ f) := by
  apply Lp.ext
  calc
    (involutionL1 μ (convolutionL1 μ f g) : G → ℂ) =ᵐ[μ] involution (convolution μ f g) :=
      (coe_involutionL1 _).trans (involution_congr (coe_convolutionL1 f g))
    _ =ᵐ[μ] convolution μ (involution g) (involution f) :=
      Filter.EventuallyEq.of_eq (involution_convolution f g)
    _ =ᵐ[μ] (convolutionL1 μ (involutionL1 μ g) (involutionL1 μ f) : G → ℂ) :=
      ((coe_convolutionL1 _ _).trans (Filter.EventuallyEq.of_eq
        (convolution_congr (coe_involutionL1 g) (coe_involutionL1 f)))).symm

end MeasurableGroup

section Borel

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

/-- The representative convolution and involution make complex L¹ a commutative
Banach algebra with an isometric involution, for any Haar measure on the group. -/
theorem convolutionAlgebra {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : @Measure G (borel G)) (hμ : leftHaarValue μ) :
    Specs.AN06.Groups.AbelianConvolution.IsConvolutionAlgebra μ
      (convolutionL1 μ) (involutionL1 μ) := by
  have : IsFiniteMeasureOnCompacts μ := ⟨fun {K} hK => hμ.2.1.1 K hK⟩
  let hInv := Haar.abelian_haar_invariance μ hμ
  have : IsInvInvariant μ := ⟨hInv.2.2.map_eq⟩
  have : IsMulLeftInvariant μ := ⟨fun x => (Haar.haar_measurePreserving_mul_left μ hμ x).map_eq⟩
  have : IsMulRightInvariant μ :=
    ⟨fun x => (Haar.haar_measurePreserving_mul_right μ hInv.2.1 x).map_eq⟩
  refine
    { sigmaFinite := inferInstance
      integrable_sections := fun _ _ => integrable_sections
      integrable_convolution := fun _ _ => integrable_convolution
      integrable_involution := fun _ => integrable_involution
      coe_convolution := ?_
      coe_involution := ?_
      mul_assoc := convolutionL1_assoc
      mul_comm := convolutionL1_comm
      add_mul := convolutionL1_add_left
      mul_add := ?_
      smul_mul := convolutionL1_smul_left
      mul_smul := ?_
      norm_mul_le := norm_convolutionL1_le
      complete := inferInstance
      inv_add := involutionL1_add
      inv_smul := involutionL1_smul
      inv_inv := involutionL1_involution
      inv_mul := involutionL1_convolution
      norm_inv := norm_involutionL1 }
  · intro f g F H hf hg
    exact (coe_convolutionL1 f g).trans (Filter.EventuallyEq.of_eq (convolution_congr hf hg))
  · intro f F hf
    exact (coe_involutionL1 f).trans (involution_congr hf)
  · intro f g k
    rw [convolutionL1_comm f (g + k), convolutionL1_add_left,
      convolutionL1_comm g f, convolutionL1_comm k f]
  · intro c f g
    rw [convolutionL1_comm f (c • g), convolutionL1_smul_left, convolutionL1_comm g f]

end Borel

end AN06.Groups.AbelianConvolution
