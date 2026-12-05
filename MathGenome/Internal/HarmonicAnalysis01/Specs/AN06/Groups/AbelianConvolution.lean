import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ConvolutionData
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch21.HaarDefinition
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The convolution algebra part of AN06-D01-02. -/
namespace Specs.AN06.Groups.AbelianConvolution

open MeasureTheory
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)

universe u

abbrev ConvolutionL1Type :=
  ∀ {G : Type u} [Group G] [MeasurableSpace G] (μ : Measure G),
    Lp ℂ 1 μ → Lp ℂ 1 μ → Lp ℂ 1 μ

abbrev InvolutionL1Type :=
  ∀ {G : Type u} [Group G] [MeasurableSpace G] (μ : Measure G),
    Lp ℂ 1 μ → Lp ℂ 1 μ

/-- Take the L¹ class of the representative integral when it is in L¹.
The Haar theorem establishes this membership for every pair of inputs. -/
noncomputable def convolutionL1Value : ConvolutionL1Type.{u} := by
  classical
  exact fun μ f g =>
    if h : MemLp (ConvolutionData.convolutionValue μ f g) 1 μ then h.toLp _ else 0

/-- Take the L¹ class of the conjugate at the inverse when it is in L¹.
The Haar theorem establishes this membership for every input. -/
noncomputable def involutionL1Value : InvolutionL1Type.{u} := by
  classical
  exact fun μ f =>
    if h : MemLp (ConvolutionData.involutionValue f) 1 μ then h.toLp _ else 0

/-- The representative formulas and the laws of the nonunital commutative
Banach algebra and its conjugate-linear involution, on the native L¹ space. -/
structure IsConvolutionAlgebra {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) (conv : Lp ℂ 1 μ → Lp ℂ 1 μ → Lp ℂ 1 μ)
    (inv : Lp ℂ 1 μ → Lp ℂ 1 μ) : Prop where
  sigmaFinite : SigmaFinite μ
  integrable_sections (F H : G → ℂ) (hF : Integrable F μ) (hH : Integrable H μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => F y * H (y⁻¹ * x)) μ
  integrable_convolution (F H : G → ℂ) (hF : Integrable F μ) (hH : Integrable H μ) :
    Integrable (ConvolutionData.convolutionValue μ F H) μ
  integrable_involution (F : G → ℂ) (hF : Integrable F μ) :
    Integrable (ConvolutionData.involutionValue F) μ
  coe_convolution {f g : Lp ℂ 1 μ} {F H : G → ℂ}
    (hf : (f : G → ℂ) =ᵐ[μ] F) (hg : (g : G → ℂ) =ᵐ[μ] H) :
    (conv f g : G → ℂ) =ᵐ[μ] ConvolutionData.convolutionValue μ F H
  coe_involution {f : Lp ℂ 1 μ} {F : G → ℂ} (hf : (f : G → ℂ) =ᵐ[μ] F) :
    (inv f : G → ℂ) =ᵐ[μ] ConvolutionData.involutionValue F
  mul_assoc (f g h : Lp ℂ 1 μ) : conv (conv f g) h = conv f (conv g h)
  mul_comm (f g : Lp ℂ 1 μ) : conv f g = conv g f
  add_mul (f g h : Lp ℂ 1 μ) : conv (f + g) h = conv f h + conv g h
  mul_add (f g h : Lp ℂ 1 μ) : conv f (g + h) = conv f g + conv f h
  smul_mul (c : ℂ) (f g : Lp ℂ 1 μ) : conv (c • f) g = c • conv f g
  mul_smul (c : ℂ) (f g : Lp ℂ 1 μ) : conv f (c • g) = c • conv f g
  norm_mul_le (f g : Lp ℂ 1 μ) : ‖conv f g‖ ≤ ‖f‖ * ‖g‖
  complete : CompleteSpace (Lp ℂ 1 μ)
  inv_add (f g : Lp ℂ 1 μ) : inv (f + g) = inv f + inv g
  inv_smul (c : ℂ) (f : Lp ℂ 1 μ) : inv (c • f) = star c • inv f
  inv_inv (f : Lp ℂ 1 μ) : inv (inv f) = f
  inv_mul (f g : Lp ℂ 1 μ) : inv (conv f g) = conv (inv g) (inv f)
  norm_inv (f : Lp ℂ 1 μ) : ‖inv f‖ = ‖f‖

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

def convolutionAlgebra : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : @Measure G (borel G)), leftHaarValue μ →
    IsConvolutionAlgebra μ (convolutionL1Value μ) (involutionL1Value μ)

end Specs.AN06.Groups.AbelianConvolution
