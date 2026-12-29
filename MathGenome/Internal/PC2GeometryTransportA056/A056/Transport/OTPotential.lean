import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential

noncomputable section
open scoped RealInnerProductSpace
namespace A056.OTPotential

namespace Checked

abbrev lineIsometry : E 1 ≃ₗᵢ[ℝ] ℝ := A056.OTPotential.lineIsometry

abbrev finiteDomain {V : Type} : (V → EReal) → Set V := A056.OTPotential.finiteDomain

abbrev epigraph {V : Type} : (V → EReal) → Set (V × ℝ) := A056.OTPotential.epigraph

abbrev ProperConvex {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → Prop := A056.OTPotential.ProperConvex

abbrev subdifferential {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → V → Set V := A056.OTPotential.subdifferential

abbrev subgradientImage {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → Set V → Set V := A056.OTPotential.subgradientImage

abbrev conjugate {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → V → EReal := A056.OTPotential.conjugate

abbrev realPart {V : Type} : (V → EReal) → V → ℝ := A056.OTPotential.realPart

abbrev DifferentiableAt {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (V → EReal) → V → Prop := A056.OTPotential.DifferentiableAt

abbrev HasGradientAt {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] : (V → EReal) → V → V → Prop := A056.OTPotential.HasGradientAt

abbrev gradient {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] : (V → EReal) → V → V := A056.OTPotential.gradient

end Checked

end A056.OTPotential
