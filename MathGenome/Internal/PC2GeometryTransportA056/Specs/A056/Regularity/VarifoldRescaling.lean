import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace A056.Rescaling

variable {N m : ℕ} {U W : Set (E N)}

def forward (a : E N) (r : ℝ) (Q : E N ≃ₗᵢ[ℝ] E N) (x : E N) :=
  Q (η a r x)

def back (a : E N) (r : ℝ) (Q : E N ≃ₗᵢ[ℝ] E N) (y : E N) :=
  r • Q.symm y + a

def laws : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m)
    (a : E N) (r : ℝ) (_hr : 0 < r) (Q : E N ≃ₗᵢ[ℝ] E N),
  let f := forward a r Q
  let g := back a r Q
  let d := r⁻¹ ^ m
  ∃ F : C1Diffeomorphism U (f '' U), F.val = (f,g) ∧
  ∀ (W : Set (E N)) (_ : IsOpen W) (i : W ⊆ f '' U),
  ∃ (B : Varifold W m) (j : W → U),
    B.val = (V.push F).comap (fun z : GrassmannBundle W m =>
      (Set.inclusion i z.1, z.2)) ∧
    (∀ y, (j y).val = g y.val) ∧
    B.weight = ENNReal.ofReal d • V.weight.comap j ∧
    B.M = j ⁻¹' V.M ∧
    (∀ (y : W) (c : ℝ≥0∞), B.HasTheta y c ↔ V.HasTheta (j y) c) ∧
    (∀ X : VariationTest W, ∃ Y : VariationTest U,
      Y.val = (fun x => Q.symm (X.val (f x))) ∧
      B.firstVariation X = (d * r) * V.firstVariation Y) ∧
    (∀ ν, V.HasFirstVariation ν → ∃ τ, B.HasFirstVariation τ ∧
      τ.variation = ENNReal.ofReal (d * r) • ν.variation.comap j) ∧
    (∀ H, V.HasGeneralizedMeanCurvature H →
      B.HasGeneralizedMeanCurvature (fun y => r • Q (H (j y)))) ∧
    (∀ (H : U → E N) (s : Set W) (p : ℝ≥0∞), MeasurableSet s → p ≠ 0 →
      eLpNorm (fun y => r • Q (H (j y))) p (B.weight.restrict s) =
        ENNReal.ofReal (r ^ (1 - (m : ℝ) / p.toReal)) *
          eLpNorm H p (V.weight.restrict (j '' s)))
end A056.Rescaling
