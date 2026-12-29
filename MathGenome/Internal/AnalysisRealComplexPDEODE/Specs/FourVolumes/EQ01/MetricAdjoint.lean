import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open MeasureTheory Matrix
open scoped ContDiff ComplexOrder
namespace FourVolumes.EQ01.MetricAdjoint.Spec
open Spatial.Spec Symbols.Spec

variable {n N M m : ℕ}
abbrev MetricField (n N : ℕ) := Space n → Matrix (Fin N) (Fin N) ℂ
abbrev Field (n N : ℕ) := Space n → Fin N → ℂ
def Smooth (Ω : Domain n) (u : Field n N) :=
  ∀ j, ContDiffOn ℝ ∞ (fun x => u x j) Ω

def weight (ρ : Space n → ℝ) (H : MetricField n N) (x : Space n) :=
  (ρ x : ℂ) • H x

def pairing (W : MetricField n N) (u v : Field n N) (x : Space n) :=
  ∑ j, u x j * star ((W x).mulVec (v x) j)

def flux (A : Coefficients ℂ n N M m) (W : MetricField n M) (a : Index n m)
    (x : Space n) := (A x a)ᴴ * W x

def divergence (A : Coefficients ℂ n N M m) (W : MetricField n M)
    (v : Field n M) (x : Space n) (j : Fin N) :=
  ∑ a, (-1 : ℂ) ^ a.2.val.card *
    multiPartial (fun y => (flux A W a y).mulVec (v y) j) a.2.val x

def adjoint (A : Coefficients ℂ n N M m) (U : MetricField n N) (W : MetricField n M)
    (v : Field n M) (x : Space n) :=
  ((U x)⁻¹).mulVec (divergence A W v x)

/-- A jet formula represents the operator on smooth fields. Its restriction to
pure order m jets is given by the top coefficients B, independently of all lower slots. -/
def Represents (Ω : Domain n) (P : Field n M → Field n N)
    (B : Coefficients ℂ n M N m) :=
  ∀ x ∈ Ω, ∃ L : Jet ℂ n M m →ₗ[ℂ] (Fin N → ℂ),
    (∀ v, Smooth Ω v → P v x = L (jet m v x)) ∧
    ∀ z, (∀ a : Index n m, a.1.val < m → z a = 0) →
      L z = ∑ a with a.1.val = m, (B x a).mulVec (z a)

def Statement : Prop :=
  ∀ {n N M m : ℕ} (Ω : Domain n) (A : Coefficients ℂ n N M m)
    (ρ : Space n → ℝ) (H : MetricField n N) (G : MetricField n M),
    (∀ a j k, ContDiffOn ℝ ∞ (fun x => A x a j k) Ω) →
    ContDiffOn ℝ ∞ ρ Ω → (∀ x ∈ Ω, 0 < ρ x) →
    (∀ j k, ContDiffOn ℝ ∞ (fun x => H x j k) Ω) →
    (∀ x ∈ Ω, (H x).PosDef) →
    (∀ j k, ContDiffOn ℝ ∞ (fun x => G x j k) Ω) →
    (∀ x ∈ Ω, (G x).PosDef) →
    let U := weight ρ H
    let W := weight ρ G
    let P := adjoint A U W
    (∀ (φ : Fin N → Test ℂ Ω) (v : Field n M), Smooth Ω v →
      let u : Field n N := fun x j => φ j x
      (∫ x in (Ω : Set (Space n)), pairing W (action A u) v x) =
        ∫ x in (Ω : Set (Space n)), pairing U u (P v) x) ∧
    ∃ B : Coefficients ℂ n M N m, Represents Ω P B ∧
      ∀ x ∈ Ω, ∀ ξ, principalSymbol B x ξ =
        (H x)⁻¹ * (principalSymbol A x ξ)ᴴ * G x
end FourVolumes.EQ01.MetricAdjoint.Spec
