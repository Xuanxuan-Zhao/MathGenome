import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.Caccioppoli

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace FourVolumes.EQ01.C05_01
open Spatial.Spec
open P201 (hGradient hZeroUnderlying)
open P201Specs.Caccioppoli (IsLocalH1)

variable {n : ℕ} {Ω : Domain n}

def Cutoff : Prop :=
  ∀ {d : ℕ} (U V : Domain d), CompactlyContained U V →
    ∃ χ : Test ℝ V, ∃ W : Domain d, closure (U : Set (Space d)) ⊆ W ∧ ∀ x ∈ W, χ x = 1

def Product (χ : Test ℝ Ω) (u : Space n → ℝ) (g : Space n → Space n)
    (w : H10 ℝ Ω) : Prop :=
  (hZeroUnderlying Ω w : Space n → ℝ) =ᵐ[domainMeasure Ω] (fun x => χ x * u x) ∧
  (hGradient w.val : Space n → Space n) =ᵐ[domainMeasure Ω]
    (fun x => χ x • g x + u x • gradient χ x)

abbrev Field (d : ℕ) := Space d → Space d →L[ℝ] Space d

def error (χ : Test ℝ Ω) (A : Field n) (u : Space n → ℝ) (g : Space n → Space n)
    (v : Space n → ℝ) (h : Space n → Space n) (x : Space n) :=
  u x * inner ℝ (A x (gradient χ x)) (h x) - v x * inner ℝ (A x (g x)) (gradient χ x)

def Localization : Prop :=
  ∀ {d : ℕ} (V : Domain d) (u : Space d → ℝ) (g : Space d → Space d),
    IsLocalH1 V u g → ∀ χ : Test ℝ V, ∃ w : H10 ℝ V, Product χ u g w ∧
    ∀ (A : Field d), (∀ U, CompactlyContained U V → MemLp A ∞ (domainMeasure U)) →
    ∀ v : H10 ℝ V, ∃ z : H10 ℝ V, Product χ (hZeroUnderlying V v) (hGradient v.val) z ∧
      (∫ x in V, inner ℝ (A x (hGradient w.val x)) (hGradient v.val x)) =
      (∫ x in V, inner ℝ (A x (g x)) (hGradient z.val x)) +
      ∫ x in V, error χ A u g (hZeroUnderlying V v) (hGradient v.val) x

def Support : Prop :=
  ∀ {d : ℕ} {V : Domain d} (χ : Test ℝ V) (A : Field d) u g v h,
    tsupport (error χ A u g v h) ⊆ tsupport (gradient χ)

def Identity : Prop :=
  ∀ {d : ℕ} (V : Domain d) (u : Space d → ℝ) (g : Space d → Space d),
    IsLocalH1 V u g → ∀ χ φ : Test ℝ V,
      (∫ x in V, error χ (fun _ => ContinuousLinearMap.id ℝ _) u g φ (gradient φ) x) =
      ∫ x in V, (-2 * inner ℝ (gradient χ x) (g x) - u x * laplacian χ x) * φ x

end FourVolumes.EQ01.C05_01
