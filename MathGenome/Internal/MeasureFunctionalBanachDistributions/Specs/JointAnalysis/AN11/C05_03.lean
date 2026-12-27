import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BesovCharts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BesovGagliardo
import MathGenome.Internal.FourierSobolev.Specs.P102.Fractional.LocalizationPullback

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp)
open Specs.JointAnalysis.AN11.BandBounds Specs.JointAnalysis.AN11.BesovCharts
namespace Specs.JointAnalysis.AN11.C05_03

/-- Distinct frequency monomials of total degree r, removing permutations. -/
def symbols (d r : ℕ) : Finset (Euclidean d → ℂ) := by
  classical
  exact Finset.univ.image (@monomial d r)

def derivativeNorm {d : ℕ} (R : InhomogeneousResolution d) (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (r : ℕ) (f : EuclideanLp d p) :=
  ‖f‖ₑ + ∑ a ∈ symbols d r,
    inhomogeneousBesovNorm R s p p (Tempered.multiplier a (Tempered.regularLp f))

def derivativesType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (R : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → 0 < s → ∀ r : ℕ,
  (∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ f : EuclideanLp d p,
    normB R (s+r) f ≤ C * derivativeNorm R s r f ∧
    derivativeNorm R s r f ≤ C * normB R (s+r) f) ∧
  (∀ T : Tempered.Distribution d, T ∈ InhomogeneousBesov R (s+r) p p ↔
    ∃ f : EuclideanLp d p, Tempered.regularLp f = T ∧ derivativeNorm R s r f < ∞)

structure Chart (d : ℕ) where
  G : Set (Euclidean d)
  H : Set (Euclidean d)
  source : IsOpen G
  target : IsOpen H
  change : G ≃ₜ H
  K : ℝ≥0
  K' : ℝ≥0
  forward : LipschitzWith K change
  backward : LipschitzWith K' change.symm
  φ : Euclidean d → ℂ
  L : ℝ≥0
  M : ℝ≥0
  lip : LipschitzOnWith L φ G
  bound : ∀ x ∈ G, ‖φ x‖ ≤ M
  δ : ℝ
  pos : 0 < δ
  interior : ∀ x ∈ G, φ x ≠ 0 → ∀ y ∉ G, δ ≤ dist x y

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def Chart.localize (a : Chart d) (u : Euclidean d → ℂ) :=
  a.G.indicator (fun x => a.φ x * P102.Fractional.Pullback.raw a.change u x)

def localizedType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (R : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → 0 < s → s < 1 →
    ∀ a : Chart d, ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ f : EuclideanLp d p, normB R s f < ∞ → ∃ g : EuclideanLp d p,
      ⇑g =ᵐ[volume] a.localize f ∧ normB R s g ≤ C * normB R s f

def RechartsLip {ι κ : Type} [Fintype ι] (a : κ → ι → Chart d)
    (f : ι → EuclideanLp d p) (g : κ → EuclideanLp d p) : Prop :=
  ∀ k, ⇑(g k) =ᵐ[volume] fun x => ∑ i, (a k i).localize (f i) x

def lipAtlasType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (R : InhomogeneousResolution d) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → 0 < s → s < 1 →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ι → Chart d)
      (b : ι → κ → Chart d), ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (f : ι → EuclideanLp d p) (g : κ → EuclideanLp d p),
      RechartsLip a f g → RechartsLip b g f →
      (∑ k, normB R s (g k)) ≤ C * ∑ i, normB R s (f i) ∧
      (∑ i, normB R s (f i)) ≤ C * ∑ k, normB R s (g k)

def bandDescriptionsType : Prop :=
  BesovGagliardo.equivalenceType ∧ derivativesType ∧ Differences.diagonalDifferencesType ∧
  boundedType ∧ atlasType ∧ localizedType ∧ lipAtlasType

open _root_.P102.Fractional

namespace Point

def equivalenceType : Prop :=
  ∀ (r : InhomogeneousResolution 0) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → 0 < s → s < 1 →
  (∃ A B : ℝ≥0∞, 0 < A ∧ A < ∞ ∧ 0 < B ∧ B < ∞ ∧
    ∀ f : EuclideanLp 0 p,
      inhomogeneousBesovNorm r s p p (Tempered.regularLp f) ≤
        A * (‖f‖ₑ + seminorm Set.univ s p f) ∧
      ‖f‖ₑ + seminorm Set.univ s p f ≤
        B * inhomogeneousBesovNorm r s p p (Tempered.regularLp f)) ∧
  (∀ T : Tempered.Distribution 0, T ∈ InhomogeneousBesov r s p p ↔
    ∃ f : EuclideanLp 0 p, Tempered.regularLp f = T ∧ seminorm Set.univ s p f < ∞ ∧
      ∀ g : EuclideanLp 0 p, Tempered.regularLp g = T → g = f)

def derivativesType : Prop :=
  ∀ (R : InhomogeneousResolution 0) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → 0 < s → ∀ r : ℕ,
  (∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ f : EuclideanLp 0 p,
    normB R (s+r) f ≤ C * derivativeNorm R s r f ∧
    derivativeNorm R s r f ≤ C * normB R (s+r) f) ∧
  (∀ T : Tempered.Distribution 0, T ∈ InhomogeneousBesov R (s+r) p p ↔
    ∃ f : EuclideanLp 0 p, Tempered.regularLp f = T ∧ derivativeNorm R s r f < ∞)

def diagonalDifferencesType : Prop :=
  ∀ (r : InhomogeneousResolution 0) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → ∀ m : ℕ,
    0 < s → s < m → Differences.Characterization r s p p m

def boundedType : Prop :=
  ∀ (r : InhomogeneousResolution 0) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ⊤ → 0 < s →
    ∀ a : Transition 0, ∃ L : EuclideanLp 0 p →L[ℂ] EuclideanLp 0 p, Acts a L ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f, normB r s (L f) ≤ C * normB r s f

def atlasType : Prop :=
  ∀ (r : InhomogeneousResolution 0) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ⊤ → 0 < s →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ι → Transition 0)
      (b : ι → κ → Transition 0), ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (f : ι → EuclideanLp 0 p) (g : κ → EuclideanLp 0 p),
      Recharts a f g → Recharts b g f →
      (∑ k, normB r s (g k)) ≤ C * ∑ i, normB r s (f i) ∧
      (∑ i, normB r s (f i)) ≤ C * ∑ k, normB r s (g k)

def localizedType : Prop :=
  ∀ (R : InhomogeneousResolution 0) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → 0 < s → s < 1 →
    ∀ a : Chart 0, ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ f : EuclideanLp 0 p, normB R s f < ∞ → ∃ g : EuclideanLp 0 p,
      ⇑g =ᵐ[volume] a.localize f ∧ normB R s g ≤ C * normB R s f

def lipAtlasType : Prop :=
  ∀ (R : InhomogeneousResolution 0) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → 0 < s → s < 1 →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ι → Chart 0)
      (b : ι → κ → Chart 0), ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (f : ι → EuclideanLp 0 p) (g : κ → EuclideanLp 0 p),
      RechartsLip a f g → RechartsLip b g f →
      (∑ k, normB R s (g k)) ≤ C * ∑ i, normB R s (f i) ∧
      (∑ i, normB R s (f i)) ≤ C * ∑ k, normB R s (g k)

end Point

def pointDescriptionsType : Prop :=
  Point.equivalenceType ∧ Point.derivativesType ∧ Point.diagonalDifferencesType ∧
  Point.boundedType ∧ Point.atlasType ∧ Point.localizedType ∧ Point.lipAtlasType

end Specs.JointAnalysis.AN11.C05_03
