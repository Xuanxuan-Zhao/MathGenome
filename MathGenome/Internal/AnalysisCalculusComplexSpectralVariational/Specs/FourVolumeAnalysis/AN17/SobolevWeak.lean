import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Weak

open Filter TopologicalSpace VariationalNotes.Sobolev VariationalNotes.Existence.Specs
open scoped Topology
namespace FourVolumeAnalysis.AN17.Sobolev.Spec

def Banach : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent),
    CompleteSpace (W1p Ω m p)

def Reflexive : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent),
    1 < p.real → IsReflexive (W1p Ω m p)

def ZeroStructure : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent),
    CompleteSpace (W1pZero Ω m p) ∧ (1 < p.real → IsReflexive (W1pZero Ω m p))

def AffineWeakClosed : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent) (u₀ : W1p Ω m p),
    @IsClosed _ (weakTopology (W1p Ω m p)) (affineClass Ω m p u₀)

def WeakFields : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent)
    (a : ℕ → W1p Ω m p) (u : W1p Ω m p), WeaklyConverges a u →
    (∀ f : ValueLp Ω m p →L[ℝ] ℝ,
      Tendsto (fun n => f (value Ω m p (a n))) atTop (𝓝 (f (value Ω m p u)))) ∧
    (∀ g : GradientLp Ω m p →L[ℝ] ℝ,
      Tendsto (fun n => g (gradient Ω m p (a n))) atTop (𝓝 (g (gradient Ω m p u))))

def WeakOfValue : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent), 1 < p.real →
    ∀ (a : ℕ → W1p Ω m p) (u : W1p Ω m p), Bornology.IsBounded (Set.range a) →
    Tendsto (fun n => value Ω m p (a n)) atTop (𝓝 (value Ω m p u)) →
    WeaklyConverges a u

def WeakZeroIff : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent)
    (a : ℕ → W1pZero Ω m p) (u : W1pZero Ω m p),
    WeaklyConverges (fun n => (a n).val) u.val ↔
      ∀ f : W1pZero Ω m p →L[ℝ] ℝ, Tendsto (fun n => f (a n)) atTop (𝓝 (f u))

end FourVolumeAnalysis.AN17.Sobolev.Spec
