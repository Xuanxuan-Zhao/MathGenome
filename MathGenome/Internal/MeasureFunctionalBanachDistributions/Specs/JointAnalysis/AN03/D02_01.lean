import MathGenome.Internal.RealAnalysis.D11.Ch20.PairingNormEndpoint
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C01_01

open Set MeasureTheory D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u v

namespace Specs.JointAnalysis.AN03.D02_01

def essentialLEType := ∀ {X : Type u} [MeasurableSpace X], Measure X → Set X → Set X → Prop

def essentialLEValue {X : Type u} [MeasurableSpace X] (μ : Measure X) (E F : Set X) : Prop :=
  μ (E \ F) = 0

def essentialSupType :=
  ∀ {X : Type u} [MeasurableSpace X], Measure X → Set (Set X) → Set X → Prop

def essentialSupValue {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (A : Set (Set X)) (G : Set X) : Prop :=
  MeasurableSet G ∧ (∀ E ∈ A, essentialLEValue μ E G) ∧
    ∀ H, MeasurableSet H → (∀ E ∈ A, essentialLEValue μ E H) → essentialLEValue μ G H

def propertyType := ∀ {X : Type u} [MeasurableSpace X], Measure X → Prop

def localizableValue {X : Type u} [MeasurableSpace X] (μ : Measure X) : Prop :=
  semifinite μ ∧ ∀ A : Set (Set X), (∀ E ∈ A, MeasurableSet E) →
    ∃ G, essentialSupValue μ A G

def strictDecompositionType :=
  ∀ {X : Type u} [MeasurableSpace X], Measure X → ∀ {ι : Type v}, (ι → Set X) → Prop

def strictDecompositionValue {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {ι : Type v} (P : ι → Set X) : Prop :=
  (∀ i, MeasurableSet (P i) ∧ μ (P i) < ∞) ∧
  Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = univ ∧
  (∀ E, MeasurableSet E ↔ ∀ i, MeasurableSet (E ∩ P i)) ∧
  ∀ E, MeasurableSet E → μ E = ∑' i, μ (E ∩ P i)

def strictlyLocalizableValue {X : Type u} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ (ι : Type u) (P : ι → Set X), strictDecompositionValue μ P

def locallyDeterminedValue {X : Type u} [MeasurableSpace X] (μ : Measure X) : Prop :=
  semifinite μ ∧ ∀ E : Set X,
    (∀ F, MeasurableSet F → μ F < ∞ → MeasurableSet (E ∩ F)) → MeasurableSet E

def sigmaFinite_iff : Prop := Specs.JointAnalysis.AN03.C01_01.sigmaFinite_iff.{u}

def semifinite_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), semifinite μ ↔
    ∀ E, MeasurableSet E → μ E = ∞ →
      ∃ F, F ⊆ E ∧ MeasurableSet F ∧ 0 < μ F ∧ μ F < ∞

def arbitrarySum : Prop :=
  ∀ {ι : Type v} (f : ι → ℝ≥0∞), ∑' i, f i = ⨆ I : Finset ι, ∑ i ∈ I, f i

def essentialSup_unique : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {μ : Measure X} {A : Set (Set X)} {G H : Set X},
    essentialSupValue μ A G → essentialSupValue μ A H → G =ᵐ[μ] H

def essentialSup_iUnion : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) {ι : Type v} [Countable ι]
    (E : ι → Set X), (∀ i, MeasurableSet (E i)) → essentialSupValue μ (range E) (⋃ i, E i)

end Specs.JointAnalysis.AN03.D02_01
