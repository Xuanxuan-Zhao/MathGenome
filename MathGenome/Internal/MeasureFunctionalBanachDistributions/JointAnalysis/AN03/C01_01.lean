import MathGenome.Internal.RealAnalysis.D11.Ch01.MeasureDefinitions

open Set MeasureTheory D11.Ch01.MeasureDefinitions
open scoped ENNReal

universe u v

namespace JointAnalysis.AN03.C01_01

def nullSet {X : Type u} [MeasurableSpace X] (μ : Measure X) (s : Set X) : Prop :=
  ∃ N, s ⊆ N ∧ MeasurableSet N ∧ μ N = 0

theorem sigmaAlgebra_iff :
  ∀ {X : Type u} (A : Set (Set X)),
    (∃ m : MeasurableSpace X, ∀ s, MeasurableSet[m] s ↔ s ∈ A) ↔
      univ ∈ A ∧ (∀ s ∈ A, sᶜ ∈ A) ∧
      (∀ E : ℕ → Set X, (∀ n, E n ∈ A) → (⋃ n, E n) ∈ A) := by
  intro X A
  constructor
  · rintro ⟨m, hm⟩
    let : MeasurableSpace X := m
    exact ⟨(hm univ).mp MeasurableSet.univ, fun s hs => (hm sᶜ).mp ((hm s).mpr hs).compl,
      fun E hE => (hm _).mp (MeasurableSet.iUnion fun n => (hm _).mpr (hE n))⟩
  · rintro ⟨hu, hc, hi⟩
    exact ⟨{
      MeasurableSet' := fun s => s ∈ A
      measurableSet_empty := by simpa using hc univ hu
      measurableSet_compl := hc
      measurableSet_iUnion := hi
    }, fun _ => Iff.rfl⟩

theorem algebra_iff :
  ∀ {X : Type u} (A : Set (Set X)),
    IsSetAlgebra A ↔ univ ∈ A ∧ (∀ s ∈ A, sᶜ ∈ A) ∧
      (∀ s ∈ A, ∀ t ∈ A, s ∪ t ∈ A) := by
  intro X A
  exact D11.Ch01.SetSystems.algebra_iff A

theorem finiteUnion :
  ∀ {X : Type u} {ι : Type v} {A : Set (Set X)}, IsSetAlgebra A →
    ∀ (I : Finset ι) (E : ι → Set X), (∀ i ∈ I, E i ∈ A) → (⋃ i ∈ I, E i) ∈ A := by
  intro X ι A h I E hE
  exact h.biUnion_mem I hE

theorem trace_iff :
  ∀ {X : Type u} [m : MeasurableSpace X] (E : Set X),
    (inferInstance : MeasurableSpace E) = m.comap (Subtype.val : E → X) ∧
    ∀ B : Set E, MeasurableSet B ↔
      ∃ A : Set X, MeasurableSet A ∧ (Subtype.val : E → X) '' B = E ∩ A := by
  intro X m E
  exact ⟨rfl, D11.Ch01.SetSystems.trace_image_iff m E⟩

theorem measure_laws :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), μ ∅ = 0 ∧
    ∀ {ι : Type v} [Countable ι] (E : ι → Set X), (∀ i, MeasurableSet (E i)) →
      (Pairwise fun i j => Disjoint (E i) (E j)) →
      μ (⋃ i, E i) = ∑' i, μ (E i) := by
  intro X m μ
  refine ⟨measure_empty, ?_⟩
  intro ι hι E hE hd
  exact measure_iUnion hd hE

theorem measure_correspondence :
  ∀ {X : Type u} [MeasurableSpace X] (p : SourceMeasure X),
    ∃! μ : Measure X, ∀ (s : Set X) (hs : MeasurableSet s), μ s = p.value ⟨s, hs⟩ := by
  intro X m p
  exact D11.Ch01.MeasureDefinitions.measure_correspondence p

theorem finite_iff :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), IsFiniteMeasure μ ↔ μ univ < ∞ := by
  intro X m μ
  exact isFiniteMeasure_iff μ

theorem sigmaFinite_iff :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    SigmaFinite μ ↔ ∃ E : ℕ → Set X,
      (∀ n, MeasurableSet (E n) ∧ μ (E n) < ∞) ∧ (⋃ n, E n) = univ := by
  intro X m μ
  exact D11.Ch01.MeasureDefinitions.sigmaFinite_iff μ

theorem exhaustion_iff :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    SigmaFinite μ ↔ ∃ E : ℕ → Set X, Monotone E ∧
      (∀ n, MeasurableSet (E n) ∧ μ (E n) < ∞) ∧ (⋃ n, E n) = univ := by
  intro X m μ
  constructor
  · intro h
    let : SigmaFinite μ := h
    exact ⟨spanningSets μ, monotone_spanningSets μ,
      fun n => ⟨measurableSet_spanningSets μ n, measure_spanningSets_lt_top μ n⟩,
      iUnion_spanningSets μ⟩
  · rintro ⟨E, _, hE, hu⟩
    exact (sigmaFinite_iff μ).mpr ⟨E, hE, hu⟩

theorem null_iff :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (s : Set X),
    nullSet μ s ↔ μ s = 0 := by
  intro X m μ s
  exact D11.Ch01.MeasureDefinitions.negligible_iff μ s

theorem complete_iff :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    μ.IsComplete ↔ ∀ s, nullSet μ s → MeasurableSet s := by
  intro X m μ
  exact (D11.Ch01.MeasureDefinitions.complete_iff μ).symm

end JointAnalysis.AN03.C01_01
