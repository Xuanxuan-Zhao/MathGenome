import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C04_03

namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04 Set

def degree_id : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {y : E n}, IsOpen U → Bornology.IsBounded U →
    y ∈ U → degreeValue id U y = 1

def degree_exists : Prop :=
  ∀ {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n},
    admissibleValue F U y → degreeValue F U y ≠ 0 → ∃ x ∈ U, F x = y

def degree_homotopy : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} (H : ℝ × E n → E n) (y : ℝ → E n),
    IsOpen U → Bornology.IsBounded U →
    ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U) → ContinuousOn y (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, y t ∉ (fun x => H (t,x)) '' frontier U) →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      degreeValue (fun x => H (s,x)) U (y s) = degreeValue (fun x => H (t,x)) U (y t)

def degree_additive : Prop :=
  ∀ {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n},
    admissibleValue F U y → ∀ {ι : Type} [Fintype ι] (V : ι → Set (E n)),
    (∀ i, IsOpen (V i)) → (∀ i, V i ⊆ U) → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ closure U, F x = y → x ∈ ⋃ i, V i) →
    (∀ i, admissibleValue F (V i) y) ∧ degreeValue F U y = ∑ i, degreeValue F (V i) y

def degree_excision : Prop :=
  ∀ {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n},
    admissibleValue F U y → ∀ {V}, IsOpen V → V ⊆ U →
    (∀ x ∈ closure U, F x = y → x ∈ V) →
    admissibleValue F V y ∧ degreeValue F U y = degreeValue F V y

end Specs.FourVolumeAnalysis.AN17.Brouwer
