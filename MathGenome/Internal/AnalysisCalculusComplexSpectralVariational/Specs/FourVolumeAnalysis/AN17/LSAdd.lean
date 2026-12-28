import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LSChoice

open Set
namespace Specs.FourVolumeAnalysis.AN17
universe u

def lsDegree_additive : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : Set X} {T : ↥(closure U) → X}, IsOpen U → Bornology.IsBounded U → CompactMap T →
    (∀ x : ↥(closure U), x.val ∈ frontier U → x.val ≠ T x) →
    ∀ {ι : Type} [Fintype ι] (V : ι → Set X),
    (∀ i, IsOpen (V i)) → ∀ hV : ∀ i, V i ⊆ U,
    Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x : ↥(closure U), x.val = T x → x.val ∈ ⋃ i, V i) →
    lsDegreeValue U T = ∑ i, lsDegreeValue (V i) (fun x => T ⟨x.val, closure_mono (hV i) x.property⟩)

def lsDegree_zero_of_no_fixed : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : Set X} {T : ↥(closure U) → X}, IsOpen U → Bornology.IsBounded U → CompactMap T →
    (∀ x : ↥(closure U), x.val ∈ frontier U → x.val ≠ T x) →
    (∀ x : ↥(closure U), x.val ∈ U → x.val ≠ T x) → lsDegreeValue U T = 0

def lsDegree_exists_fixed : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : Set X} {T : ↥(closure U) → X}, IsOpen U → Bornology.IsBounded U → CompactMap T →
    (∀ x : ↥(closure U), x.val ∈ frontier U → x.val ≠ T x) →
    lsDegreeValue U T ≠ 0 → ∃ x : ↥(closure U), x.val ∈ U ∧ x.val = T x

end Specs.FourVolumeAnalysis.AN17
