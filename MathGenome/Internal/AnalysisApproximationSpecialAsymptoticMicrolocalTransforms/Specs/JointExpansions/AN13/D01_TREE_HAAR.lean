import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_HAAR_BASIS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_ADAPTIVE_INTERFACE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TreeSpace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TermData

open MeasureTheory
open scoped NNReal
namespace JointExpansions.AN13.Grid

def selectedIndex {d : ℕ} (t : Tree d) : TreeIndex t → HaarIndex d
  | none => none
  | some (q,e) => some (q.val,e)

abbrev HaarSystem (d : ℕ) (K : Type) [RCLike K] :=
  HilbertBasis (HaarIndex d) K (Lp K 2 (domainMeasure d))

def Expected.treeSelection : Prop :=
  Expected.treeBasis ∧
  ∀ {d : ℕ} (t : Tree d), Function.Injective (selectedIndex t) ∧
    ∀ (K : Type) [RCLike K] (B : HaarSystem d K),
    (∀ i, ⇑(B i) =ᵐ[domainMeasure d] haarValue K i) →
    ∀ i, ⇑(B (selectedIndex t i)) =ᵐ[domainMeasure d] fun x => (treeHaar t i x : K)

def Expected.treeGraphRate : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ L : ℝ≥0, ∃ C : ℝ, 0 < C ∧
  ∀ φ : Point m → ℝ, Set.MapsTo φ (omega m) (Set.Icc 0 1) →
    LipschitzOnWith L φ (omega m) → ∀ (K : Type) [RCLike K] (B : HaarSystem (m+1) K),
    (∀ i, ⇑(B i) =ᵐ[domainMeasure (m+1)] haarValue K i) →
    ∃ f : Lp K 2 (domainMeasure (m+1)),
      (⇑f =ᵐ[domainMeasure (m+1)] fun x => (graphStep φ x : K)) ∧
      ∀ n : ℕ, 1 ≤ n → Specs.JointExpansions.AN13.termError B n f ≤
        C * (n : ℝ)^(-1/((2 : ℝ)*m))

def Expected.treeStepRate : Prop :=
  ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ (K : Type) [RCLike K] (B : HaarSystem 1 K),
    (∀ i, ⇑(B i) =ᵐ[domainMeasure 1] haarValue K i) →
    ∃ f : Lp K 2 (domainMeasure 1),
      (⇑f =ᵐ[domainMeasure 1] fun x => if c < x 0 then (1 : K) else 0) ∧
      ∀ n : ℕ, 1 ≤ n → Specs.JointExpansions.AN13.termError B n f ≤
        (2 : ℝ)^(-((n-1 : ℕ) : ℝ)/2)

end JointExpansions.AN13.Grid
