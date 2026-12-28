import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LSAdd

namespace Specs.FourVolumeAnalysis.AN17
open Set
universe u

def lsDegree_normalization : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : Set X}, IsOpen U → Bornology.IsBounded U → (0 : X) ∈ U →
    lsDegreeValue U (fun _ => 0) = 1

def lsDegree_homotopy : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : Set X} {T : Icc (0 : ℝ) 1 × ↥(closure U) → X},
    IsOpen U → Bornology.IsBounded U → CompactHomotopy U T →
    (∀ t (x : ↥(closure U)), x.val ∈ frontier U → x.val ≠ T (t,x)) →
    ∀ s t, lsDegreeValue U (fun x => T (s,x)) = lsDegreeValue U (fun x => T (t,x))

def lsDegree_continuation : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : Set X} {T : Icc (0 : ℝ) 1 × ↥(closure U) → X},
    IsOpen U → Bornology.IsBounded U → CompactHomotopy U T →
    (∀ t (x : ↥(closure U)), x.val ∈ frontier U → x.val ≠ T (t,x)) →
    lsDegreeValue U (fun x => T (⟨0,le_rfl,zero_le_one⟩,x)) ≠ 0 →
    ∀ t, ∃ x : ↥(closure U), x.val ∈ U ∧ x.val = T (t,x)

/-- The full degree and continuation theorem, using the common choice and
additivity statements to specify the same integer on all subdomains. -/
def leraySchauder_degree : Prop :=
  lsApprox_exists.{u} ∧ lsDegree_eq.{u} ∧ lsDegree_normalization.{u} ∧
  lsDegree_additive.{u} ∧ lsDegree_exists_fixed.{u} ∧
  lsDegree_homotopy.{u} ∧ lsDegree_continuation.{u}

end Specs.FourVolumeAnalysis.AN17
