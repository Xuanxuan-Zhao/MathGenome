import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.HenselData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MaximalImmediate
import Mathlib.FieldTheory.SeparableClosure

namespace JointFoundations.FND03.Valued
open IntermediateField Polynomial
universe u v w t
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

def simpleRootsOver (B : ValuationSubring L) (F : IntermediateField K L) : Set L :=
  {y | ∃ (p : B[X]) (c x : B), (∀ n, (p.coeff n : L) ∈ F) ∧
    (c : L) ∈ F ∧ (x : L) = y ∧ p.eval x = 0 ∧
    IsLocalRing.residue B x = IsLocalRing.residue B c ∧
    IsLocalRing.residue B ((derivative p).eval x) ≠ 0}

namespace Laws
def henselization_exists : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosure K L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) →
    ∃ H : IntermediateField K L, IsHenselizationIn.{u,v,w} A B H ∧
      ImmediateIntermediate A B H ∧ Algebra.IsSeparable K H ∧
      ∃ (M : IntermediateField K L) (F : ℕ → IntermediateField K L),
        Maximal (ImmediateIntermediate A B) M ∧ H ≤ M ∧ F 0 = ⊥ ∧
        (∀ n, F (n+1) = F n ⊔ IntermediateField.adjoin K (simpleRootsOver B (F n))) ∧
        H = ⨆ n, F n

def henselization_compositum : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosure K L]
    {A : ValuationSubring K} {B : ValuationSubring L} {H : IntermediateField K L},
    IsHenselizationIn.{u,v,w} A B H →
    ∀ M : IntermediateField K L, IsHenselization.{v,v,w}
      (B.comap (algebraMap M L))
      (B.comap (algebraMap (IntermediateField.extendScalars
        (show M ≤ M ⊔ H from le_sup_left)) L))

def henselization_union : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (B : ValuationSubring L), Henselian B →
    ∀ {ι : Type t} [Nonempty ι] (F : ι → IntermediateField K L),
    Directed (· ≤ ·) F →
    ∀ (H : ∀ i, IntermediateField (F i) L) (U : IntermediateField ((⨆ i, F i) : IntermediateField K L) L),
      (∀ i, IsHenselization.{v,v,w} (B.comap (algebraMap (F i) L))
        (B.comap (algebraMap (H i) L))) →
      IsHenselization.{v,v,w} (B.comap (algebraMap ((⨆ i, F i) : IntermediateField K L) L))
        (B.comap (algebraMap U L)) →
      U.restrictScalars K = ⨆ i, (H i).restrictScalars K
end Laws
end JointFoundations.FND03.Valued
