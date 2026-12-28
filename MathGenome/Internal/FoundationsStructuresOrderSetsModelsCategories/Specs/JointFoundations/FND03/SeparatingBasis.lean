import Mathlib.FieldTheory.SeparablyGenerated

namespace Specs.JointFoundations.FND03

def separatingBasis : Prop :=
  ∀ (k R : Type*) [Field k] [Field R] [Algebra k R] [PerfectField k]
    [Algebra.EssFiniteType k R],
    ∃ s : Finset R, IsTranscendenceBasis k ((↑) : s → R) ∧
      Module.Finite (IntermediateField.adjoin k (s : Set R)) R ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set R)) R

def positiveBasis : Prop :=
  ∀ (k R : Type*) [Field k] [Field R] [Algebra k R] [PerfectField k]
    [Algebra.EssFiniteType k R] (p : ℕ) [Fact p.Prime] [CharP R p],
    ∃ s : Finset R, IsTranscendenceBasis k ((↑) : s → R) ∧
      Module.Finite (IntermediateField.adjoin k (s : Set R)) R ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set R)) R ∧
      Module.finrank (frobenius R p).fieldRange R = p ^ (Algebra.trdeg k R).toNat ∧
      LinearIndependent (frobenius R p).fieldRange
        (fun e : s → Fin p => ∏ i : s, (i : R) ^ (e i).val)

end Specs.JointFoundations.FND03
