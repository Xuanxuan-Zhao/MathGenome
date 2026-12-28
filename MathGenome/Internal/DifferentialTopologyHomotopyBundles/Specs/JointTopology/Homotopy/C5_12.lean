import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFormExtend

namespace JointTopology.Homotopy.PL

/-- The augmentation evaluates at vertex zero. Its section is the inclusion
of scalars, with the remaining homotopy lowering cochain degree. -/
def simplexContraction : Prop :=
  ∀ (m : SimplexCategory) (S : SimplexForms m),
    ∃ (ε : S.A →ₐ[ℚ] ℚ) (h : S.A →ₗ[ℚ] S.A),
      (∀ i, ε (S.t i) = if i = 0 then 1 else 0) ∧
      (∀ i a, a ∈ S.A.grade (i+1) → ε a = 0) ∧
      (∀ a, ε (S.A.d a) = 0) ∧
      (∀ i a, a ∈ S.A.grade (i+1) → h a ∈ S.A.grade i) ∧
      (∀ a, a ∈ S.A.grade 0 → h a = 0) ∧
      ∀ a, S.A.d (h a) + h (S.A.d a) = a - algebraMap ℚ S.A (ε a)

def restrictionAndContraction : Prop :=
  HFormExtend.extensionSpec ∧ simplexContraction

end JointTopology.Homotopy.PL
