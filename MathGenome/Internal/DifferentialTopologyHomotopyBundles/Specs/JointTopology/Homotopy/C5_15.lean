import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEMInduct

noncomputable section
universe u
namespace JointTopology.Homotopy.C5_15.Spec
open P202.Cellular HUniversalPrimitive.Spec HUniversal.Spec PL PL.Integration

/-- Use the rational line in the universe of the space, with coordinate
b (). The identity in this coordinate is imposed by dual. Degree is r+1.
FreeEM expresses the cohomology isomorphism in the polynomial model of 5.13. -/
def rationalEM : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S), Laws S J →
  ∃ h : Hure.{u}, HUniversal.Spec.normalized h ∧
  ∀ (W : Type u) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (b : Module.Basis Unit ℚ (W →ₗ[ℚ] ℚ)) (r : ℕ),
    C5_14.Spec.FreeEM P J h b r ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
      (M : HUniversal.Spec.Model W r Y),
      ∃ _ : PathConnectedSpace Y, ∃ a, dual P J b h M a ∧
        ∃ j : Lambda (V Unit (r+1)) →ₐ[ℚ] Alg P Y,
          ∀ i, j (letterAt (r+1) i) = (a i).val

end JointTopology.Homotopy.C5_15.Spec
