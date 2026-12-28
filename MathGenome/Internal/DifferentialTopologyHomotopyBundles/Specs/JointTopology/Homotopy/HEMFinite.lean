import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_15

noncomputable section
universe u
namespace JointTopology.Homotopy.HEMFinite.Spec
open P202.Cellular HUniversalPrimitive.Spec HUniversal.Spec PL PL.Integration

/-- In the polynomial cohomology model of 5.13, every choice of dual cocycles
induces the free algebra isomorphism. The index type can be empty. -/
def finiteEM : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S), Laws S J →
  ∃ h : Hure.{u}, HUniversal.Spec.normalized h ∧
  ∀ (W : Type u) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (ι : Type) [Fintype ι] (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)) (r : ℕ),
    C5_14.Spec.FreeEM P J h b r ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
      (M : HUniversal.Spec.Model W r Y),
      ∃ _ : PathConnectedSpace Y,
        (∀ n, FiniteDimensional ℚ ↥((Alg P Y).cohomologyGrade n)) ∧
        ∃ a, dual P J b h M a ∧
          ∃ j : Lambda (V ι (r+1)) →ₐ[ℚ] Alg P Y,
            ∀ i, j (letterAt (r+1) i) = (a i).val

end JointTopology.Homotopy.HEMFinite.Spec
