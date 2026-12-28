import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_14

noncomputable section
universe u
namespace JointTopology.Homotopy.HEMInduct.Spec
open P202.Cellular HUniversalPrimitive.Spec HUniversal.Spec PL PL.Integration

/-- The two parity conclusions on the total cohomology ring. The first
clause identifies the constants in the quotient in either parity. -/
def Calculation (A : CDGA.{u}) (n : ℕ) (v : A.Cohomology) : Prop :=
  (∀ q : ℚ, ∀ x : A.Cohomology, q • (1 : A.Cohomology) = v * x → q = 0) ∧
  (Even n →
    (∀ x : A.Cohomology, ∃ (q : ℚ) (y : A.Cohomology), x = q • (1 : A.Cohomology) + v*y) ∧
    Function.Injective (fun x : A.Cohomology => v*x)) ∧
  (Odd n → v*v = 0 ∧ v ≠ 0 ∧
    ∀ x : A.Cohomology, ∃ q t : ℚ, x = q • (1 : A.Cohomology) + t • v)

/-- The same normalization works for all induction steps. A singleton
dual basis allows any copy of the rational line, with the identity
coordinate in the standard copy. -/
def inductionStep : Prop :=
  ∀ {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S), Laws S J →
  ∃ h : Hure.{u}, HUniversal.Spec.normalized h ∧
  ∀ (W : Type u) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (b : Module.Basis Unit ℚ (W →ₗ[ℚ] ℚ)) (r : ℕ)
    (Y : Type u) [TopologicalSpace Y] [CWStructure Y]
    (M : HUniversal.Spec.Model W (r+1) Y),
    ∃ _ : PathConnectedSpace Y,
    (∃ α, dual P J b h M α) ∧
    (C5_14.Spec.FreeEM P J h b r →
      ∀ α, ∀ ha : dual P J b h M α,
      Calculation (Alg P Y) (r+2)
        (Ideal.Quotient.mk (Alg P Y).boundaries ⟨(α ()).val,(ha ()).1⟩))

end JointTopology.Homotopy.HEMInduct.Spec
