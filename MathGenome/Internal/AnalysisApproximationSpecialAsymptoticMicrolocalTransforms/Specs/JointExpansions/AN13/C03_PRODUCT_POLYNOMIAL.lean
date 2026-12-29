import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace Specs.JointExpansions.AN13

/-- Coordinate evaluation in the algebra of continuous functions on the compact set. -/
def realCoordinatePolynomialsDense : Prop :=
  ∀ (d : ℕ) (K : Set (Fin d → ℝ)) [CompactSpace K],
    Dense (Set.range (MvPolynomial.aeval (R := ℝ)
      (fun i : Fin d => (⟨fun x : K => x.val i,
        (continuous_apply i).comp continuous_subtype_val⟩ : C(K, ℝ)))))

/-- The second copy of the variables evaluates to conjugate coordinates. -/
def complexCoordinatePolynomialsDense : Prop :=
  ∀ (d : ℕ) (K : Set (Fin d → ℂ)) [CompactSpace K],
    let z : Fin d → C(K, ℂ) := fun i =>
      ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩
    Dense (Set.range (MvPolynomial.aeval (R := ℂ) (Sum.elim z (fun i => star (z i)))))

def productFunctionsDense : Prop :=
  ∀ {ι : Type*} [Fintype ι] (K : ι → Type*) [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)] (𝕂 : Type*) [RCLike 𝕂],
    Dense (Submodule.span 𝕂
      {g : C((∀ i, K i), 𝕂) | ∃ f : ∀ i, C(K i, 𝕂),
        ∀ x : ∀ i, K i, g x = ∏ i, f i (x i)} : Set C((∀ i, K i), 𝕂))

end Specs.JointExpansions.AN13
