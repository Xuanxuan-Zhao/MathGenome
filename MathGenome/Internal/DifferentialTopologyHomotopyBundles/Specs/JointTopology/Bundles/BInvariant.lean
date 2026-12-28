import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BForms
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Data.Fintype.Perm

namespace JointTopology.Bundles.InvariantData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open scoped DirectSum
noncomputable section
universe u
variable {d n k : ℕ} {G M : Type u} [TopologicalSpace G] [Group G]
  [TopologicalSpace M] {L : Manifold d .euclidean G} (H : LieStructure L)

abbrev Tensor (L : Manifold d .euclidean G) (k : ℕ) :=
  MultilinearMap ℝ (fun _ : Fin k => PrincipalLieAlgebra L) ℝ

/-- Intrinsic definition of a homogeneous polynomial as a multilinear diagonal.
The submodule consists of functions, independent of the presenting tensor. -/
def homogeneous (k : ℕ) : Submodule ℝ (PrincipalLieAlgebra L → ℝ) where
  carrier := {f | (∃ T : Tensor L k, ∀ x, T (fun _ => x) = f x) ∧
    ∀ g x, f (Ad L H g x) = f x}
  zero_mem' := ⟨⟨0, fun _ => rfl⟩, fun _ _ => rfl⟩
  add_mem' := by
    rintro f h ⟨⟨T, ht⟩, hf⟩ ⟨⟨U, hu⟩, hh⟩
    exact ⟨⟨T + U, fun x => congrArg₂ (· + ·) (ht x) (hu x)⟩,
      fun g x => congrArg₂ (· + ·) (hf g x) (hh g x)⟩
  smul_mem' := by
    rintro c f ⟨⟨T, ht⟩, hf⟩
    exact ⟨⟨c • T, fun x => congrArg (c • ·) (ht x)⟩,
      fun g x => congrArg (c • ·) (hf g x)⟩

def constant (c : ℝ) : homogeneous H 0 :=
  ⟨fun _ => c, ⟨MultilinearMap.constOfIsEmpty ℝ _ c, fun _ => rfl⟩, fun _ _ => rfl⟩

instance graded : SetLike.GradedMonoid (homogeneous H) where
  one_mem := (constant H 1).property
  mul_mem := by
    rintro i j f h ⟨⟨T, ht⟩, hf⟩ ⟨⟨U, hu⟩, hh⟩
    refine ⟨⟨(TensorProduct.lid ℝ ℝ).toLinearMap.compMultilinearMap
      ((T.domCoprod U).domDomCongr finSumFinEquiv), ?_⟩,
      fun g x => congrArg₂ (· * ·) (hf g x) (hh g x)⟩
    intro x
    change (TensorProduct.lid ℝ ℝ) (TensorProduct.tmul ℝ (T (fun _ => x))
      (U (fun _ => x))) = f x * h x
    rw [TensorProduct.lid_tmul, ht, hu, smul_eq_mul]

abbrev invariantAlgebra := ⨁ i : ℕ, homogeneous H i

def evaluate : invariantAlgebra H →ₐ[ℝ] (PrincipalLieAlgebra L → ℝ) :=
  DirectSum.coeAlgHom (homogeneous H)

variable {H}

/-- Average a presentation over all orderings of the slots. -/
def polarization (Q : homogeneous H k) : Tensor L k :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin k), Q.property.1.choose.domDomCongr σ

variable {S : Manifold n .euclidean M}

def polarizedForm (Q : homogeneous H k) (degrees : Fin k → ℕ)
    (α : (i : Fin k) → FormData.LieForm S L (degrees i)) :
    smoothFormValue S (∑ i, degrees i) :=
  FormData.multilinearWedge (S := S) (L := L) (polarization Q) degrees α

def characteristicForm (Q : homogeneous H k) (A : FormData.LieForm S L 1) :
    smoothFormValue S (2*k) :=
  cast (congrArg (smoothFormValue S) (show (∑ _ : Fin k, (2 : ℕ)) = 2*k by
    simp [Nat.mul_comm])) (polarizedForm (S := S) Q (fun _ => 2)
      (fun _ => FormData.localCurvature H A))

end
end JointTopology.Bundles.InvariantData


namespace JointTopology.Bundles.InvariantExpected
noncomputable section
abbrev TensorType := type_of% @InvariantData.Tensor
abbrev TensorValue : TensorType := @InvariantData.Tensor
abbrev homogeneousType := type_of% @InvariantData.homogeneous
abbrev homogeneousValue : homogeneousType := @InvariantData.homogeneous
abbrev constantType := type_of% @InvariantData.constant
abbrev constantValue : constantType := @InvariantData.constant
abbrev invariantAlgebraType := type_of% @InvariantData.invariantAlgebra
abbrev invariantAlgebraValue : invariantAlgebraType := @InvariantData.invariantAlgebra
abbrev evaluateType := type_of% @InvariantData.evaluate
abbrev evaluateValue : evaluateType := @InvariantData.evaluate
abbrev polarizationType := type_of% @InvariantData.polarization
abbrev polarizationValue : polarizationType := @InvariantData.polarization
abbrev polarizedFormType := type_of% @InvariantData.polarizedForm
abbrev polarizedFormValue : polarizedFormType := @InvariantData.polarizedForm
abbrev characteristicFormType := type_of% @InvariantData.characteristicForm
abbrev characteristicFormValue : characteristicFormType := @InvariantData.characteristicForm
end
end JointTopology.Bundles.InvariantExpected
