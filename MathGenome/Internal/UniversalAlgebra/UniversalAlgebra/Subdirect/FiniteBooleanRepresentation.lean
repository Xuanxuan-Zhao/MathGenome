import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.FiniteBooleanRepresentation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.BooleanFactors
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.BooleanImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.IndecomposableFactors
import Mathlib.Data.Fintype.EquivFin

universe u

namespace UniversalAlgebra

/-- Every finite Boolean algebra is a finite direct power of the two-element
Boolean algebra, with the empty power for a singleton. -/
theorem boolean_exists_iso_finite_power {A : Type u} [BooleanAlgebra A] [Finite A] :
    ∃ n : ℕ, Nonempty (AlgIso (booleanOperations A) (Algebra.pi (fun _ : Fin n => boolAlgebra))) ∧
      (n = 0 ↔ Subsingleton A) := by
  obtain ⟨I, hI, B, hB, ⟨e⟩, hEmpty⟩ :=
    (booleanOperations A).exists_finite_indecomposable_decomposition
  let : Fintype I := Fintype.ofFinite I
  let (i : I) : Nonempty (B i).val.Carrier := (B i).property
  have factorIso (i : I) : Nonempty (AlgIso (B i).val.algebra boolAlgebra) := by
    let projection := (Hom.piProj (fun j => (B j).val.algebra) i).comp e.toHom
    have surjective : Function.Surjective projection.toFun :=
      (Function.surjective_eval (β := fun j => (B j).val.Carrier) i).comp e.toEquiv.surjective
    obtain ⟨boolean, operations⟩ := projection.exists_booleanAlgebra_of_surjective surjective
    let := boolean
    rw [← operations]
    exact boolean_iso_bool_of_directlyIndecomposable (operations ▸ (hB i).2)
  let factors (i : I) : AlgIso (B i).val.algebra boolAlgebra := Classical.choice (factorIso i)
  let index := Fintype.equivFin I
  refine ⟨Fintype.card I, ⟨{
    toEquiv := e.toEquiv.trans ((Equiv.piCongrRight (fun i => (factors i).toEquiv)).trans
      (Equiv.arrowCongr index (Equiv.refl Bool)))
    map_op' := ?_ }⟩, Fintype.card_eq_zero_iff.trans hEmpty⟩
  intro σ x
  funext j
  let i := index.symm j
  change factors i (e ((booleanOperations A).op σ x) i) =
    boolAlgebra.op σ (fun k => factors i (e (x k) i))
  exact (congrArg (factors i) (congrFun (e.map_op' σ x) i)).trans
    ((factors i).map_op' σ (fun k => e (x k) i))

end UniversalAlgebra
