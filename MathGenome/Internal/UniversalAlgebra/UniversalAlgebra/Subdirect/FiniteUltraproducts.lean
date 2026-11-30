import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Ultraproduct
import Mathlib.Order.Filter.Ultrafilter.Basic

universe s w u

namespace UniversalAlgebra.NonemptyAlg

open Filter

variable {S : Signature.{s}} {I : Type w}

private def factorEquiv {B D : NonemptyAlg.{s, u} S} (h : B = D) :
    B.val.Carrier ≃ D.val.Carrier :=
  Equiv.cast (congrArg (fun E : NonemptyAlg S => E.val.Carrier) h)

private theorem factorEquiv_op {B D : NonemptyAlg.{s, u} S} (h : B = D)
    (σ : S.Symbol) (a : Fin (S.arity σ) → B.val.Carrier) :
    factorEquiv h (B.val.algebra.op σ a) =
      D.val.algebra.op σ (fun j => factorEquiv h (a j)) := by
  subst D
  rfl

/-- Represent a value of the chosen factor by that value wherever the factor occurs. -/
private noncomputable def constantOnFactor (K : I → NonemptyAlg.{s, u} S)
    (B : NonemptyAlg.{s, u} S) (b : B.val.Carrier) (i : I) : (K i).val.Carrier := by
  classical
  exact if h : K i = B then factorEquiv h.symm b else Classical.choice (K i).property

private theorem constantOnFactor_eq (K : I → NonemptyAlg.{s, u} S)
    {B : NonemptyAlg.{s, u} S} (b : B.val.Carrier) {i : I} (h : K i = B) :
    constantOnFactor K B b i = factorEquiv h.symm b := by
  classical
  simp only [constantOnFactor, dite_eq_left h]

/-- If the factors range over a finite set of finite nonempty algebras, then exactly one
factor occurs on an ultrafilter member, and the ultraproduct is isomorphic to it. -/
theorem exists_unique_ultraproduct_factor [Nonempty I]
    (U : Ultrafilter I) (K : I → NonemptyAlg.{s, u} S)
    (C : Set (NonemptyAlg.{s, u} S)) (hC : C.Finite)
    (hFinite : ∀ B ∈ C, Finite B.val.Carrier) (hK : ∀ i, K i ∈ C) :
    ∃ B ∈ C, {i | K i = B} ∈ U ∧
      (∀ D ∈ C, {i | K i = D} ∈ U → D = B) ∧
      Nonempty (AlgIso (NonemptyAlg.ultraproduct K U).val.algebra B.val.algebra) := by
  obtain ⟨B, hB, hCell⟩ := (U.eventually_exists_mem_iff (P := fun B i => K i = B) hC).mp
    (Eventually.of_forall fun i => ⟨K i, hK i, rfl⟩)
  refine ⟨B, hB, hCell, ?_, ?_⟩
  · intro D _ hD
    have hD' : ∀ᶠ i in U, K i = D := hD
    obtain ⟨i, hiB, hiD⟩ := (hCell.and hD').exists
    exact hiD.symm.trans hiB
  · -- Map the chosen factor into the ultraproduct by constant representatives on its cell.
    let M : ∀ i, Algebra S (K i).val.Carrier := fun i => (K i).val.algebra
    let q := Algebra.ultraproductProjection M U
    let repr := constantOnFactor K B
    let f : Hom B.val.algebra (NonemptyAlg.ultraproduct K U).val.algebra :=
      { toFun := fun b => q (repr b)
        map_op' := by
          intro σ a
          change q (repr (B.val.algebra.op σ a)) =
            (Algebra.ultraproduct M U).op σ (fun j => q (repr (a j)))
          rw [Algebra.ultraproduct_op_projection]
          apply (Algebra.ultraproductProjection_eq_iff M U _ _).2
          exact hCell.mono fun i hi => by
            change repr (B.val.algebra.op σ a) i = (K i).val.algebra.op σ
              (fun j => repr (a j) i)
            simpa only [repr, constantOnFactor_eq K _ hi] using factorEquiv_op hi.symm σ a }
    have hInjective : Function.Injective f := by
      intro b c hbc
      have hEq : ∀ᶠ i in U, repr b i = repr c i :=
        (Algebra.ultraproductProjection_eq_iff M U _ _).1 hbc
      obtain ⟨i, hi, hEqAt⟩ := (hCell.and hEq).exists
      apply (factorEquiv hi.symm).injective
      simpa only [repr, constantOnFactor_eq K _ hi] using hEqAt
    have hSurjective : Function.Surjective f := by
      intro y
      obtain ⟨x, rfl⟩ := Algebra.ultraproductProjection_surjective M U y
      let _ : Finite B.val.Carrier := hFinite B hB
      have hValues : ∀ᶠ i in U, ∃ b : B.val.Carrier, repr b i = x i :=
        hCell.mono fun i hi => by
          obtain ⟨b, hb⟩ := (factorEquiv hi.symm).surjective (x i)
          exact ⟨b, (constantOnFactor_eq K b hi).trans hb⟩
      obtain ⟨b, hb⟩ := U.eventually_exists_iff.mp hValues
      exact ⟨b, (Algebra.ultraproductProjection_eq_iff M U _ _).2 hb⟩
    exact ⟨(f.toAlgIso ⟨hInjective, hSurjective⟩).symm⟩

end UniversalAlgebra.NonemptyAlg
