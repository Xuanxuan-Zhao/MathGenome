import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.BooleanFactors
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.BooleanImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Representation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Simplicity

universe u

namespace UniversalAlgebra

/-- Every Boolean algebra embeds in a power of the two-element Boolean algebra.
The embedding identifies it with the range subalgebra, and for a singleton it
identifies it with the whole empty power. -/
theorem exists_embedding_into_bool_power {A : Type u} [BooleanAlgebra A] :
    ∃ (I : Type u) (f : Hom (booleanOperations A) (Algebra.pi (fun _ : I => boolAlgebra))),
      Function.Injective f ∧
      (∃ e : AlgIso (booleanOperations A) f.rangeAlgebra, e.toHom = f.toRange) ∧
      (Subsingleton A → IsEmpty I ∧
        ∃ e : AlgIso (booleanOperations A) (Algebra.pi (fun _ : I => boolAlgebra)), e.toHom = f) := by
  classical
  obtain ⟨I, θ, hquot, hf, _, _, htrivial⟩ := (booleanOperations A).exists_subdirect_representation
  have factorIso (i : I) : Nonempty (AlgIso (θ i).quotientAlgebra boolAlgebra) := by
    let : Nonempty (Quotient (θ i).toSetoid) := (θ i).quotient_nonempty inferInstance
    have hIndecomp := (hquot i).isDirectlyIndecomposable
    obtain ⟨B, hB⟩ := (θ i).quotientMap.exists_booleanAlgebra_of_surjective
      (θ i).quotientMap_surjective
    let : BooleanAlgebra (Quotient (θ i).toSetoid) := B
    rw [← hB] at hIndecomp ⊢
    exact boolean_iso_bool_of_directlyIndecomposable hIndecomp
  let e (i : I) := Classical.choice (factorIso i)
  let f := Hom.piLift (fun i => (e i).toHom.comp (θ i).quotientMap)
  have hinj : Function.Injective f := by
    intro a b hab
    apply hf.1
    funext i
    exact (e i).toEquiv.injective (congrFun hab i)
  have hRange : Function.Injective f.toRange :=
    fun _ _ h => hinj (congrArg Subtype.val h)
  refine ⟨I, f, hinj, ⟨f.toRange.toAlgIso ⟨hRange, f.toRange_surjective⟩, rfl⟩, ?_⟩
  intro hsingle
  let : IsEmpty I := (htrivial hsingle).1
  have hsurj : Function.Surjective f :=
    fun q => ⟨⊥, (Algebra.pi_empty_carrier (fun _ : I => Bool)).2.elim (f ⊥) q⟩
  exact ⟨inferInstance, f.toAlgIso ⟨hinj, hsurj⟩, rfl⟩

end UniversalAlgebra
