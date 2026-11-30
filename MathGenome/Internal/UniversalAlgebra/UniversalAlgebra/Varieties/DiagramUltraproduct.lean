import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.DiagramUltraproduct
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.SetAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.OperationDiagram
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Ultraproduct

universe s u w i

namespace UniversalAlgebra

private theorem exists_ultrafilter_on_finite_subdiagrams {S : Signature.{s}}
    (A : NonemptyAlg.{s, u} S) {I : Type i} (index : I ≃ FiniteOperationSubdiagram A) :
    ∃ U : Ultrafilter I,
      ∀ d : FiniteOperationSubdiagram A, {j | d.val ⊆ (index j).val} ∈ U := by
  classical
  let tail (d : FiniteOperationSubdiagram A) : Set I := {j | d.val ⊆ (index j).val}
  have finite_intersection (T : Finset (Set I)) (hT : (T : Set (Set I)) ⊆ Set.range tail) :
      ∃ d : FiniteOperationSubdiagram A, ∀ t ∈ T, index.symm d ∈ t := by
    induction T using Finset.induction_on with
    | empty =>
        exact ⟨⟨∅, by simp⟩, by simp⟩
    | @insert t T _ ih =>
        obtain ⟨d, rfl⟩ := hT (Finset.mem_insert_self t T)
        obtain ⟨e, he⟩ := ih (fun _ ht => hT (Finset.mem_insert_of_mem ht))
        let union : FiniteOperationSubdiagram A := ⟨d.val ∪ e.val, by
          rw [Finset.coe_union]
          exact Set.union_subset d.property e.property⟩
        refine ⟨union, fun t ht => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simpa only [tail, Set.mem_ofPred_eq, Equiv.apply_symm_apply] using
            (Finset.subset_union_left : d.val ⊆ d.val ∪ e.val)
        · obtain ⟨g, rfl⟩ := hT (Finset.mem_insert_of_mem ht)
          have hge : g.val ⊆ e.val := by
            simpa only [tail, Set.mem_ofPred_eq, Equiv.apply_symm_apply] using he (tail g) ht
          simpa only [tail, Set.mem_ofPred_eq, Equiv.apply_symm_apply] using
            hge.trans (Finset.subset_union_right : e.val ⊆ d.val ∪ e.val)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (Set.range tail)
    (fun T hT => by
      obtain ⟨d, hd⟩ := finite_intersection T hT
      exact ⟨index.symm d, Set.mem_sInter.mpr hd⟩)
  exact ⟨U, fun d => hU (Set.mem_range_self d)⟩

private theorem exists_ultraproduct_hom_on_index {S : Signature.{s}}
    (A : NonemptyAlg.{s, u} S) (K : SetAlgClass.{s, w} S)
    (a b : A.val.Carrier) (h : DiagramUltraproductSpec.HasSeparatingRealizations A K a b)
    {I : Type i} (index : I ≃ FiniteOperationSubdiagram A) :
    ∃ (B : I → SetAlg.{s, w} S) (U : Ultrafilter I),
      (∀ j, K (B j)) ∧
        ∃ f : Hom A.val.algebra (Algebra.ultraproduct (fun j => (B j).algebra) U),
          f a ≠ f b := by
  classical
  unfold DiagramUltraproductSpec.HasSeparatingRealizations at h
  choose B hBK v hv hsep using fun j : I => h (index j)
  obtain ⟨U, hU⟩ := exists_ultrafilter_on_finite_subdiagrams A index
  let M (j : I) := (B j).algebra
  let p := Algebra.ultraproductProjection M U
  let f : Hom A.val.algebra (Algebra.ultraproduct M U) :=
    { toFun := fun c => p (fun j => v j c)
      map_op' := fun σ c => by
        change p (fun j => v j (A.val.algebra.op σ c)) =
          (Algebra.ultraproduct M U).op σ (fun k => p (fun j => v j (c k)))
        rw [Algebra.ultraproduct_op_projection M U σ (fun k j => v j (c k))]
        apply (Algebra.ultraproductProjection_eq_iff M U _ _).2
        let eqn : Term S A.val.Carrier × Term S A.val.Carrier :=
          (Term.app σ (fun k => Term.var (c k)), Term.var (A.val.algebra.op σ c))
        have heqn : eqn ∈ operationDiagram A := ⟨σ, c, rfl⟩
        let d : FiniteOperationSubdiagram A := ⟨{eqn}, by
          simpa only [Finset.coe_singleton, Set.singleton_subset_iff, operationDiagram] using heqn⟩
        refine Filter.mem_of_superset (f := U.toFilter) (Ultrafilter.mem_coe.mpr (hU d)) ?_
        intro j hj
        have hmem : eqn ∈ (index j).val := hj (Finset.mem_singleton_self eqn)
        exact (hv j eqn hmem).symm }
  refine ⟨B, U, hBK, f, fun hEq => ?_⟩
  change p (fun j => v j a) = p (fun j => v j b) at hEq
  obtain ⟨j, hj⟩ := U.nonempty_of_mem ((Algebra.ultraproductProjection_eq_iff M U _ _).1 hEq)
  exact hsep j hj

/-- Finite separating realizations in the original class give a separating homomorphism
into an ultraproduct on the native index of finite subdiagrams. -/
theorem exists_ultraproduct_hom_separating : DiagramUltraproductSpec.SeparatesPair.{s, u, w} := by
  intro S A K a b _ h
  exact exists_ultraproduct_hom_on_index A K a b h (Equiv.refl _)

private theorem finiteOperationSubdiagram_small {S : Signature.{s}} [Small.{w} S.Symbol]
    (A : NonemptyAlg.{s, u} S) [Small.{w} A.val.Carrier] :
    Small.{w} (FiniteOperationSubdiagram A) := by
  let equation : (Σ σ : S.Symbol, Fin (S.arity σ) → A.val.Carrier) → ↥(operationDiagram A) :=
    fun ⟨σ, c⟩ => ⟨(Term.app σ (fun j => Term.var (c j)), Term.var (A.val.algebra.op σ c)),
      ⟨σ, c, rfl⟩⟩
  have : Small.{w} ↥(operationDiagram A) := small_of_surjective (f := equation) (by
    intro e
    obtain ⟨σ, c, he⟩ := e.property
    exact ⟨⟨σ, c⟩, Subtype.ext he.symm⟩)
  let toSet (d : FiniteOperationSubdiagram A) : Set ↥(operationDiagram A) :=
    {e | e.val ∈ d.val}
  apply small_of_injective (f := toSet)
  intro d e h
  apply Subtype.ext
  apply Finset.ext
  intro p
  constructor
  · intro hp
    let q : ↥(operationDiagram A) := ⟨p, d.property hp⟩
    show q ∈ toSet e
    rw [← h]
    exact hp
  · intro hp
    let q : ↥(operationDiagram A) := ⟨p, e.property hp⟩
    show q ∈ toSet d
    rw [h]
    exact hp

/-- The finite-subdiagram index and the ultraproduct have set representatives, and the
graph on the index set records the exact members of the original class. -/
theorem exists_set_ultraproduct_hom_separating :
    DiagramUltraproductSpec.SeparatesPairOnSet.{s, u, w} := by
  intro S _ A _ K a b _ h
  have : Small.{w} (FiniteOperationSubdiagram A) := finiteOperationSubdiagram_small A
  let I := SetAlgebraSpec.setOfType.{w} (FiniteOperationSubdiagram A)
  let index : SetElements I ≃ FiniteOperationSubdiagram A :=
    (SetAlgebraSpec.equivElements.{w} (FiniteOperationSubdiagram A)).symm
  obtain ⟨B, U, hBK, f, hsep⟩ := exists_ultraproduct_hom_on_index A K a b h index
  let M := Algebra.ultraproduct (fun j => (B j).algebra) U
  let hM := ultraproduct_nonempty U (fun j => (B j).nonempty)
  let C : SetAlg.{s, w} S := SetAlg.ofAlgebra M hM
  let iso : AlgIso M C.algebra := SetAlg.ofAlgebraIso M hM
  let G := SetAlgebraSpec.setGraph I (fun j => SetAlgebraSpec.modelCode (B j))
  refine ⟨I, index, B, U, G, C, hBK, rfl, ?_, ⟨iso⟩, iso.toHom.comp f, ?_⟩
  · refine ⟨B, rfl, fun B' hB' => ?_⟩
    have hcodes := SetAlg.setGraph_injective I hB'
    exact funext fun j => SetAlg.modelCode_injective (congrFun hcodes j)
  · intro heq
    exact hsep (iso.toEquiv.injective heq)

end UniversalAlgebra
