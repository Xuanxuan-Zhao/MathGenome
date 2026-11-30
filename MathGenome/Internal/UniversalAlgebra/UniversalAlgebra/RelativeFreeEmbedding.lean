import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeExtension

universe u

namespace UniversalAlgebra.RelativeFree

/-- The relative free algebra embeds into a product with one factor for each
pair of terms whose quotient classes are distinct. -/
theorem exists_product_embedding {S : Signature.{u}} {X : Type u}
    (K : NonemptyAlg.{u, u} S → Prop) (_hX : Nonempty (Term S X)) :
    ∃ (I : Type u) (A : I → NonemptyAlg.{u, u} S),
      (∀ i, K (A i)) ∧ (IsEmpty I ↔ Subsingleton (RelativeFree K X)) ∧
      Nonempty (Embedding (algebra K X) (NonemptyAlg.pi A).val.algebra) := by
  classical
  let I := {p : Term S X × Term S X // quotientMap K X p.1 ≠ quotientMap K X p.2}
  have separates (i : I) : ∃ A : NonemptyAlg.{u, u} S, K A ∧
      ∃ v : X → A.val.Carrier,
        i.val.1.eval A.val.algebra v ≠ i.val.2.eval A.val.algebra v := by
    by_contra! h
    exact i.property ((quotientMap_eq_iff K i.val.1 i.val.2).mpr h)
  choose A hA v hv using separates
  let f (i : I) : Hom (algebra K X) (A i).val.algebra := extension K (A i) (hA i) (v i)
  have eval_factor (i : I) (p : Term S X) :
      f i (quotientMap K X p) = p.eval (A i).val.algebra (v i) :=
    DFunLike.congr_fun (extension_comp_quotientMap K (A i) (hA i) (v i)) p
  refine ⟨I, A, hA, ?_, ⟨⟨Hom.piLift f, (Hom.piLift_injective_iff f).mpr ?_⟩⟩⟩
  · constructor
    · intro hI
      constructor
      intro a b
      obtain ⟨p, rfl⟩ := quotientMap_surjective K X a
      obtain ⟨q, rfl⟩ := quotientMap_surjective K X b
      by_contra hpq
      exact hI.false ⟨(p, q), hpq⟩
    · intro h
      exact ⟨fun i => i.property (h.elim _ _)⟩
  · intro a b hab
    obtain ⟨p, rfl⟩ := quotientMap_surjective K X a
    obtain ⟨q, rfl⟩ := quotientMap_surjective K X b
    let i : I := ⟨(p, q), hab⟩
    refine ⟨i, fun heq => hv i ?_⟩
    simpa only [eval_factor] using heq

end UniversalAlgebra.RelativeFree

universe s w x

namespace UniversalAlgebra.SetRelativeFree

variable {S : Signature.{s}} {X : Type x}

/-- The pairs of original terms separated by some evaluation in the class. -/
def separatingIndex (K : SetAlgClass.{s, w} S) (X : Type x) : Type (max s x) :=
  {p : Term S X × Term S X // ¬ setRelativeIdentityCongruence K X p.1 p.2}

/-- The original relative free quotient embeds in a product of original members. -/
theorem exists_product_embedding (K : SetAlgClass.{s, w} S)
    [Small.{w} (Term S X)] (_hX : Nonempty (Term S X)) :
    ∃ A : separatingIndex K X → SetAlg.{s, w} S,
      (∀ i, K (A i)) ∧
      (IsEmpty (separatingIndex K X) ↔ Subsingleton (SetRelativeFree K X)) ∧
      Nonempty (Embedding (algebra K X) (Algebra.pi fun i => (A i).algebra)) := by
  classical
  have separates (i : separatingIndex K X) : ∃ A : SetAlg.{s, w} S, K A ∧
      ∃ v : X → A.Carrier, i.val.1.eval A.algebra v ≠ i.val.2.eval A.algebra v := by
    by_contra! h
    exact i.property ((setRelativeIdentityCongruence_rel K i.val.1 i.val.2).mpr h)
  choose A hA v hv using separates
  let f (i : separatingIndex K X) : Hom (algebra K X) (A i).algebra :=
    extension K (A i) (hA i) (v i)
  have eval_factor (i : separatingIndex K X) (p : Term S X) :
      f i (quotientMap K X p) = p.eval (A i).algebra (v i) :=
    DFunLike.congr_fun (extension_comp_quotientMap K (A i) (hA i) (v i)) p
  have hinj : Function.Injective (Hom.piLift f) := by
    apply (Hom.piLift_injective_iff f).mpr
    intro a b hab
    obtain ⟨p, rfl⟩ := quotientMap_surjective K X a
    obtain ⟨q, rfl⟩ := quotientMap_surjective K X b
    let i : separatingIndex K X := ⟨(p, q), fun hpq =>
      hab ((quotientMap_eq_iff K p q).mpr ((setRelativeIdentityCongruence_rel K p q).mp hpq))⟩
    refine ⟨i, fun heq => hv i ?_⟩
    simpa only [eval_factor] using heq
  refine ⟨A, hA, ?_, ⟨⟨Hom.piLift f, hinj⟩⟩⟩
  constructor
  · intro hI
    let _ := hI
    exact (Hom.piLift_injective_iff_subsingleton f).mp hinj
  · intro h
    exact ⟨fun i => i.property ((setRelativeIdentityCongruence_rel K i.val.1 i.val.2).mpr
      ((quotientMap_eq_iff K i.val.1 i.val.2).mp (h.elim _ _)))⟩

/-- Reindex the separating product by an actual set and collect the exact factor codes. -/
theorem exists_set_product_embedding (K : SetAlgClass.{s, w} S)
    [Small.{w} S.Symbol] [Small.{w} X] (hX : Nonempty (Term S X)) :
    ∃ (I G : ZFSet.{w}) (A : SetElements I → SetAlg.{s, w} S),
      SetAlgebraSpec.setGraph I (fun i => SetAlgebraSpec.modelCode (A i)) = G ∧
      (∀ i, K (A i)) ∧ (IsEmpty (SetElements I) ↔ Subsingleton (SetRelativeFree K X)) ∧
      Nonempty (Embedding (algebra K X) (Algebra.pi fun i => (A i).algebra)) := by
  let _ : Small.{w} (Term S X) :=
    Term.small_of_small_symbols_and_variables S X inferInstance inferInstance
  let _ : Small.{w} (separatingIndex K X) :=
    small_subtype (Term S X × Term S X) _
  obtain ⟨A, hA, hEmpty, ⟨g⟩⟩ := exists_product_embedding K hX
  let I := SetAlgebraSpec.setOfType.{w} (separatingIndex K X)
  let e : separatingIndex K X ≃ SetElements I :=
    SetAlgebraSpec.equivElements.{w} (separatingIndex K X)
  let B (i : SetElements I) : SetAlg.{s, w} S := A (e.symm i)
  let f (i : SetElements I) : Hom (algebra K X) (B i).algebra :=
    (Hom.piProj (fun j => (A j).algebra) (e.symm i)).comp g.val
  refine ⟨I, SetAlgebraSpec.setGraph I (fun i => SetAlgebraSpec.modelCode (B i)), B,
    rfl, fun i => hA (e.symm i), ?_, ⟨⟨Hom.piLift f, ?_⟩⟩⟩
  · exact (show IsEmpty (SetElements I) ↔ IsEmpty (separatingIndex K X) from
      ⟨fun h => ⟨fun i => h.false (e i)⟩, fun h => ⟨fun i => h.false (e.symm i)⟩⟩).trans hEmpty
  · intro a b hab
    apply g.property
    funext i
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    exact congrFun hab j

end UniversalAlgebra.SetRelativeFree
