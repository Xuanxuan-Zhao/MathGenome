import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Renaming
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientFactorization
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeEmbedding
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.IdentityModelOperators
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators

universe u

namespace UniversalAlgebra.Varieties

variable {S : Signature.{u}}

/-- Namesake evaluation descends to the relative free quotient on the carrier of a
model of the identities of the class. The classes of variables map onto the carrier. -/
theorem exists_surjective_evaluation (K : AlgClass.{u, u} S)
    (A : NonemptyAlg.{u, u} S) (hA : A ∈ Mod (Id K)) :
    ∃ f : Hom (RelativeFree.algebra K A.val.Carrier) A.val.algebra,
      f.comp (RelativeFree.quotientMap K A.val.Carrier) = Term.evalHom A.val.algebra id ∧
      (∀ a : A.val.Carrier, f (RelativeFree.generator K a) = a) ∧
      Function.Surjective f := by
  have constant_on_classes (p q : Term S A.val.Carrier)
      (hpq : relativeIdentityCongruence K A.val.Carrier p q) :
      Term.evalHom A.val.algebra id p = Term.evalHom A.val.algebra id q := by
    obtain ⟨n, e, he⟩ := exists_contextualIdentity_iff p q
    let E : ContextualIdentity S :=
      ⟨n, (p.renameOn (p.identitySupport q) Set.subset_union_left e,
           q.renameOn (p.identitySupport q) Set.subset_union_right e)⟩
    have hE : E ∈ Id K := by
      intro B hB
      let : Nonempty B.val.Carrier := B.property
      exact (he B.val.algebra).mpr ((relativeIdentityCongruence_rel K p q).mp hpq B hB)
    let : Nonempty A.val.Carrier := A.property
    exact ((he A.val.algebra).mp (hA E hE)) id
  obtain ⟨f, hf⟩ :=
    ((relativeIdentityCongruence K A.val.Carrier).quotientFactor_iff
      (Term.evalHom A.val.algebra id)).mpr constant_on_classes
  have on_generators (a : A.val.Carrier) : f (RelativeFree.generator K a) = a :=
    DFunLike.congr_fun hf (Term.variable a)
  exact ⟨f, hf, on_generators, fun a => ⟨RelativeFree.generator K a, on_generators a⟩⟩

/-- Each model of the identities of the class is a homomorphic image of a
nonempty subalgebra, up to isomorphism, of a product of members of the class. -/
theorem mod_id_subset_hsp (K : AlgClass.{u, u} S) : Mod (Id K) ⊆ AlgClass.HSP K := by
  intro A hA
  have hTerms : Nonempty (Term S A.val.Carrier) := A.property.map Term.variable
  obtain ⟨f, _, _, hf⟩ := exists_surjective_evaluation K A hA
  obtain ⟨I, B, hB, _, hEmbedding⟩ := RelativeFree.exists_product_embedding K hTerms
  have hProduct : NonemptyAlg.pi B ∈ AlgClass.P K :=
    ⟨I, B, hB, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩⟩⟩
  have hSubalgebra : RelativeFree.bundled K A.val.Carrier hTerms ∈
      AlgClass.S (AlgClass.P K) :=
    ⟨NonemptyAlg.pi B, hProduct, hEmbedding⟩
  exact ⟨RelativeFree.bundled K A.val.Carrier hTerms, hSubalgebra, f, hf⟩

end UniversalAlgebra.Varieties

universe s w

namespace UniversalAlgebra.SetAlgClass

variable {S : Signature.{s}}

/-- Namesake evaluation on the decoded carrier factors through the original
relative free quotient and is surjective on the classes of variables. -/
theorem exists_surjective_evaluation (K : SetAlgClass.{s, w} S)
    (A : SetAlg.{s, w} S) (hA : Mod (Id K) A) :
    ∃ f : Hom (SetRelativeFree.algebra K A.Carrier) A.algebra,
      f.comp (SetRelativeFree.quotientMap K A.Carrier) = Term.evalHom A.algebra id ∧
      (∀ a : A.Carrier, f (SetRelativeFree.generator K a) = a) ∧
      Function.Surjective f := by
  have constant_on_classes (p q : Term S A.Carrier)
      (hpq : setRelativeIdentityCongruence K A.Carrier p q) :
      Term.evalHom A.algebra id p = Term.evalHom A.algebra id q := by
    obtain ⟨n, e, he⟩ := exists_contextualIdentity_iff p q
    let E : ContextualIdentity S :=
      ⟨n, (p.renameOn (p.identitySupport q) Set.subset_union_left e,
           q.renameOn (p.identitySupport q) Set.subset_union_right e)⟩
    have hE : E ∈ Id K := by
      intro B hB
      let _ : Nonempty B.Carrier := B.nonempty
      exact (he B.algebra).mpr ((setRelativeIdentityCongruence_rel K p q).mp hpq B hB)
    let _ : Nonempty A.Carrier := A.nonempty
    exact ((he A.algebra).mp (hA E hE)) id
  obtain ⟨f, hf⟩ :=
    ((setRelativeIdentityCongruence K A.Carrier).quotientFactor_iff
      (Term.evalHom A.algebra id)).mpr constant_on_classes
  have on_generators (a : A.Carrier) : f (SetRelativeFree.generator K a) = a :=
    DFunLike.congr_fun hf (Term.variable a)
  exact ⟨f, hf, on_generators, fun a => ⟨SetRelativeFree.generator K a, on_generators a⟩⟩

/-- Each model of the identities of the original class is a surjective image of
a subalgebra, up to isomorphism, of a set-indexed product of original members. -/
theorem mod_id_subset_hsp [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S) :
    ∀ A, Mod (Id K) A → HSP K A := by
  intro A hA
  let _ : Small.{w} (Term S A.Carrier) :=
    Term.small_of_small_symbols_and_variables S A.Carrier inferInstance inferInstance
  have hTerms : Nonempty (Term S A.Carrier) := A.nonempty.map Term.variable
  obtain ⟨f, _, _, hf⟩ := exists_surjective_evaluation K A hA
  obtain ⟨I, _, B, _, hB, _, ⟨g⟩⟩ := SetRelativeFree.exists_set_product_embedding K hTerms
  let M := Algebra.pi (fun i => (B i).algebra)
  have hM : Nonempty ((i : SetElements I) → (B i).Carrier) :=
    ⟨fun i => Classical.choice (B i).nonempty⟩
  let product : SetAlg.{s, w} S := SetAlg.ofAlgebra M hM
  let productIso : AlgIso M product.algebra := SetAlg.ofAlgebraIso M hM
  have hProduct : P K product := ⟨SetElements I, B, hB, ⟨productIso⟩⟩
  let free := SetRelativeFree.bundled K A.Carrier hTerms
  let freeIso : AlgIso (SetRelativeFree.algebra K A.Carrier) free.algebra :=
    SetRelativeFree.bundledIso K A.Carrier hTerms
  have hSubalgebra : SetAlgClass.S (P K) free := by
    refine ⟨product, hProduct,
      ⟨⟨productIso.toHom.comp (g.val.comp freeIso.symm.toHom), ?_⟩⟩⟩
    exact productIso.toEquiv.injective.comp (g.property.comp freeIso.toEquiv.symm.injective)
  exact ⟨free, hSubalgebra, f.comp freeIso.symm.toHom,
    hf.comp freeIso.toEquiv.symm.surjective⟩

end UniversalAlgebra.SetAlgClass
