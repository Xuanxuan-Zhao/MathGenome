import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Renaming
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.IdentityKernel

universe s w x y

namespace UniversalAlgebra.SetRelativeFree

variable {S : Signature.{s}} {X : Type x}

private theorem eval_generator (K : SetAlgClass.{s, w} S) (t : Term S X) :
    t.eval (algebra K X) (generator K) = quotientMap K X t := by
  change t.eval (algebra K X) (quotientMap K X ∘ Term.variable) = _
  rw [← Hom.map_eval]
  change quotientMap K X (t.subst Term.variable) = _
  rw [Term.subst_variable]

/-- The relative free algebra on infinitely many generators and its defining class
satisfy exactly the same identities, in any variable context. -/
theorem satisfiesIdentity_iff_of_infinite (K : SetAlgClass.{s, w} S) {X : Type x} [Infinite X]
    {Y : Type y} (p q : Term S Y) :
    (algebra K X).SatisfiesIdentity p q ↔ K.SatisfiesIdentity p q := by
  have hTerms : Nonempty (Term S X) := (Infinite.nonempty X).map Term.variable
  constructor
  · intro h
    let _ : Nonempty (SetRelativeFree K X) := hTerms.map (quotientMap K X)
    obtain ⟨f, hf, rename_iff⟩ :=
      exists_infinite_renaming_iff.{s, y, x, max s x} (Y := X) p q
    let p' := p.renameOn (p.identitySupport q) Set.subset_union_left f
    let q' := q.renameOn (p.identitySupport q) Set.subset_union_right f
    have renamed : (algebra K X).SatisfiesIdentity p' q' := (rename_iff (algebra K X)).mpr h
    have equal_classes : quotientMap K X p' = quotientMap K X q' := by
      simpa only [eval_generator] using renamed (generator K)
    have valid_in_class :=
      (quotientMap_eq_iff_satisfiesIdentity K hTerms p' q').mp equal_classes
    intro A hA
    let _ : Nonempty A.Carrier := A.nonempty
    exact (A.algebra.satisfiesIdentity_renameOn_iff p q (p.identitySupport q)
      Set.subset_union_left Set.subset_union_right f hf).mp (valid_in_class A hA)
  · intro h v
    obtain ⟨lift, hlift⟩ := (quotientMap_surjective K X).hasRightInverse
    let substitution := lift ∘ v
    have hv : (quotientMap K X : Term S X → SetRelativeFree K X) ∘ substitution = v :=
      funext fun a => hlift (v a)
    have hSubst : K.SatisfiesIdentity (p.subst substitution) (q.subst substitution) :=
      fun A hA => A.algebra.satisfiesIdentity_subst p q substitution (h A hA)
    have hClasses :=
      (quotientMap_eq_iff_satisfiesIdentity K hTerms
        (p.subst substitution) (q.subst substitution)).mpr hSubst
    change quotientMap K X (p.eval (Term.algebra S X) substitution) =
      quotientMap K X (q.eval (Term.algebra S X) substitution) at hClasses
    simpa only [Hom.map_eval, hv] using hClasses

end UniversalAlgebra.SetRelativeFree
