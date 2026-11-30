import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeEmbedding
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators

universe u

namespace UniversalAlgebra.RelativeFree

/-- The canonical relative free quotient is free in a class closed under
isomorphisms, nonempty subalgebras, and products including the empty product. -/
theorem free_in_class {S : Signature.{u}} {X : Type u} (K : AlgClass.{u, u} S)
    (hX : Nonempty (Term S X)) (hIso : K.ClosedUnderIsomorphisms)
    (hSub : K.ClosedUnderSubalgebras) (hProd : K.ClosedUnderProducts) :
    bundled K X hX ∈ K ∧ IsFreeOn K (algebra K X) (generator K) := by
  obtain ⟨I, A, hA, _, ⟨e⟩⟩ := exists_product_embedding K hX
  let P := NonemptyAlg.pi A
  have hP : P ∈ K := hProd (show P ∈ K.P from
    ⟨I, A, hA, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩⟩⟩)
  let _ : Nonempty (RelativeFree K X) := (bundled K X hX).property
  let R := e.val.rangeSubalgebra.toNonemptyAlg
  have hR : R ∈ K := hSub (show R ∈ K.S from
    ⟨P, hP, ⟨⟨e.val.rangeInclusion, Subtype.val_injective⟩⟩⟩)
  have he : Function.Injective e.val.toRange := fun _ _ hab =>
    e.property (congrArg Subtype.val hab)
  have iso : AlgIso (algebra K X) R.val.algebra :=
    e.val.toRange.toAlgIso ⟨he, e.val.toRange_surjective⟩
  exact ⟨hIso (show bundled K X hX ∈ K.I from ⟨R, hR, ⟨iso.symm⟩⟩), isFreeOn K hX⟩

end UniversalAlgebra.RelativeFree

universe s w x

namespace UniversalAlgebra.SetRelativeFree

/-- The original relative free quotient has a realization in the class, with
the universal property on both the native and the transported marking. -/
theorem free_in_class {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S)
    [Small.{w} (Term S X)] (hX : Nonempty (Term S X))
    (hIso : K.ClosedUnderIsomorphisms) (hSub : K.ClosedUnderSubalgebras)
    (hProd : K.ClosedUnderProducts) :
    K (bundled K X hX) ∧ SetAlgClass.freeOn K (algebra K X) (generator K) ∧
      SetAlgClass.freeOn K (bundled K X hX).algebra
        ((bundledIso K X hX).toEquiv ∘ generator K) := by
  let F := bundled K X hX
  let e := bundledIso K X hX
  have hFree := isFreeOn K hX
  refine ⟨?_, hFree, ?_⟩
  · obtain ⟨A, hA, _, ⟨g⟩⟩ := exists_product_embedding K hX
    let _ : Small.{w} (separatingIndex K X) := small_subtype (Term S X × Term S X) _
    let M := Algebra.pi fun i => (A i).algebra
    have hM : Nonempty (∀ i, (A i).Carrier) := hX.map (g.val ∘ quotientMap K X)
    let P : SetAlg.{s, w} S := SetAlg.ofAlgebra M hM
    let pIso : AlgIso M P.algebra := SetAlg.ofAlgebraIso M hM
    have hP : K P := hProd (SetAlgClass.mem_P_of_small_family A hA pIso)

    let f : Hom F.algebra M := g.val.comp e.symm.toHom
    have hf : Function.Injective f := g.property.comp e.toEquiv.symm.injective
    have hRange : Nonempty (Set.range f) := F.nonempty.map f.toRange
    let R : SetAlg.{s, w} S := SetAlg.ofAlgebra f.rangeAlgebra hRange
    let rIso : AlgIso f.rangeAlgebra R.algebra := SetAlg.ofAlgebraIso f.rangeAlgebra hRange
    let inclusion : Hom R.algebra P.algebra :=
      pIso.toHom.comp (f.rangeInclusion.comp rIso.symm.toHom)
    have hInclusion : Function.Injective inclusion :=
      pIso.toEquiv.injective.comp (Subtype.val_injective.comp rIso.toEquiv.symm.injective)
    have hR : K R := hSub ⟨P, hP, ⟨⟨inclusion, hInclusion⟩⟩⟩
    have hToRange : Function.Injective f.toRange := fun _ _ h =>
      hf (congrArg Subtype.val h)
    let j := rIso.toHom.comp f.toRange
    have hj : Function.Bijective j :=
      ⟨rIso.toEquiv.injective.comp hToRange, rIso.toEquiv.surjective.comp f.toRange_surjective⟩
    exact hIso ⟨R, hR, ⟨(j.toAlgIso hj).symm⟩⟩
  · intro A hA assignment
    obtain ⟨f, hf, hUnique⟩ := hFree A hA assignment
    refine ⟨f.comp e.symm.toHom, ?_, ?_⟩
    · intro a
      change f (e.toEquiv.symm (e.toEquiv (generator K a))) = assignment a
      rw [e.toEquiv.symm_apply_apply, hf]
    · intro g hg
      have hComp : g.comp e.toHom = f := hUnique (g.comp e.toHom) hg
      apply Hom.ext
      intro b
      obtain ⟨a, rfl⟩ := e.toEquiv.surjective b
      change g (e.toEquiv a) = f (e.toEquiv.symm (e.toEquiv a))
      rw [e.toEquiv.symm_apply_apply]
      exact DFunLike.congr_fun hComp a

end UniversalAlgebra.SetRelativeFree
