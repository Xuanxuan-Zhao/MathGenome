import Mathlib.Logic.Relation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismKernel

universe s u v w

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w}
  {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}

/-- The binary Cartesian product with coordinatewise operations. -/
def Algebra.prod (N : Algebra S B) (P : Algebra S C) : Algebra S (B × C) where
  op σ a := (N.op σ (fun i => (a i).1), P.op σ (fun i => (a i).2))

/-- The first projection of the binary product. -/
def Hom.prodFst (N : Algebra S B) (P : Algebra S C) : Hom (N.prod P) N where
  toFun := Prod.fst
  map_op' _ _ := rfl

/-- The second projection of the binary product. -/
def Hom.prodSnd (N : Algebra S B) (P : Algebra S C) : Hom (N.prod P) P where
  toFun := Prod.snd
  map_op' _ _ := rfl

/-- Pair two homomorphisms out of the same algebra. -/
def Hom.prodLift (f : Hom M N) (g : Hom M P) : Hom M (N.prod P) where
  toFun a := (f a, g a)
  map_op' σ a := Prod.ext (f.map_op σ a) (g.map_op σ a)

/-- The kernel conditions for a pair of surjective homomorphisms to be jointly bijective. -/
private theorem prodLift_bijective_iff (f : Hom M N) (g : Hom M P)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Bijective (f.prodLift g) ↔
      f.ker ⊓ g.ker = ⊥ ∧
      Relation.Comp (f.ker : A → A → Prop) (g.ker : A → A → Prop) =
        ((⊤ : Congruence M) : A → A → Prop) := by
  have injectiveIff : Function.Injective (f.prodLift g) ↔ f.ker ⊓ g.ker = ⊥ := by
    constructor
    · intro hinj
      refine le_antisymm ?_ bot_le
      intro x y hxy
      obtain ⟨hfx, hgx⟩ := (Congruence.inf_rel_iff f.ker g.ker x y).1 hxy
      exact (Congruence.bot_rel_iff x y).2 (hinj (Prod.ext hfx hgx))
    · intro h x y hxy
      apply (Congruence.bot_rel_iff x y).1
      rw [← h]
      exact (Congruence.inf_rel_iff f.ker g.ker x y).2
        ⟨congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩
  have surjectiveIff : Function.Surjective (f.prodLift g) ↔
      Relation.Comp (f.ker : A → A → Prop) (g.ker : A → A → Prop) =
        ((⊤ : Congruence M) : A → A → Prop) := by
    constructor
    · intro h
      funext x y
      apply propext
      refine ⟨fun _ => Congruence.top_rel x y, fun _ => ?_⟩
      obtain ⟨a, ha⟩ := h (f x, g y)
      exact ⟨a, (congrArg Prod.fst ha).symm, congrArg Prod.snd ha⟩
    · rintro h ⟨b, c⟩
      obtain ⟨x, rfl⟩ := hf b
      obtain ⟨y, rfl⟩ := hg c
      have hxy : Relation.Comp (f.ker : A → A → Prop) (g.ker : A → A → Prop) x y := by
        rw [h]
        exact Congruence.top_rel x y
      obtain ⟨a, hxa, hay⟩ := hxy
      exact ⟨a, Prod.ext ((f.ker_iff x a).1 hxa).symm ((g.ker_iff a y).1 hay)⟩
  exact and_congr injectiveIff surjectiveIff

namespace Congruence

/-- Send each element to its two congruence classes. -/
def quotientBinaryProductMap (α β : Congruence M) :
    Hom M (α.quotientAlgebra.prod β.quotientAlgebra) :=
  α.quotientMap.prodLift β.quotientMap

/-- The canonical binary quotient map is an isomorphism exactly when the meet
is equality and the left-to-right composition is total. -/
theorem quotientBinaryProductMap_isIso_iff [Nonempty A] (α β : Congruence M) :
    (∃ e : AlgIso M (α.quotientAlgebra.prod β.quotientAlgebra),
      e.toHom = quotientBinaryProductMap α β) ↔
    α ⊓ β = ⊥ ∧
      Relation.Comp (α : A → A → Prop) (β : A → A → Prop) =
        ((⊤ : Congruence M) : A → A → Prop) := by
  have hbij := prodLift_bijective_iff α.quotientMap β.quotientMap
    α.quotientMap_surjective β.quotientMap_surjective
  rw [ker_quotientMap, ker_quotientMap] at hbij
  change Function.Bijective (quotientBinaryProductMap α β) ↔ _ at hbij
  constructor
  · rintro ⟨e, he⟩
    apply hbij.mp
    rw [← he]
    exact e.toEquiv.bijective
  · intro h
    exact ⟨(quotientBinaryProductMap α β).toAlgIso (hbij.mpr h), rfl⟩

/-- A total composite of congruences is total in reverse order as well and
forces the join to be total. -/
theorem reverse_comp_eq_top_and_sup (α β : Congruence M)
    (h : Relation.Comp (α : A → A → Prop) (β : A → A → Prop) =
      ((⊤ : Congruence M) : A → A → Prop)) :
    Relation.Comp (β : A → A → Prop) (α : A → A → Prop) =
        ((⊤ : Congruence M) : A → A → Prop) ∧ α ⊔ β = ⊤ := by
  have total (x y : A) :
      Relation.Comp (α : A → A → Prop) (β : A → A → Prop) x y := by
    rw [h]
    exact top_rel x y
  constructor
  · funext x y
    apply propext
    refine ⟨fun _ => top_rel x y, fun _ => ?_⟩
    obtain ⟨a, hya, hax⟩ := total y x
    exact ⟨a, β.toSetoid.symm' hax, α.toSetoid.symm' hya⟩
  · refine le_antisymm le_top ?_
    intro x y _
    obtain ⟨a, hxa, hay⟩ := total x y
    exact (α ⊔ β).toSetoid.trans'
      ((le_iff.mp le_sup_left) hxa) ((le_iff.mp le_sup_right) hay)

end Congruence

/-- A binary decomposition is recovered from the kernels of its two coordinate
maps, with the quotient classes sent to the corresponding coordinates. -/
theorem AlgIso.binary_quotient_reconstruction [Nonempty A] (e : AlgIso M (N.prod P)) :
    let α := ((Hom.prodFst N P).comp e.toHom).ker
    let β := ((Hom.prodSnd N P).comp e.toHom).ker
    α ⊓ β = ⊥ ∧
    Relation.Comp (α : A → A → Prop) (β : A → A → Prop) =
        ((⊤ : Congruence M) : A → A → Prop) ∧
    ∃ eB : AlgIso α.quotientAlgebra N, ∃ eC : AlgIso β.quotientAlgebra P,
      (∀ a, eB (α.quotientMap a) = (e a).1) ∧
      (∀ a, eC (β.quotientMap a) = (e a).2) ∧
      ∃ E : AlgIso (α.quotientAlgebra.prod β.quotientAlgebra) (N.prod P),
        (∀ q, E q = (eB q.1, eC q.2)) ∧
        E.toHom.comp (α.quotientBinaryProductMap β) = e.toHom := by
  let f := (Hom.prodFst N P).comp e.toHom
  let g := (Hom.prodSnd N P).comp e.toHom
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hf : Function.Surjective f := fun b => by
    obtain ⟨a, ha⟩ := e.toEquiv.surjective (b, (e a₀).2)
    exact ⟨a, congrArg Prod.fst ha⟩
  have hg : Function.Surjective g := fun c => by
    obtain ⟨a, ha⟩ := e.toEquiv.surjective ((e a₀).1, c)
    exact ⟨a, congrArg Prod.snd ha⟩
  have h := (prodLift_bijective_iff f g hf hg).1 e.toEquiv.bijective
  let eB := f.quotientKerIsoOfSurjective hf
  let eC := g.quotientKerIsoOfSurjective hg
  have heB (a : A) : eB (f.ker.quotientMap a) = (e a).1 :=
    f.quotientKerIsoOfSurjective_apply hf a
  have heC (a : A) : eC (g.ker.quotientMap a) = (e a).2 :=
    g.quotientKerIsoOfSurjective_apply hg a
  let E : AlgIso (f.ker.quotientAlgebra.prod g.ker.quotientAlgebra) (N.prod P) :=
    { toEquiv := Equiv.prodCongr eB.toEquiv eC.toEquiv
      map_op' := fun σ q =>
        Prod.ext (eB.map_op' σ (fun i => (q i).1)) (eC.map_op' σ (fun i => (q i).2)) }
  exact ⟨h.1, h.2, eB, eC, heB, heC, E, fun _ => rfl,
    Hom.ext fun a => Prod.ext (heB a) (heC a)⟩

end UniversalAlgebra
