import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_01

open CategoryTheory MonoidalCategory
open Specs.JointFoundations.FND08.D04
noncomputable section
namespace JointFoundations.FND08.D04

universe w u v s t

theorem endomorphism : Endomorphism := by
  intro D _ _ _ T h S A
  constructor
  · intro I _ x z f
    unfold rename
    erw [h.refl, Category.id_comp]
  · intro I L M _ _ _ e d x z f
    unfold rename
    erw [← Category.assoc, h.trans e d (A ∘ x)]
    rfl
  · intro J L _ _ I B _ _ e d y z x g f
    unfold rename compose
    let X := fun j => A ∘ x j
    erw [← Category.assoc, h.equivariant e d X]
    erw [Category.assoc, Category.assoc]
    erw [← Category.assoc (T.perm e _).hom, h.natural e
      (X := fun j => T.obj (X j)) (Y := A ∘ y) f, Category.assoc,
      ← Category.assoc (T.map _), h.comp]
    rfl
  · intro I _ x z f
    unfold compose identityOp rename
    erw [h.unary (X := T.obj (A ∘ x)) (Y := A z) f, ← Category.assoc, h.left]
    rfl
  · intro J _ y z g
    unfold compose identityOp rename
    erw [← Category.assoc, h.right (A ∘ y)]
    rfl
  · intro J _ I _ K _ z y x a g f k
    unfold compose rename
    let U := fun j i => A ∘ a j i
    erw [← Category.assoc (T.map _), h.blocks (I := I)
      (X := fun j i => T.obj (U j i)) (Y := fun j => A ∘ x j) k,
      Category.assoc, ← Category.assoc, h.nested U]
    erw [← Category.assoc (T.map _), h.comp, Category.assoc, Category.assoc,
      ← Category.assoc (T.map _), h.comp]
    rfl

/-- Package the operations for any family, including the family indexed
by all objects used as target of the algebra maps. -/
def endomorphismOperad {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (T : Tensors.{w,u,v} C) (h : Coherent T)
    {S : Type s} (A : S → C) : ColoredOperad.{s,v,w} :=
  endo T A (endomorphism C T h S A)

theorem algebra : AlgebraTheorem := by
  intro D _ _ T P B h
  let forward : Algebra T P B h → Action T P B := by
    rintro ⟨⟨c, f, r, i, m⟩, hc⟩
    change c = B at hc
    subst c
    exact ⟨@f, @r, i, @m⟩
  let back : Action T P B → Algebra T P B h := fun a =>
    ⟨⟨B, @a.map, @a.map_reindex, a.map_unit, @a.map_subst⟩, rfl⟩
  refine ⟨⟨forward, back, ?_, ?_⟩, ?_⟩
  · rintro ⟨⟨c, f, r, i, m⟩, hc⟩
    change c = B at hc
    subst c
    rfl
  · intro a
    rfl
  · intros
    rfl

theorem algebraOfCoherent {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (T : Tensors.{w,u,v} C) (h : Coherent T)
    (P : ColoredOperad.{s,t,w}) (A : P.Color → C) :
    Nonempty ({ F : P.Hom (endomorphismOperad T h (id : C → C)) // F.color = A } ≃
      Action T P A) :=
  ⟨(algebra C T P A (endomorphism C T h C id)).choose⟩

open Expr
variable {P : ColoredOperad.{s,t,w}} {I : Type w} [Finite I] {x : I → P.Color} {z : P.Color}

/-- Contract the frontier of corollas before evaluating anything below
it. For a single edge the other corollas are the unary units. -/
theorem contractFrontier {J : Type w} [Finite J] {B : J → Type w} [∀ j, Finite (B j)]
    {K : ∀ j, B j → Type w} [∀ j i, Finite (K j i)]
    {y : J → P.Color} {b : ∀ j, B j → P.Color} {a : ∀ j i, K j i → P.Color}
    (g : P.Op y z) (f : ∀ j, P.Op (b j) (y j)) (h : ∀ j i, Expr P (a j i) (b j i)) :
    Move (relabel (Equiv.sigmaAssoc K)
      (graft (I := fun j => Sigma (K j)) (x := fun j p => a j p.1 p.2)
        (atom g) (fun j => graft (atom (f j)) (h j))))
      (graft (I := fun p : Sigma B => K p.1 p.2) (x := fun p => a p.1 p.2)
        (atom (P.subst g f)) (fun p => h p.1 p.2)) :=
  .trans (.symm (.subst_assoc (atom g) (fun j => atom (f j)) h))
    (.parallel (.collapse g f) (fun _ => .refl _))

private theorem invariant {a b : Expr P x z} (m : Move a b) : eval a = eval b := by
  induction m with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | under e _ ih => exact congrArg (P.reindex e) ih
  | parallel _ _ ih jh => exact congrArg₂ (fun g f => P.subst g f) ih (funext jh)
  | collapse | label => rfl
  | reindex_refl f => exact P.reindex_refl (eval f)
  | reindex_trans e d f => exact P.reindex_trans e d (eval f)
  | reindex_subst e d g f => exact P.reindex_subst e d (eval g) (fun j => eval (f j))
  | unit_subst f => exact P.unit_subst (eval f)
  | subst_unit g => exact P.subst_unit (eval g)
  | subst_assoc g f h =>
    exact P.subst_assoc (eval g) (fun j => eval (f j)) (fun j i => eval (h j i))

private theorem normalize (a : Expr P x z) : Move a (atom (eval a)) := by
  induction a with
  | atom f => exact .refl _
  | relabel e g ih => exact .trans (.under e ih) (.label e (eval g))
  | graft g f ih jh => exact .trans (.parallel ih jh) (.collapse (eval g) (fun j => eval (f j)))

theorem tree : TreeTheorem := by
  intro Q I _ x z a
  exact ⟨normalize a, fun _ m => invariant m, fun _ _ m n => (invariant m).symm.trans (invariant n)⟩

end JointFoundations.FND08.D04
