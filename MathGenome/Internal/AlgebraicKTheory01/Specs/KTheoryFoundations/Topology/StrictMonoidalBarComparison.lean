import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite Simplicial
open CategoryTheory.Functor.LaxMonoidal
open KTheoryFoundations.ReducedBarSpec

universe u

namespace KTheoryFoundations.StrictMonoidalBarComparisonSpec

/-- The category tensor realizes a strict multiplication on objects. -/
structure IsStrictTensor (U : Type u) [SmallCategory U] [Monoid U]
    [MonoidalCategory U] : Prop where
  unit_obj : 𝟙_ U = (1 : U)
  tensor_obj (x y : U) : x ⊗ y = x * y
  associator (x y z : U) : (α_ x y z).hom = eqToHom (by
    rw [tensor_obj, tensor_obj, tensor_obj, tensor_obj, mul_assoc])
  leftUnitor (x : U) : (λ_ x).hom = eqToHom (by rw [tensor_obj, unit_obj, one_mul])
  rightUnitor (x : U) : (ρ_ x).hom = eqToHom (by rw [tensor_obj, unit_obj, mul_one])

/-- Structure isomorphisms of a strict tensor map are equality transports. -/
structure IsStrictTensorMap {U V : Type u} [SmallCategory U] [SmallCategory V]
    [MonoidalCategory U] [MonoidalCategory V] (G : U ⥤ V) [G.Monoidal] : Prop where
  unit_obj : (𝟙_ V) = G.obj (𝟙_ U)
  tensor_obj (x y : U) : G.obj x ⊗ G.obj y = G.obj (x ⊗ y)
  unit_hom : ε G = eqToHom unit_obj
  tensor_hom (x y : U) : μ G x y = eqToHom (tensor_obj x y)

/-- The ordered tensor of a row of entries, with the empty product at the right. -/
def block (U : Type u) [SmallCategory U] [MonoidalCategory U] (n : ℕ) :
    (Fin n → U) ⥤ U :=
  match n with
  | 0 => (Functor.const _).obj (𝟙_ U)
  | n + 1 =>
      (Pi.eval (fun _ : Fin (n + 1) ↦ U) 0).prod'
        (Functor.pi' (fun i : Fin n ↦ Pi.eval (fun _ : Fin (n + 1) ↦ U) i.succ) ⋙
          block U n) ⋙ tensor U

/-- The operator for a simplex map takes the ordered tensor of each consecutive block. -/
def blockOperator (U : Type u) [SmallCategory U] [MonoidalCategory U]
    {m n : SimplexCategory} (a : m ⟶ n) :
    (Fin n.len → U) ⥤ (Fin m.len → U) :=
  Functor.pi' fun i ↦
    let p := a.toOrderHom i.castSucc
    let q := a.toOrderHom i.succ
    Functor.pi' (fun j : Fin (q.val - p.val) ↦
      Pi.eval (fun _ : Fin n.len ↦ U)
        ⟨p.val + j.val, by have := j.isLt; have := q.isLt; omega⟩) ⋙
      block U (q.val - p.val)

/-- The strict simplicial identities for the supplied block operators. -/
structure BlockBarLaws (U : Type u) [SmallCategory U] [MonoidalCategory U] : Prop where
  id (n : SimplexCategory) : blockOperator U (𝟙 n) = 𝟭 _
  comp {k m n : SimplexCategory} (a : k ⟶ m) (b : m ⟶ n) :
    blockOperator U (a ≫ b) = blockOperator U b ⋙ blockOperator U a

def blockBar (U : Type u) [SmallCategory U] [MonoidalCategory U] (L : BlockBarLaws U) :
    SimplexCategoryᵒᵖ ⥤ Cat.{u,u} where
  obj n := Cat.of (Fin n.unop.len → U)
  map f := (blockOperator U f.unop).toCatHom
  map_id n := congrArg Functor.toCatHom (L.id n.unop)
  map_comp f g := congrArg Functor.toCatHom (L.comp g.unop f.unop)

/-- The ordered product over the interval with the two given endpoints. -/
def interval (U : Type u) [SmallCategory U] [MonoidalCategory U] {n : SimplexCategory}
    {i j : Fin (n.len + 1)} (h : i ≤ j) : (Fin n.len → U) ⥤ U :=
  blockOperator U (SimplexCategory.mkOfLe i j h) ⋙
    Pi.eval (fun _ : Fin 1 ↦ U) 0

/-- Evaluation at a specified interval of a coherent string. -/
def intervalEval (C : Type u) [SmallCategory C] [MonoidalCategory C]
    {n : SimplexCategory} {i j : Fin (n.len + 1)} (h : i ≤ j) :
    MonoidalString C n ⥤ C where
  obj X := X.obj h
  map f := MonoidalString.Hom.app f h
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The interval identifications are natural in the row, preserve the chosen
unit, and identify every join with the tensor comparison on the ordered blocks.
The same value and isomorphism are used whenever the ordered product is the same. -/
def RespectsBlockEvaluation {U C : Type u} [SmallCategory U] [SmallCategory C]
    [MonoidalCategory U] [MonoidalCategory C] {n : SimplexCategory}
    (P : U ⥤ C) [P.Monoidal] (value : ∀ u : U, Σ c : C, c ≅ P.obj u)
    (s : (Fin n.len → U) ⥤ MonoidalString C n) : Prop :=
  ∃ (e : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j),
      s ⋙ intervalEval C h ≅ interval U h ⋙ P)
    (d : ∀ (i : Fin (n.len + 1)) (x : Fin n.len → U),
      (𝟙_ U) = (interval U (le_refl i)).obj x)
    (b : ∀ {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k) (x : Fin n.len → U),
      (interval U h).obj x ⊗ (interval U h').obj x = (interval U (h.trans h')).obj x),
    (∀ {i j} (h : i ≤ j) x,
      ∃ a : (s.obj x).obj h = (value ((interval U h).obj x)).1,
        (e h).hom.app x = eqToHom a ≫ (value ((interval U h).obj x)).2.hom) ∧
    (∀ i x, eqToHom ((s.obj x).diag i).symm ≫ (e (le_refl i)).hom.app x =
      ε P ≫ P.map (eqToHom (d i x))) ∧
    ∀ {i j k} (h : i ≤ j) (h' : j ≤ k) x,
      (s.obj x).join h h' ≫ (e (h.trans h')).hom.app x =
        ((e h).hom.app x ⊗ₘ (e h').hom.app x) ≫
          μ P ((interval U h).obj x) ((interval U h').obj x) ≫ P.map (eqToHom (b h h' x))

/-- The comparison evaluates each consecutive edge by the corresponding entry
and commutes with the actual entrywise map of strict bars. -/
def strictBarToCoherent : Prop :=
  ∀ (U V C D : Type u) [SmallCategory U] [SmallCategory V] [SmallCategory C] [SmallCategory D]
    [Monoid U] [Monoid V] [MonoidalCategory U] [MonoidalCategory V]
    [MonoidalCategory C] [MonoidalCategory D],
    IsStrictTensor U → IsStrictTensor V →
    ∀ (L : BlockBarLaws U) (K : BlockBarLaws V)
      (G : U ⥤ V) [G.Monoidal] (P : U ⥤ C) [P.Monoidal]
      (Q : V ⥤ D) [Q.Monoidal] (F : C ⥤ D) [F.Monoidal]
      (e : G ⋙ Q ≅ P ⋙ F) [NatTrans.IsMonoidal e.hom],
      IsStrictTensorMap G → Function.Injective G.obj →
      ∀ (g : blockBar U L ⟶ blockBar V K),
        (∀ n : SimplexCategory, g.app (op n) =
          (Functor.pi (fun _ : Fin n.len ↦ G)).toCatHom) →
        ∃ (s : blockBar U L ⟶ monoidalBarCategories C)
          (r : blockBar V K ⟶ monoidalBarCategories D),
          (∀ n : ℕ, Nonempty ((s.app (op ⦋n⦌)).toFunctor ⋙ MonoidalString.eval n ≅
            Functor.pi (fun _ : Fin n ↦ P))) ∧
          (∀ n : ℕ, Nonempty ((r.app (op ⦋n⦌)).toFunctor ⋙ MonoidalString.eval n ≅
            Functor.pi (fun _ : Fin n ↦ Q))) ∧
          (∃ value, ∀ n : SimplexCategory, RespectsBlockEvaluation P value (s.app (op n)).toFunctor) ∧
          (∃ value, ∀ n : SimplexCategory, RespectsBlockEvaluation Q value (r.app (op n)).toFunctor) ∧
          g ≫ r = s ≫ monoidalBarCategoriesMap F

end KTheoryFoundations.StrictMonoidalBarComparisonSpec
