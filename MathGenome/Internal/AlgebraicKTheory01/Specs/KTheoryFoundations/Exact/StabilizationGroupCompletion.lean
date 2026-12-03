import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBarRealizationComparison
import Mathlib.CategoryTheory.InducedCategory

/-! The group-completion assertion of C07. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Convexity MonoidalCategory Opposite P202Specs.Topology
open scoped Simplicial

universe u

namespace KTheoryFoundations.StabilizationGroupCompletionSpec

open Specs.C07 TopologyModelSpec ReducedBarSpec

open ReducedBarRealizationComparisonSpec

/-- The reduced bar of the direct-sum inclusion exhibits the actual space of
pairs as the group completion. The two homotopies identify the comparison
with the loop of the bar map and identify its restriction to the original
space with the inclusion at zero denominator. -/
def stabilizationGroupCompletion : Prop :=
  ∀ (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E],
    ∃ (M : MonoidalCategory (Core E)) (N : MonoidalCategory (Fractions E)),
      M.toMonoidalCategoryStruct = coreSumStruct ∧
      N.toMonoidalCategoryStruct = sumStruct ∧
      letI := M
      letI := N
      ∃ F : (inclusion (E := E)).CoreMonoidal,
        F.εIso ≍ (inclusionUnit (E := E)) ∧
        (∀ X Y, F.μIso X Y ≍ inclusionTensor X Y) ∧
        letI := F.toMonoidal
        let X := monoidalCategorySpace (Core E)
        let i := (classifyingModelMap (inclusion (E := E))).hom
        let d := monoidalClassifyingUnit (Fractions E)
        HasHomotopyInverse d ∧
        ∃ q : C(groupCompletion X, classifyingModel (Fractions E)),
          HasHomotopyInverse q ∧
          (d.comp q).Homotopic
            (completionMap (monoidalCategorySpaceMap (inclusion (E := E)))).map ∧
          (q.comp (monoidalClassifyingUnit (Core E))).Homotopic i

section StrictBar

variable (C : Type u) [SmallCategory C] [MonoidalCategory C]

/-- Evaluate a word by right-associated tensor, ending with the unit. -/
def wordValue (w : List C) : C :=
  match w with
  | [] => 𝟙_ C
  | a :: as => a ⊗ wordValue as

/-- Morphisms of words are morphisms of their evaluated tensors. -/
abbrev Words := InducedCategory C (wordValue C)

abbrev evaluateWords : Words C ⥤ C := inducedFunctor (wordValue C)

/-- The product comparison for concatenation of words. -/
def appendIso (as bs : List C) :
    wordValue C as ⊗ wordValue C bs ≅ wordValue C (as ++ bs) :=
  match as with
  | [] => λ_ (wordValue C bs)
  | a :: as =>
      α_ a (wordValue C as) (wordValue C bs) ≪≫ whiskerLeftIso a (appendIso as bs)

/-- The strict product is concatenation, with morphisms transported across the
canonical tensor comparison of word values. -/
def appendWords : (Words C × Words C) ⥤ Words C where
  obj x := (show List C from x.1) ++ (show List C from x.2)
  map {x y} f := InducedCategory.homMk
    ((appendIso C x.1 x.2).inv ≫ (f.1.hom ⊗ₘ f.2.hom) ≫ (appendIso C y.1 y.2).hom)
  map_id x := by
    apply InducedCategory.hom_ext
    change (appendIso C x.1 x.2).inv ≫
        (𝟙 (wordValue C x.1) ⊗ₘ 𝟙 (wordValue C x.2)) ≫
        (appendIso C x.1 x.2).hom = 𝟙 _
    simp
  map_comp {x y z} f g := by
    apply InducedCategory.hom_ext
    change (appendIso C x.1 x.2).inv ≫
      ((f.1.hom ≫ g.1.hom) ⊗ₘ (f.2.hom ≫ g.2.hom)) ≫ (appendIso C z.1 z.2).hom =
      ((appendIso C x.1 x.2).inv ≫ (f.1.hom ⊗ₘ f.2.hom) ≫ (appendIso C y.1 y.2).hom) ≫
        ((appendIso C y.1 y.2).inv ≫ (g.1.hom ⊗ₘ g.2.hom) ≫ (appendIso C z.1 z.2).hom)
    rw [← tensorHom_comp_tensorHom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Tensor an ordered tuple of words. -/
def wordBlock (n : ℕ) : (Fin n → Words C) ⥤ Words C :=
  match n with
  | 0 => (Functor.const _).obj []
  | n + 1 =>
      (Pi.eval (fun _ : Fin (n + 1) ↦ Words C) 0).prod'
        (Functor.pi' (fun i : Fin n ↦ Pi.eval (fun _ : Fin (n + 1) ↦ Words C) i.succ) ⋙
          wordBlock n) ⋙ appendWords C

/-- Restrict a bar string by multiplying each block of consecutive entries
between two successive selected vertices. An empty block inserts the unit. -/
def wordOperator {m n : SimplexCategory} (f : m ⟶ n) :
    (Fin n.len → Words C) ⥤ (Fin m.len → Words C) :=
  Functor.pi' fun i ↦
    let a := f.toOrderHom i.castSucc
    let b := f.toOrderHom i.succ
    Functor.pi' (fun j : Fin (b.val - a.val) ↦
      Pi.eval (fun _ : Fin n.len ↦ Words C)
        ⟨a.val + j.val, by have := j.isLt; have := b.isLt; omega⟩) ⋙
      wordBlock C (b.val - a.val)

/-- Strict simplicial identities for the actual block functors. -/
structure WordBarLaws : Prop where
  id (n : SimplexCategory) : wordOperator C (𝟙 n) = 𝟭 _
  comp {k m n : SimplexCategory} (a : k ⟶ m) (b : m ⟶ n) :
    wordOperator C (a ≫ b) = wordOperator C b ⋙ wordOperator C a

def wordBarCategories (L : WordBarLaws C) : SimplexCategoryᵒᵖ ⥤ Cat.{u,u} where
  obj n := Cat.of (Fin n.unop.len → Words C)
  map f := (wordOperator C f.unop).toCatHom
  map_id n := congrArg Functor.toCatHom (L.id n.unop)
  map_comp f g := congrArg Functor.toCatHom (L.comp g.unop f.unop)

/-- The nerves of the category-level reduced bar of the word model. -/
def wordBar (L : WordBarLaws C) : ReducedSimplicialBar.{u} where
  rows := wordBarCategories C L ⋙ nerveFunctor
  zeroUnique n := by
    change Unique (Fin (n.unop.len + 1) ⥤ (Fin 0 → Words C))
    letI : Subsingleton (Fin 0 → Words C) := ⟨fun _ _ ↦ funext fun i ↦ i.elim0⟩
    letI (x y : Fin 0 → Words C) : Subsingleton (x ⟶ y) := ⟨fun _ _ ↦ funext fun i ↦ i.elim0⟩
    exact
      { default := (Functor.const _).obj Fin.elim0
        uniq := fun F ↦
          Functor.ext_of_iso
            (NatIso.ofComponents (fun _ ↦ eqToIso (Subsingleton.elim _ _))
              (fun _ ↦ Subsingleton.elim _ _))
            (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _) }

/-- The product on the realization is induced by word concatenation on the
nerve of the product category. -/
def IsWordMonoid (M : TopologicalMonoid.{u})
    (e : M.space ≅ classifyingModel (Words C)) : Prop :=
  letI := M.monoid
  e.hom 1 = classifyingVertex (D := Words C) [] ∧
  ∀ x : classifyingModel (Words C × Words C),
    e.hom (e.inv (classifyingModelMap (CategoryTheory.Prod.fst (Words C) (Words C)) x) *
        e.inv (classifyingModelMap (CategoryTheory.Prod.snd (Words C) (Words C)) x)) =
          classifyingModelMap (appendWords C) x

/-- Coordinate descriptions of the two maps from the strict category bar.
The first is the product comparison to the strict topological bar. The
second evaluates each single word on the corresponding edge of the
coherent bar. -/
def WordBarComparisons (L : WordBarLaws C) (M : TopologicalMonoid.{u})
    (e : M.space ≅ classifyingModel (Words C))
    (t : (realizedRows (wordBar C L)).space ≅ (reducedBar M).space)
    (s : (wordBar C L).rows ⟶ (monoidalCategoryBar C).rows) : Prop :=
  let B := wordBar C L
  let W := realizedRows B
  letI : CompactlyGeneratedSpace (W.space.obj (op ⦋1⦌)) := kification_cg _
  (∃ j : realization.obj (barDiagonal B) ≅ realize W.space,
    j.hom (vertex (diagonalVertex B)) = basepoint W ∧ DiagonalBarCharts B j) ∧
  (∀ (n : ℕ) (x : (realizedRows (wordBar C L)).space.obj (op ⦋n⦌)) (i : Fin n),
    ((t.hom.app (op ⦋n⦌)) x).2.1 i =
      e.inv (classifyingModelMap (Pi.eval (fun _ : Fin n ↦ Words C) i) x)) ∧
  (∀ n : ℕ,
    ∃ k : (Fin n → Words C) ⥤ MonoidalString C ⦋n⦌,
      s.app (op ⦋n⦌) = nerveMap k ∧
      Nonempty (k ⋙ MonoidalString.eval n ≅ Functor.pi (fun _ : Fin n ↦ evaluateWords C))) ∧
  (∀ n, IsWeakEquivalence (realization.map (s.app n)).hom) ∧
  (((completionMap t.hom).map).comp (completionUnit (realizedRows (wordBar C L)))).Homotopic
    ((strictCompletionUnit M).comp
      (e.inv.hom.comp (classifyingModelMap (Pi.eval (fun _ : Fin 1 ↦ Words C) 0)).hom)) ∧
  (((completionMap (realizedRowsMap s)).map).comp (completionUnit W)).Homotopic
    ((monoidalClassifyingUnit C).comp
      (classifyingModelMap ((Pi.eval (fun _ : Fin 1 ↦ Words C) 0) ⋙ evaluateWords C)).hom)

end StrictBar

section StrictInclusion

variable {C D : Type u} [SmallCategory C] [SmallCategory D] [MonoidalCategory C]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The coherent product isomorphism used to apply a strong monoidal functor
to a word. -/
def wordMapIso (as : List C) : wordValue D (as.map F.obj) ≅ F.obj (wordValue C as) :=
  match as with
  | [] => Functor.Monoidal.εIso F
  | a :: as => whiskerLeftIso (F.obj a) (wordMapIso as) ≪≫
      Functor.Monoidal.μIso F a (wordValue C as)

def mapWords : Words C ⥤ Words D where
  obj as := as.map F.obj
  map {as bs} f := InducedCategory.homMk
    ((wordMapIso F as).hom ≫ F.map f.hom ≫ (wordMapIso F bs).inv)
  map_id as := by apply InducedCategory.hom_ext; simp [InducedCategory.homMk]
  map_comp f g := by apply InducedCategory.hom_ext; simp [InducedCategory.homMk, Category.assoc]

/-- The strict and coherent bar comparisons are compatible with the functor
induced by the direct-sum inclusion. Naturality is required for the reduced
diagrams themselves and therefore for the maps of actual based loop spaces. -/
def StrictBarComparison : Prop :=
  ∃ (L : WordBarLaws C) (K : WordBarLaws D)
    (M N : TopologicalMonoid.{u})
    (e : M.space ≅ classifyingModel (Words C))
    (f : N.space ≅ classifyingModel (Words D)),
    letI := M.monoid
    letI := N.monoid
    IsWordMonoid C M e ∧ IsWordMonoid D N f ∧
    ∃ (g : M.space →* N.space) (hg : Continuous g)
      (b : (wordBar C L).rows ⟶ (wordBar D K).rows)
      (t : (realizedRows (wordBar C L)).space ≅ (reducedBar M).space)
      (v : (realizedRows (wordBar D K)).space ≅ (reducedBar N).space)
      (s : (wordBar C L).rows ⟶ (monoidalCategoryBar C).rows)
      (r : (wordBar D K).rows ⟶ (monoidalCategoryBar D).rows),
      (∀ x, f.hom (g x) = classifyingModelMap (mapWords F) (e.hom x)) ∧
      (∀ n : ℕ, b.app (op ⦋n⦌) =
        nerveMap (Functor.pi (fun _ : Fin n ↦ mapWords F))) ∧
      WordBarComparisons C L M e t s ∧ WordBarComparisons D K N f v r ∧
      realizedRowsMap b ≫ v.hom = t.hom ≫ reducedBarMap g hg ∧
      b ≫ r = s ≫ monoidalCategoryBarMap F

end StrictInclusion

/-- The concrete strict-word bar comparison for the stabilization inclusion. -/
def stabilizationStrictBarComparison : Prop :=
  ∀ (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E],
    ∃ (M : MonoidalCategory (Core E)) (N : MonoidalCategory (Fractions E)),
      M.toMonoidalCategoryStruct = coreSumStruct ∧
      N.toMonoidalCategoryStruct = sumStruct ∧
      letI := M
      letI := N
      ∃ F : (inclusion (E := E)).CoreMonoidal,
        F.εIso ≍ (inclusionUnit (E := E)) ∧
        (∀ X Y, F.μIso X Y ≍ inclusionTensor X Y) ∧
        letI := F.toMonoidal
        StrictBarComparison (inclusion (E := E))

end KTheoryFoundations.StabilizationGroupCompletionSpec
