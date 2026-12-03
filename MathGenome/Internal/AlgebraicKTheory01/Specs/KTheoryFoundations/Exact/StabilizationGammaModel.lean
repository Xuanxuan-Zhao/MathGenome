import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.GroupCompletionHomology
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBarRealizationComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped Simplicial ZeroObject

universe u

namespace KTheoryFoundations.StabilizationGammaModelSpec

open GroupCompletionHomologySpec ReducedBarSpec ReducedBarRealizationComparisonSpec
open DerivedBarSegalComparisonSpec (powerProjection)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Subsets of the finite pointed set that avoid its basepoint, ordered by inclusion. -/
abbrev Subsets (A : FinitePointed) := { s : Set A.obj // A.obj.point ∉ s }

def empty (A : FinitePointed) : Subsets A := ⟨∅, Set.notMem_empty _⟩

def singleton {A : FinitePointed} (x : A.obj) (hx : x ≠ A.obj.point) : Subsets A :=
  ⟨{x}, fun h ↦ hx (Set.mem_singleton_iff.mp h).symm⟩

def memberSingleton {A : FinitePointed} (s : Subsets A) (a : s.val) : Subsets A :=
  singleton a.val (fun h ↦ s.property (by simpa only [← h] using a.property))

theorem singleton_le {A : FinitePointed} {s : Subsets A} (a : s.val) :
    memberSingleton s a ≤ s := by
  intro b h
  have e : b = a.val := Set.mem_singleton_iff.mp h
  simpa only [e] using a.property

def preimage {A B : FinitePointed} (f : A ⟶ B) : Subsets B ⥤ Subsets A where
  obj s := ⟨f.hom.toFun ⁻¹' s.val, by
    change f.hom.toFun A.obj.point ∉ s.val
    rw [f.hom.map_point]
    exact s.property⟩
  map {s t} g := homOfLE (fun _ h ↦ (leOfHom g) h)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

variable {E : Type u} [SmallCategory E] [HasZeroObject E]

def subsetCofan {A : FinitePointed} (D : Subsets A ⥤ E) (s : Subsets A) :
    Cofan (fun a : s.val ↦ D.obj (memberSingleton s a)) :=
  Cofan.mk (D.obj s) (fun a ↦ D.map (homOfLE (singleton_le a)))

/-- Diagrams of specified coproducts of singleton objects, with the chosen zero
at the empty subset. Morphisms in this full subgroupoid are natural isomorphisms. -/
abbrev SumDiagram (E : Type u) [SmallCategory E] [HasZeroObject E] (A : FinitePointed) :=
  ObjectProperty.FullSubcategory
    (fun D : Core (Subsets A ⥤ E) ↦
      D.of.obj (empty A) = 0 ∧ ∀ s, Nonempty (IsColimit (subsetCofan D.of s)))

abbrev forgetDiagram (E : Type u) [SmallCategory E] [HasZeroObject E] (A : FinitePointed) :
    SumDiagram E A ⥤ Core (Subsets A ⥤ E) :=
  ObjectProperty.ι _

def singletonEval {A : FinitePointed} (a : A.obj) (ha : a ≠ A.obj.point) :
    SumDiagram E A ⥤ Core E :=
  forgetDiagram E A ⋙ ((evaluation (Subsets A) E).obj (singleton a ha)).core

def enumeratedPoint {A : FinitePointed} {n : ℕ} (e : A.obj ≃ Option (Fin n))
    (he : e A.obj.point = none) (i : Fin n) : {a : A.obj // a ≠ A.obj.point} :=
  ⟨e.symm (some i), by intro h; simpa [he] using congrArg e h⟩

def eval {A : FinitePointed} {n : ℕ} (e : A.obj ≃ Option (Fin n))
    (he : e A.obj.point = none) : SumDiagram E A ⥤ (Fin n → Core E) :=
  Functor.pi' fun i ↦ singletonEval (enumeratedPoint e he i).val (enumeratedPoint e he i).property

/-- A covariant category diagram given by precomposition with subset preimages. -/
structure GammaCategories (E : Type u) [SmallCategory E] [HasZeroObject E] where
  push : ∀ {A B : FinitePointed}, (A ⟶ B) → SumDiagram E A ⥤ SumDiagram E B
  push_id : ∀ A, push (𝟙 A) = 𝟭 _
  push_comp : ∀ {A B C} (f : A ⟶ B) (g : B ⟶ C), push (f ≫ g) = push f ⋙ push g
  pullback : ∀ {A B} (f : A ⟶ B),
    push f ⋙ forgetDiagram E B =
      forgetDiagram E A ⋙ (((Functor.whiskeringLeft (Subsets B) (Subsets A) E).obj (preimage f))).core

def GammaCategories.toCat (G : GammaCategories E) :
    FinitePointed ⥤ Cat.{u,u} where
  obj A := Cat.of (SumDiagram E A)
  map f := (G.push f).toCatHom
  map_id A := congrArg Functor.toCatHom (G.push_id A)
  map_comp f g := congrArg Functor.toCatHom (G.push_comp f g)

def GammaCategories.diagram (G : GammaCategories E) : FinitePointed ⥤ SSet.{u} :=
  G.toCat ⋙ nerveFunctor

/-- Nonconstant circle simplices whose cut lies between the two vertices. -/
def interval (n : SimplexCategory) (i j : Fin (n.len + 1)) : Subsets (circleLevel n) :=
  ⟨{ x | ∃ g : CircleEdge n, x = some g ∧ g.val.toOrderHom i = 0 ∧ g.val.toOrderHom j = 1 },
    by rintro ⟨g, h, _⟩; cases h⟩

theorem firstInclusion {n : SimplexCategory} {i j k : Fin (n.len + 1)} (h : j ≤ k) :
    interval n i j ≤ interval n i k := by
  rintro _ ⟨g, rfl, hi, hj⟩
  exact ⟨g, rfl, hi, le_antisymm (Fin.le_last _) (hj ▸ g.val.toOrderHom.monotone h)⟩

theorem secondInclusion {n : SimplexCategory} {i j k : Fin (n.len + 1)} (h : i ≤ j) :
    interval n j k ≤ interval n i k := by
  rintro _ ⟨g, rfl, hj, hk⟩
  exact ⟨g, rfl, le_antisymm (hj ▸ g.val.toOrderHom.monotone h) (Fin.zero_le _), hk⟩

section Comparison

variable [Preadditive E] [HasFiniteBiproducts E] [MonoidalCategory (Core E)]

/-- The interval functors and their inclusions are recorded before realization.
The two inclusions apply in particular to the binary span in degree two. -/
structure IntervalComparison (G : GammaCategories E) : Type (u + 1) where
  rows : circle ⋙ G.toCat ⟶ monoidalBarCategories (Core E)
  equivalence : ∀ n, (rows.app n).toFunctor.IsEquivalence
  intervalObj : ∀ (n : SimplexCategory) (X : SumDiagram E (circleLevel n))
    (i j : Fin (n.len + 1)) (h : i ≤ j),
    (((rows.app (op n)).toFunctor.obj X).obj h).of = X.obj.of.obj (interval n i j)
  intervalMap : ∀ (n : SimplexCategory) {X Y : SumDiagram E (circleLevel n)}
    (f : X ⟶ Y) (i j : Fin (n.len + 1)) (h : i ≤ j),
    ((MonoidalString.Hom.app ((rows.app (op n)).toFunctor.map f) h).iso.hom) ≍
      (f.hom.iso.hom.app (interval n i j))
  join_eq : ∀ (n : SimplexCategory) (X : SumDiagram E (circleLevel n))
    (i j k : Fin (n.len + 1)) (h : i ≤ j) (h' : j ≤ k),
    (((rows.app (op n)).toFunctor.obj X).join h h').iso.hom ≍
      biprod.desc (X.obj.of.map (homOfLE (firstInclusion (i := i) h')))
        (X.obj.of.map (homOfLE (secondInclusion (k := k) h)))

def IntervalComparison.nerveRows {G : GammaCategories E} (R : IntervalComparison G) :
    circle ⋙ G.diagram ⟶ (monoidalCategoryBar (Core E)).rows :=
  Functor.whiskerRight R.rows nerveFunctor

end Comparison

/-- The Segal functor is the tuple of the actual projections to the pointed one-set. -/
def projectionTuple (G : GammaCategories E) {A : FinitePointed} {n : ℕ}
    (e : A.obj ≃ Option (Fin n)) (he : e A.obj.point = none) :
    SumDiagram E A ⥤ (Fin n → SumDiagram E (circleLevel ⦋1⦌)) :=
  Functor.pi' fun i ↦ G.push (selectPoint (enumeratedPoint e he i).val
    (enumeratedPoint e he i).property)

def oneEval : SumDiagram E (circleLevel ⦋1⦌) ⥤ Core E :=
  singletonEval (some circleGenerator) (by intro h; cases h)

/-- The direct-sum core gives a reduced special Γ-space and an interval comparison
with the coherent bar for the prescribed direct sum. -/
def coreGammaComparison : Prop :=
  ∀ (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (M : MonoidalCategory (Core E)), M.toMonoidalCategoryStruct =
      KTheoryFoundations.Specs.C07.coreSumStruct →
    letI := M
    ∃ (G : GammaCategories E) (S : CommutativeMonoidalSpace.{u})
      (_R : IntervalComparison G),
      S.diagram = G.diagram ∧
      ∀ (A : FinitePointed) (n : ℕ) (e : A.obj ≃ Option (Fin n))
        (he : e A.obj.point = none),
        (eval (E := E) e he).IsEquivalence ∧
        projectionTuple G e he ⋙ Functor.pi (fun _ : Fin n ↦ oneEval (E := E)) = eval e he ∧
        gammaSegalMap G.diagram e he =
          nerveMap (projectionTuple G e he) ≫ (nervePowerIso _ n).hom ∧
        (∀ i : Fin n, gammaSegalMap G.diagram e he ≫
          powerProjection (G.diagram.obj (circleLevel ⦋1⦌)) i =
          nerveMap (G.push (selectPoint (enumeratedPoint e he i).val (enumeratedPoint e he i).property)))

end KTheoryFoundations.StabilizationGammaModelSpec
