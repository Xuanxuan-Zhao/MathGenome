import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SimplicialHomology
import Mathlib.Algebra.Category.ModuleCat.Products

/-! The canonical coproduct maps for normalized homology of simplicial families. -/

noncomputable section

open CategoryTheory
open scoped Simplicial DirectSum

universe u r

namespace KTheoryFoundations.SimplicialFamilyHomologySpec

/-- The simplicial set whose simplices are pairs of an index and a simplex
in the corresponding member of the family. -/
def disjointUnion {I : Type u} (X : I → SSet.{u}) : SSet.{u} where
  obj n := Σ i, (X i).obj n
  map f := ↾fun ⟨i, x⟩ => ⟨i, (X i).map f x⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (ConcreteCategory.congr_hom ((X i).map_id _) x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (ConcreteCategory.congr_hom ((X i).map_comp f g) x)

/-- Inclusion of the indicated simplicial set. -/
def inclusion {I : Type u} (X : I → SSet.{u}) (i : I) : X i ⟶ disjointUnion X where
  app n := ↾fun x : (X i).obj n => (⟨i, x⟩ : Σ k, (X k).obj n)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- A map of families, with no injectivity condition on the index map. -/
def disjointUnionMap {I J : Type u} {X : I → SSet.{u}} {Y : J → SSet.{u}}
    (a : I → J) (f : ∀ i, X i ⟶ Y (a i)) : disjointUnion X ⟶ disjointUnion Y where
  app n := ↾fun ⟨i, x⟩ => ⟨a i, (f i).app n x⟩
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    exact congrArg (Sigma.mk (a i)) (ConcreteCategory.congr_hom ((f i).naturality g) x)

variable {R : Type r} [CommRing R]

attribute [local instance] Classical.decEq

set_option quotPrecheck false

local notation "H[" A "," q "]" => (SimplicialHomologySpec.simplicialHomology R q).obj A

/-- The direct sum map induced by the actual simplicial inclusions. -/
def homologyComparison {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R) (q : ℕ) :
    ModuleCat.of R (⨁ i, H[A, q].obj (X i)) ⟶ H[A, q].obj (disjointUnion X) :=
  ModuleCat.ofHom (DirectSum.toModule R I _ fun i => (H[A, q].map (inclusion X i)).hom)

/-- The direct sum of the homologies maps isomorphically to the homology of the family. -/
def homologyComparisonIsIso : Prop :=
  ∀ {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R) (q : ℕ),
    IsIso (homologyComparison X A q)

/-- Formula for the family map on every direct summand. -/
def homologyMapOnSummand : Prop :=
  ∀ {I J : Type u} {X : I → SSet.{u}} {Y : J → SSet.{u}}
    (a : I → J) (f : ∀ i, X i ⟶ Y (a i)) (A : ModuleCat.{u} R) (q : ℕ) (i : I),
    ModuleCat.ofHom (DirectSum.lof R I (fun k => H[A, q].obj (X k)) i) ≫
        homologyComparison X A q ≫ H[A, q].map (disjointUnionMap a f) =
      H[A, q].map (f i) ≫
        ModuleCat.ofHom (DirectSum.lof R J (fun k => H[A, q].obj (Y k)) (a i)) ≫
        homologyComparison Y A q

/-- The comparison in finite-support coordinates when every summand is identified
with one module. -/
def finsuppComparison {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R) (q : ℕ)
    (B : ModuleCat.{u} R) (e : ∀ i, B ≅ H[A, q].obj (X i)) :
    ModuleCat.of R (I →₀ B) ⟶ H[A, q].obj (disjointUnion X) :=
  ModuleCat.ofHom (Finsupp.lsum R fun i => ((e i).hom ≫ H[A, q].map (inclusion X i)).hom)

/-- The map in finite-support coordinates is an isomorphism. -/
def finsuppComparisonIsIso : Prop :=
  ∀ {I : Type u} (X : I → SSet.{u}) (A : ModuleCat.{u} R) (q : ℕ)
    (B : ModuleCat.{u} R) (e : ∀ i, B ≅ H[A, q].obj (X i)),
    IsIso (finsuppComparison X A q B e)

/-- A family map sends a singleton to the singleton at its image index,
with coefficient transported through the chosen identifications. -/
def homologyMapOnSingleton : Prop :=
  ∀ {I J : Type u} {X : I → SSet.{u}} {Y : J → SSet.{u}}
    (a : I → J) (f : ∀ i, X i ⟶ Y (a i)) (A : ModuleCat.{u} R) (q : ℕ)
    (B C : ModuleCat.{u} R)
    (e : ∀ i, B ≅ H[A, q].obj (X i)) (e' : ∀ j, C ≅ H[A, q].obj (Y j)) (i : I) (b : B),
    H[A, q].map (disjointUnionMap a f) (finsuppComparison X A q B e (Finsupp.single i b)) =
      finsuppComparison Y A q C e'
        (Finsupp.single (a i) (((e i).hom ≫ H[A, q].map (f i) ≫ (e' (a i)).inv) b))

def disjointUnionType := type_of% (@disjointUnion)
def inclusionType := type_of% (@inclusion)
def disjointUnionMapType := type_of% (@disjointUnionMap)
section ComparisonDefinitions

-- The coefficient and simplex universes are independent.
set_option linter.checkUnivs false

def homologyComparisonType := type_of% (@homologyComparison.{u,r})
def finsuppComparisonType := type_of% (@finsuppComparison.{u,r})

abbrev homologyComparisonValue := @homologyComparison.{u,r}
abbrev finsuppComparisonValue := @finsuppComparison.{u,r}

end ComparisonDefinitions

def homologyComparisonIsIsoType : Prop :=
  ∀ {R : Type r} [CommRing R], homologyComparisonIsIso.{u,r} (R := R)

def homologyMapOnSummandType : Prop :=
  ∀ {R : Type r} [CommRing R], homologyMapOnSummand.{u,r} (R := R)

def finsuppComparisonIsIsoType : Prop :=
  ∀ {R : Type r} [CommRing R], finsuppComparisonIsIso.{u,r} (R := R)

def homologyMapOnSingletonType : Prop :=
  ∀ {R : Type r} [CommRing R], homologyMapOnSingleton.{u,r} (R := R)

end KTheoryFoundations.SimplicialFamilyHomologySpec
