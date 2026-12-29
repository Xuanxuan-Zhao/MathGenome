import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Sheaves
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
universe u v
namespace FourVolumes.AN05.CompactSections

variable {X : TopCat.{u}} {C : Type (u+1)} [Category.{u} C]
  {FC : C → C → Type u} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]
  [HasColimits C] [HasLimits C]

def Represents (A : X.Sheaf C) (K : Set X)
    [HasWeakSheafify (Opens.grothendieckTopology (TopCat.of K)) C]
    (s : ToType ((inverseImage K A).obj.obj (op ⊤)))
    (U : Opens X) (h : K ⊆ U) (t : ToType (A.obj.obj (op U))) : Prop :=
  ∀ x : TopCat.of K, (inverseImageStalk K A x).hom
    (A.presheaf.germ U x.val (h x.property) t) =
    (inverseImage K A).presheaf.germ ⊤ x trivial s

def comparisonType : Prop :=
  ∀ {X : TopCat.{u}} [T2Space X] [LocallyCompactSpace X]
    {C : Type (u+1)} [Category.{u} C]
    {FC : C → C → Type u} {CC : C → Type u}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]
    [HasColimits C] [HasLimits C] [PreservesFilteredColimits (forget C)]
    [PreservesLimits (forget C)] [(forget C).ReflectsIsomorphisms]
    (A : X.Sheaf C) (K : Set X) [HasWeakSheafify (Opens.grothendieckTopology (TopCat.of K)) C],
    IsCompact K →
    (∀ s, ∃ U h t, Represents A K s U h t) ∧
    (∀ U h t, ∃! s, Represents A K s U h t) ∧
    (∀ s U h t V k r, Represents A K s U h t → Represents A K s V k r →
      ∃ W : Opens X, K ⊆ W ∧ ∃ (i : W ⟶ U) (j : W ⟶ V), A.obj.map i.op t = A.obj.map j.op r)

def gluingType : Prop :=
  ∀ {X : TopCat.{u}} [T2Space X]
    {C : Type (u+1)} [Category.{u} C]
    {FC : C → C → Type u} {CC : C → Type u}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]
    [HasColimits C] [HasLimits C] [PreservesFilteredColimits (forget C)]
    [PreservesLimits (forget C)] [(forget C).ReflectsIsomorphisms]
    (A : X.Sheaf C) {ι : Type v} [Finite ι] (K : ι → Set X), (∀ i, IsCompact (K i)) →
    ∀ (U : ι → Opens X) (h : ∀ i, K i ⊆ U i) (t : ∀ i, ToType (A.obj.obj (op (U i)))),
    (∀ i j x (hi : x ∈ K i) (hj : x ∈ K j),
      A.presheaf.germ (U i) x (h i hi) (t i) = A.presheaf.germ (U j) x (h j hj) (t j)) →
    ∃ (W : Opens X) (r : ToType (A.obj.obj (op W))) (k : ∀ i, K i ⊆ W),
      ∀ i x (hi : x ∈ K i), A.presheaf.germ W x (k i hi) r = A.presheaf.germ (U i) x (h i hi) (t i)

def pullMap (K : Set X) {A B : AbSheaf X} (f : A ⟶ B) : inverseImage K A ⟶ inverseImage K B :=
  (presheafToSheaf _ _).map ((TopCat.Presheaf.pullback _ (inclusion K)).map f.hom)

def restrictionExactType : Prop :=
  ∀ {X : TopCat.{u}} (K : Set X) {A B D : AbSheaf X} (f : A ⟶ B) (g : B ⟶ D),
    abExact f g → abExact (pullMap K f) (pullMap K g)
end FourVolumes.AN05.CompactSections
