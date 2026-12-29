import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05

variable {X Y : TopCat.{u}}
abbrev AbSheaf (X : TopCat.{u}) := X.Sheaf AddCommGrpCat.{u}
abbrev Rings (X : TopCat.{u}) := CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}
abbrev Modules (R : Rings X) := SheafOfModules.{u} R

section
variable {C : Type (u+1)} [Category.{u} C]
def directImage (f : X ⟶ Y) (A : X.Sheaf C) : Y.Sheaf C :=
  (TopCat.Sheaf.pushforward C f).obj A

variable [HasColimits C] [HasTerminal C] (K : Set X)
  [HasWeakSheafify (Opens.grothendieckTopology (TopCat.of K)) C]

def inclusion (K : Set X) : TopCat.of K ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def inverseImage (A : X.Sheaf C) : (TopCat.of K).Sheaf C :=
  (presheafToSheaf _ C).obj ((TopCat.Presheaf.pullback C (inclusion K)).obj A.obj)

def inverseImageStalk (A : X.Sheaf C) (x : TopCat.of K) :
    TopCat.Presheaf.stalk A.obj (inclusion K x) ≅ TopCat.Presheaf.stalk (inverseImage K A).obj x := by
  let P := (TopCat.Presheaf.pullback C (inclusion K)).obj A.obj
  let hi := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C P
  exact TopCat.Presheaf.stalkPullbackIso C (inclusion K) A.obj x ≪≫
    @asIso _ _ _ _ _ hi
end

variable {A B D : AbSheaf X} {R : Rings X} {F G H : Modules R}

def underlying (F : Modules R) : AbSheaf X := (SheafOfModules.toSheaf R).obj F

def abKernel (f : A ⟶ B) : AbSheaf X := kernel f
def abImage (f : A ⟶ B) : AbSheaf X := image f
def abCokernel (f : A ⟶ B) : AbSheaf X := cokernel f
def modKernel (f : F ⟶ G) : Modules R := kernel f
def modImage (f : F ⟶ G) : Modules R := image f
def modCokernel (f : F ⟶ G) : Modules R := cokernel f

def flabby (A : AbSheaf X) : Prop :=
  ∀ ⦃U V : Opens X⦄ (h : V ≤ U), Function.Surjective (A.obj.map (homOfLE h).op)

def abEpi (f : A ⟶ B) : Prop :=
  ∀ x : X, Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f.hom)

def modEpi (f : F ⟶ G) : Prop := abEpi ((SheafOfModules.toSheaf R).map f)

def abExact (f : A ⟶ B) (g : B ⟶ D) : Prop :=
  ∀ x : X, Function.Exact ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f.hom)
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map g.hom)

def modExact (f : F ⟶ G) (g : G ⟶ H) : Prop :=
  abExact ((SheafOfModules.toSheaf R).map f) ((SheafOfModules.toSheaf R).map g)

abbrev Scalars (R : Rings X) (U : Opens X) := R.obj.obj (op U)
abbrev Sections (F : Modules R) (U : Opens X) := F.val.obj (op U)

variable {U V W : Opens X} {n : ℕ}

def restrict (F : Modules R) (h : V ≤ U) (t : Sections F U) : Sections F V :=
  F.val.map (homOfLE h).op t

def familyMap (F : Modules R) (s : Fin n → Sections F U) (h : V ≤ U) :
    (Fin n → Scalars R V) →ₗ[Scalars R V] Sections F V :=
  Fintype.linearCombination _ (fun i => restrict F h (s i))

def relations (F : Modules R) (s : Fin n → Sections F U) (h : V ≤ U) :
    Submodule (Scalars R V) (Fin n → Scalars R V) :=
  LinearMap.ker (familyMap F s h)

/-- Every germ has a representative which is a linear combination on a smaller open. -/
def generates (F : Modules R) (s : Fin n → Sections F U) : Prop :=
  ∀ (V : Opens X) (h : V ≤ U) (t : Sections F V) (x : X), x ∈ V →
    ∃ (W : Opens X) (k : W ≤ V), x ∈ W ∧
      ∃ a, familyMap F s (k.trans h) a = restrict F k t

def locallyFG (F : Modules R) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ (n : ℕ) (s : Fin n → Sections F U), generates F s

def restrictTuple (R : Rings X) (h : V ≤ U) (a : Fin n → Scalars R U) :
    Fin n → Scalars R V := fun i => R.obj.map (homOfLE h).op (a i)

/-- Columns of a finite free presentation, with image equal to the kernel locally. -/
def finiteRelationsOn (F : Modules R) (s : Fin n → Sections F U) (h : V ≤ U) : Prop :=
  ∃ (m : ℕ) (r : Fin m → ↥(relations F s h)),
    ∀ (W : Opens X) (k : W ≤ V) (a : ↥(relations F s (k.trans h))) (x : X), x ∈ W →
      ∃ (T : Opens X) (l : T ≤ W), x ∈ T ∧ ∃ b : Fin m → Scalars R T,
        (∑ j, b j • restrictTuple R (l.trans k) (r j).val) = restrictTuple R l a.val

def coherent (F : Modules R) : Prop :=
  locallyFG F ∧ ∀ (U : Opens X) (n : ℕ) (s : Fin n → Sections F U) (x : X), x ∈ U →
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ finiteRelationsOn F s h

def finitelyPresented (F : Modules R) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ (n : ℕ) (s : Fin n → Sections F U),
    generates F s ∧ finiteRelationsOn F s le_rfl

/-- A two-sided ideal presented as a submodule sheaf of the left regular module. -/
def idealInclusion (J : Modules R) (i : J ⟶ SheafOfModules.unit R) : Prop :=
  ∀ U : Opens X, Function.Injective (i.val.app (op U)) ∧
    ∀ (a : Sections J U) (b : Scalars R U), ∃ c : Sections J U,
      i.val.app (op U) c = @HMul.hMul (Scalars R U) (Scalars R U) (Scalars R U) _ (i.val.app (op U) a) b

/-- Quotient sheaf specified up to isomorphism by its projection and ideal.
Only local representatives are required. -/
def ringQuotient {Q : Rings X} (J : Modules R) (i : J ⟶ SheafOfModules.unit R)
    (q : R ⟶ Q) : Prop :=
  idealInclusion J i ∧ TopCat.Presheaf.IsLocallySurjective q.hom ∧
    ∀ (U : Opens X) (a : Scalars R U),
      q.hom.app (op U) a = 0 ↔ ∃ b : Sections J U, i.val.app (op U) b = a

def abLiftType : Prop :=
  ∀ {X : TopCat.{u}} {A B : AbSheaf X} (f : A ⟶ B), abEpi f →
    TopCat.Presheaf.IsLocallySurjective f.hom

def modLiftType : Prop :=
  ∀ {X : TopCat.{u}} {R : Rings X} {F G : Modules R} (f : F ⟶ G), modEpi f →
    TopCat.Presheaf.IsLocallySurjective ((SheafOfModules.toSheaf R).map f).hom

def naturalType : Prop :=
  ∀ {X : TopCat.{u}} {R : Rings X} (F : Modules R) {U V W : Opens X}
    {n : ℕ} (s : Fin n → Sections F U) (h : V ≤ U) (k : W ≤ V)
    (a : Fin n → Scalars R V),
    restrict F k (familyMap F s h a) = familyMap F s (k.trans h) (restrictTuple R k a)

end FourVolumes.AN05
-- Binding types
namespace FourVolumes.AN05
def AbSheafType := type_of% (@AbSheaf.{u})
def RingsType := type_of% (@Rings.{u})
def ModulesType := type_of% (@Modules.{u})
def directImageType := type_of% (@directImage.{u})
def inclusionType := type_of% (@inclusion.{u})
def inverseImageType := type_of% (@inverseImage.{u})
def inverseImageStalkType := type_of% (@inverseImageStalk.{u})
def underlyingType := type_of% (@underlying.{u})
def abKernelType := type_of% (@abKernel.{u})
def abImageType := type_of% (@abImage.{u})
def abCokernelType := type_of% (@abCokernel.{u})
def modKernelType := type_of% (@modKernel.{u})
def modImageType := type_of% (@modImage.{u})
def modCokernelType := type_of% (@modCokernel.{u})
def flabbyType := type_of% (@flabby.{u})
def abEpiType := type_of% (@abEpi.{u})
def modEpiType := type_of% (@modEpi.{u})
def abExactType := type_of% (@abExact.{u})
def modExactType := type_of% (@modExact.{u})
def ScalarsType := type_of% (@Scalars.{u})
def SectionsType := type_of% (@Sections.{u})
def restrictType := type_of% (@restrict.{u})
def familyMapType := type_of% (@familyMap.{u})
def relationsType := type_of% (@relations.{u})
def generatesType := type_of% (@generates.{u})
def locallyFGType := type_of% (@locallyFG.{u})
def restrictTupleType := type_of% (@restrictTuple.{u})
def finiteRelationsOnType := type_of% (@finiteRelationsOn.{u})
def coherentType := type_of% (@coherent.{u})
def finitelyPresentedType := type_of% (@finitelyPresented.{u})
def idealInclusionType := type_of% (@idealInclusion.{u})
def ringQuotientType := type_of% (@ringQuotient.{u})
end FourVolumes.AN05
