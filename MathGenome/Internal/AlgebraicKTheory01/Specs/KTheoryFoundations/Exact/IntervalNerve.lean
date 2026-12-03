import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.CategoryTheory.Widesubcategory

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Simplicial

universe u v

namespace KTheoryFoundations.IntervalNerveSpec

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- The morphism property cutting out the wide category of admissible monomorphisms. -/
def admissibleMonos (A : ExactStructureData E) : MorphismProperty E :=
  fun _ _ f ↦ ExactStructureData.IsFirstLeg A.IsConflation f

instance (A : ExactStructureData E) : (admissibleMonos A).IsMultiplicative where
  id_mem := A.admissibleMono_id
  comp_mem f g hf hg := A.admissibleMono_comp (i := f) (j := g) hf hg

abbrev AdmissibleMonomorphisms (A : ExactStructureData E) :=
  WideSubcategory (admissibleMonos A)

/-- An arrow, viewed as an interval. -/
@[ext] structure Interval (C : Type u) [Category.{v} C] where
  left : C
  right : C
  arrow : left ⟶ right

namespace Interval

variable {C : Type u} [Category.{v} C]

/-- A map from an inner interval to an outer interval. -/
@[ext] structure Nesting (I J : Interval C) where
  leftLeg : J.left ⟶ I.left
  rightLeg : I.right ⟶ J.right
  factors : leftLeg ≫ I.arrow ≫ rightLeg = J.arrow

instance : Category.{v} (Interval C) where
  Hom := Nesting
  id I := ⟨𝟙 I.left, 𝟙 I.right, by simp⟩
  comp f g := ⟨g.leftLeg ≫ f.leftLeg, f.rightLeg ≫ g.rightLeg, by
    simp only [Category.assoc, ← g.factors, ← f.factors]⟩
  id_comp _ := Nesting.ext (by simp) (by simp)
  comp_id _ := Nesting.ext (by simp) (by simp)
  assoc _ _ _ := Nesting.ext (by simp) (by simp)

def map {D : Type*} [Category* D] (F : C ⥤ D) : Interval C ⥤ Interval D where
  obj I := ⟨F.obj I.left, F.obj I.right, F.map I.arrow⟩
  map f := ⟨F.map f.leftLeg, F.map f.rightLeg, by simpa using congrArg F.map f.factors⟩
  map_id I := Nesting.ext (F.map_id I.left) (F.map_id I.right)
  map_comp f g := Nesting.ext (F.map_comp g.leftLeg f.leftLeg) (F.map_comp f.rightLeg g.rightLeg)

end Interval

abbrev AdmissibleInterval (A : ExactStructureData E) := Interval (AdmissibleMonomorphisms A)

/-- The ordinal sum `[n]ᵒᵖ ⋆ [n]`. -/
abbrev doubled (n : SimplexCategory) : SimplexCategory := ⦋n.len + n.len + 1⦌

private theorem doubled_len (n : SimplexCategory) :
    (n.len + 1) + (n.len + 1) = (doubled n).len + 1 := by simp; omega

/-- The left endpoint of the ith pair, in reversed order. -/
def leftEnd (n : SimplexCategory) (i : Fin (n.len + 1)) : Fin ((doubled n).len + 1) :=
  (i.rev.castAdd (n.len + 1)).cast (doubled_len n)

/-- The right endpoint of the ith pair. -/
def rightEnd (n : SimplexCategory) (i : Fin (n.len + 1)) : Fin ((doubled n).len + 1) :=
  (i.natAdd (n.len + 1)).cast (doubled_len n)

theorem leftEnd_antitone (n : SimplexCategory) : Antitone (leftEnd n) := by
  intro i j h
  change j.rev ≤ i.rev
  exact Fin.rev_le_rev.mpr h

theorem rightEnd_monotone (n : SimplexCategory) : Monotone (rightEnd n) := by
  intro i j h
  simpa [rightEnd] using h

theorem leftEnd_le_rightEnd (n : SimplexCategory) (i j : Fin (n.len + 1)) :
    leftEnd n i ≤ rightEnd n j := by
  change i.rev.val ≤ n.len + 1 + j.val
  omega

private def doubleFun {n m : SimplexCategory} (f : n ⟶ m)
    (i : Fin ((n.len + 1) + (n.len + 1))) : Fin ((doubled m).len + 1) :=
  Fin.addCases (fun j ↦ leftEnd m (f.toOrderHom j.rev))
    (fun j ↦ rightEnd m (f.toOrderHom j)) i

private theorem doubleFun_mono {n m : SimplexCategory} (f : n ⟶ m) : Monotone (doubleFun f) := by
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [doubleFun, Fin.addCases_left, Fin.addCases_right] <;> intro h
  · apply leftEnd_antitone
    apply f.toOrderHom.monotone
    apply Fin.rev_le_rev.mpr
    exact h
  · exact leftEnd_le_rightEnd m _ _
  · exfalso
    rename_i x y
    change n.len + 1 + x.val ≤ y.val at h
    omega
  · apply rightEnd_monotone
    apply f.toOrderHom.monotone
    rename_i x y
    change n.len + 1 + x.val ≤ n.len + 1 + y.val at h
    exact Nat.le_of_add_le_add_left h

private def doubleMap {n m : SimplexCategory} (f : n ⟶ m) : doubled n ⟶ doubled m :=
  SimplexCategory.Hom.mk
    ⟨fun i ↦ doubleFun f (i.cast (doubled_len n).symm), fun _ _ h ↦ doubleFun_mono f h⟩

private theorem doubleMap_left {n m : SimplexCategory} (f : n ⟶ m) (i : Fin (n.len + 1)) :
    (doubleMap f).toOrderHom (leftEnd n i) = leftEnd m (f.toOrderHom i) := by
  change doubleFun f (((i.rev.castAdd (n.len + 1)).cast (doubled_len n)).cast
    (doubled_len n).symm) = _
  simp [doubleFun]

private theorem doubleMap_right {n m : SimplexCategory} (f : n ⟶ m) (i : Fin (n.len + 1)) :
    (doubleMap f).toOrderHom (rightEnd n i) = rightEnd m (f.toOrderHom i) := by
  change doubleFun f (((i.natAdd (n.len + 1)).cast (doubled_len n)).cast
    (doubled_len n).symm) = _
  simp only [Fin.cast_cast, Fin.cast_eq_self, doubleFun, Fin.addCases_right]

theorem paired_ends_cover (n : SimplexCategory) (i : Fin ((doubled n).len + 1)) :
    (∃ j, i = leftEnd n j) ∨ ∃ j, i = rightEnd n j := by
  let j := i.cast (doubled_len n).symm
  have h : i = j.cast (doubled_len n) := rfl
  rw [h]
  cases j using Fin.addCases with
  | left j => exact Or.inl ⟨j.rev, by simp [leftEnd]⟩
  | right j => exact Or.inr ⟨j, rfl⟩

/-- Paired edgewise subdivision, as the functor on simplex operators. -/
def pairedOrdinal : SimplexCategory ⥤ SimplexCategory where
  obj := doubled
  map := doubleMap
  map_id n := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    rcases paired_ends_cover n i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [doubleMap_left]
    · simp [doubleMap_right]
  map_comp {n m k} f g := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    rcases paired_ends_cover n i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp [doubleMap_left]
    · simp [doubleMap_right]

theorem pairedOrdinal_map_left {n m : SimplexCategory} (f : n ⟶ m) (i : Fin (n.len + 1)) :
    (pairedOrdinal.map f).toOrderHom (leftEnd n i) = leftEnd m (f.toOrderHom i) :=
  doubleMap_left f i

theorem pairedOrdinal_map_right {n m : SimplexCategory} (f : n ⟶ m) (i : Fin (n.len + 1)) :
    (pairedOrdinal.map f).toOrderHom (rightEnd n i) = rightEnd m (f.toOrderHom i) :=
  doubleMap_right f i

/-- The paired edgewise subdivision of simplicial sets. -/
abbrev pairedSubdivision : SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj pairedOrdinal.op

/-- Subdivision in the horizontal simplicial direction. -/
abbrev horizontalPairedSubdivision :
    TopologyModelSpec.BisimplicialSet.{u} ⥤ TopologyModelSpec.BisimplicialSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (pairedOrdinal.op.prod (𝟭 _))

/-- The chain of the paired intervals in the doubled ordinal. -/
def pairedIntervals (n : SimplexCategory) :
    Fin (n.len + 1) ⥤ Interval (Fin ((doubled n).len + 1)) where
  obj i := ⟨leftEnd n i, rightEnd n i, homOfLE (leftEnd_le_rightEnd n i i)⟩
  map f := ⟨homOfLE (leftEnd_antitone n (leOfHom f)),
    homOfLE (rightEnd_monotone n (leOfHom f)), Subsingleton.elim _ _⟩
  map_id _ := Interval.Nesting.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_comp _ _ := Interval.Nesting.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The original simplex coordinates of the midpoints of the paired endpoints. -/
noncomputable def pairedCoordinates (n : SimplexCategory) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    StdSimplex ℝ (Fin ((doubled n).len + 1)) :=
  convexCombPair (1 / 2 : ℝ) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (t.map (leftEnd n)) (t.map (rightEnd n))

/-- The actual simplex-by-simplex identification of the paired nerve and the interval nerve. -/
def PairedIntervalNerve : Prop :=
  ∀ (C : Type u) [Category.{v} C],
    ∃ e : pairedSubdivision.obj (nerve C) ≅ nerve (Interval C),
      ∀ (n : SimplexCategory) (x : (nerve C).obj (op (doubled n))),
        e.hom.app (op n) x = pairedIntervals n ⋙ Interval.map x

/-- The natural homeomorphism induced by the paired midpoint maps on simplices. -/
def PairedRealization : Prop :=
  ∃ e : pairedSubdivision.{u} ⋙ TopologyModelSpec.realization ≅ TopologyModelSpec.realization,
    ∀ (X : SSet.{u}) (n : SimplexCategory) (x : X.obj (op (doubled n))) t,
      (e.hom.app X) (TopologyModelSpec.simplexMap (X := pairedSubdivision.obj X) x (ULift.up t)) =
        TopologyModelSpec.simplexMap x (ULift.up (pairedCoordinates n t))

/-- The corresponding comparison on the diagonal realizations of bisimplicial sets. -/
def HorizontalPairedRealization : Prop :=
  Nonempty (horizontalPairedSubdivision.{u} ⋙ TopologyModelSpec.bisimplicialRealization ≅
    TopologyModelSpec.bisimplicialRealization)

/-- The chosen zero object is initial among admissible monomorphisms. -/
def IsInitialAdmissibleZero : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E),
    Nonempty (IsInitial (⟨Specs.C01.zeroObjectValue A⟩ : AdmissibleMonomorphisms A))

/-- Both classifying spaces contract to their distinguished vertices. -/
def IntervalContractions : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E),
    let z : AdmissibleMonomorphisms A := ⟨Specs.C01.zeroObjectValue A⟩
    let i : AdmissibleInterval A := ⟨z, z, 𝟙 z⟩
    (ContinuousMap.id (TopologyModelSpec.classifyingSpace.obj (Cat.of (AdmissibleMonomorphisms A)))).Homotopic
      (ContinuousMap.const _ (TopologyModelSpec.classifyingVertex z)) ∧
    (ContinuousMap.id (TopologyModelSpec.classifyingSpace.obj (Cat.of (AdmissibleInterval A)))).Homotopic
      (ContinuousMap.const _ (TopologyModelSpec.classifyingVertex i))

def PairedOrdinalType := SimplexCategory ⥤ SimplexCategory

def PairedSubdivisionType := SSet.{u} ⥤ SSet.{u}

def HorizontalPairedSubdivisionType :=
  TopologyModelSpec.BisimplicialSet.{u} ⥤ TopologyModelSpec.BisimplicialSet.{u}

-- These declarations describe polymorphic signatures as values.
set_option linter.checkUnivs false

def AdmissibleCategoryType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → Type u

def IntervalType := ∀ (C : Type u) [Category.{v} C], Type (max u v)

abbrev intervalValue := @Interval

def AdmissibleIntervalType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → Type (max u v)

end KTheoryFoundations.IntervalNerveSpec
