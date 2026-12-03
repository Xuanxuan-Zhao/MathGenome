import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.BoundedExactComplexes
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.RelativeFlags
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuillenA
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

open CategoryTheory CategoryTheory.Limits Opposite
open KTheoryFoundations.Waldhausen.SConstructionSpec
open scoped Simplicial

universe u v u' v'

namespace KTheoryFoundations.Specs.ComplexCylinder

open BoundedComplexes RelativeFlags TopologyModelSpec

variable {V : Type u} [Category.{v} V]

/-- Index the chosen subquotients in each of the vertical directions, together
with the vertices of the string of vertical isomorphisms. -/
structure GridIndex {r : ℕ} (ns : Fin r → ℕ) (m : ℕ) where
  fst : Fin (m + 1)
  snd : ∀ k, Ar (ns k)

instance {r : ℕ} {ns : Fin r → ℕ} {m : ℕ} : PartialOrder (GridIndex ns m) :=
  PartialOrder.lift (fun x => (x.fst, x.snd)) (by
    intro a b h
    cases a
    cases b
    exact congrArg (fun p => GridIndex.mk p.1 p.2) h)

/-- Restrict an array to a line parallel to one of its S-directions. -/
def line {r : ℕ} {ns : Fin r → ℕ} {m : ℕ} (p : GridIndex ns m) (k : Fin r) :
    Ar (ns k) →o GridIndex ns m where
  toFun x := ⟨p.1, Function.update p.2 k x⟩
  monotone' := by
    classical
    intro x y h
    refine ⟨le_rfl, fun j => ?_⟩
    by_cases e : j = k
    · subst j
      simpa using h
    · simp [Function.update_of_ne e]

/-- The isomorphism-string axis has no quotient entries. -/
def stringLine {r : ℕ} {ns : Fin r → ℕ} {m : ℕ} (p : ∀ k, Ar (ns k)) :
    Fin (m + 1) →o GridIndex ns m where
  toFun j := ⟨j, p⟩
  monotone' := fun _ _ h => ⟨h, le_rfl⟩

variable [Preadditive V] [HasFiniteBiproducts V]

/-- An iterated exact S-diagram in the isomorphism-string degree `m`.
The use of arbitrary zero objects on the diagonals gives the exact-category
version of the S-construction. -/
def IsVerticalGrid (D : ExactStructureData V) {r : ℕ} (ns : Fin r → ℕ) (m : ℕ) :
    ObjectProperty (GridIndex ns m ⥤ V) :=
  fun X => (∀ p k, IsExactDiagram D ((line p k).toFunctor ⋙ X)) ∧
    ∀ p a b (h : a ≤ b), IsIso (X.map ((stringLine p).toFunctor.map (homOfLE h)))

abbrev VerticalGrid (D : ExactStructureData V) {r : ℕ} (ns : Fin r → ℕ) (m : ℕ) :=
  (IsVerticalGrid D ns m).FullSubcategory

variable {r : ℕ} {ns : Fin r → ℕ} {m : ℕ}

/-- All horizontal maps are tested on every vertical stage and subquotient. -/
def horizontalArrows (D : ExactStructureData V) (w : MorphismProperty V) (cof : Bool) :
    MorphismProperty (VerticalGrid D ns m) :=
  fun _ _ f => ∀ p, w (f.hom.app p) ∧
    (cof = true → ExactStructureData.IsFirstLeg D.IsConflation (f.hom.app p))

instance (D : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative]
    (cof : Bool) : (horizontalArrows (ns := ns) (m := m) D w cof).IsMultiplicative where
  id_mem _ _ := ⟨w.id_mem _, fun _ => D.admissibleMono_id _⟩
  comp_mem _ _ hf hg p := ⟨w.comp_mem _ _ (hf p).1 (hg p).1,
    fun h => D.admissibleMono_comp ((hf p).2 h) ((hg p).2 h)⟩

abbrev Horizontal (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (cof : Bool) (ns : Fin r → ℕ) (m : ℕ) :=
  WideSubcategory (horizontalArrows (ns := ns) (m := m) D w cof)

def horizontalInclusion (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (ns : Fin r → ℕ) (m : ℕ) :
    Horizontal D w true ns m ⥤ Horizontal D w false ns m where
  obj X := ⟨X.obj⟩
  map f := ⟨f.hom, fun p => ⟨(f.property p).1, by simp⟩⟩

/-- The array of relative flags retains every horizontal quotient and
all the vertical quotients of those entries. -/
def IsRelativeArray (D : ExactStructureData V) (U : ObjectProperty V)
    (ns : Fin r → ℕ) (m j : ℕ) : ObjectProperty (Ar (j + 1) ⥤ VerticalGrid D ns m) :=
  fun X => ∀ p : GridIndex ns m,
    IsRelativeDiagram D U
      (X ⋙ (IsVerticalGrid D ns m).ι ⋙ (evaluation _ V).obj p)

abbrev RelativeArray (D : ExactStructureData V) (U : ObjectProperty V)
    (ns : Fin r → ℕ) (m j : ℕ) :=
  (IsRelativeArray D U ns m j).FullSubcategory

abbrev arrayIsos (D : ExactStructureData V) (U : ObjectProperty V)
    (ns : Fin r → ℕ) (m j : ℕ) : MorphismProperty (RelativeArray D U ns m j) :=
  MorphismProperty.isomorphisms _

/-- The relative array has a canonical horizontal first row, starting with
the initial term of the relative flag. -/
def relativeRow (j : ℕ) : Fin (j + 1) →o Ar (j + 1) :=
  row.comp ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩

/-- Natural isomorphisms of strings of weak cofibrations. -/
abbrev HorizontalFlags (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (ns : Fin r → ℕ) (m j : ℕ) :=
  WideSubcategory (MorphismProperty.isomorphisms (Fin (j + 1) ⥤ Horizontal D w true ns m))

def horizontalForget (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (cof : Bool) (ns : Fin r → ℕ) (m : ℕ) :
    Horizontal D w cof ns m ⥤ VerticalGrid D ns m where
  obj X := X.obj
  map f := f.hom

def rowOfArray (D : ExactStructureData V) (U : ObjectProperty V)
    (ns : Fin r → ℕ) (m j : ℕ) :
    WideSubcategory (arrayIsos D U ns m j) ⥤ (Fin (j + 1) ⥤ VerticalGrid D ns m) where
  obj X := (relativeRow j).toFunctor ⋙ X.obj.obj
  map f := Functor.whiskerLeft (relativeRow j).toFunctor f.hom.hom

def forgetFlag (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (ns : Fin r → ℕ) (m j : ℕ) :
    HorizontalFlags D w ns m j ⥤ (Fin (j + 1) ⥤ VerticalGrid D ns m) where
  obj X := X.obj ⋙ horizontalForget D w true ns m
  map f := Functor.whiskerRight f.hom (horizontalForget D w true ns m)

/-- The exact structure on a grid has pointwise conflations. The pointwise
criterion also applies to diagrams in one more S-direction and to the
relative Waldhausen cofibrations in that direction. -/
def VerticalGridExact : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (D : ExactStructureData V) (r : ℕ) (ns : Fin r → ℕ) (m : ℕ),
    ∃ h : HasFiniteBiproducts (VerticalGrid D ns m), letI := h
    ∃ G : ExactStructureData (VerticalGrid D ns m),
      (∀ S, G.IsConflation S ↔ PointwiseConflation D S) ∧
      (∀ {X Y : VerticalGrid D ns m} (f : X ⟶ Y),
        ExactStructureData.IsFirstLeg G.IsConflation f ↔
          ∀ p, ExactStructureData.IsFirstLeg D.IsConflation (f.hom.app p)) ∧
      (∀ j (U : ObjectProperty V) (X : Ar (j + 1) ⥤ VerticalGrid D ns m),
        IsRelativeArray D U ns m j X ↔ IsRelativeDiagram G
          (fun Q => ∀ p : GridIndex ns m, U (Q.obj.obj p)) X) ∧
      ∀ (W : Waldhausen.WaldhausenStructure (VerticalGrid D ns m)),
        W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg G.IsConflation f) →
        ∀ n {X Y : S W n} (f : X ⟶ Y),
          Waldhausen.RelativeCofibrationSpec.cofibrations W n f ↔
            ∀ q p, ExactStructureData.IsFirstLeg D.IsConflation ((f.hom.app q).hom.app p)

/-- After the vertical isomorphism strings are recorded in the index,
the horizontal category has all natural transformations of those strings
whose components are in the specified horizontal arrow class. -/
def reindex {s : ℕ} {ls : Fin r → ℕ} {ns : Fin r → ℕ}
    (α : SimplexCategory.mk s ⟶ SimplexCategory.mk m)
    (β : ∀ k, SimplexCategory.mk (ls k) ⟶ SimplexCategory.mk (ns k)) :
    GridIndex ls s →o GridIndex ns m where
  toFun p := ⟨α.toOrderHom p.1, fun k => arMap (β k) (p.2 k)⟩
  monotone' := fun _ _ h => ⟨α.toOrderHom.monotone h.1,
    fun k => (arMap (β k)).monotone (h.2 k)⟩

theorem reindex_line {s : ℕ} {ls : Fin r → ℕ} {ns : Fin r → ℕ}
    (α : SimplexCategory.mk s ⟶ SimplexCategory.mk m)
    (β : ∀ k, SimplexCategory.mk (ls k) ⟶ SimplexCategory.mk (ns k))
    (p : GridIndex ls s) (k : Fin r) :
    (reindex α β).comp (line p k) =
      (line (reindex α β p) k).comp (arMap (β k)) := by
  classical
  apply OrderHom.ext
  funext x
  apply congrArg (GridIndex.mk _)
  funext i
  change arMap (β i) (Function.update p.snd k x i) =
    Function.update (fun j => arMap (β j) (p.snd j)) k (arMap (β k) x) i
  by_cases h : i = k
  · subst i
    simp
  · simp [Function.update_of_ne h]

/-- Restrict the vertical quotient diagrams and the isomorphism string. -/
def restrictGrid (D : ExactStructureData V)
    {s : ℕ} {ls : Fin r → ℕ} {ns : Fin r → ℕ}
    (α : SimplexCategory.mk s ⟶ SimplexCategory.mk m)
    (β : ∀ k, SimplexCategory.mk (ls k) ⟶ SimplexCategory.mk (ns k)) :
    VerticalGrid D ns m ⥤ VerticalGrid D ls s where
  obj X := ⟨(reindex α β).toFunctor ⋙ X.obj, by
    refine ⟨fun p k => ?_, fun p a b h => ?_⟩
    · change IsExactDiagram D (((reindex α β).comp (line p k)).toFunctor ⋙ X.obj)
      rw [reindex_line]
      exact exactDiagram_reindex D (β k) (X.property.1 (reindex α β p) k)
    · exact X.property.2 (fun k => arMap (β k) (p k))
        (α.toOrderHom a) (α.toOrderHom b) (α.toOrderHom.monotone h)⟩
  map f := ⟨Functor.whiskerLeft (reindex α β).toFunctor f.hom⟩

def restrictHorizontal (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (cof : Bool)
    {s : ℕ} {ls : Fin r → ℕ} {ns : Fin r → ℕ}
    (α : SimplexCategory.mk s ⟶ SimplexCategory.mk m)
    (β : ∀ k, SimplexCategory.mk (ls k) ⟶ SimplexCategory.mk (ns k)) :
    Horizontal D w cof ns m ⥤ Horizontal D w cof ls s where
  obj X := ⟨(restrictGrid D α β).obj X.obj⟩
  map f := ⟨(restrictGrid D α β).map f.hom, fun p => f.property (reindex α β p)⟩

/-- Restrict all axes of a relative array, using the augmented operator
on horizontal quotient diagrams. -/
def restrictRelativeArray (D : ExactStructureData V) (U : ObjectProperty V)
    {s k j : ℕ} {ls : Fin r → ℕ} {ns : Fin r → ℕ}
    (α : SimplexCategory.mk s ⟶ SimplexCategory.mk m)
    (β : ∀ t, SimplexCategory.mk (ls t) ⟶ SimplexCategory.mk (ns t))
    (γ : SimplexCategory.mk k ⟶ SimplexCategory.mk j) :
    RelativeArray D U ns m j ⥤ RelativeArray D U ls s k where
  obj X := ⟨(arMap (augmented γ)).toFunctor ⋙ X.obj ⋙ restrictGrid D α β, by
    intro p
    refine ⟨exactDiagram_reindex D (augmented γ) (X.property (reindex α β p)).1, ?_⟩
    intro a ha
    exact (X.property (reindex α β p)).2 (arMap (augmented γ) a)
      (augmented_preserves_positive γ a.val.1 ha)⟩
  map f := ⟨Functor.whiskerLeft _ (Functor.whiskerRight f.hom (restrictGrid D α β))⟩

def restrictRelativeArrayIsos (D : ExactStructureData V) (U : ObjectProperty V)
    {s k j : ℕ} {ls : Fin r → ℕ} {ns : Fin r → ℕ}
    (α : SimplexCategory.mk s ⟶ SimplexCategory.mk m)
    (β : ∀ t, SimplexCategory.mk (ls t) ⟶ SimplexCategory.mk (ns t))
    (γ : SimplexCategory.mk k ⟶ SimplexCategory.mk j) :
    WideSubcategory (arrayIsos D U ns m j) ⥤ WideSubcategory (arrayIsos D U ls s k) where
  obj X := ⟨(restrictRelativeArray D U α β γ).obj X.obj⟩
  map f := ⟨(restrictRelativeArray D U α β γ).map f.hom, by
    haveI : IsIso f.hom := f.property
    exact (restrictRelativeArray D U α β γ).map_isIso f.hom⟩

def restrictHorizontalFlags (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] {s k j : ℕ} {ls : Fin r → ℕ} {ns : Fin r → ℕ}
    (α : SimplexCategory.mk s ⟶ SimplexCategory.mk m)
    (β : ∀ t, SimplexCategory.mk (ls t) ⟶ SimplexCategory.mk (ns t))
    (γ : SimplexCategory.mk k ⟶ SimplexCategory.mk j) :
    HorizontalFlags D w ns m j ⥤ HorizontalFlags D w ls s k where
  obj X := ⟨γ.toOrderHom.toFunctor ⋙ X.obj ⋙ restrictHorizontal D w true α β⟩
  map f := ⟨Functor.whiskerLeft _ (Functor.whiskerRight f.hom (restrictHorizontal D w true α β)),
    by
      haveI : IsIso f.hom := f.property
      infer_instance⟩

/-- Take the diagonal of the vertical S-directions and the isomorphism-string
direction, retaining the horizontal nerve as a separate direction. -/
def horizontalDiagram (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (cof : Bool) (r : ℕ) : SimplicialObject Cat.{v, max u v} where
  obj n := Cat.of (Horizontal D w cof (fun _ : Fin r => n.unop.len) n.unop.len)
  map α := (restrictHorizontal D w cof α.unop (fun _ => α.unop)).toCatHom
  map_id n := by
    rfl
  map_comp α β := by
    rfl

def horizontalNerve (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (cof : Bool) (r : ℕ) : BisimplicialSet.{max u v} :=
  Functor.uncurry.obj (horizontalDiagram D w cof r ⋙ nerveFunctor)

def horizontalNerveMap (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (r : ℕ) :
    horizontalNerve D w true r ⟶ horizontalNerve D w false r :=
  Functor.uncurry.map (Functor.whiskerRight
    { app := fun n => (horizontalInclusion D w (fun _ : Fin r => n.unop.len) n.unop.len).toCatHom
      naturality := fun _ _ _ => rfl } nerveFunctor)

def noStringsDiagram (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (r : ℕ) : SimplicialObject Cat.{v, max u v} where
  obj n := Cat.of (Horizontal D w false (fun _ : Fin r => n.unop.len) 0)
  map α := (restrictHorizontal D w false (𝟙 (SimplexCategory.mk 0))
    (fun _ => α.unop)).toCatHom
  map_id n := by
    rfl
  map_comp α β := by
    rfl

/-- The constant vertical string is defined in each degree by repeating
the only vertex of a string of length zero. -/
def constantStrings (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (r : ℕ) : noStringsDiagram D w r ⟶ horizontalDiagram D w false r where
  app n := (restrictHorizontal D w false
    (SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin 1)))
    (fun _ : Fin r => 𝟙 n.unop)).toCatHom
  naturality := by
    intro a b f
    rfl

def constantStringsNerve (D : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative] (r : ℕ) :
    Functor.uncurry.obj (noStringsDiagram D w r ⋙ nerveFunctor) ⟶ horizontalNerve D w false r :=
  Functor.uncurry.map (Functor.whiskerRight (constantStrings D w r) nerveFunctor)

section CommaData

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (B : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative]
  (ns : Fin r → ℕ) (m : ℕ) (Y : Horizontal B w false ns m)

local notation "F" => horizontalInclusion B w ns m
local notation "Comma" => CostructuredArrow F Y

/-- The identity of the target regarded as an object of the over-target comma. -/
def identityOverTarget : Comma :=
  CostructuredArrow.mk (S := F) (Y := (⟨Y.obj⟩ : Horizontal B w true ns m)) (𝟙 Y)

/-- The cylinder and its two inclusions in the actual comma category.
The weak-equivalence and relative admissibility requirements are carried by
the horizontal categories. The equations specify all the interval entries. -/
structure CylinderOnComma (K : V ⥤ V) (j : 𝟭 V ⟶ K) where
  cylinder : Comma ⥤ Comma
  fromSource : 𝟭 Comma ⟶ cylinder
  fromTarget : (Functor.const Comma).obj (identityOverTarget B w ns m Y) ⟶ cylinder
  obj_eq (X : Comma) (p : GridIndex ns m) :
    (cylinder.obj X).left.obj.obj.obj p = (Y.obj.obj.obj p ⊞ K.obj (X.left.obj.obj.obj p))
  projection_eq (X : Comma) (p : GridIndex ns m) :
    HEq ((cylinder.obj X).hom.hom.hom.app p)
      (biprod.fst : Y.obj.obj.obj p ⊞ K.obj (X.left.obj.obj.obj p) ⟶ Y.obj.obj.obj p)
  map_eq {X X' : Comma} (a : X ⟶ X') (p : GridIndex ns m) :
    HEq ((cylinder.map a).left.hom.hom.app p)
      (biprod.map (𝟙 (Y.obj.obj.obj p)) (K.map (a.left.hom.hom.app p)))
  fromSource_eq (X : Comma) (p : GridIndex ns m) :
    HEq ((fromSource.app X).left.hom.hom.app p)
      (biprod.lift (X.hom.hom.hom.app p) (j.app (X.left.obj.obj.obj p)))
  fromTarget_eq (X : Comma) (p : GridIndex ns m) :
    HEq ((fromTarget.app X).left.hom.hom.app p)
      (biprod.inl : Y.obj.obj.obj p ⟶ Y.obj.obj.obj p ⊞ K.obj (X.left.obj.obj.obj p))

end CommaData

section Complexes

open HomologicalComplex
open HomologicalComplex.homotopyCofiber

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  {A : Type u'} [Category.{v'} A] [Abelian A]

theorem cochain_predecessor (j : ℤ) : ∃ k, (ComplexShape.up ℤ).Rel k j :=
  ⟨j - 1, by change j - 1 + 1 = j; omega⟩

def identitySquare {K L : CochainComplex E ℤ} (a : K ⟶ L) :
    Arrow.mk (𝟙 K) ⟶ Arrow.mk (𝟙 L) :=
  Arrow.homMk a a (by simp)

noncomputable abbrev coneFunctor : CochainComplex E ℤ ⥤ CochainComplex E ℤ where
  obj K := homotopyCofiber (𝟙 K)
  map a := mapArrowHom _ _ cochain_predecessor (identitySquare a)
  map_id K := by
    change mapArrowHom _ _ _ (𝟙 (Arrow.mk (𝟙 K))) = _
    exact mapArrowHom_id _ _
  map_comp a b := mapArrowHom_comp _ _ _ _ (identitySquare a) (identitySquare b)

/-- The ambient acyclic objects among the bounded complexes. -/
def acyclicObjects (i : E ⥤ A) [i.Additive] (acyclic : Bool) :
    ObjectProperty (Complexes i none acyclic) :=
  fun X => ((inclusion i none acyclic).obj X).Acyclic

/-- A bounded lift of the identity-cone functor produces the specified
cylinder, projection and inclusions at every vertex of each comma. -/
def CylinderCommaMaps : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) (acyclic : Bool),
    letI := h.additive
    ∀ [HasFiniteBiproducts (Complexes i none acyclic)]
      (B : ExactStructureData (Complexes i none acyclic)),
      B.IsConflation = conflations D →
      ∀ (W : Waldhausen.WaldhausenStructure (Complexes i none acyclic)),
        W.weakEquivalences = w →
        let F := (objects i none acyclic).ι
        ∃ (K : Complexes i none acyclic ⥤ Complexes i none acyclic)
          (j : 𝟭 (Complexes i none acyclic) ⟶ K),
          K ⋙ F = F ⋙ coneFunctor ∧
          (∀ X, HEq (j.app X).hom (CochainComplex.mappingCone.inr (𝟙 X.obj))) ∧
          ∀ (r : ℕ) (ns : Fin r → ℕ) (m : ℕ)
            (Y : Horizontal B W.weakEquivalences false ns m),
            Nonempty (CylinderOnComma B W.weakEquivalences ns m Y K j)

/-- The actual over-target comma of the horizontal inclusion contracts,
including when the target vertex is a string of vertical isomorphisms. -/
def CylinderCommasContractible : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) (acyclic : Bool),
    letI := h.additive
    ∀ [HasFiniteBiproducts (Complexes i none acyclic)]
      (B : ExactStructureData (Complexes i none acyclic)),
      B.IsConflation = conflations D →
      ∀ (W : Waldhausen.WaldhausenStructure (Complexes i none acyclic)),
        W.weakEquivalences = w →
        ∀ (r : ℕ) (ns : Fin r → ℕ) (m : ℕ) (X : Horizontal B W.weakEquivalences false ns m),
          ContractibleSpace (classifyingSpace.obj
            (Cat.of (CostructuredArrow (horizontalInclusion B W.weakEquivalences ns m) X)))

/-- The comparison is levelwise, also with the isomorphism strings present,
and is a weak equivalence on the diagonal realization. The constant-string
map identifies its target with the model using the ambient weak arrows alone. -/
def CylinderComparison : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) (acyclic : Bool),
    letI := h.additive
    ∀ [HasFiniteBiproducts (Complexes i none acyclic)]
      (B : ExactStructureData (Complexes i none acyclic)),
      B.IsConflation = conflations D →
      ∀ (W : Waldhausen.WaldhausenStructure (Complexes i none acyclic)),
        W.weakEquivalences = w →
        (∀ (r : ℕ) (ns : Fin r → ℕ) (m : ℕ),
          IsWeakEquivalence
            (classifyingSpace.map (horizontalInclusion B W.weakEquivalences ns m).toCatHom).hom) ∧
        ∀ r : ℕ,
          IsWeakEquivalence
            (bisimplicialRealization.map (horizontalNerveMap B W.weakEquivalences r)).hom ∧
          IsWeakEquivalence
            (bisimplicialRealization.map (constantStringsNerve B W.weakEquivalences r)).hom

/-- Taking the first row identifies relative flags with horizontal flags of
quasi-isomorphic cofibrations, degree by degree with their isomorphisms. -/
def RelativeFlagIdentification : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) (acyclic : Bool),
    letI := h.additive
    ∀ [HasFiniteBiproducts (Complexes i none acyclic)]
      (B : ExactStructureData (Complexes i none acyclic)),
      B.IsConflation = conflations D →
      ∀ (W : Waldhausen.WaldhausenStructure (Complexes i none acyclic)),
        W.weakEquivalences = w →
        ∀ (r : ℕ),
          let U := acyclicObjects i acyclic
          let w := W.weakEquivalences
          ∃ F : ∀ (ns : Fin r → ℕ) (m j : ℕ),
              WideSubcategory (arrayIsos B U ns m j) ⥤ HorizontalFlags B w ns m j,
            (∀ ns m j, (F ns m j).IsEquivalence ∧
              F ns m j ⋙ forgetFlag B w ns m j = rowOfArray B U ns m j) ∧
            ∀ {ns ls : Fin r → ℕ} {m s j k : ℕ}
              (α : SimplexCategory.mk s ⟶ SimplexCategory.mk m)
              (β : ∀ t, SimplexCategory.mk (ls t) ⟶ SimplexCategory.mk (ns t))
              (γ : SimplexCategory.mk k ⟶ SimplexCategory.mk j),
              F ns m j ⋙ restrictHorizontalFlags B w α β γ =
                restrictRelativeArrayIsos B U α β γ ⋙ F ls s k

end Complexes

end KTheoryFoundations.Specs.ComplexCylinder
