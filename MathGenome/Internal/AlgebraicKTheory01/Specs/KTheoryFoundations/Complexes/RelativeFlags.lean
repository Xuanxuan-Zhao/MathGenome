import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.SConstruction
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.RelativeCofibrations
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-! Quotient diagrams for the relative flag construction of SC08. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open KTheoryFoundations.Waldhausen.SConstructionSpec
open scoped ZeroObject
open Opposite

universe u v

namespace KTheoryFoundations.Specs.RelativeFlags

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

/-- Extension closure for the specified conflations of the ambient exact category. -/
def ExtensionClosed (A : ExactStructureData V) (U : ObjectProperty V) : Prop :=
  ∀ ⦃S : ShortComplex V⦄, A.IsConflation S → U S.X₁ → U S.X₃ → U S.X₂

/-- An exact flag diagram includes its quotient maps and quotient conflations. -/
def IsExactDiagram (A : ExactStructureData V) {n : ℕ} (X : Ar n ⥤ V) : Prop :=
  (∀ i, IsZero (X.obj (diagonal i))) ∧
  ∀ i j k (h : i ≤ j) (l : j ≤ k),
    ∃ w : X.map (across h l) ≫ X.map (down h l) = 0,
      A.IsConflation (ShortComplex.mk _ _ w)

/-- The first vertex is added to `[n]`. In row zero the entries at positive
vertices are the stages of the flag. The other rows are its subquotients. -/
def IsRelativeDiagram (A : ExactStructureData V) (U : ObjectProperty V) {n : ℕ}
    (X : Ar (n + 1) ⥤ V) : Prop :=
  IsExactDiagram A X ∧ ∀ p, p.val.1 ≠ 0 → U (X.obj p)

/-- Relative flags with all of their quotient diagrams and natural transformations. -/
abbrev Relative (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ) :=
  ObjectProperty.FullSubcategory (IsRelativeDiagram (n := n) A U)

/-- Exact flags in the subcategory, recorded as ambient diagrams whose entries lie in it. -/
def IsQuotientDiagram (A : ExactStructureData V) (U : ObjectProperty V) {n : ℕ}
    (X : Ar n ⥤ V) : Prop :=
  IsExactDiagram A X ∧ ∀ p, U (X.obj p)

abbrev Quotient (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ) :=
  ObjectProperty.FullSubcategory (IsQuotientDiagram (n := n) A U)

/-- The conflations are tested at every stage and every subquotient. -/
def PointwiseConflation (A : ExactStructureData V) {J : Type*} [Category* J]
    {P : ObjectProperty (J ⥤ V)} (S : ShortComplex P.FullSubcategory) : Prop :=
  ∀ p, ∃ w : S.f.hom.app p ≫ S.g.hom.app p = 0,
    A.IsConflation (ShortComplex.mk _ _ w)

/-- The interval embedding that forgets the added initial vertex. -/
def positiveIntervals (n : ℕ) : Ar n →o Ar (n + 1) where
  toFun p := interval p.val.1.succ p.val.2.succ (Fin.succ_le_succ_iff.mpr p.property)
  monotone' := fun _ _ h => ⟨Fin.succ_le_succ_iff.mpr h.1, Fin.succ_le_succ_iff.mpr h.2⟩

/-- The quotient of a relative flag, retaining its specified induced subquotients. -/
def quotient (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ) :
    Relative A U n ⥤ Quotient A U n where
  obj X := ⟨(positiveIntervals n).toFunctor ⋙ X.obj, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      exact X.property.1.1 i.succ
    · intro i j k h l
      exact X.property.1.2 i.succ j.succ k.succ
        (Fin.succ_le_succ_iff.mpr h) (Fin.succ_le_succ_iff.mpr l)
    · intro p
      exact X.property.2 ((positiveIntervals n) p) (Fin.succ_ne_zero _)
    ⟩
  map f := ⟨Functor.whiskerLeft (positiveIntervals n).toFunctor f.hom⟩

/-- Evaluation at the initial stage of the unquotiented flag. -/
def evaluate (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ) :
    Relative A U n ⥤ V where
  obj X := X.obj.obj (row (Fin.succ (0 : Fin (n + 1))))
  map f := f.hom.app _

set_option linter.checkUnivs false

def RelativeType := type_of% (@Relative)
def QuotientType := type_of% (@Quotient)
def QuotientFunctorType := type_of% (@quotient)
def EvaluateType := type_of% (@evaluate)

/-- The extension of a simplex operator fixing the added first vertex. -/
def augmented {m n : SimplexCategory} (α : m ⟶ n) :
    SimplexCategory.mk (m.len + 1) ⟶ SimplexCategory.mk (n.len + 1) :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 (fun i => (α.toOrderHom i).succ)
      monotone' := by
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun _ => le_rfl
        · exact fun _ => Fin.zero_le _
        · exact fun h => (Fin.succ_ne_zero _ (le_antisymm h (Fin.zero_le _))).elim
        · exact fun h => Fin.succ_le_succ_iff.mpr
            (α.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)) }

@[simp] theorem augmented_zero {m n : SimplexCategory} (α : m ⟶ n) :
    (augmented α).toOrderHom 0 = 0 := rfl

@[simp] theorem augmented_succ {m n : SimplexCategory} (α : m ⟶ n)
    (i : Fin (m.len + 1)) :
    (augmented α).toOrderHom i.succ = (α.toOrderHom i).succ := rfl

@[simp] theorem augmented_id (m : SimplexCategory) :
    augmented (𝟙 m) = 𝟙 _ := by
  ext i
  exact Fin.cases rfl (fun _ => rfl) i

@[simp] theorem augmented_comp {l m n : SimplexCategory} (α : l ⟶ m) (β : m ⟶ n) :
    augmented (α ≫ β) = augmented α ≫ augmented β := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- Reindexing an exact diagram along an order-preserving simplex operator. -/
theorem exactDiagram_reindex (A : ExactStructureData V) {m n : SimplexCategory}
    (α : m ⟶ n) {X : Ar n.len ⥤ V} (hX : IsExactDiagram A X) :
    IsExactDiagram A ((arMap α).toFunctor ⋙ X) :=
  ⟨fun i => hX.1 (α.toOrderHom i),
    fun i j k h l => hX.2 (α.toOrderHom i) (α.toOrderHom j) (α.toOrderHom k)
      (α.toOrderHom.monotone h) (α.toOrderHom.monotone l)⟩

/-- Reindexing in the augmented ordinal, preserving its positive vertices. -/
def restrictAlong (A : ExactStructureData V) (U : ObjectProperty V)
    {m n : ℕ} (α : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk (n + 1))
    (h : ∀ i, i ≠ 0 → α.toOrderHom i ≠ 0) :
    Relative A U n ⥤ Relative A U m where
  obj X := ⟨(arMap α).toFunctor ⋙ X.obj, exactDiagram_reindex A α X.property.1,
    fun p hp => X.property.2 (arMap α p) (h p.val.1 hp)⟩
  map f := ⟨Functor.whiskerLeft (arMap α).toFunctor f.hom⟩

theorem restrictAlong_congr (A : ExactStructureData V) (U : ObjectProperty V)
    {m n : ℕ} {α β : SimplexCategory.mk (m + 1) ⟶ SimplexCategory.mk (n + 1)}
    (e : α = β) (hα) (hβ) :
    restrictAlong A U α hα = restrictAlong A U β hβ := by
  subst β
  rfl

theorem augmented_preserves_positive {m n : SimplexCategory} (α : m ⟶ n)
    (i : Fin (m.len + 2)) (h : i ≠ 0) : (augmented α).toOrderHom i ≠ 0 := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact (h rfl).elim
  · exact Fin.succ_ne_zero _

/-- The operators on relative flags retain the added vertex. -/
def restrict (A : ExactStructureData V) (U : ObjectProperty V)
    {m n : SimplexCategory} (α : m ⟶ n) :
    Relative A U n.len ⥤ Relative A U m.len :=
  restrictAlong A U (augmented α) (augmented_preserves_positive α)

/-- Quotient diagrams are reindexed in both subquotient indices. -/
def restrictQuotient (A : ExactStructureData V) (U : ObjectProperty V)
    {m n : SimplexCategory} (α : m ⟶ n) :
    Quotient A U n.len ⥤ Quotient A U m.len where
  obj X := ⟨(arMap α).toFunctor ⋙ X.obj,
    exactDiagram_reindex A α X.property.1, fun p => X.property.2 (arMap α p)⟩
  map f := ⟨Functor.whiskerLeft (arMap α).toFunctor f.hom⟩

/-- Collapse the two initial vertices to the initial vertex of the quotient diagram. -/
def collapse (n : ℕ) : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk n :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 id
      monotone' := by
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun _ => le_rfl
        · exact fun _ => Fin.zero_le _
        · exact fun h => (Fin.succ_ne_zero _ (le_antisymm h (Fin.zero_le _))).elim
        · exact fun h => Fin.succ_le_succ_iff.mp h }

/-- A quotient flag included as a relative flag with zero initial stage. -/
def initialZero (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ) :
    Quotient A U n ⥤ Relative A U n where
  obj X := ⟨(arMap (collapse n)).toFunctor ⋙ X.obj,
    exactDiagram_reindex A (collapse n) X.property.1, fun p _ => X.property.2 (arMap (collapse n) p)⟩
  map f := ⟨Functor.whiskerLeft (arMap (collapse n)).toFunctor f.hom⟩

def QuotientCommutes : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V)
    {m n : SimplexCategory} (α : m ⟶ n),
    restrict A U α ⋙ quotient A U m.len = quotient A U n.len ⋙ restrictQuotient A U α

def restrictType := type_of% (@restrict)
def restrictQuotientType := type_of% (@restrictQuotient)
def initialZeroType := type_of% (@initialZero)

/-- The componentwise extension operation on exact quotient diagrams. -/
def DiagramExtensionClosed : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) {n : ℕ} (S : ShortComplex (Ar n ⥤ V)),
    (∀ p, A.IsConflation (S.map ((evaluation _ _).obj p))) →
    IsExactDiagram A S.X₁ → IsExactDiagram A S.X₃ → IsExactDiagram A S.X₂

def RelativeExtensionClosed : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ)
    (S : ShortComplex (Ar (n + 1) ⥤ V)),
    ExtensionClosed A U →
    (∀ p, A.IsConflation (S.map ((evaluation _ _).obj p))) →
    IsRelativeDiagram A U S.X₁ → IsRelativeDiagram A U S.X₃ → IsRelativeDiagram A U S.X₂

def QuotientExtensionClosed : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ)
    (S : ShortComplex (Ar n ⥤ V)),
    ExtensionClosed A U →
    (∀ p, A.IsConflation (S.map ((evaluation _ _).obj p))) →
    IsQuotientDiagram A U S.X₁ → IsQuotientDiagram A U S.X₃ → IsQuotientDiagram A U S.X₂


/-- Each relative degree and each quotient degree carries its pointwise exact
structure, and the three indicated functors are exact. -/
def ExactStructuresExist : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ),
    ExtensionClosed A U → U (0 : V) →
    ∃ (hR : HasFiniteBiproducts (Relative A U n)) (hQ : HasFiniteBiproducts (Quotient A U n)),
      letI := hR
      letI := hQ
      ∃ (R : ExactStructureData (Relative A U n)) (Q : ExactStructureData (Quotient A U n)),
        (∀ S, R.IsConflation S ↔ PointwiseConflation A S) ∧
        (∀ S, Q.IsConflation S ↔ PointwiseConflation A S) ∧
        C01.isExactFunctorValue R A (evaluate A U n) ∧
        C01.isExactFunctorValue R Q (quotient A U n) ∧
        C01.isExactFunctorValue Q R (initialZero A U n)


/-- The constant flag has the object at every stage and zero at its subquotients. -/
def constantActive {n : ℕ} (p : Ar (n + 1)) : Bool :=
  decide (p.val.1 = 0 ∧ p.val.2 ≠ 0)

def stageObject (X : V) : Bool → V
  | false => 0
  | true => X

def stageMap {X Y : V} (f : X ⟶ Y) : (a b : Bool) → (stageObject X a ⟶ stageObject Y b)
  | false, false => 0
  | false, true => 0
  | true, false => 0
  | true, true => f

theorem stageMap_id (X : V) (b : Bool) : stageMap (𝟙 X) b b = 𝟙 _ := by
  cases b
  · exact (isZero_zero V).eq_of_src _ _
  · rfl

theorem stageMap_comp {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) (a b c : Bool)
    (h : a = true → c = true → b = true) :
    stageMap f a b ≫ stageMap g b c = stageMap (f ≫ g) a c := by
  cases a <;> cases b <;> cases c
  all_goals first
    | rfl
    | exact zero_comp
    | exact comp_zero
    | exact Bool.noConfusion (h rfl rfl)

theorem constantActive_between {n : ℕ} {p q r : Ar (n + 1)} (f : p ≤ q) (g : q ≤ r)
    (hp : constantActive p = true) (hr : constantActive r = true) :
    constantActive q = true := by
  simp only [constantActive, decide_eq_true_eq] at hp hr ⊢
  exact ⟨le_antisymm (hr.1 ▸ g.1) (Fin.zero_le _),
    fun h => hp.2 (le_antisymm (h ▸ f.2) (Fin.zero_le _))⟩

/-- The underlying diagram of a constant relative flag. -/
def constantDiagram (n : ℕ) : V ⥤ (Ar (n + 1) ⥤ V) where
  obj X :=
    { obj := fun p => stageObject X (constantActive p)
      map := fun {p q} _ => stageMap (𝟙 X) (constantActive p) (constantActive q)
      map_id := fun p => stageMap_id X (constantActive p)
      map_comp := fun {p q r} f g => by
        simpa only [Category.id_comp] using
          (stageMap_comp (𝟙 X) (𝟙 X) _ _ _
            (constantActive_between (leOfHom f) (leOfHom g))).symm }
  map f :=
    { app := fun p => stageMap f (constantActive p) (constantActive p)
      naturality := by
        intro p q h
        change stageMap (𝟙 _) (constantActive p) (constantActive q) ≫
          stageMap f (constantActive q) (constantActive q) =
          stageMap f (constantActive p) (constantActive p) ≫
          stageMap (𝟙 _) (constantActive p) (constantActive q)
        calc
          _ = stageMap f (constantActive p) (constantActive q) := by
            simpa only [Category.id_comp] using
              stageMap_comp (𝟙 _) f (constantActive p) (constantActive q) (constantActive q)
                (fun _ h => h)
          _ = _ := by
            simpa only [Category.comp_id] using
              (stageMap_comp f (𝟙 _) (constantActive p) (constantActive p) (constantActive q)
                (fun h _ => h)).symm }
  map_id X := by ext p; exact stageMap_id X (constantActive p)
  map_comp f g := by ext p; exact (stageMap_comp f g _ _ _ (fun h _ => h)).symm

/-- On a relative diagram, this reindexing sends each interval to its
image in the initial-zero flag of the quotient. -/
def clampIntervals (n : ℕ) : Ar (n + 1) →o Ar (n + 1) :=
  (positiveIntervals n).comp (arMap (collapse n))

theorem le_clampIntervals {n : ℕ} (p : Ar (n + 1)) : p ≤ clampIntervals n p := by
  have h (i : Fin (n + 2)) : i ≤ ((collapse n).toOrderHom i).succ :=
    Fin.cases (Fin.zero_le _) (fun i => le_rfl) i
  exact ⟨h p.val.1, h p.val.2⟩

/-- The projection of a flag to the initial-zero flag of its quotient. -/
def project (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ) :
    𝟭 (Relative A U n) ⟶ quotient A U n ⋙ initialZero A U n where
  app X := ⟨{
    app p := X.obj.map (homOfLE (le_clampIntervals p))
    naturality p q f := by
      change X.obj.map f ≫ X.obj.map (homOfLE (le_clampIntervals q)) =
        X.obj.map (homOfLE (le_clampIntervals p)) ≫ X.obj.map ((clampIntervals n).toFunctor.map f)
      simp only [← Functor.map_comp]
      congr 1
  }⟩
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    ext p
    exact (f.hom.naturality (homOfLE (le_clampIntervals p))).symm

/-- The section by initial-zero flags is a right inverse to quotient. -/
def QuotientSection : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ),
    initialZero A U n ⋙ quotient A U n = 𝟭 _

def projectType := type_of% (@project)


abbrev firstStage (n : ℕ) : Ar (n + 1) := row (Fin.succ (0 : Fin (n + 1)))

theorem succ_zero_le_of_ne_zero {n : ℕ} {i : Fin (n + 2)} (h : i ≠ 0) :
    Fin.succ (0 : Fin (n + 1)) ≤ i := by
  revert h
  exact Fin.cases (fun h => (h rfl).elim) (fun i _ =>
    Fin.succ_le_succ_iff.mpr (Fin.zero_le i)) i

theorem firstStage_le {n : ℕ} {p : Ar (n + 1)} (h : constantActive p = true) :
    firstStage n ≤ p := by
  have hp := (decide_eq_true_eq.mp h).2
  exact ⟨Fin.zero_le _, succ_zero_le_of_ne_zero hp⟩

/-- The structure map from the initial stage to an interval off the first row vanishes. -/
theorem firstStage_map_zero (A : ExactStructureData V) {n : ℕ} {X : Ar (n + 1) ⥤ V}
    (hX : IsExactDiagram A X) {p : Ar (n + 1)} (h : firstStage n ≤ p)
    (hp : constantActive p = false) : X.map (homOfLE h) = 0 := by
  have hb : p.val.2 ≠ 0 := by
    intro he
    have hh := h.2
    change Fin.succ (0 : Fin (n + 1)) ≤ p.val.2 at hh
    rw [he] at hh
    exact Fin.succ_ne_zero _ (le_antisymm hh (Fin.zero_le _))
  have ha : p.val.1 ≠ 0 := by simpa [constantActive, hb] using hp
  let f : firstStage n ⟶ diagonal p.val.1 :=
    homOfLE ⟨Fin.zero_le _, succ_zero_le_of_ne_zero ha⟩
  let g : diagonal p.val.1 ⟶ p := homOfLE ⟨le_rfl, p.property⟩
  rw [Subsingleton.elim (homOfLE h) (f ≫ g), X.map_comp,
    (hX.1 p.val.1).eq_of_tgt (X.map f) 0, zero_comp]

def stageInclude {X Y : V} : (a : Bool) → (a = true → (X ⟶ Y)) → (stageObject X a ⟶ Y)
  | false, _ => 0
  | true, f => f rfl

theorem stageInclude_naturality {X Y Z : V} (a b : Bool) (g : Y ⟶ Z)
    (f : a = true → (X ⟶ Y)) (k : b = true → (X ⟶ Z))
    (h : ∀ e : a = true, f e ≫ g = if hb : b = true then k hb else 0) :
    stageMap (𝟙 X) a b ≫ stageInclude b k = stageInclude a f ≫ g := by
  cases a <;> cases b
  · exact (zero_comp).trans (zero_comp).symm
  · exact (zero_comp).trans (zero_comp).symm
  · change (0 : X ⟶ (0 : V)) ≫ (0 : (0 : V) ⟶ Z) = f rfl ≫ g
    exact (zero_comp).trans (by simpa using (h rfl).symm)
  · change 𝟙 X ≫ k rfl = f rfl ≫ g
    exact (Category.id_comp _).trans (by simpa using (h rfl).symm)

theorem stageInclude_map {W X Y Z : V} (a : Bool) (f : W ⟶ X) (g : Y ⟶ Z)
    (s : a = true → (W ⟶ Y)) (t : a = true → (X ⟶ Z))
    (h : ∀ e : a = true, f ≫ t e = s e ≫ g) :
    stageMap f a a ≫ stageInclude a t = stageInclude a s ≫ g := by
  cases a
  · exact (zero_comp).trans (zero_comp).symm
  · exact h rfl

/-- Inclusion of the constant flag on the first stage, as a transformation of
underlying diagrams. Its components are the flag inclusions or zero. -/
def includeDiagram (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ) :
    evaluate A U n ⋙ constantDiagram n ⟶ (show ObjectProperty (Ar (n + 1) ⥤ V) from IsRelativeDiagram A U).ι where
  app X :=
    { app := fun p => stageInclude (constantActive p)
        (fun hp => X.obj.map (homOfLE (firstStage_le hp)))
      naturality := by
        intro p q f
        apply stageInclude_naturality
        intro hp
        have h : firstStage n ≤ q := (firstStage_le hp).trans (leOfHom f)
        change X.obj.map (homOfLE (firstStage_le hp)) ≫ X.obj.map f =
          if hb : constantActive q = true then X.obj.map (homOfLE (firstStage_le hb)) else 0
        by_cases hq : constantActive q = true
        · rw [dite_eq_left hq, ← X.obj.map_comp]
          congr 1
        · rw [dite_eq_right hq, ← X.obj.map_comp]
          have e : homOfLE (firstStage_le hp) ≫ f = homOfLE h := Subsingleton.elim _ _
          rw [e]
          exact firstStage_map_zero A X.property.1 h (Bool.eq_false_iff.mpr hq) }
  naturality X Y f := by
    ext p
    change stageMap (f.hom.app (firstStage n)) (constantActive p) (constantActive p) ≫ _ = _
    apply stageInclude_map
    intro h
    exact (f.hom.naturality (homOfLE (firstStage_le h))).symm


open scoped Simplicial

/-- Relative flags form a simplicial category by restriction at the unaugmented vertices. -/
def simplicialRelative (A : ExactStructureData V) (U : ObjectProperty V) :
    SimplicialObject Cat.{v, max u v} where
  obj n := Cat.of (Relative A U n.unop.len)
  map α := (restrict A U α.unop).toCatHom
  map_id x := by
    simp only [unop_id, restrict]
    rw [restrictAlong_congr A U (augmented_id x.unop) _ (fun _ h => h)]
    rfl
  map_comp α β := by
    simp only [unop_comp, restrict]
    rw [restrictAlong_congr A U (augmented_comp β.unop α.unop) _
      (fun i h => augmented_preserves_positive α.unop _
        (augmented_preserves_positive β.unop i h))]
    rfl

/-- Exact quotient diagrams with their usual simplicial operators. -/
def simplicialQuotient (A : ExactStructureData V) (U : ObjectProperty V) :
    SimplicialObject Cat.{v, max u v} where
  obj n := Cat.of (Quotient A U n.unop.len)
  map α := (restrictQuotient A U α.unop).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The quotient construction is simplicial. -/
def simplicialProjection (A : ExactStructureData V) (U : ObjectProperty V) :
    simplicialRelative A U ⟶ simplicialQuotient A U where
  app n := (quotient A U n.unop.len).toCatHom
  naturality _ _ _ := rfl

def simplicialRelativeType := type_of% (@simplicialRelative)
def simplicialQuotientType := type_of% (@simplicialQuotient)
def simplicialProjectionType := type_of% (@simplicialProjection)


/-- Constant flags, their exactness and their natural inclusion as the kernel
of the projection to the initial-zero quotient. -/
def ConstantPackage : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ),
    ExtensionClosed A U → U (0 : V) →
    ∃ h : HasFiniteBiproducts (Relative A U n), letI := h
      ∃ (R : ExactStructureData (Relative A U n)) (C : V ⥤ Relative A U n)
        (ι : evaluate A U n ⋙ C ⟶ 𝟭 _),
        (∀ S, R.IsConflation S ↔ PointwiseConflation A S) ∧
        C ⋙ (show ObjectProperty (Ar (n + 1) ⥤ V) from IsRelativeDiagram A U).ι =
          constantDiagram n ∧
        C01.isExactFunctorValue A R C ∧
        (∀ X, HEq (ι.app X).hom ((includeDiagram A U n).app X)) ∧
        (∀ X, ∃ w : ι.app X ≫ (project A U n).app X = 0,
          R.IsConflation (ShortComplex.mk _ _ w)) ∧
        C ⋙ evaluate A U n = 𝟭 _ ∧
        (∀ X, IsZero ((C ⋙ quotient A U n).obj X)) ∧
        ∀ X, IsZero ((quotient A U n).obj X) → IsIso (ι.app X)

/-- The initial stage of the included quotient is zero. -/
def InitialZeroEvaluation : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ) (X : Quotient A U n),
    IsZero ((initialZero A U n ⋙ evaluate A U n).obj X)

/-- A restriction functor is exact for the pointwise relative structures. -/
def RelativeRestrictionExact : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) {m n : SimplexCategory}
    (α : m ⟶ n) [HasFiniteBiproducts (Relative A U n.len)]
    [HasFiniteBiproducts (Relative A U m.len)]
    (R : ExactStructureData (Relative A U n.len)) (T : ExactStructureData (Relative A U m.len)),
    (∀ S, R.IsConflation S ↔ PointwiseConflation A S) →
    (∀ S, T.IsConflation S ↔ PointwiseConflation A S) →
    C01.isExactFunctorValue R T (restrict A U α)

/-- The quotient restriction functor is exact for the pointwise structures. -/
def QuotientRestrictionExact : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) {m n : SimplexCategory}
    (α : m ⟶ n) [HasFiniteBiproducts (Quotient A U n.len)]
    [HasFiniteBiproducts (Quotient A U m.len)]
    (R : ExactStructureData (Quotient A U n.len)) (T : ExactStructureData (Quotient A U m.len)),
    (∀ S, R.IsConflation S ↔ PointwiseConflation A S) →
    (∀ S, T.IsConflation S ↔ PointwiseConflation A S) →
    C01.isExactFunctorValue R T (restrictQuotient A U α)


theorem constantActive_augmented {m n : SimplexCategory} (α : m ⟶ n)
    (p : Ar (m.len + 1)) : constantActive (arMap (augmented α) p) = constantActive p := by
  change decide ((augmented α).toOrderHom p.val.1 = 0 ∧
    (augmented α).toOrderHom p.val.2 ≠ 0) = decide (p.val.1 = 0 ∧ p.val.2 ≠ 0)
  rcases Fin.eq_zero_or_eq_succ p.val.1 with h | ⟨i, h⟩ <;> rw [h]
  · rcases Fin.eq_zero_or_eq_succ p.val.2 with k | ⟨j, k⟩ <;> rw [k] <;>
      simp [Fin.succ_ne_zero]
  · simp [Fin.succ_ne_zero]

theorem stageMap_change {X Y : V} (f : X ⟶ Y) {a b c d : Bool} (h : a = b) (k : c = d) :
    eqToHom (congrArg (stageObject X) h) ≫ stageMap f b d =
      stageMap f a c ≫ eqToHom (congrArg (stageObject Y) k) := by
  subst b d
  simp

/-- Restricting a constant diagram gives the constant diagram in the new degree. -/
def constantRestriction {m n : SimplexCategory} (α : m ⟶ n) :
    constantDiagram (V := V) n.len ⋙
      (Functor.whiskeringLeft _ _ V).obj (arMap (augmented α)).toFunctor ≅ constantDiagram m.len :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun p => eqToIso (congrArg (stageObject X) (constantActive_augmented α p))) (by
      intro p q f
      exact (stageMap_change (𝟙 X) (constantActive_augmented α p)
        (constantActive_augmented α q)).symm)) (by
      intro X Y f
      ext p
      exact (stageMap_change f (constantActive_augmented α p) (constantActive_augmented α p)).symm)

def constantRestrictionType := type_of% (@constantRestriction)


/-- Realize a quotient diagram in the inherited full subcategory. -/
def liftQuotient (A : ExactStructureData V) (U : ObjectProperty V) (n : ℕ) :
    Quotient A U n ⥤ (Ar n ⥤ U.FullSubcategory) where
  obj X := U.lift X.obj X.property.2
  map f := {
    app p := ⟨f.hom.app p⟩
    naturality _ _ g := by
      apply U.ι.map_injective
      exact f.hom.naturality g }
  map_id X := by ext p; rfl
  map_comp f g := by ext p; rfl

def InheritedQuotients : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V), ExtensionClosed A U → U (0 : V) →
    ∃ h : HasFiniteBiproducts U.FullSubcategory, letI := h
      ∃ E : ExactStructureData U.FullSubcategory,
        (∀ S, E.IsConflation S ↔ A.IsConflation (S.map U.ι)) ∧
        ∀ n (X : Quotient A U n), IsExactDiagram E ((liftQuotient A U n).obj X)

def liftQuotientType := type_of% (@liftQuotient)


open KTheoryFoundations.Waldhausen (WaldhausenStructure)

/-- Match the exact-category flag model with the chosen-zero Waldhausen model. -/
def ChosenZeroFlags : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (W : WaldhausenStructure V) (n : ℕ),
    W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg A.IsConflation f) →
    ∀ X : Ar n ⥤ V,
      (∀ i, X.obj (diagonal i) = W.zero) →
      (IsExactDiagram A X ↔ IsSObject W X)

/-- A choice of Waldhausen structure with the admissible monomorphisms and isomorphisms. -/
def ExactWaldhausenExists : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V),
    ∃ W : WaldhausenStructure V,
      W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg A.IsConflation f) ∧
      W.weakEquivalences = MorphismProperty.isomorphisms V


/-- The quotient is a simplicial diagram of the standard S-construction
on the full subcategory with its ambiently induced exact structure. -/
def StandardQuotient : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V), ExtensionClosed A U → U (0 : V) →
    ∃ h : HasFiniteBiproducts U.FullSubcategory, letI := h
      ∃ (E : ExactStructureData U.FullSubcategory) (W : WaldhausenStructure U.FullSubcategory)
        (q : simplicialQuotient A U ⟶ simplicialS W),
        (∀ S, E.IsConflation S ↔ A.IsConflation (S.map U.ι)) ∧
        W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg E.IsConflation f) ∧
        W.weakEquivalences = MorphismProperty.isomorphisms U.FullSubcategory ∧
        (∀ n, (q.app n).toFunctor.IsEquivalence) ∧
        (∀ (n : SimplexCategoryᵒᵖ) (X : (simplicialQuotient A U).obj n),
          Nonempty (((liftQuotient A U n.unop.len).obj X) ≅ ((q.app n).toFunctor.obj X).obj)) ∧
        ∀ (n : SimplexCategoryᵒᵖ) [HasFiniteBiproducts (Quotient A U n.unop.len)]
          (Q : ExactStructureData (Quotient A U n.unop.len)),
          (∀ S, Q.IsConflation S ↔ PointwiseConflation A S) →
          ∀ T : WaldhausenStructure (S W n.unop.len),
            KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.IsRelativeStructure W n.unop.len T →
            ∃ P : WaldhausenStructure (Quotient A U n.unop.len),
              P.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg Q.IsConflation f) ∧
              P.weakEquivalences = MorphismProperty.isomorphisms (Quotient A U n.unop.len) ∧
              _root_.Specs.KTheoryFoundations.Waldhausen.isExact P T (q.app n).toFunctor


/-- Closure under extensions makes membership independent of the choice of zero. -/
def ContainsChosenZero : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V),
    ExtensionClosed A U → (∃ Z, U Z ∧ IsZero Z) → U (0 : V)

/-- The augmented model realizes each system of chosen subquotients of a flag.
The extra initial entry in the input flag is the chosen zero. -/
def RelativePresentation : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) (W : WaldhausenStructure V)
    (n : ℕ),
    W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg A.IsConflation f) →
    ∀ (F : Flag W (n + 1)) (Q : FlagQuotients W F),
      (∀ p, p.val.1 ≠ 0 → U (Q.obj p)) →
      ∃ X : Relative A U n, (∀ p, X.obj.obj p = Q.obj p) ∧
        Nonempty (F.obj ≅ row.toFunctor ⋙ X.obj)


/-- In the exact-category case the relative Waldhausen cofibration
condition on S-diagrams is equivalent to admissibility on every subquotient. -/
def StandardCofibrations : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (W : WaldhausenStructure V) (n : ℕ),
    W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg A.IsConflation f) →
    ∀ {X Y : S W n} (f : X ⟶ Y),
      KTheoryFoundations.Waldhausen.RelativeCofibrationSpec.cofibrations W n f ↔
        ∀ p, W.cofibrations (f.hom.app p)


/-- The constant inclusions commute with every simplex operator. -/
def SimplicialConstants : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V), U (0 : V) →
    ∃ C : ∀ n, V ⥤ Relative A U n,
      (∀ n, C n ⋙ (show ObjectProperty (Ar (n + 1) ⥤ V) from IsRelativeDiagram A U).ι =
        constantDiagram n) ∧
      ∀ {m n : SimplexCategory} (α : m ⟶ n), C n.len ⋙ restrict A U α = C m.len


/-- Extension closure recovers all interval quotients from the consecutive ones. -/
def SuccessiveQuotients : Prop :=
  ∀ {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V) {n : ℕ} {X : Ar (n + 1) ⥤ V},
    ExtensionClosed A U → U (0 : V) → IsExactDiagram A X →
    ((∀ p, p.val.1 ≠ 0 → U (X.obj p)) ↔
      ∀ i : Fin (n + 1), i.castSucc ≠ 0 →
        U (X.obj (interval i.castSucc i.succ i.castSucc_le_succ)))

end KTheoryFoundations.Specs.RelativeFlags
