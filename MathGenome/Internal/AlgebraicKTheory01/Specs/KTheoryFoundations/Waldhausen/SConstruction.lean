import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.Category
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Widesubcategory

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v w z

namespace KTheoryFoundations.Waldhausen.SConstructionSpec

/-- The arrow poset of the ordinal `[n]`, with the coordinatewise order. -/
abbrev Ar (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}

abbrev interval {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) : Ar n :=
  ⟨(i, j), h⟩

abbrev diagonal {n : ℕ} (i : Fin (n + 1)) : Ar n := interval i i le_rfl

def row {n : ℕ} : Fin (n + 1) →o Ar n where
  toFun j := interval 0 j (Fin.zero_le j)
  monotone' := fun _ _ h => ⟨le_rfl, h⟩

abbrev across {n : ℕ} {i j k : Fin (n + 1)} (h : i ≤ j) (l : j ≤ k) :
    interval i j h ⟶ interval i k (h.trans l) := homOfLE ⟨le_rfl, l⟩

abbrev down {n : ℕ} {i j k : Fin (n + 1)} (h : i ≤ j) (l : j ≤ k) :
    interval i k (h.trans l) ⟶ interval j k l := homOfLE ⟨h, le_rfl⟩

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]

def IsSObject (W : WaldhausenStructure C) {n : ℕ} (A : Ar n ⥤ C) : Prop :=
  (∀ i, A.obj (diagonal i) = W.zero) ∧
  (∀ i j k (h : i ≤ j) (l : j ≤ k), W.cofibrations (A.map (across h l))) ∧
  ∀ i j k (h : i ≤ j) (l : j ≤ k),
    IsPushout (A.map (across h l)) (A.map (down h le_rfl))
      (A.map (down h l)) (A.map (across le_rfl l))

/-- Actual quotient diagrams, with natural transformations as arrows. -/
abbrev S (W : WaldhausenStructure C) (n : ℕ) :=
  ObjectProperty.FullSubcategory (IsSObject (n := n) W)

def isWeak (W : WaldhausenStructure C) {n : ℕ} : MorphismProperty (S W n) :=
  fun _ _ f => ∀ p, W.weakEquivalences (f.hom.app p)

instance (W : WaldhausenStructure C) (n : ℕ) : (isWeak (n := n) W).IsMultiplicative where
  id_mem _ _ := W.weakEquivalences.id_mem _
  comp_mem _ _ hf hg p := W.weakEquivalences.comp_mem _ _ (hf p) (hg p)

abbrev wS (W : WaldhausenStructure C) (n : ℕ) := WideSubcategory (isWeak (n := n) W)

def IsFlag (W : WaldhausenStructure C) {n : ℕ} (X : Fin (n + 1) ⥤ C) : Prop :=
  X.obj 0 = W.zero ∧ ∀ i j (h : i ≤ j), W.cofibrations (X.map (homOfLE h))

abbrev Flag (W : WaldhausenStructure C) (n : ℕ) :=
  ObjectProperty.FullSubcategory (IsFlag (n := n) W)

def firstRow (W : WaldhausenStructure C) (n : ℕ) : S W n ⥤ Flag W n where
  obj A := ⟨row.toFunctor ⋙ A.obj, A.property.1 0,
    fun i j h => A.property.2.1 0 i j (Fin.zero_le i) h⟩
  map f := ⟨Functor.whiskerLeft row.toFunctor f.hom⟩

/-- The quotient projection from stage `j` of the first row to the `(i,j)` entry. -/
abbrev projection {n : ℕ} (A : Ar n ⥤ C) (p : Ar n) :
    A.obj (row p.val.2) ⟶ A.obj p :=
  A.map (homOfLE ⟨Fin.zero_le _, le_rfl⟩)

/-- A family of actual chosen quotients, with the diagonal equal to the chosen zero. -/
structure FlagQuotients (W : WaldhausenStructure C) {n : ℕ} (X : Flag W n) where
  obj : Ar n → C
  π : ∀ p, X.obj.obj p.val.2 ⟶ obj p
  pushout : ∀ p, IsPushout (X.obj.map (homOfLE p.property))
    (W.zeroIsZero.from_ _) (π p) (W.zeroIsZero.to_ _)
  diag : ∀ i, obj (diagonal i) = W.zero

/-- Restriction of both coordinates by an operator in the simplex category. -/
def arMap {m n : SimplexCategory} (α : m ⟶ n) : Ar m.len →o Ar n.len where
  toFun p := interval (α.toOrderHom p.val.1) (α.toOrderHom p.val.2)
    (α.toOrderHom.monotone p.property)
  monotone' := fun _ _ h => ⟨α.toOrderHom.monotone h.1, α.toOrderHom.monotone h.2⟩

def restrict (W : WaldhausenStructure C) {m n : SimplexCategory} (α : m ⟶ n) :
    S W n.len ⥤ S W m.len where
  obj A := ⟨(arMap α).toFunctor ⋙ A.obj,
    fun i => A.property.1 (α.toOrderHom i),
    fun i j k h l => A.property.2.1 (α.toOrderHom i) (α.toOrderHom j) (α.toOrderHom k)
      (α.toOrderHom.monotone h) (α.toOrderHom.monotone l),
    fun i j k h l => A.property.2.2 (α.toOrderHom i) (α.toOrderHom j) (α.toOrderHom k)
      (α.toOrderHom.monotone h) (α.toOrderHom.monotone l)⟩
  map f := ⟨Functor.whiskerLeft (arMap α).toFunctor f.hom⟩

def restrictWeak (W : WaldhausenStructure C) {m n : SimplexCategory} (α : m ⟶ n) :
    wS W n.len ⥤ wS W m.len where
  obj A := ⟨(restrict W α).obj A.obj⟩
  map f := ⟨(restrict W α).map f.hom, fun p => f.property (arMap α p)⟩

def simplicialS (W : WaldhausenStructure C) : SimplicialObject Cat.{v, max u v} where
  obj n := Cat.of (S W n.unop.len)
  map α := (restrict W α.unop).toCatHom
  map_id _ := rfl
  map_comp f g := by
    simp only [unop_comp]
    rfl

def simplicialWeakS (W : WaldhausenStructure C) : SimplicialObject Cat.{v, max u v} where
  obj n := Cat.of (wS W n.unop.len)
  map α := (restrictWeak W α.unop).toCatHom
  map_id _ := rfl
  map_comp f g := by
    simp only [unop_comp]
    rfl

def doubleNerve (W : WaldhausenStructure C) : TopologyModelSpec.BisimplicialSet.{max u v} :=
  Functor.uncurry.obj (simplicialWeakS W ⋙ nerveFunctor)

def zeroFlag (W : WaldhausenStructure C) (n : ℕ) : S W n :=
  ⟨(Functor.const _).obj W.zero, fun _ => rfl,
    fun _ _ _ _ _ => W.cofibrations.id_mem _, fun _ _ _ _ _ => IsPushout.of_id_fst⟩

def realizedS (W : WaldhausenStructure C) : TopCat.{max u v} :=
  TopologyModelSpec.bisimplicialRealization.obj (doubleNerve W)

def realizedBasepoint (W : WaldhausenStructure C) : realizedS W :=
  TopologyModelSpec.vertex (X := TopologyModelSpec.bisimplicialDiagonal.obj (doubleNerve W))
    (show ComposableArrows (wS W 0) 0 from
      CategoryTheory.nerveEquiv.symm (⟨zeroFlag W 0⟩ : wS W 0))

abbrev KSpace (W : WaldhausenStructure C) := TopologyModelSpec.Loops (realizedBasepoint W)

def KBasepoint (W : WaldhausenStructure C) : KSpace W :=
  TopologyModelSpec.loopBasepoint (realizedBasepoint W)

section ExactMaps

set_option backward.isDefEq.respectTransparency false

open Classical

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

/-- Replace each zero object by the chosen representative. -/
def normalizedObj (V : WaldhausenStructure D) (Y : D) : D :=
  if IsZero Y then V.zero else Y

def normalizationIso (V : WaldhausenStructure D) (Y : D) : Y ≅ normalizedObj V Y :=
  if h : IsZero Y then
    (h.iso V.zeroIsZero).trans (eqToIso (ite_eq_left h).symm)
  else
    eqToIso (ite_eq_right h).symm

/-- Transport arrows along the canonical isomorphisms to the normalized objects. -/
def normalizeZeros (V : WaldhausenStructure D) : D ⥤ D where
  obj := normalizedObj V
  map {X Y} f := (normalizationIso V X).inv ≫ f ≫ (normalizationIso V Y).hom
  map_id _ := by simp
  map_comp _ _ := by simp

theorem normalize_isExact (V : WaldhausenStructure D) : Exact V V (normalizeZeros V) := by
  have stable (P : MorphismProperty D) [P.IsMultiplicative]
      (hP : MorphismProperty.isomorphisms D ≤ P) {X Y : D} (f : X ⟶ Y) (hf : P f) :
      P ((normalizeZeros V).map f) :=
    P.comp_mem _ _ (hP _ (MorphismProperty.isomorphisms.infer_property _))
      (P.comp_mem _ _ hf (hP _ (MorphismProperty.isomorphisms.infer_property _)))
  refine ⟨V.zeroIsZero.of_iso (normalizationIso V V.zero).symm,
    fun {_ _} f hf => stable _ V.isomorphisms_le_cofibrations f hf,
    fun {_ _} f hf => stable _ V.isomorphisms_le_weakEquivalences f hf, ?_⟩
  intro A B X P i f j k _ h
  refine h.of_iso (normalizationIso V A) (normalizationIso V B)
    (normalizationIso V X) (normalizationIso V P) ?_ ?_ ?_ ?_ <;> simp [normalizeZeros]

/-- On literal diagonal-zero diagrams, strictly zero-preserving exact functors act
by postcomposition. -/
def mapSStrict (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (F : C ⥤ D) (hF : Exact W V F) (h0 : F.obj W.zero = V.zero) (n : ℕ) :
    S W n ⥤ S V n where
  obj A := ⟨A.obj ⋙ F, fun i => (congrArg F.obj (A.property.1 i)).trans h0,
    fun i j k h l => hF.2.1 _ (A.property.2.1 i j k h l),
    fun i j k h l => hF.2.2.2 (A.property.2.1 i j k h l) (A.property.2.2 i j k h l)⟩
  map f := ⟨Functor.whiskerRight f.hom F⟩
  map_id A := by
    apply ObjectProperty.hom_ext
    exact NatTrans.ext (funext fun p => F.map_id (A.obj.obj p))
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact NatTrans.ext (funext fun p => F.map_comp (f.hom.app p) (g.hom.app p))

def mapWeakSStrict (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (F : C ⥤ D) (hF : Exact W V F) (h0 : F.obj W.zero = V.zero) (n : ℕ) :
    wS W n ⥤ wS V n where
  obj A := ⟨(mapSStrict W V F hF h0 n).obj A.obj⟩
  map f := ⟨(mapSStrict W V F hF h0 n).map f.hom, fun p => hF.2.2.1 _ (f.property p)⟩
  map_id _ := WideSubcategory.hom_ext _ ((mapSStrict W V F hF h0 n).map_id _)
  map_comp f g := WideSubcategory.hom_ext _ ((mapSStrict W V F hF h0 n).map_comp f.hom g.hom)

variable {D : Type u} [Category.{v} D]

def exactWeakS (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (F : C ⥤ D) (hF : Exact W V F) (h0 : F.obj W.zero = V.zero) :
    simplicialWeakS W ⟶ simplicialWeakS V where
  app n := (mapWeakSStrict W V F hF h0 n.unop.len).toCatHom
  naturality _ _ _ := rfl

def exactDoubleNerve (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (F : C ⥤ D) (hF : Exact W V F) (h0 : F.obj W.zero = V.zero) :
    doubleNerve W ⟶ doubleNerve V :=
  Functor.uncurry.map (Functor.whiskerRight (exactWeakS W V F hF h0) nerveFunctor)

theorem exactComposite {E : Type*} [Category* E]
    {W : WaldhausenStructure C} {V : WaldhausenStructure D} {T : WaldhausenStructure E}
    {F : C ⥤ D} {G : D ⥤ E} (hF : Exact W V F) (hG : Exact V T G) :
    Exact W T (F ⋙ G) := by
  refine ⟨?_, fun {_ _} i hi => hG.2.1 _ (hF.2.1 i hi),
    fun {_ _} f hf => hG.2.2.1 _ (hF.2.2.1 f hf), ?_⟩
  · exact hG.1.of_iso (G.mapIso (hF.1.iso V.zeroIsZero))
  · intro A B X P i f j k hi hp
    exact hG.2.2.2 (hF.2.1 i hi) (hF.2.2.2 hi hp)

lemma strictMap_zeroFlag (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (F : C ⥤ D) (hF : Exact W V F) (h0 : F.obj W.zero = V.zero) (n : ℕ) :
    (mapSStrict W V F hF h0 n).obj (zeroFlag W n) = zeroFlag V n := by
  apply ObjectProperty.FullSubcategory.ext
  refine CategoryTheory.Functor.ext (fun _ => h0) (fun p q f => ?_)
  change F.map (𝟙 W.zero) = eqToHom h0 ≫ 𝟙 V.zero ≫ eqToHom h0.symm
  simp

/-- The based map before looping, induced by a strict exact functor. -/
def realizedMapStrict (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (F : C ⥤ D) (hF : Exact W V F) (h0 : F.obj W.zero = V.zero) :
    TopologyModelSpec.BasedMap (realizedBasepoint W) (realizedBasepoint V) where
  map := (TopologyModelSpec.bisimplicialRealization.map (exactDoubleNerve W V F hF h0)).hom
  point := by
    let f := TopologyModelSpec.bisimplicialDiagonal.map (exactDoubleNerve W V F hF h0)
    change TopologyModelSpec.realization.map f (TopologyModelSpec.vertex _) =
      TopologyModelSpec.vertex _
    let x := (CategoryTheory.nerveEquiv.symm (⟨zeroFlag W 0⟩ : wS W 0))
    have e := (congrArg (fun g => TopologyModelSpec.realization.map g)
      (SSet.yonedaEquiv_symm_comp x f))
    rw [CategoryTheory.Functor.map_comp] at e
    exact (congrArg (fun g => g default) e).trans (congrArg TopologyModelSpec.vertex (by
      change (nerveMap (mapWeakSStrict W V F hF h0 0)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (⟨zeroFlag W 0⟩ : wS W 0)) =
        ComposableArrows.mk₀ (⟨zeroFlag V 0⟩ : wS V 0)
      rw [nerveMap_app_mk₀]
      exact congrArg (fun A : S V 0 => ComposableArrows.mk₀ (⟨A⟩ : wS V 0))
        (strictMap_zeroFlag W V F hF h0 0)))

def KMapStrict (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (F : C ⥤ D) (hF : Exact W V F) (h0 : F.obj W.zero = V.zero) :
    TopologyModelSpec.BasedMap (KBasepoint W) (KBasepoint V) :=
  TopologyModelSpec.loopMap (realizedMapStrict W V F hF h0)

/-- For exact functors preserving zero up to isomorphism, use their canonically normalized
representatives to obtain actual based maps on the literal chosen-zero diagrams. -/
def KMap (W : WaldhausenStructure C) (V : WaldhausenStructure D)
    (F : C ⥤ D) (hF : Exact W V F) :
    TopologyModelSpec.BasedMap (KBasepoint W) (KBasepoint V) :=
  KMapStrict W V (F ⋙ normalizeZeros V) (exactComposite hF (normalize_isExact V))
    (ite_eq_left hF.1)

end ExactMaps

section Obligations

def IsFlagIffConsecutive : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ} (X : Fin (n + 1) ⥤ C),
    IsFlag W X ↔ X.obj 0 = W.zero ∧
      ∀ i : Fin n, W.cofibrations (X.map (homOfLE i.castSucc_le_succ))

def EntryPushout : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ} (A : S W n) (p : Ar n),
    IsPushout (((firstRow W n).obj A).obj.map (homOfLE p.property))
      (W.zeroIsZero.from_ _) (projection A.obj p) (W.zeroIsZero.to_ _)

def FlagExtension : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ} {X : Flag W n} (Q : FlagQuotients W X),
    ∃ (A : S W n) (e : X ≅ (firstRow W n).obj A)
      (h : ∀ p, A.obj.obj p = Q.obj p), ∀ p,
      e.hom.hom.app p.val.2 ≫ projection A.obj p ≫ eqToHom (h p) = Q.π p

def FirstRowIsEquivalence : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (n : ℕ), (firstRow W n).IsEquivalence

def ZeroFlagIsZero : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (n : ℕ),
    IsZero (zeroFlag W n)

def SZeroUnique : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (A : S W 0), A = zeroFlag W 0

def evalOne (W : WaldhausenStructure C) : S W 1 ⥤ C where
  obj A := A.obj.obj (row 1)
  map f := f.hom.app (row 1)

def SOneIsEquivalence : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C), (evalOne W).IsEquivalence

def STwoCofibrationSequence : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} (A : S W 2),
    _root_.Specs.KTheoryFoundations.Waldhausen.isCofibrationSequence W
      (A.obj.map (across (i := 0) (j := 1) (k := 2) (by decide) (by decide)))
      (A.obj.map (down (i := 0) (j := 1) (k := 2) (by decide) (by decide)))

def CofibrationSequenceRealized : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {X Y Z : C} (f : X ⟶ Y) (q : Y ⟶ Z),
    _root_.Specs.KTheoryFoundations.Waldhausen.isCofibrationSequence W f q →
    ∃ (A : S W 2) (e₁ : X ≅ A.obj.obj (row 1)) (e₂ : Y ≅ A.obj.obj (row 2))
      (e₃ : A.obj.obj (interval 1 2 (by decide)) ≅ Z),
      f ≫ e₂.hom = e₁.hom ≫ A.obj.map (across (i := 0) (j := 1) (k := 2)
        (by decide) (by decide)) ∧ e₂.hom ≫ projection A.obj (interval 1 2 (by decide)) ≫
        e₃.hom = q

def FirstFaceEntry : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ} (A : S W (n + 1)) (j : Fin (n + 1)),
    ((firstRow W n).obj ((restrict W (SimplexCategory.δ 0)).obj A)).obj.obj j =
      A.obj.obj (interval (1 : Fin (n + 2)) j.succ
        (Fin.succ_le_succ_iff.mpr (Fin.zero_le j)))

def PositiveFaceEntry : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ} (A : S W (n + 1)) (i : Fin (n + 2)), i ≠ 0 →
    ∀ (j : Fin (n + 1)),
      ((firstRow W n).obj ((restrict W (SimplexCategory.δ i)).obj A)).obj.obj j =
        A.obj.obj (row (i.succAbove j))

def LastFaceEntry : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ} (A : S W (n + 1)) (j : Fin (n + 1)),
    ((firstRow W n).obj ((restrict W (SimplexCategory.δ (Fin.last (n + 1)))).obj A)).obj.obj j =
      A.obj.obj (row j.castSucc)

def DegeneracyEntry : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ} (A : S W n) (i : Fin (n + 1)) (j : Fin (n + 2)),
    ((firstRow W (n + 1)).obj ((restrict W (SimplexCategory.σ i)).obj A)).obj.obj j =
      A.obj.obj (row (i.predAbove j))

def DegeneracyRepeats : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ} (A : S W n) (i : Fin (n + 1)),
    ((firstRow W (n + 1)).obj ((restrict W (SimplexCategory.σ i)).obj A)).obj.obj i.castSucc =
      ((firstRow W (n + 1)).obj ((restrict W (SimplexCategory.σ i)).obj A)).obj.obj i.succ

def DegeneracyRepeatMap : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C} {n : ℕ}
    (A : S W n) (i : Fin (n + 1)),
    let R := ((firstRow W (n + 1)).obj ((restrict W (SimplexCategory.σ i)).obj A)).obj
    ∃ e : R.obj i.castSucc = R.obj i.succ, R.map (homOfLE i.castSucc_le_succ) = eqToHom e

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

def KMapStrictId : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (h : Exact W W (𝟭 C)) (p : KSpace W),
    (KMapStrict W W (𝟭 C) h rfl).map p = p

def KMapStrictComp : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C}
    {D : Type u} [Category.{v} D] {E : Type u} [Category.{v} E]
    {V : WaldhausenStructure D} {T : WaldhausenStructure E} {F : C ⥤ D} {G : D ⥤ E}
    (hF : Exact W V F) (hG : Exact V T G)
    (zF : F.obj W.zero = V.zero) (zG : G.obj V.zero = T.zero) (p : KSpace W),
    (KMapStrict W T (F ⋙ G) (exactComposite hF hG) ((congrArg G.obj zF).trans zG)).map p =
      (KMapStrict V T G hG zG).map ((KMapStrict W V F hF zF).map p)

def KMapComp : Prop :=
  ∀ {C : Type u} [Category.{v} C] {W : WaldhausenStructure C}
    {D : Type u} [Category.{v} D] {E : Type u} [Category.{v} E]
    {V : WaldhausenStructure D} {T : WaldhausenStructure E} {F : C ⥤ D} {G : D ⥤ E}
    (hF : Exact W V F) (hG : Exact V T G) (p : KSpace W),
    (KMap W T (F ⋙ G) (exactComposite hF hG)).map p =
      (KMap V T G hG).map ((KMap W V F hF).map p)

def KMapIdentityHomotopy : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C) (h : Exact W W (𝟭 C)),
    ContinuousMap.HomotopicRel (KMap W W (𝟭 C) h).map (ContinuousMap.id _)
      {KBasepoint W}

end Obligations

section DefinitionTypes

set_option linter.checkUnivs false

def ArType := type_of% (@Ar)
def intervalType := type_of% (@interval)
def diagonalType := type_of% (@diagonal)
def rowType := type_of% (@row)
def acrossType := type_of% (@across)
def downType := type_of% (@down)
def IsSObjectType := type_of% (@IsSObject)
def SType := type_of% (@S)
def isWeakType := type_of% (@isWeak)
def wSType := type_of% (@wS)
def IsFlagType := type_of% (@IsFlag)
def FlagType := type_of% (@Flag)
def firstRowType := type_of% (@firstRow)
def projectionType := type_of% (@projection)
def flagQuotients := @FlagQuotients
def FlagQuotientsType := type_of% (@flagQuotients)
def arMapType := type_of% (@arMap)
def restrictType := type_of% (@restrict)
def restrictWeakType := type_of% (@restrictWeak)
def simplicialSType := type_of% (@simplicialS)
def simplicialWeakSType := type_of% (@simplicialWeakS)
def doubleNerveType := type_of% (@doubleNerve)
def zeroFlagType := type_of% (@zeroFlag)
def realizedSType := type_of% (@realizedS)
def realizedBasepointType := type_of% (@realizedBasepoint)
def KSpaceType := type_of% (@KSpace)
def KBasepointType := type_of% (@KBasepoint)
def evalOneType := type_of% (@evalOne)
def normalizedObjType := type_of% (@normalizedObj)
def normalizationIsoType := type_of% (@normalizationIso)
def normalizeZerosType := type_of% (@normalizeZeros)
def mapSStrictType := type_of% (@mapSStrict)
def mapWeakSStrictType := type_of% (@mapWeakSStrict)
def exactWeakSType := type_of% (@exactWeakS)
def exactDoubleNerveType := type_of% (@exactDoubleNerve)
def KMapStrictType := type_of% (@KMapStrict)
def KMapType := type_of% (@KMap)

end DefinitionTypes

end KTheoryFoundations.Waldhausen.SConstructionSpec
