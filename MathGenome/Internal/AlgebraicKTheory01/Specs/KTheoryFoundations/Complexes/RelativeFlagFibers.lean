import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.RelativeFlags
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Realization

/-! The iterated vertical spaces and homotopy fibers of the relative flag diagram. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology ZeroObject

universe u

namespace KTheoryFoundations.Specs.RelativeFlagFibers

open _root_.KTheoryFoundations.Waldhausen (WaldhausenStructure)
open _root_.KTheoryFoundations.Waldhausen.SConstructionSpec
open _root_.KTheoryFoundations.Waldhausen.RelativeCofibrationSpec (IsRelativeStructure)
open _root_.KTheoryFoundations.TopologyModelSpec
open RelativeFlags (Relative Quotient ExtensionClosed)

local notation "Exact" => _root_.Specs.KTheoryFoundations.Waldhausen.isExact

/-- Small Waldhausen categories with strictly zero-preserving exact functors. -/
structure WaldhausenCat where
  carrier : Type u
  category : Category.{u} carrier
  structureData : WaldhausenStructure carrier

attribute [instance] WaldhausenCat.category

abbrev WaldhausenCat.of {C : Type u} [Category.{u} C] (W : WaldhausenStructure C) :
    WaldhausenCat.{u} := ⟨C, inferInstance, W⟩

/-- The functor is strict only on the chosen zero object. -/
def Strict (X Y : WaldhausenCat.{u}) (F : X.carrier ⥤ Y.carrier) : Prop :=
  Exact X.structureData Y.structureData F ∧ F.obj X.structureData.zero = Y.structureData.zero

instance : Category.{u} WaldhausenCat.{u} where
  Hom X Y := {F : X.carrier ⥤ Y.carrier // Strict X Y F}
  id X := ⟨𝟭 _, ⟨X.structureData.zeroIsZero, fun {_ _} _ h => h, fun {_ _} _ h => h, fun {_ _ _ _ _ _ _ _} _ h => h⟩, rfl⟩
  comp f g := ⟨f.val ⋙ g.val, exactComposite f.property.1 g.property.1,
    (congrArg g.val.obj f.property.2).trans g.property.2⟩
  id_comp _ := Subtype.ext (by rfl)
  comp_id _ := Subtype.ext (by rfl)
  assoc _ _ _ := Subtype.ext (by rfl)

def forgetWaldhausen : WaldhausenCat.{u} ⥤ Cat.{u, u} where
  obj X := Cat.of X.carrier
  map f := f.val.toCatHom

def weakCategory : WaldhausenCat.{u} ⥤ Cat.{u, u} where
  obj X := Cat.of (WideSubcategory X.structureData.weakEquivalences)
  map {X Y} f := (show WideSubcategory X.structureData.weakEquivalences ⥤
      WideSubcategory Y.structureData.weakEquivalences from
    { obj := fun A => ⟨f.val.obj A.obj⟩
      map := fun g => ⟨f.val.map g.hom, f.property.1.2.2.1 _ g.property⟩
      map_id := fun A => WideSubcategory.hom_ext _ (f.val.map_id A.obj)
      map_comp := fun g h => WideSubcategory.hom_ext _ (f.val.map_comp g.hom h.hom) }).toCatHom

/-- The structure on each (S_n) uses relative cofibrations. The two exactness
fields certify the usual restriction and postcomposition functors. -/
structure VerticalConstruction where
  stage : ∀ (X : WaldhausenCat.{u}) (n : ℕ), WaldhausenStructure (S X.structureData n)
  relative : ∀ X n, IsRelativeStructure X.structureData n (stage X n)
  restrictExact : ∀ (X : WaldhausenCat.{u}) {m n : SimplexCategory} (α : m ⟶ n),
    Exact (stage X n.len) (stage X m.len) (restrict X.structureData α)
  mapExact : ∀ {X Y : WaldhausenCat.{u}} (f : X ⟶ Y) (n : ℕ),
    Exact (stage X n) (stage Y n)
      (mapSStrict X.structureData Y.structureData f.val f.property.1 f.property.2 n)

def VerticalConstruction.simplicial (L : VerticalConstruction.{u}) :
    WaldhausenCat.{u} ⥤ (SimplexCategoryᵒᵖ ⥤ WaldhausenCat.{u}) where
  obj X :=
    { obj := fun n => WaldhausenCat.of (L.stage X n.unop.len)
      map := fun {m n} α => ⟨restrict X.structureData α.unop, L.restrictExact X α.unop, by
        change (restrict X.structureData α.unop).obj (L.stage X m.unop.len).zero = _
        rw [(L.relative X m.unop.len).1, (L.relative X n.unop.len).1]
        rfl⟩
      map_id := fun _ => Subtype.ext (by rfl)
      map_comp := fun _ _ => Subtype.ext (by rfl) }
  map {X Y} f :=
    { app := fun n => ⟨mapSStrict X.structureData Y.structureData f.val f.property.1
        f.property.2 n.unop.len, L.mapExact f n.unop.len, by
          change (mapSStrict X.structureData Y.structureData f.val f.property.1 f.property.2 n.unop.len).obj (L.stage X n.unop.len).zero = _
          rw [(L.relative X n.unop.len).1, (L.relative Y n.unop.len).1]
          exact strictMap_zeroFlag _ _ _ f.property.1 f.property.2 _⟩
      naturality := fun _ _ _ => Subtype.ext (by rfl) }
  map_id _ := NatTrans.ext (funext fun _ => Subtype.ext (by rfl))
  map_comp _ _ := NatTrans.ext (funext fun _ => Subtype.ext (by rfl))

/-- Diagonal of the nerve and the indicated number of (S)-directions. -/
def VerticalConstruction.nerve (L : VerticalConstruction.{u}) (k : ℕ) :
    WaldhausenCat.{u} ⥤ SSet.{u} :=
  match k with
  | 0 => weakCategory ⋙ nerveFunctor
  | k + 1 => L.simplicial ⋙ (Functor.whiskeringRight _ _ _).obj (L.nerve k) ⋙
      Functor.uncurry ⋙ bisimplicialDiagonal

def VerticalConstruction.space (L : VerticalConstruction.{u}) (k : ℕ) :
    WaldhausenCat.{u} ⥤ TopCat.{u} :=
  L.nerve k ⋙ realization

/-- The all-zero vertex of the iterated (S)-construction. -/
def VerticalConstruction.zeroVertex (L : VerticalConstruction.{u}) :
    (k : ℕ) → (X : WaldhausenCat.{u}) → (L.nerve k).obj X _⦋0⦌
  | 0, X => ComposableArrows.mk₀ (⟨X.structureData.zero⟩ : WideSubcategory X.structureData.weakEquivalences)
  | k + 1, X => L.zeroVertex k ((L.simplicial.obj X).obj (op ⦋0⦌))

def VerticalConstruction.basepoint (L : VerticalConstruction.{u}) (k : ℕ)
    (X : WaldhausenCat.{u}) : (L.space k).obj X :=
  vertex (L.zeroVertex k X)

section
variable {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]

/-- The ambient exact-category Waldhausen structure. -/
def AmbientModel (A : ExactStructureData V) (W : WaldhausenStructure V) : Prop :=
  W.zero = 0 ∧ W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg A.IsConflation f) ∧
    W.weakEquivalences = MorphismProperty.isomorphisms V

/-- The pointwise Waldhausen structure on an exact diagram category. -/
def DiagramModel (A : ExactStructureData V) {J : Type} [Category J]
    {P : ObjectProperty (J ⥤ V)} (W : WaldhausenStructure P.FullSubcategory) : Prop :=
  W.zero.obj = (Functor.const J).obj (0 : V) ∧
    W.cofibrations = (fun _ _ f => ExactStructureData.IsFirstLeg
      (RelativeFlags.PointwiseConflation A) f) ∧
    W.weakEquivalences = MorphismProperty.isomorphisms _

/-- The simplicial Waldhausen models for the categories of relative flags and
of quotient flags, using the exact structures on every interval. -/
structure RelativeModels (A : ExactStructureData V) (U : ObjectProperty V) where
  ambient : WaldhausenStructure V
  source : ∀ n, WaldhausenStructure (Relative A U n)
  target : ∀ n, WaldhausenStructure (Quotient A U n)
  ambient_model : AmbientModel A ambient
  source_model : ∀ n, DiagramModel A (source n)
  target_model : ∀ n, DiagramModel A (target n)
  eval_strict : ∀ n, Strict (WaldhausenCat.of (source n)) (WaldhausenCat.of ambient)
    (RelativeFlags.evaluate A U n)
  quotient_strict : ∀ n, Strict (WaldhausenCat.of (source n)) (WaldhausenCat.of (target n))
    (RelativeFlags.quotient A U n)
  initialZero_strict : ∀ n, Strict (WaldhausenCat.of (target n)) (WaldhausenCat.of (source n))
    (RelativeFlags.initialZero A U n)
  source_restrict : ∀ {m n : SimplexCategory} (α : m ⟶ n),
    Strict (WaldhausenCat.of (source n.len)) (WaldhausenCat.of (source m.len))
      (RelativeFlags.restrict A U α)
  target_restrict : ∀ {m n : SimplexCategory} (α : m ⟶ n),
    Strict (WaldhausenCat.of (target n.len)) (WaldhausenCat.of (target m.len))
      (RelativeFlags.restrictQuotient A U α)
  constantFlag : ∀ n, WaldhausenCat.of ambient ⟶ WaldhausenCat.of (source n)
  constant_diagram : ∀ n, (constantFlag n).val ⋙
    (show ObjectProperty (Ar (n + 1) ⥤ V) from RelativeFlags.IsRelativeDiagram A U).ι =
      RelativeFlags.constantDiagram n
  constant_restrict : ∀ {m n : SimplexCategory} (α : m ⟶ n),
    (constantFlag n.len).val ⋙ RelativeFlags.restrict A U α = (constantFlag m.len).val
  constant_quotient : ∀ n, (constantFlag n).val ⋙ RelativeFlags.quotient A U n =
    (Functor.const V).obj (target n).zero

variable {A : ExactStructureData V} {U : ObjectProperty V} (M : RelativeModels A U)

def RelativeModels.relative : SimplexCategoryᵒᵖ ⥤ WaldhausenCat.{u} where
  obj n := WaldhausenCat.of (M.source n.unop.len)
  map α := ⟨RelativeFlags.restrict A U α.unop, M.source_restrict α.unop⟩
  map_id n := Subtype.ext (congrArg Cat.Hom.toFunctor ((RelativeFlags.simplicialRelative A U).map_id n))
  map_comp α β := Subtype.ext (congrArg Cat.Hom.toFunctor ((RelativeFlags.simplicialRelative A U).map_comp α β))

def RelativeModels.quotients : SimplexCategoryᵒᵖ ⥤ WaldhausenCat.{u} where
  obj n := WaldhausenCat.of (M.target n.unop.len)
  map α := ⟨RelativeFlags.restrictQuotient A U α.unop, M.target_restrict α.unop⟩
  map_id _ := Subtype.ext (by rfl)
  map_comp _ _ := Subtype.ext (by rfl)

def RelativeModels.projection : M.relative ⟶ M.quotients where
  app n := ⟨RelativeFlags.quotient A U n.unop.len, M.quotient_strict n.unop.len⟩
  naturality _ _ _ := Subtype.ext (by rfl)

def RelativeModels.constants : (Functor.const SimplexCategoryᵒᵖ).obj
    (WaldhausenCat.of M.ambient) ⟶ M.relative where
  app n := M.constantFlag n.unop.len
  naturality _ _ α := Subtype.ext (M.constant_restrict α.unop).symm

def RelativeModels.evaluation (n : SimplexCategoryᵒᵖ) :
    M.relative.obj n ⟶ WaldhausenCat.of M.ambient :=
  ⟨RelativeFlags.evaluate A U n.unop.len, M.eval_strict n.unop.len⟩

def RelativeModels.sectionFlag (n : SimplexCategoryᵒᵖ) :
    M.quotients.obj n ⟶ M.relative.obj n :=
  ⟨RelativeFlags.initialZero A U n.unop.len, M.initialZero_strict n.unop.len⟩

/-- An inverse induced by the coproduct of the constant and initial-zero flags.
The two projections identify the product-category space with the actual product. -/
def VerticalProduct (L : VerticalConstruction.{u}) (k : ℕ) (n : SimplexCategoryᵒᵖ) : Prop :=
  let X := WaldhausenCat.of M.ambient
  let Q := M.quotients.obj n
  let R := M.relative.obj n
  let T := L.space k
  ∃ (W : WaldhausenStructure (V × Quotient A U n.unop.len)),
    let P := WaldhausenCat.of W
    ∃ (fst : P ⟶ X) (snd : P ⟶ Q) (split : P ⟶ R),
      fst.val = CategoryTheory.Prod.fst _ _ ∧ snd.val = CategoryTheory.Prod.snd _ _ ∧
      (∀ ⦃A B⦄ (f : A ⟶ B), W.cofibrations f ↔
        M.ambient.cofibrations f.1 ∧ (M.target n.unop.len).cofibrations f.2) ∧
      W.weakEquivalences = MorphismProperty.isomorphisms _ ∧
      (∃ (ι₁ : fst.val ⋙ (M.constants.app n).val ⟶ split.val)
        (ι₂ : snd.val ⋙ (M.sectionFlag n).val ⟶ split.val),
        ∀ p, Nonempty (IsColimit (BinaryCofan.mk (ι₁.app p) (ι₂.app p)))) ∧
      ∃ e : T.obj P ≃ₜ compactlyGeneratedProduct (T.obj X) (T.obj Q),
        (∀ x, e x = (T.map fst x, T.map snd x)) ∧
        ∃ g : C(T.obj R, compactlyGeneratedProduct (T.obj X) (T.obj Q)),
          (∀ x, g x = (T.map (M.evaluation n) x, T.map (M.projection.app n) x)) ∧
          IsWeakEquivalence g ∧
          let s := (T.map split).hom.comp ⟨e.symm, e.symm.continuous⟩
          (s.comp g).Homotopic (ContinuousMap.id _) ∧
            (g.comp s).Homotopic (ContinuousMap.id _)

def VerticalFibers (L : VerticalConstruction.{u}) (k : ℕ) : Prop :=
  let T := L.space k
  ∃ c : ∀ n, C(T.obj (WaldhausenCat.of M.ambient),
      HomotopyFiber (T.map (M.projection.app n)).hom (L.basepoint k (M.quotients.obj n))),
    (∀ n x, (c n x).val.1 = T.map (M.constants.app n) x ∧
      (c n x).val.2 = ContinuousMap.const _ (L.basepoint k (M.quotients.obj n))) ∧
    (∀ n, PathConnectedSpace (T.obj (M.quotients.obj n)) ∧ IsWeakEquivalence (c n)) ∧
    ∀ {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n),
      ∃ h : (T.map (M.quotients.map α)).hom.comp (T.map (M.projection.app m)).hom =
          (T.map (M.projection.app n)).hom.comp (T.map (M.relative.map α)).hom,
        (∀ y, IsWeakEquivalence
          (fiberMap (T.map (M.relative.map α)).hom (T.map (M.quotients.map α)).hom h y)) ∧
        ∃ _z : T.map (M.quotients.map α) (L.basepoint k (M.quotients.obj m)) =
            L.basepoint k (M.quotients.obj n),
          ∀ x, HEq (fiberMap (T.map (M.relative.map α)).hom (T.map (M.quotients.map α)).hom
            h (L.basepoint k (M.quotients.obj m)) (c m x)) (c n x)

/-- Comparison with the chosen-diagonal model of (S_j U), using the actual
quotient intervals and the inherited exact structure on (U). -/
def StandardQuotientSpaces (L : VerticalConstruction.{u}) : Prop :=
  ∃ h : HasFiniteBiproducts U.FullSubcategory, letI := h
  ∃ (E : ExactStructureData U.FullSubcategory) (W : WaldhausenStructure U.FullSubcategory)
    (q : RelativeFlags.simplicialQuotient A U ⟶ simplicialS W),
    (∀ S, E.IsConflation S ↔ A.IsConflation (S.map U.ι)) ∧
    AmbientModel E W ∧
    (∀ n, (q.app n).toFunctor.IsEquivalence) ∧
    (∀ (n : SimplexCategoryᵒᵖ) (X : (RelativeFlags.simplicialQuotient A U).obj n),
      Nonempty (((RelativeFlags.liftQuotient A U n.unop.len).obj X) ≅
        ((q.app n).toFunctor.obj X).obj)) ∧
    ∀ n, ∃ f : M.quotients.obj n ⟶ (L.simplicial.obj (WaldhausenCat.of W)).obj n,
      f.val = (q.app n).toFunctor ∧
        ∀ k : ℕ, IsWeakEquivalence ((L.space (k + 1)).map f).hom

end

/-- Relative flag additivity in every positive vertical degree and the
homotopy-cartesian transition squares, with the specified constant-flag fiber. -/
def Statement : Prop :=
  ∀ {V : Type u} [Category.{u} V] [Preadditive V] [HasFiniteBiproducts V]
    (A : ExactStructureData V) (U : ObjectProperty V), ExtensionClosed A U →
    (∃ Z, U Z ∧ IsZero Z) →
    ∃ (L : VerticalConstruction.{u}) (M : RelativeModels A U),
      StandardQuotientSpaces M L ∧
      ∀ k : ℕ, (∀ n, VerticalProduct M L (k + 1) n) ∧ VerticalFibers M L (k + 1)

end KTheoryFoundations.Specs.RelativeFlagFibers
