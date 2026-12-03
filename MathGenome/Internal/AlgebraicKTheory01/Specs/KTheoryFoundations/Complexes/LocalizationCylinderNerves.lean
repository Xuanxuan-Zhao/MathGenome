import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Complexes.ComplexCylinderComparison

/-! The one-direction relative grid and its comparison with the weak nerve. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped Simplicial
open KTheoryFoundations.Waldhausen.SConstructionSpec

universe u v u' v'

namespace KTheoryFoundations.Specs.LocalizationCylinderNerves

set_option backward.isDefEq.respectTransparency false

open ComplexCylinder RelativeFlags TopologyModelSpec
open BoundedComplexes
open Waldhausen (WaldhausenStructure)

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

abbrev verticalDegree (n : ℕ) : Fin 1 → ℕ := fun _ => n

abbrev relativeRowCategory (B : ExactStructureData V) (U : ObjectProperty V) (n j : ℕ) :=
  WideSubcategory (arrayIsos B U (verticalDegree n) 0 j)


abbrev Degrees := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ

/-- Keep the flag length and repeat the S-degree as the isomorphism nerve degree. -/
def repeatVertical : Degrees ⥤ Degrees × SimplexCategoryᵒᵖ where
  obj p := (p, p.2)
  map f := (f, f.2)

def nerveOfRows (R : Degrees ⥤ Cat.{v, max u v}) : BisimplicialSet.{max u v} :=
  repeatVertical ⋙ Functor.uncurry.obj (R ⋙ nerveFunctor)

def nerveOfRowsMap {R T : Degrees ⥤ Cat.{v, max u v}} (f : R ⟶ T) :
    nerveOfRows R ⟶ nerveOfRows T :=
  Functor.whiskerLeft repeatVertical (Functor.uncurry.map (Functor.whiskerRight f nerveFunctor))

private def restrictAugmented (B : ExactStructureData V) (U : ObjectProperty V)
    {n n' j j' : ℕ} (β : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (γ : SimplexCategory.mk (j' + 1) ⟶ SimplexCategory.mk (j + 1))
    (hγ : ∀ a, a ≠ 0 → γ.toOrderHom a ≠ 0) :
    relativeRowCategory B U n j ⥤ relativeRowCategory B U n' j' where
  obj X := ⟨⟨(arMap γ).toFunctor ⋙ X.obj.obj ⋙ restrictGrid B (𝟙 _) (fun _ => β), by
    intro p
    exact ⟨exactDiagram_reindex B γ (X.obj.property (reindex (𝟙 _) (fun _ => β) p)).1,
      fun a ha => (X.obj.property (reindex (𝟙 _) (fun _ => β) p)).2 (arMap γ a)
        (hγ a.val.1 ha)⟩⟩⟩
  map f :=
    let G := restrictGrid B (𝟙 (SimplexCategory.mk 0)) (fun _ : Fin 1 => β)
    let a := Functor.whiskerLeft (arMap γ).toFunctor (Functor.whiskerRight f.hom.hom G)
    ⟨⟨a⟩, by
      letI : IsIso f.hom := f.property
      letI : IsIso f.hom.hom := (ObjectProperty.ι _).map_isIso f.hom
      haveI ha : IsIso a := by dsimp [a]; infer_instance
      exact (isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)).1 ha⟩

/-- The isomorphism categories of relative arrays with zero string length. -/
def relativeRows (B : ExactStructureData V) (U : ObjectProperty V) :
    Degrees ⥤ Cat.{v, max u v} where
  obj p := Cat.of (relativeRowCategory B U p.2.unop.len p.1.unop.len)
  map f := (restrictAugmented (j := _) (j' := _) B U f.2.unop
    (augmented f.1.unop) (augmented_preserves_positive _)).toCatHom
  map_id p := by
    change (restrictAugmented (j := p.1.unop.len) (j' := p.1.unop.len) B U
      (𝟙 (unop p.2)) (augmented (𝟙 (unop p.1))) _).toCatHom = _
    simp only [augmented_id]
    rfl
  map_comp f g := by
    rename_i p q t
    change (restrictAugmented (j := p.1.unop.len) (j' := t.1.unop.len) B U
      (g.2.unop ≫ f.2.unop) (augmented (g.1.unop ≫ f.1.unop)) _).toCatHom = _
    simp only [augmented_comp]
    rfl

theorem relativeRows_map (B : ExactStructureData V) (U : ObjectProperty V)
    {p q : Degrees} (f : p ⟶ q) :
    (relativeRows B U).map f =
      (restrictRelativeArrayIsos B U (𝟙 _) (fun _ => f.2.unop) f.1.unop).toCatHom := rfl

/-- The displayed directions are the flag length and the common S- and isomorphism degree. -/
def relativeNerve (B : ExactStructureData V) (U : ObjectProperty V) :
    BisimplicialSet.{max u v} := nerveOfRows (relativeRows B U)

def flagRows (B : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative] :
    Degrees ⥤ Cat.{v, max u v} where
  obj p := Cat.of (HorizontalFlags B w (verticalDegree p.2.unop.len) 0 p.1.unop.len)
  map f := (restrictHorizontalFlags B w (𝟙 _) (fun _ => f.2.unop) f.1.unop).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

open TopologyBisimplicialSpec (transpose)

def weakNerve (B : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative] :
    BisimplicialSet.{max u v} :=
  transpose.obj (Functor.uncurry.obj (noStringsDiagram B w 1 ⋙ nerveFunctor))

def isoRows (B : ExactStructureData V) : Degrees ⥤ Cat.{v, max u v} :=
  CategoryTheory.Prod.snd _ _ ⋙ noStringsDiagram B (MorphismProperty.isomorphisms V) 1

def isoNerve (B : ExactStructureData V) : BisimplicialSet.{max u v} :=
  nerveOfRows (isoRows B)

abbrev diagonalMap {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :=
  bisimplicialDiagonal.map f

theorem isoNerve_diagonal (B : ExactStructureData V) :
    bisimplicialDiagonal.obj (isoNerve B) =
      bisimplicialDiagonal.obj (weakNerve B (MorphismProperty.isomorphisms V)) := rfl

def cylinderNerve (B : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative]
    (cof : Bool) : BisimplicialSet.{max u v} :=
  transpose.obj (horizontalNerve B w cof 1)



/-- Reinterpret an isomorphism string as a string of weak equivalences. -/
def enlarge (B : ExactStructureData V) (W : WaldhausenStructure V) :
    bisimplicialDiagonal.obj (isoNerve B) ⟶
      bisimplicialDiagonal.obj (weakNerve B W.weakEquivalences) :=
  eqToHom (isoNerve_diagonal B) ≫ diagonalMap (transpose.map (Functor.uncurry.map (Functor.whiskerRight
    { app := fun n =>
        ({ obj := fun X => ⟨X.obj⟩
           map := fun f => ⟨f.hom, fun p =>
             ⟨W.isomorphisms_le_weakEquivalences _ (f.property p).1, by simp⟩⟩ } :
          Horizontal B (MorphismProperty.isomorphisms V) false (verticalDegree n.unop.len) 0 ⥤
          Horizontal B W.weakEquivalences false (verticalDegree n.unop.len) 0).toCatHom
      naturality := fun _ _ _ => rfl } nerveFunctor)))

def cylinderInclusion (B : ExactStructureData V) (W : WaldhausenStructure V) :
    cylinderNerve B W.weakEquivalences true ⟶ cylinderNerve B W.weakEquivalences false :=
  transpose.map (horizontalNerveMap B W.weakEquivalences 1)

def constantVertical (B : ExactStructureData V) (W : WaldhausenStructure V) :
    weakNerve B W.weakEquivalences ⟶ cylinderNerve B W.weakEquivalences false :=
  transpose.map (constantStringsNerve B W.weakEquivalences 1)

def gridForget (B : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative]
    (cof : Bool) (n m : ℕ) :
    Horizontal B w cof (verticalDegree n) m ⥤ (GridIndex (verticalDegree n) m ⥤ V) :=
  horizontalForget B w cof _ _ ⋙ (IsVerticalGrid B (verticalDegree n) m).ι

/-- Read the horizontal flags and their vertical isomorphisms as one rectangle. -/
def flagRectangle (B : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative]
    {n m j : ℕ}
    (X : ComposableArrows (HorizontalFlags B w (verticalDegree n) 0 j) m) :
    (Fin (j + 1) × GridIndex (verticalDegree n) m) ⥤ V :=
  let forget : HorizontalFlags B w (verticalDegree n) 0 j ⥤
      Fin (j + 1) ⥤ GridIndex (verticalDegree n) 0 ⥤ V :=
    wideSubcategoryInclusion (MorphismProperty.isomorphisms _) ⋙
      (Functor.whiskeringRight _ _ _).obj (gridForget B w true n 0)
  let diagrams := X ⋙ forget
  let index : (Fin (j + 1) × GridIndex (verticalDegree n) m) ⥤
      Fin (m + 1) × (Fin (j + 1) × GridIndex (verticalDegree n) 0) :=
    { obj := fun p => (p.2.fst, p.1, ⟨0, p.2.snd⟩)
      map := fun f => (homOfLE (leOfHom f.2).1, f.1, homOfLE ⟨le_rfl, (leOfHom f.2).2⟩)
      map_id _ := rfl
      map_comp _ _ := rfl }
  index ⋙ Functor.uncurry.obj
    (diagrams ⋙ (Functor.uncurry :
      (Fin (j + 1) ⥤ GridIndex (verticalDegree n) 0 ⥤ V) ⥤
        (Fin (j + 1) × GridIndex (verticalDegree n) 0 ⥤ V)))

def horizontalRectangle (B : ExactStructureData V) (w : MorphismProperty V) [w.IsMultiplicative]
    (cof : Bool) {n m j : ℕ}
    (X : ComposableArrows (Horizontal B w cof (verticalDegree n) m) j) :
    (Fin (j + 1) × GridIndex (verticalDegree n) m) ⥤ V :=
  Functor.uncurry.obj (X ⋙ gridForget B w cof n m)

def IsRectangleExchange (B : ExactStructureData V) (w : MorphismProperty V)
    [w.IsMultiplicative]
    (e : nerveOfRows (flagRows B w) ≅ cylinderNerve B w true) : Prop :=
  ∀ (p : Degrees) (X : (nerveOfRows (flagRows B w)).obj p),
    horizontalRectangle B w true
      (n := p.2.unop.len) (m := p.2.unop.len) (j := p.1.unop.len) (e.hom.app p X) =
    flagRectangle B w (n := p.2.unop.len) (m := p.2.unop.len) (j := p.1.unop.len) X

/-- The constant flag uses the chosen zero at its horizontal subquotients.
The model retains maps between every pair of comparable entries. -/
def IsConstantFlagMap (B : ExactStructureData V) (U : ObjectProperty V) (zero : V)
    (c : isoRows B ⟶ relativeRows B U) : Prop :=
  ∀ (p : Degrees) (X : (isoRows B).obj p), let Y := (c.app p).toFunctor.obj X
    let active := fun (a : Ar (p.1.unop.len + 1)) => constantActive a
    (∀ a t, (Y.obj.obj.obj a).obj.obj t =
      if active a then X.obj.obj.obj t else zero) ∧
    (∀ a b (f : a ⟶ b) s t (g : s ⟶ t),
      (active a = true → active b = true →
        HEq (((Y.obj.obj.map f).hom.app s) ≫ (Y.obj.obj.obj b).obj.map g)
          (X.obj.obj.map g)) ∧
      (active a = false ∨ active b = false →
        HEq (((Y.obj.obj.map f).hom.app s) ≫ (Y.obj.obj.obj b).obj.map g)
          (0 : (if active a then X.obj.obj.obj s else zero) ⟶
               (if active b then X.obj.obj.obj t else zero)))) ∧
    ∀ (X' : (isoRows B).obj p) (f : X ⟶ X') a t,
      (active a = true →
        HEq ((((c.app p).toFunctor.map f).hom.hom.app a).hom.app t) (f.hom.hom.app t)) ∧
      (active a = false →
        HEq ((((c.app p).toFunctor.map f).hom.hom.app a).hom.app t) (0 : zero ⟶ zero))

/-- A two-step simplicial homotopy has a common initial endpoint. Using the
simplicial cylinders gives strictly commuting comparisons of squares. -/
structure CompatibleHomotopy {X Y : SSet.{u}} (f g : X ⟶ Y) where
  middle : X ⟶ Y
  toFirst : X ⊗ Δ[1] ⟶ Y
  toSecond : X ⊗ Δ[1] ⟶ Y
  first_zero : SSet.ι₀ ≫ toFirst = middle
  second_zero : SSet.ι₀ ≫ toSecond = middle
  first_one : SSet.ι₁ ≫ toFirst = f
  second_one : SSet.ι₁ ≫ toSecond = g
  zero_weak : IsWeakEquivalence (realization.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1])).hom
  one_weak : IsWeakEquivalence (realization.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1])).hom

/-- The maps in the relative comparison and their compatibility at the
isomorphism-nerve corner. -/
structure Comparison (B : ExactStructureData V) (U : ObjectProperty V)
    (W : WaldhausenStructure V) where
  constantRows : isoRows B ⟶ relativeRows B U
  constantRows_spec : IsConstantFlagMap B U W.zero constantRows
  firstRow : relativeRows B U ⟶ flagRows B W.weakEquivalences
  firstRow_spec (p : Degrees) :
    (firstRow.app p).toFunctor ⋙ forgetFlag B W.weakEquivalences
      (verticalDegree p.2.unop.len) 0 p.1.unop.len =
    rowOfArray B U (verticalDegree p.2.unop.len) 0 p.1.unop.len
  firstRow_equivalence (p : Degrees) : (firstRow.app p).toFunctor.IsEquivalence
  exchange : nerveOfRows (flagRows B W.weakEquivalences) ≅
    cylinderNerve B W.weakEquivalences true
  exchange_spec : IsRectangleExchange B W.weakEquivalences exchange
  firstRow_weak :
    IsWeakEquivalence (bisimplicialRealization.map (nerveOfRowsMap firstRow)).hom
  inclusion_weak :
    IsWeakEquivalence (bisimplicialRealization.map (cylinderInclusion B W)).hom
  constantVertical_weak :
    IsWeakEquivalence (bisimplicialRealization.map (constantVertical B W)).hom
  compatibility : CompatibleHomotopy
    (diagonalMap (nerveOfRowsMap constantRows ≫ nerveOfRowsMap firstRow ≫ exchange.hom ≫
      cylinderInclusion B W))
    (enlarge B W ≫ diagonalMap (constantVertical B W))

section Naturality

variable {V' : Type u} [Category.{v} V'] [Preadditive V'] [HasFiniteBiproducts V']
  {B : ExactStructureData V} {B' : ExactStructureData V'}
  {U : ObjectProperty V} {U' : ObjectProperty V'}
  {W : WaldhausenStructure V} {W' : WaldhausenStructure V'}

/-- Entrywise strict exact functors supply the same image of a chosen zero
in both the constant flags and the normalized vertical S-diagrams. -/
structure Entrywise (B : ExactStructureData V) (U : ObjectProperty V)
    (W : WaldhausenStructure V) (B' : ExactStructureData V') (U' : ObjectProperty V')
    (W' : WaldhausenStructure V') where
  functor : V ⥤ V'
  additive : functor.Additive
  conflation : letI := additive
    ∀ ⦃S : ShortComplex V⦄, B.IsConflation S → B'.IsConflation (S.map functor)
  quotient : ∀ ⦃X⦄, U X → U' (functor.obj X)
  weak : ∀ ⦃X Y⦄ (f : X ⟶ Y), W.weakEquivalences f →
    W'.weakEquivalences (functor.map f)
  zero : functor.obj W.zero = W'.zero

variable (F : Entrywise B U W B' U' W')

theorem Entrywise.exactDiagram {n : ℕ} {X : Ar n ⥤ V} (h : IsExactDiagram B X) :
    IsExactDiagram B' (X ⋙ F.functor) := by
  letI := F.additive
  refine ⟨fun i => F.functor.map_isZero (h.1 i), ?_⟩
  intro i j k e d
  obtain ⟨z, hz⟩ := h.2 i j k e d
  exact ⟨(ShortComplex.mk _ _ z |>.map F.functor).zero, F.conflation hz⟩

theorem Entrywise.admissible {X Y : V} {f : X ⟶ Y}
    (hf : ExactStructureData.IsFirstLeg B.IsConflation f) :
    ExactStructureData.IsFirstLeg B'.IsConflation (F.functor.map f) := by
  obtain ⟨Z, g, z, h⟩ := hf
  letI := F.additive
  exact ⟨F.functor.obj Z, F.functor.map g, (ShortComplex.mk f g z |>.map F.functor).zero,
    F.conflation h⟩

def Entrywise.grid {n m : ℕ} :
    VerticalGrid B (verticalDegree n) m ⥤ VerticalGrid B' (verticalDegree n) m where
  obj X := ⟨X.obj ⋙ F.functor,
    fun p k => F.exactDiagram (X.property.1 p k),
    fun p a b h => by
      letI := X.property.2 p a b h
      exact F.functor.map_isIso _⟩
  map f := ⟨Functor.whiskerRight f.hom F.functor⟩

def Entrywise.relative {n j : ℕ} :
    relativeRowCategory B U n j ⥤ relativeRowCategory B' U' n j where
  obj X := ⟨⟨X.obj.obj ⋙ F.grid, fun p =>
    ⟨F.exactDiagram (X.obj.property p).1, fun a ha => F.quotient ((X.obj.property p).2 a ha)⟩⟩⟩
  map f :=
    let G : RelativeArray B U (verticalDegree n) 0 j ⥤
        RelativeArray B' U' (verticalDegree n) 0 j :=
      { obj := fun X => ⟨X.obj ⋙ F.grid, fun p =>
          ⟨F.exactDiagram (X.property p).1, fun a ha => F.quotient ((X.property p).2 a ha)⟩⟩
        map := fun f => ⟨Functor.whiskerRight f.hom F.grid⟩ }
    ⟨G.map f.hom, by
      have := f.property
      exact Functor.map_isIso G f.hom⟩

def Entrywise.relativeRows : relativeRows B U ⟶ relativeRows B' U' where
  app _ := F.relative.toCatHom
  naturality _ _ _ := rfl

def Entrywise.horizontal {w₀ : MorphismProperty V} {w₁ : MorphismProperty V'}
    [w₀.IsMultiplicative] [w₁.IsMultiplicative]
    (hw : ∀ ⦃X Y⦄ (f : X ⟶ Y), w₀ f → w₁ (F.functor.map f))
    (cof : Bool) {n m : ℕ} :
    Horizontal B w₀ cof (verticalDegree n) m ⥤ Horizontal B' w₁ cof (verticalDegree n) m where
  obj X := ⟨F.grid.obj X.obj⟩
  map f := ⟨F.grid.map f.hom, fun p =>
    ⟨hw _ (f.property p).1, fun e => F.admissible ((f.property p).2 e)⟩⟩

def Entrywise.flagRows : flagRows B W.weakEquivalences ⟶ flagRows B' W'.weakEquivalences where
  app p :=
    ({ obj := fun X => ⟨X.obj ⋙ F.horizontal F.weak true⟩
       map := fun f => ⟨Functor.whiskerRight f.hom (F.horizontal F.weak true), by
         have := f.property
         infer_instance⟩ } :
      HorizontalFlags B W.weakEquivalences (verticalDegree p.2.unop.len) 0 p.1.unop.len ⥤
      HorizontalFlags B' W'.weakEquivalences (verticalDegree p.2.unop.len) 0 p.1.unop.len).toCatHom
  naturality _ _ _ := rfl

def Entrywise.cylinder (cof : Bool) :
    cylinderNerve B W.weakEquivalences cof ⟶ cylinderNerve B' W'.weakEquivalences cof :=
  transpose.map (Functor.uncurry.map (Functor.whiskerRight
    { app := fun _ => (F.horizontal F.weak cof).toCatHom
      naturality := fun _ _ _ => rfl } nerveFunctor))

def Entrywise.weakNerve : weakNerve B W.weakEquivalences ⟶ weakNerve B' W'.weakEquivalences :=
  transpose.map (Functor.uncurry.map (Functor.whiskerRight
    { app := fun _ => (F.horizontal F.weak false).toCatHom
      naturality := fun _ _ _ => rfl } nerveFunctor))

def Entrywise.isoRows : isoRows B ⟶ isoRows B' where
  app _ := (F.horizontal (w₀ := MorphismProperty.isomorphisms V)
    (w₁ := MorphismProperty.isomorphisms V') (by
      intro X Y f hf
      letI : IsIso f := hf
      exact F.functor.map_isIso f) false).toCatHom
  naturality _ _ _ := rfl

/-- The same simplicial cylinders give natural homotopies on the two corners.
The inclusion and constant-section squares are required to commute strictly. -/
def Comparison.Natural (P : Comparison B U W) (Q : Comparison B' U' W') : Prop :=
  P.constantRows ≫ F.relativeRows = F.isoRows ≫ Q.constantRows ∧
  P.firstRow ≫ F.flagRows = F.relativeRows ≫ Q.firstRow ∧
  P.exchange.hom ≫ F.cylinder true = nerveOfRowsMap F.flagRows ≫ Q.exchange.hom ∧
  cylinderInclusion B W ≫ F.cylinder false = F.cylinder true ≫ cylinderInclusion B' W' ∧
  constantVertical B W ≫ F.cylinder false = F.weakNerve ≫ constantVertical B' W' ∧
  enlarge B W ≫ diagonalMap F.weakNerve = diagonalMap (nerveOfRowsMap F.isoRows) ≫ enlarge B' W' ∧
  P.compatibility.middle ≫ diagonalMap (F.cylinder false) =
    diagonalMap (nerveOfRowsMap F.isoRows) ≫ Q.compatibility.middle ∧
  P.compatibility.toFirst ≫ diagonalMap (F.cylinder false) =
    (diagonalMap (nerveOfRowsMap F.isoRows) ⊗ₘ 𝟙 (Δ[1] : SSet.{max u v})) ≫
      Q.compatibility.toFirst ∧
  P.compatibility.toSecond ≫ diagonalMap (F.cylinder false) =
    (diagonalMap (nerveOfRowsMap F.isoRows) ⊗ₘ 𝟙 (Δ[1] : SSet.{max u v})) ≫
      Q.compatibility.toSecond

end Naturality

/-- Both bounded categories use ambient quasi-isomorphisms and degreewise
admissible sequences. Their chosen Waldhausen zero is used in the constants. -/
def BoundedComparisonFamily :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : Type u'} [Category.{v'} A] [Abelian A]
    {D : ExactStructureData E} {i : E ⥤ A} (h : Embedding D i) (acyclic : Bool),
    letI := h.additive
    ∀ [HasFiniteBiproducts (Complexes i none acyclic)]
      (B : ExactStructureData (Complexes i none acyclic)), B.IsConflation = conflations D →
      ∀ (W : WaldhausenStructure (Complexes i none acyclic)), W.weakEquivalences = w →
        Comparison B (acyclicObjects i acyclic) W

/-- One family of comparisons works simultaneously for the two bounded categories
and commutes with entrywise maps, including strict normalized inclusions. -/
def NaturalBoundedComparison : Prop :=
  ∃ P : BoundedComparisonFamily.{u,v,u',v'},
    ∀ {E E' : Type u} [Category.{v} E] [Category.{v} E'] [Preadditive E] [Preadditive E']
      [HasFiniteBiproducts E] [HasFiniteBiproducts E']
      {A A' : Type u'} [Category.{v'} A] [Category.{v'} A'] [Abelian A] [Abelian A']
      {D : ExactStructureData E} {D' : ExactStructureData E'}
      {i : E ⥤ A} {i' : E' ⥤ A'}
      (h : Embedding D i) (h' : Embedding D' i') (a a' : Bool),
      letI := h.additive
      letI := h'.additive
      ∀ [HasFiniteBiproducts (Complexes i none a)] [HasFiniteBiproducts (Complexes i' none a')]
        (B : ExactStructureData (Complexes i none a)) (B' : ExactStructureData (Complexes i' none a'))
        (hB : B.IsConflation = conflations D) (hB' : B'.IsConflation = conflations D')
        (W : WaldhausenStructure (Complexes i none a))
        (W' : WaldhausenStructure (Complexes i' none a'))
        (hW : W.weakEquivalences = w) (hW' : W'.weakEquivalences = w)
        (F : Entrywise B (acyclicObjects i a) W B' (acyclicObjects i' a') W'),
        Comparison.Natural F (P h a B hB W hW) (P h' a' B' hB' W' hW')

set_option linter.checkUnivs false in
def relativeNerveType := type_of% (@relativeNerve)

end KTheoryFoundations.Specs.LocalizationCylinderNerves
