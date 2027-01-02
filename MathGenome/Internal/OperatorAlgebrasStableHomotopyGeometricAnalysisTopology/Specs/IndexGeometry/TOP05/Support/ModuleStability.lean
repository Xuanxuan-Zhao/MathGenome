import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Telescope
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Adjunction.Additive

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonObj
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.ModuleStabilitySpec
open TelescopeSpec TriangleSpec ConvolutionSpec OrthogonalComparison LevelSpec
universe u v w
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type v} [Category.{w} C] [Preadditive C]
def diff (D : J.{u} ⥤ C) (Y : C) : (∀ i, D.obj i ⟶ Y) →+ (∀ i, D.obj i ⟶ Y) where
  toFun f i := f i - D.map (step i) ≫ f (next i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Preadditive.comp_add]; abel

def exactTel (B : C ⥤ C) {D : J.{u} ⥤ C} (c : Cocone D) : Prop :=
  ∀ Y : C, ∃ l : (∀ i, D.obj i ⟶ B.obj Y) →+ (c.pt ⟶ Y),
    Function.Exact (diff D (B.obj Y)) l ∧
    Function.Exact l (fun f i => c.ι.app i ≫ f) ∧
    Function.Exact (fun (f : c.pt ⟶ Y) i => c.ι.app i ≫ f) (diff D Y)

def adjacent {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∀ T : C, Function.Exact (fun a : Z ⟶ T => g ≫ a) (fun b : Y ⟶ T => f ≫ b) ∧
    Function.Exact (fun a : T ⟶ X => a ≫ f) (fun b : T ⟶ Y => b ≫ g)

def triangle (S : C ⥤ C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (d : Z ⟶ S.obj X) :=
  adjacent f g ∧ adjacent g d ∧ adjacent d (S.map f)

def conePair {X Y Z : H.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ (A B : ConvenientSpectrum.{u}) (i : A ⟶ B)
    (a : X ≅ L.obj A) (b : Y ≅ L.obj B) (c : Z ≅ L.obj (convenientMappingCofiber i)),
    f ≫ b.hom = a.hom ≫ L.map i ∧ g ≫ c.hom = b.hom ≫ L.map (convenientCofiberInclusion i)

def coneTriangle (T : H.{u} ⥤ H.{u}) (σ : suspensionFunctor ⋙ L ≅ L ⋙ T)
    {X Y Z : H.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (d : Z ⟶ T.obj X) : Prop :=
  ∃ (A B : ConvenientSpectrum.{u}) (i : A ⟶ B)
    (a : X ≅ L.obj A) (b : Y ≅ L.obj B) (c : Z ≅ L.obj (convenientMappingCofiber i)),
    f ≫ b.hom = a.hom ≫ L.map i ∧ g ≫ c.hom = b.hom ≫ L.map (convenientCofiberInclusion i) ∧
    d ≫ T.map a.hom = c.hom ≫ L.map (convenientBoundary i) ≫ σ.hom.app A

variable [Preadditive H.{u}]
def telescopes (V : C ⥤ H.{u}) (S : ℤ → (C ≌ C)) : Prop :=
  ∀ D : J.{u} ⥤ C, ∃ c : Cocone D, exactTel (S 1).inverse c ∧
    Tel _ (V.mapCocone c) ∧ ∀ n, Tel _ (((S n).functor ⋙ V).mapCocone c)
end

abbrev U (A : Sp.{u}) [MonoidalCategory Sp.{u}] [MonObj A] := Mod.forget (D := Sp) A
abbrev W (A : Sp.{u}) [MonoidalCategory Sp.{u}] [MonObj A] :=
  orthWeak.inverseImage (U A)
abbrev underlying := OrthogonalSpec.restriction.{u} ⋙ L

section
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}] (A : Sp.{u}) [MonObj A]
  [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]

/-- Universal balanced quotient with the induced left action and symmetry. -/
structure Relative where
  unit : Mod.regular A ≅ 𝟙_ (CategoryTheory.Mod Sp A)
  q : ∀ X Y : CategoryTheory.Mod Sp A, X.X ⊗ Y.X ⟶ (X ⊗ Y).X
  balanced : ∀ (X Y : CategoryTheory.Mod Sp A), ((β_ X.X A).hom ≫ γ[A,X.X]) ▷ Y.X ≫ q X Y =
    (α_ X.X A Y.X).hom ≫ X.X ◁ γ[A,Y.X] ≫ q X Y
  universal : ∀ (X Y : CategoryTheory.Mod Sp A) Z (g : X.X ⊗ Y.X ⟶ Z),
    ((β_ X.X A).hom ≫ γ[A,X.X]) ▷ Y.X ≫ g =
      (α_ X.X A Y.X).hom ≫ X.X ◁ γ[A,Y.X] ≫ g → ∃! f, q X Y ≫ f = g
  linear : ∀ (X Y : CategoryTheory.Mod Sp A), A ◁ q X Y ≫ γ[A,(X ⊗ Y).X] =
    (α_ A X.X Y.X).inv ≫ γ[A,X.X] ▷ Y.X ≫ q X Y
  natural : ∀ {X Y Z T : CategoryTheory.Mod Sp A} (f : X ⟶ Y) (g : Z ⟶ T),
    q X Z ≫ (f ⊗ₘ g).hom = (f.hom ⊗ₘ g.hom) ≫ q Y T
  symmetry : ∀ (X Y : CategoryTheory.Mod Sp A), q X Y ≫ (β_ X Y).hom.hom = (β_ X.X Y.X).hom ≫ q Y X
  left : ∀ X, q (Mod.regular A) X ≫ (unit.hom ▷ X ≫ (λ_ X).hom).hom = γ[A,X.X]
  assoc : ∀ (X Y Z : CategoryTheory.Mod Sp A), q X Y ▷ Z.X ≫ q (X ⊗ Y) Z ≫ (α_ X Y Z).hom.hom =
    (α_ X.X Y.X Z.X).hom ≫ X.X ◁ q Y Z ≫ q X (Y ⊗ Z)
end

abbrev sphere (s : ConvenientSpectrum.{u}) (n : ℤ) := L.obj (convenientShift n s)
abbrev R (A : Sp.{u}) [MonoidalCategory Sp.{u}] [MonObj A] := (W A).Q.obj (Mod.regular A)

section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
  [(cofibrantObjects Sp.{u}).IsMonoidal]
  (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
  [MonoidalCategory (W A).Localization] [SymmetricCategory (W A).Localization]
  [Preadditive (W A).Localization] [Preadditive H.{u}]
  (F : H.{u} ⥤ (W A).Localization) (V : (W A).Localization ⥤ H.{u})
  (adj : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)
  (s : ConvenientSpectrum.{u})

/-- The left action is derived from the strict action even if A is not cofibrant.
The two inputs to the strict action are resolved separately. -/
structure Action [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
    [(CofibrantObject.ι ⋙ underlying.{u}).Braided] [F.Braided] where
  unit : R A ≅ 𝟙_ (W A).Localization
  prod : ∀ i j : ℤ, sphere s (i+j) ≅ sphere s i ⊗ sphere s j
  sign : ∀ i j, (prod i j).hom ≫ (β_ (sphere s i) (sphere s j)).hom =
    (if Even (i*j) then (1 : ℤ) else -1) •
      (eqToHom (congrArg (sphere s) (add_comm i j)) ≫ (prod j i).hom)
  act : ∀ M, V.obj (R A) ⊗ V.obj M ⟶ V.obj M
  strict : ∀ (M : CategoryTheory.Mod Sp A) (X Y : CofibrantObject Sp)
    (a : X.obj ⟶ A) (b : Y.obj ⟶ M.X),
    ((underlying.map a ≫ v.inv.app (Mod.regular A)) ⊗ₘ (underlying.map b ≫ v.inv.app M)) ≫
      act ((W A).Q.obj M) ≫ v.hom.app M =
    (Functor.Monoidal.μIso (CofibrantObject.ι ⋙ underlying) X Y).hom ≫
      underlying.map ((a ⊗ₘ b) ≫ γ[A,M.X])
  associative : ∀ i j k, (prod (i+j) k).hom ≫ (prod i j).hom ▷ sphere s k ≫ (α_ _ _ _).hom =
    eqToHom (congrArg (sphere s) (add_assoc i j k)) ≫ (prod i (j+k)).hom ≫ sphere s i ◁ (prod j k).hom
  multiplication : ∀ (i j : ℤ) (M : (W A).Localization)
    (x : F.obj (sphere s i) ⟶ R A) (y : F.obj (sphere s j) ⟶ M),
    adj.homEquiv _ M (F.map (prod i j).hom ≫ (Functor.Monoidal.μIso F _ _).inv ≫ (x ⊗ₘ y) ≫ unit.hom ▷ M ≫ (λ_ M).hom) =
      (prod i j).hom ≫ (adj.homEquiv _ _ x ⊗ₘ adj.homEquiv _ _ y) ≫ act M

/-- The localization triangles include all strict homotopy cofiber models
and every localized arrow admits such a model up to isomorphism. -/
structure Stable where
  sphere_eq : s.obj = sphereSpectrum
  additive : V.Additive
  shifts : ℤ → ((W A).Localization ≌ (W A).Localization)
  shift_add : ∀ n, (shifts n).functor.Additive
  zero : (shifts 0).functor ≅ 𝟭 _
  compose : ∀ i j, (shifts (i+j)).functor ≅ (shifts i).functor ⋙ (shifts j).functor
  free : ∀ n, F.obj (sphere s n) ≅ (shifts n).functor.obj (R A)
  tensor : ∀ n, (shifts n).functor ≅ tensorLeft (F.obj (sphere s n))
  baseShift : ℤ → (H.{u} ≌ H.{u})
  baseObj : ∀ n E, (baseShift n).functor.obj (L.obj E) ≅ L.obj (convenientShift n E)
  suspend : suspensionFunctor ⋙ L ≅ L ⋙ (baseShift 1).functor
  commutes : ∀ n, (shifts n).functor ⋙ V ≅ V ⋙ (baseShift n).functor
  cofibers : ∀ {X Y Z : CategoryTheory.Mod Sp A} (f : X ⟶ Y) (g : Y ⟶ Z),
    SmashSpec.cofiber f g →
    ∃ d, triangle (shifts 1).functor ((W A).Q.map f) ((W A).Q.map g) d ∧
      coneTriangle (baseShift 1).functor suspend (V.map ((W A).Q.map f)) (V.map ((W A).Q.map g))
        (V.map d ≫ (commutes 1).hom.app _)
  models : ∀ {X Y : (W A).Localization} (f : X ⟶ Y),
    ∃ (B C D : CategoryTheory.Mod Sp A) (i : B ⟶ C) (q : C ⟶ D)
      (a : X ≅ (W A).Q.obj B) (b : Y ≅ (W A).Q.obj C),
      SmashSpec.cofiber i q ∧ f ≫ b.hom = a.hom ≫ (W A).Q.map i
  telescope : telescopes V shifts
  homotopy : ∀ j, ∃ P : H.{u} ⥤ AddCommGrpCat.{u},
    Nonempty (L ⋙ P ≅ Sequential.stableGroupFunctor j) ∧
    ∃ e : ∀ E, (sphere s j ⟶ E) ≃+ P.obj E,
      ∀ {E E'} (f : E ⟶ E') x, e E' (x ≫ f) = P.map f (e E x)
  action : ∃ (_ : MonoidalCategory H.{u}) (_ : SymmetricCategory H.{u})
    (_ : (CofibrantObject.ι ⋙ underlying.{u}).Braided) (_ : F.Braided), Nonempty (Action A F V adj v s)
end

open scoped OnePoint
def Expected.stable : Prop :=
  ∀ [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (d : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y))
    (s₀ : ∀ n, OrthogonalSpec.homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n),
    (∀ n, s₀ n ⟨∞⟩ = ((𝟙_ Sp.{u}).val.level n).point) →
    (∀ m n (j : OrthogonalSpec.J m n) k, (𝟙_ Sp.{u}).val.act j (s₀ m ⟨k⟩) =
      s₀ n ⟨OrthogonalSpec.compose j k⟩) →
    (∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g)) →
    weakEquivalences Sp.{u} = orthWeak → cofibrations Sp.{u} = cof orth →
    ∀ (A : Sp.{u}) [MonObj A] [IsCommMonObj A] [ModelCategory (CategoryTheory.Mod Sp A)],
    (∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom) →
    (∀ {X Y : CategoryTheory.Mod Sp A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom) →
    ∀ [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]
      [(cofibrantObjects (CategoryTheory.Mod Sp A)).IsMonoidal],
    Nonempty (Relative A) →
    ∀ [MonoidalCategory (W A).Localization] [SymmetricCategory (W A).Localization]
      [(CofibrantObject.ι ⋙ (W A).Q).Braided]
      (F : H.{u} ⥤ (W A).Localization) (V : (W A).Localization ⥤ H.{u})
      (adj : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying),
    ∃ (_ : Preadditive (W A).Localization) (_ : Preadditive H.{u})
      (s : ConvenientSpectrum.{u}), Nonempty (Stable A F V adj v s)
end IndexGeometry.TOP05.ModuleStabilitySpec
