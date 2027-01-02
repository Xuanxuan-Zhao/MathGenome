import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ModuleStability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Localization

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonObj
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.StructuredInversionSpec
open TelescopeSpec TriangleSpec ConvolutionSpec OrthogonalComparison LevelSpec ModuleStabilitySpec
universe u v w
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type v} [Category.{w} C]
def stage (T : C ⥤ C) (M : C) : ℕ → C
  | 0 => M
  | n+1 => T.obj (stage T M n)

def tower {T : C ⥤ C} (z : 𝟭 C ⟶ T) (M : C) : J.{u} ⥤ C :=
  LocalizationSpec.down ⋙ Functor.ofSequence (X := stage T M) (fun n => z.app (stage T M n))

variable [Preadditive C] [Preadditive H.{u}]
/-- General telescope lemma supplied by the parent, independent of algebra structure. -/
def inversion (V : C ⥤ H.{u}) : Prop :=
  ∀ (T B : C ⥤ C) [T.Full] [T.Faithful] (z : 𝟭 C ⟶ T),
    (∀ M, T.map (z.app M) = z.app (T.obj M)) →
    (∀ Y, IsIso (z.app Y) → IsIso (z.app (B.obj Y))) →
    ∀ (M : C) (c : Cocone (tower.{u} z M)), exactTel B c →
      Tel _ (V.mapCocone c) → Tel _ ((T ⋙ V).mapCocone c) →
      IsIso (z.app c.pt) ∧
      (∀ Y, IsIso (z.app Y) → Function.Bijective (fun f : c.pt ⟶ Y => c.ι.app ⟨0⟩ ≫ f)) ∧
      ∀ j : ℤ, ∃ P : H.{u} ⥤ AddCommGrpCat.{u},
        Nonempty (L ⋙ P ≅ Sequential.stableGroupFunctor j) ∧
        Nonempty (IsColimit ((V ⋙ P).mapCocone c))

variable [MonoidalCategory C] [SymmetricCategory C] {D : C} (x : D ⟶ 𝟙_ C)
def scalar (M : C) := x ▷ M ≫ (λ_ M).hom
def Local (M : C) := IsIso (scalar x M)
def insert {B : C} (i : 𝟙_ C ⟶ B) (M : C) := (λ_ M).inv ≫ i ▷ M

/-- Relative symmetric monoidal model. The same cofibrant tensor and unit are used
with a second marking. E and e give a relative deformation onto the full subcategory
of local modules with its original marking, before ordinary localization. -/
structure Presentation {K : Type*} [Category* K] [MonoidalCategory K] [SymmetricCategory K]
    (Q : K ⥤ C) {B : C} (i : 𝟙_ C ⟶ B) where
  marked : MorphismProperty K
  test : ∀ {X Y : K} (f : X ⟶ Y), marked f ↔ IsIso (B ◁ Q.map f)
  extendsWeak : ∀ {X Y : K} (f : X ⟶ Y), IsIso (Q.map f) → marked f
  tensor : ∀ {X Y Z T : K} (f : X ⟶ Y) (g : Z ⟶ T), marked f → marked g → marked (f ⊗ₘ g)
  E : K ⥤ K
  e : 𝟭 K ⟶ E
  compare : E ⋙ Q ≅ Q ⋙ tensorLeft B
  compat : ∀ X, Q.map (e.app X) ≫ compare.hom.app X = insert i (Q.obj X)
  lands : ∀ X, Local x (Q.obj (E.obj X))
  sends : ∀ {X Y : K} (f : X ⟶ Y), marked f → IsIso (Q.map (E.map f))
  retracts : ∀ X, marked (e.app X)
  fixes : ∀ X, Local x (Q.obj X) → IsIso (Q.map (e.app X))

structure Smashing {B : C} (i : 𝟙_ C ⟶ B) : Prop where
  lands : ∀ M, Local x (B ⊗ M)
  universal : ∀ M Y, Local x Y → Function.Bijective (fun f : B ⊗ M ⟶ Y => insert i M ≫ f)
  action : ∀ M, Local x M → IsIso (insert i M)
  central : ∀ M, insert i M ≫ (β_ B M).hom = (ρ_ M).inv ≫ M ◁ i
  relative : ∀ M N, 
    IsIso (B ◁ (insert i M ⊗ₘ insert i N))
  closed : ∀ M N, Local x M → Local x (M ⊗ N)
  multiplication : IsIso (insert i B) ∧ insert i B = (ρ_ B).inv ≫ B ◁ i
  right : ∀ M, Local x M → ∀ (a : B ⊗ M ⟶ M), insert i M ≫ a = 𝟙 M →
    ((ρ_ M).inv ≫ M ◁ i) ≫ (β_ M B).hom ≫ a = 𝟙 M

def deg (d j : ℤ) : ℕ → ℤ
  | 0 => j
  | n+1 => deg d (d+j) n

/-- The stage identifications compute the additive colimit in each degree.
Transition is multiplication in the free sphere coordinates. -/
def Groups (V : C ⥤ H.{u}) (P : ℤ → C) (p : ∀ i j, P (i+j) ≅ P i ⊗ P j)
    (d : ℤ) (a : P d ⟶ 𝟙_ C) (M : C) {T : C ⥤ C}
    (z : 𝟭 C ⟶ T) (c : Cocone (tower.{u} z M)) : Prop :=
  ∀ j : ℤ, ∃ G : H.{u} ⥤ AddCommGrpCat.{u},
    Nonempty (L ⋙ G ≅ Sequential.stableGroupFunctor j) ∧
    Nonempty (IsColimit ((V ⋙ G).mapCocone c)) ∧
    ∃ (r : ∀ Y, (P j ⟶ Y) ≃+ G.obj (V.obj Y))
      (b : ∀ n, (P (deg d j n) ⟶ M) ≃+ (P j ⟶ stage T M n)),
      (∀ {X Y} (f : X ⟶ Y) y, r Y (y ≫ f) = G.map (V.map f) (r X y)) ∧
      (∀ y, b 0 y = y) ∧
      ∀ n y, b n y ≫ z.app (stage T M n) =
        b (n+1) (eqToHom (congrArg P (show deg d j (n+1) = d + deg d j n from by
          clear r b y
          induction n generalizing j with
          | zero => rfl
          | succ n ih => exact ih (d+j))) ≫ (p d _).hom ≫ (a ⊗ₘ y) ≫ (λ_ M).hom)
end

section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
  [(cofibrantObjects Sp.{u}).IsMonoidal]
  (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)]
  [MonoidalCategory (CategoryTheory.Mod Sp A)] [SymmetricCategory (CategoryTheory.Mod Sp A)]
  [(cofibrantObjects (CategoryTheory.Mod Sp A)).IsMonoidal]
  [MonoidalCategory (W A).Localization] [SymmetricCategory (W A).Localization]
  [(CofibrantObject.ι ⋙ (W A).Q).Braided]
  [Preadditive (W A).Localization] [Preadditive H.{u}]
  (F : H.{u} ⥤ (W A).Localization) (V : (W A).Localization ⥤ H.{u})
  (adj : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)
  (s : ConvenientSpectrum.{u}) (S : Stable A F V adj v s)

def Result [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
    [(CofibrantObject.ι ⋙ underlying.{u}).Braided] [F.Braided]
    (a : Action A F V adj v s) : Prop :=
  let P := fun j => F.obj (sphere s j)
  let p := fun i j => F.mapIso (a.prod i j) ≪≫ (Functor.Monoidal.μIso F _ _).symm
  ∀ d : ℤ, Even d → ∀ y : P d ⟶ R A,
    let x := y ≫ a.unit.hom
    let T := (S.shifts (-d)).functor
    ∃ (ad : tensorLeft (P d) ⊣ T) (z : 𝟭 _ ⟶ T),
      (∀ M, ad.homEquiv M M (scalar x M) = z.app M) ∧
      (∀ M, T.map (z.app M) = z.app (T.obj M)) ∧
      ∃ c : Cocone (tower.{u} z (R A)),
        let B := c.pt
        let i := a.unit.inv ≫ c.ι.app ⟨0⟩
        exactTel (S.shifts 1).inverse c ∧ Tel _ (V.mapCocone c) ∧ Groups V P p d x (R A) z c ∧
        (∃ (_ : MonObj B), IsCommMonObj B ∧ η[B] = i ∧ IsIso μ[B] ∧
          ∀ M, Local x M → ∃ (_ : ModObj B M), ∀ (k l : ℤ) (f : P k ⟶ R A) (g : P l ⟶ M),
            (p k l).hom ≫ ((f ≫ c.ι.app ⟨0⟩) ⊗ₘ g) ≫ γ[B,M] =
            (p k l).hom ≫ (f ⊗ₘ g) ≫ a.unit.hom ▷ M ≫ (λ_ M).hom) ∧
        Smashing x i ∧ Nonempty (Presentation x (CofibrantObject.ι ⋙ (W A).Q) i) ∧
        ∀ M, ∃ t : Cocone (tower.{u} z M),
          exactTel (S.shifts 1).inverse t ∧ Tel _ (V.mapCocone t) ∧
          Groups V P p d x M z t ∧
          ∃ e : t.pt ≅ B ⊗ M, t.ι.app ⟨0⟩ ≫ e.hom = insert i M
end

open scoped OnePoint
def Expected.localize : Prop :=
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
    (∀ M : (W A).Localization, (tensorLeft M).IsLeftAdjoint) →
    (∀ [p₁ : Preadditive (W A).Localization] [p₂ : Preadditive H.{u}], inversion V) →
    ∃ (_ : Preadditive (W A).Localization) (_ : Preadditive H.{u})
      (s : ConvenientSpectrum.{u}) (S : Stable A F V adj v s)
      (_ : MonoidalCategory H.{u}) (_ : SymmetricCategory H.{u})
      (_ : (CofibrantObject.ι ⋙ underlying.{u}).Braided) (_ : F.Braided)
      (a : Action A F V adj v s), Result A F V adj v s S a
end IndexGeometry.TOP05.StructuredInversionSpec
