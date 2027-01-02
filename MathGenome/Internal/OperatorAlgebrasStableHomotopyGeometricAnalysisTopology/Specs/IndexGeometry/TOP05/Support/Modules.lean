import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Mod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredInversion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredBordism

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.ModulesSpec
open TriangleSpec TelescopeSpec
universe u v w
variable {C : Type v} [Category.{w} C]

variable [Preadditive C]
def shiftedFree : Prop :=
  ∀ [Preadditive H.{u}] (F : H.{u} ⥤ C) (U : C ⥤ H.{u}) [U.Additive], (F ⊣ U) →
    ∃ S : ConvenientSpectrum.{u}, S.obj = sphereSpectrum ∧
    ∀ j : ℤ, ∃ P : H.{u} ⥤ AddCommGrpCat.{u},
      Nonempty (L ⋙ P ≅ Sequential.stableGroupFunctor j) ∧
      ∃ e : ∀ M, (F.obj (L.obj (convenientShift j S)) ⟶ M) ≃+ P.obj (U.obj M),
        ∀ {M N} (f : M ⟶ N) a, e N (a ≫ f) = P.map (U.map f) (e M a)

def inversion : Prop :=
  ∀ [Preadditive H.{u}] (U : C ⥤ H.{u}) [U.ReflectsIsomorphisms],
    StructuredInversionSpec.inversion U

open MonoidalCategory MonObj
def strictFree : Prop :=
  ∀ [MonoidalCategory C] (R : C) [MonObj R],
    ∃ (F : C ⥤ CategoryTheory.Mod C R) (a : F ⊣ Mod.forget (D := C) R)
      (e : F ⋙ Mod.forget (D := C) R ≅ tensorLeft R),
      ∀ X, a.unit.app X ≫ e.hom.app X = (λ_ X).inv ≫ η[R] ▷ X

open HomotopicalAlgebra
def pushoutProduct (D : Type v) [Category.{w} D] [ModelCategory D] [MonoidalCategory D] : Prop :=
  ∀ {A B K L : D} (i : A ⟶ B) (j : K ⟶ L), Cofibration i → Cofibration j →
    ∀ s : (curriedTensor D).PushoutObjObj i j,
      Cofibration s.ι ∧ (WeakEquivalence i ∨ WeakEquivalence j → WeakEquivalence s.ι)

def projective [ModelCategory C] {I : Type u} [Category.{u} I] (D : I ⥤ C) : Prop :=
  ∀ {X Y : I ⥤ C} (p : X ⟶ Y), (∀ i, Fibration (p.app i) ∧ WeakEquivalence (p.app i)) →
    ∀ f : D ⟶ Y, ∃ g : D ⟶ X, g ≫ p = f

namespace Expected

def shiftedFree : Prop := ∀ {D : Type v} [Category.{w} D] [Preadditive D],
  ModulesSpec.shiftedFree.{u} (C := D)
def inversion : Prop := ∀ {D : Type v} [Category.{w} D] [Preadditive D],
  ModulesSpec.inversion.{u} (C := D)
def strictFree : Prop := ∀ {D : Type v} [Category.{w} D], ModulesSpec.strictFree (C := D)

/-- Model-level preservation for all shapes, including filtered diagrams.
The projective cofibrant replacement and its colimit compute the derived colimit. -/
def preserve : Prop :=
  ∀ {D : Type v} [Category.{w} D] [ModelCategory D] [MonoidalCategory D]
    [SymmetricCategory D] [MonoidalClosed D],
    pushoutProduct D →
    SmashSpec.exactModels (C := D) ∧
    ∀ (X : D), IsCofibrant X → ∀ {I : Type u} [Category.{u} I] (d : I ⥤ D),
      projective d → projective (d ⋙ tensorLeft X) ∧
        ∀ c : Cocone d, IsColimit c → Nonempty (IsColimit ((tensorLeft X).mapCocone c))

/-- Derive the free functor by resolving the spectrum. Only homotopicality
of tensoring with R on cofibrant spectra is needed. Weak equivalences
of strict modules are created by the underlying-spectrum functor. -/
def derivedFree : Prop :=
  ∀ {D : Type v} [Category.{w} D] [ModelCategory D] [MonoidalCategory D]
    (R : D) [MonObj R],
    (∀ {X Y : D} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y),
      WeakEquivalence f → WeakEquivalence (R ◁ f)) →
    let U := Mod.forget (D := D) R
    let W := (weakEquivalences D).inverseImage U
    ∃ (F : D ⥤ CategoryTheory.Mod D R) (_ : F ⊣ U)
      (_ : F ⋙ U ≅ tensorLeft R)
      (G : (weakEquivalences D).Localization ⥤ W.Localization)
      (V : W.Localization ⥤ (weakEquivalences D).Localization)
      (c : (weakEquivalences D).Q ⋙ G ⟶ F ⋙ W.Q),
      Nonempty (W.Q ⋙ V ≅ U ⋙ (weakEquivalences D).Q) ∧
      (∀ X, IsCofibrant X → IsIso (c.app X)) ∧
      G.IsLeftDerivedFunctor c (weakEquivalences D) ∧ Nonempty (G ⊣ V)
end Expected

/-- Balanced smash with its quotient projections. The associator, symmetry,
unitors and action are specified on representatives. -/
structure Balanced {D : Type v} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]
    (A : D) [MonObj A] [MonoidalCategory (CategoryTheory.Mod D A)]
    [SymmetricCategory (CategoryTheory.Mod D A)] where
  unit : Mod.regular A ≅ 𝟙_ (CategoryTheory.Mod D A)
  proj : ∀ X Y : CategoryTheory.Mod D A, X.X ⊗ Y.X ⟶ (X ⊗ Y).X
  balance : ∀ (X Y : CategoryTheory.Mod D A),
    ((β_ X.X A).hom ≫ γ[A,X.X]) ▷ Y.X ≫ proj X Y =
      (α_ X.X A Y.X).hom ≫ X.X ◁ γ[A,Y.X] ≫ proj X Y
  quotient : ∀ (X Y : CategoryTheory.Mod D A) (Z : D) (f : X.X ⊗ Y.X ⟶ Z),
    ((β_ X.X A).hom ≫ γ[A,X.X]) ▷ Y.X ≫ f =
      (α_ X.X A Y.X).hom ≫ X.X ◁ γ[A,Y.X] ≫ f →
    ∃! g : (X ⊗ Y).X ⟶ Z, proj X Y ≫ g = f
  action : ∀ (X Y : CategoryTheory.Mod D A), A ◁ proj X Y ≫ γ[A,(X ⊗ Y).X] =
    (α_ A X.X Y.X).inv ≫ γ[A,X.X] ▷ Y.X ≫ proj X Y
  naturalLeft : ∀ {X Y : CategoryTheory.Mod D A} (f : X ⟶ Y) Z,
    proj X Z ≫ (f ▷ Z).hom = f.hom ▷ Z.X ≫ proj Y Z
  naturalRight : ∀ (X : CategoryTheory.Mod D A) {Y Z : CategoryTheory.Mod D A} (f : Y ⟶ Z),
    proj X Y ≫ (X ◁ f).hom = X.X ◁ f.hom ≫ proj X Z
  swap : ∀ (X Y : CategoryTheory.Mod D A), proj X Y ≫ (β_ X Y).hom.hom = (β_ X.X Y.X).hom ≫ proj Y X
  assoc : ∀ (X Y Z : CategoryTheory.Mod D A), proj X Y ▷ Z.X ≫ proj (X ⊗ Y) Z ≫ (α_ X Y Z).hom.hom =
    (α_ X.X Y.X Z.X).hom ≫ X.X ◁ proj Y Z ≫ proj X (Y ⊗ Z)
  unitLeft : ∀ (X : CategoryTheory.Mod D A), proj (Mod.regular A) X ≫ (unit.hom ▷ X ≫ (λ_ X).hom).hom = γ[A,X.X]
  unitRight : ∀ (X : CategoryTheory.Mod D A), proj X (Mod.regular A) ≫ (X ◁ unit.hom ≫ (ρ_ X).hom).hom =
    (β_ X.X A).hom ≫ γ[A,X.X]

def relative {D : Type v} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D] : Prop :=
  ∀ (A : D) [MonObj A] [IsCommMonObj A],
    ∃ (_ : MonoidalCategory (CategoryTheory.Mod D A))
      (_ : SymmetricCategory (CategoryTheory.Mod D A))
      (_ : MonoidalClosed (CategoryTheory.Mod D A)), Nonempty (Balanced A)

namespace Expected
def relative : Prop :=
  ∀ {D : Type v} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]
    [MonoidalClosed D] [HasCoequalizers D] [HasEqualizers D],
    ModulesSpec.relative (D := D)
end Expected

open ConvolutionSpec OrthogonalSpec OrthogonalComparison LevelSpec
open scoped OnePoint
/-- The simultaneous choice of the Day smash and balanced products
for every commutative orthogonal ring spectrum. -/
def Expected.orthogonal : Prop :=
  ∃ (_ : ModelCategory Sp.{u}) (_ : MonoidalCategory Sp.{u})
    (_ : SymmetricCategory Sp.{u}) (_ : MonoidalClosed Sp.{u})
    (_ : (cofibrantObjects Sp.{u}).IsMonoidal)
    (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n),
    (∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{u}).val.level n).point) ∧
    (∀ m n (j : OrthogonalSpec.J m n) k, (𝟙_ Sp.{u}).val.act j (s m ⟨k⟩) = s n ⟨compose j k⟩) ∧
    (∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j)) ∧
    weakEquivalences Sp.{u} = orthWeak ∧ cofibrations Sp.{u} = cof orth ∧
    SmashSpec.descent orthQ.{u} ∧ ModulesSpec.relative (D := Sp.{u})


def Expected.created : Prop :=
  ∀ {D : Type v} [Category.{w} D] [MonoidalCategory D] [MonoidalClosed D]
    (A : D) [MonObj A], let U := Mod.forget (D := D) A
    Nonempty (CreatesLimitsOfSize.{u,u} U) ∧ Nonempty (CreatesColimitsOfSize.{u,u} U)

def Expected.complete : Prop :=
  ∀ [MonoidalCategory Sp.{u}] [MonoidalClosed Sp.{u}] (A : Sp.{u}) [MonObj A],
    HasLimitsOfSize.{u,u} (CategoryTheory.Mod Sp.{u} A) ∧
    HasColimitsOfSize.{u,u} (CategoryTheory.Mod Sp.{u} A)

/-- A transfer to modules must create both fibrations and weak equivalences
on underlying objects. -/
def transferred {D : Type v} [Category.{w} D] [ModelCategory D] [MonoidalCategory D]
    (A : D) [MonObj A] [ModelCategory (CategoryTheory.Mod D A)] : Prop :=
  (∀ {X Y : CategoryTheory.Mod D A} (p : X ⟶ Y), Fibration p ↔ Fibration p.hom) ∧
  (∀ {X Y : CategoryTheory.Mod D A} (p : X ⟶ Y), WeakEquivalence p ↔ WeakEquivalence p.hom)

def Expected.flat : Prop :=
  ∀ {D : Type v} [Category.{w} D] [ModelCategory D] [MonoidalCategory D]
    (A : D) [MonObj A] [ModelCategory (CategoryTheory.Mod D A)], transferred A →
    ∀ {X Y : D} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y),
      WeakEquivalence f → WeakEquivalence (A ◁ f)

/-- Derivation of relative smash from transfer, without requiring the
underlying spectrum of the algebra to be cofibrant. -/
def Expected.descent : Prop :=
  ∀ {D : Type v} [Category.{w} D] [ModelCategory D] [MonoidalCategory D]
    [SymmetricCategory D] [MonoidalClosed D],
    IsCofibrant (𝟙_ D) →
    pushoutProduct D →
    ∀ (A : D) [MonObj A] [IsCommMonObj A] [ModelCategory (CategoryTheory.Mod D A)],
      transferred A →
      let E := CategoryTheory.Mod D A
      ∃ (_ : MonoidalCategory E) (_ : SymmetricCategory E) (_ : MonoidalClosed E)
        (_ : (cofibrantObjects E).IsMonoidal),
        Nonempty (Balanced A) ∧ pushoutProduct E ∧ SmashSpec.descent (weakEquivalences E).Q ∧
        SmashSpec.exactModels (C := E) ∧
        ∀ (X : E), IsCofibrant X → ∀ {I : Type u} [Category.{u} I] (d : I ⥤ E),
          projective d → projective (d ⋙ tensorLeft X) ∧
            ∀ c : Cocone d, IsColimit c → Nonempty (IsColimit ((tensorLeft X).mapCocone c))

def Expected.maps : Prop :=
  ∀ [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}],
    weakEquivalences Sp.{u} = orthWeak →
    ∀ (A : Sp.{u}) [MonObj A] [ModelCategory (CategoryTheory.Mod Sp A)], transferred A →
    let U := Mod.forget (D := Sp) A
    let W := (weakEquivalences Sp).inverseImage U
    ∃ (F : H.{u} ⥤ W.Localization) (V : W.Localization ⥤ H.{u}),
       Nonempty (F ⊣ V) ∧ V.ReflectsIsomorphisms ∧
       Nonempty (W.Q ⋙ V ≅ U ⋙ OrthogonalSpec.restriction ⋙ L) ∧
       ∃ S : ConvenientSpectrum.{u}, S.obj = sphereSpectrum ∧
       ∀ j : ℤ, ∃ P : H.{u} ⥤ AddCommGrpCat.{u},
         Nonempty (L ⋙ P ≅ Sequential.stableGroupFunctor j) ∧
         ∃ e : ∀ M, (F.obj (L.obj (convenientShift j S)) ⟶ M) ≃ P.obj (V.obj M),
           ∀ {M N} (f : M ⟶ N) a, e N (a ≫ f) = P.map (V.map f) (e M a)
end IndexGeometry.TOP05.ModulesSpec

namespace IndexGeometry.TOP05.ModulesSpec
open CategoryTheory.MorphismProperty HomotopicalAlgebra
universe u
variable {C : Type (u+1)} [Category.{u} C]
abbrev TowerIndex := Cardinal.aleph0.{u}.ord.ToType

def compactSources (P : MorphismProperty C) : Prop :=
  IsSmall.{u} P ∧ ∀ {A B : C} (i : A ⟶ B), P i →
    ∀ (D : TowerIndex.{u} ⥤ C) (c : Cocone D), IsColimit c →
      (∀ j, P.rlp.llp (c.ι.app j)) → PreservesColimit D (coyoneda.obj (Opposite.op A))

def generated [ModelCategory C] : Prop :=
  ∃ P Q : MorphismProperty C, compactSources P ∧ compactSources Q ∧
    P.rlp = trivialFibrations C ∧ Q.rlp = fibrations C

variable [HasLimitsOfSize.{u,u} C] [HasColimitsOfSize.{u,u} C]
variable (J : Type u) [Category.{u} J] (P : MorphismProperty C)
def computes [ModelCategory C] : Prop :=
  let W := (weakEquivalences C).functorCategory J
  let Q := (weakEquivalences C).Q
  ∃ (G : W.Localization ⥤ (weakEquivalences C).Localization)
    (c : W.Q ⋙ G ⟶ colim ⋙ Q),
    G.IsLeftDerivedFunctor c W ∧
    (∀ D : J ⥤ C, projective D → IsIso (c.app D) ∧ ∀ j, IsCofibrant (D.obj j)) ∧
    ∀ D : J ⥤ C, ∃ (R : J ⥤ C) (p : R ⟶ D), projective R ∧
      (∀ j, Fibration (p.app j) ∧ WeakEquivalence (p.app j)) ∧
      Nonempty (G.obj (W.Q.obj D) ≅ Q.obj (colimit R))


def Expected.hocolim : Prop :=
  ∀ {D : Type (u+1)} [Category.{u} D] [HasLimitsOfSize.{u,u} D] [HasColimitsOfSize.{u,u} D]
    [ModelCategory D], generated (C := D) → ∀ (I : Type u) [Category.{u} I], computes (C := D) I
end IndexGeometry.TOP05.ModulesSpec

namespace IndexGeometry.TOP05.ModulesSpec
open CategoryTheory.MorphismProperty HomotopicalAlgebra MonoidalCategory
universe u v w
variable {C E : Type (u+1)} [Category.{u} C] [Category.{u} E]
def imageTests (F : C ⥤ E) (P : MorphismProperty C) :=
  ofHoms (fun t : P.toSet => F.map (P.homFamily t))

def compactAlong (P K : MorphismProperty C) : Prop :=
  IsSmall.{u} P ∧ ∀ {A B : C} (i : A ⟶ B), P i →
    ∀ (D : TowerIndex.{u} ⥤ C) (c : Cocone D), IsColimit c →
      (∀ j, K (c.ι.app j)) → PreservesColimit D (coyoneda.obj (Opposite.op A))


def Expected.cofree : Prop :=
  ∀ {D : Type v} [Category.{w} D] [MonoidalCategory D] [MonoidalClosed D]
    (A : D) [MonObj A], (Mod.forget (D := D) A).IsLeftAdjoint

/-- The closure used here is the left class defined by lifting against
the right class of all the tensor images. -/
def saturation [MonoidalCategory C] (A : C) (P : MorphismProperty C) :=
  (imageTests (tensorLeft A) P).rlp.llp

def Expected.transfer : Prop :=
  ∀ {D : Type (u+1)} [Category.{u} D] [HasLimitsOfSize.{u,u} D] [HasColimitsOfSize.{u,u} D]
    [ModelCategory D] [MonoidalCategory D] [MonoidalClosed D]
    (A : D) [MonObj A] (P Q : MorphismProperty D),
    P.rlp = trivialFibrations D → Q.rlp = fibrations D →
    compactAlong P (saturation A P) → compactAlong Q (saturation A Q) →
    saturation A Q ≤ weakEquivalences D →
    ∃ _ : ModelCategory (CategoryTheory.Mod D A), transferred A ∧
      generated (C := CategoryTheory.Mod D A)

end IndexGeometry.TOP05.ModulesSpec

namespace IndexGeometry.TOP05.ModulesSpec
open MonoidalCategory MonObj HomotopicalAlgebra
open TriangleSpec TelescopeSpec ModuleStabilitySpec
open ConvolutionSpec OrthogonalComparison LevelSpec
universe u v w t r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section
variable {C : Type v} [Category.{w} C] [ModelCategory C]
  {E : Type t} [Category.{r} E] (Q : C ⥤ E)

/-- A cofiber pair in the localization, up to arbitrary isomorphisms at
all three vertices. The model starts at a cofibrant object. -/
def cofiberPair {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ (A B D : C) (i : A ⟶ B) (q : B ⟶ D)
    (a : X ≅ Q.obj A) (b : Y ≅ Q.obj B) (c : Z ≅ Q.obj D),
    SmashSpec.cofiber i q ∧ f ≫ b.hom = a.hom ≫ Q.map i ∧ g ≫ c.hom = b.hom ≫ Q.map q

def preservesCofibers [MonoidalCategory E] : Prop :=
  ∀ (M : E) {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z), cofiberPair Q f g →
    cofiberPair Q (M ◁ f) (M ◁ g) ∧ cofiberPair Q (f ▷ M) (g ▷ M)
end

section
variable {C : Type (u+1)} [Category.{u} C] [ModelCategory C]
  [HasColimitsOfSize.{u,u} C] [MonoidalCategory C]
  (W : MorphismProperty C) [MonoidalCategory W.Localization]

/-- The functor on diagrams is derived from tensoring objectwise with
a cofibrant representative. The comparison with the derived colimit
is natural on the localization of diagrams at objectwise equivalences. -/
def preservesColimits : Prop :=
  ∀ (I : Type u) [Category.{u} I],
    let D := W.functorCategory I
    ∃ (G : D.Localization ⥤ W.Localization) (c : D.Q ⋙ G ⟶ colim ⋙ W.Q),
      G.IsLeftDerivedFunctor c D ∧
      (∀ d : I ⥤ C, projective d → IsIso (c.app d) ∧ ∀ j, IsCofibrant (d.obj j)) ∧
      (∀ d : I ⥤ C, ∃ (r : I ⥤ C) (p : r ⟶ d), projective r ∧
        (∀ j, Fibration (p.app j) ∧ WeakEquivalence (p.app j)) ∧
        Nonempty (G.obj (D.Q.obj d) ≅ W.Q.obj (colimit r))) ∧
      ∀ M : W.Localization, ∃ (K : CofibrantObject C) (_ : W.Q.obj K.obj ≅ M),
        let T := (Functor.whiskeringRight I C C).obj (tensorLeft K.obj)
        ∃ (B : D.Localization ⥤ D.Localization) (b : D.Q ⋙ B ⟶ T ⋙ D.Q),
          B.IsLeftDerivedFunctor b D ∧
          (∀ d : I ⥤ C, projective d → IsIso (b.app d) ∧ projective (T.obj d)) ∧
          Nonempty (G ⋙ tensorLeft M ≅ B ⋙ G)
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

/-- Both coordinates for a class are specified. The map from a shift of the
regular module is first pulled back along the free-sphere comparison,
then transposed by the derived free-forgetful adjunction. -/
def shiftedMaps : Prop :=
  ∀ j : ℤ, ∃ (P : H.{u} ⥤ AddCommGrpCat.{u})
    (_ : L ⋙ P ≅ Sequential.stableGroupFunctor j)
    (e : ∀ X, (sphere s j ⟶ X) ≃+ P.obj X)
    (r : ∀ M, ((S.shifts j).functor.obj (R A) ⟶ M) ≃+ P.obj (V.obj M)),
    (∀ {X Y} (f : X ⟶ Y) a, e Y (a ≫ f) = P.map f (e X a)) ∧
    (∀ M a, r M a = e (V.obj M) (adj.homEquiv _ M ((S.free j).hom ≫ a))) ∧
    ∀ {M N} (f : M ⟶ N) a, r N (a ≫ f) = P.map (V.map f) (r M a)
end

section
open StructuredInversionSpec
variable {C : Type v} [Category.{w} C] [MonoidalCategory C]
    (P : ℤ → C) (p : ∀ i j, P (i+j) ≅ P i ⊗ P j)
    (d : ℤ) (x : P d ⟶ 𝟙_ C)

/-- The transition from denominator n to denominator n+1 is multiplication
by the chosen class, using the ordered sphere isomorphism. -/
def numerators (M : C) (j : ℤ) : ℕ ⥤ Type w :=
  Functor.ofSequence (X := fun n => (P (StructuredInversionSpec.deg d j n) ⟶ M)) fun n =>
    TypeCat.ofHom (fun y => eqToHom (congrArg P (show StructuredInversionSpec.deg d j (n+1) = d + StructuredInversionSpec.deg d j n from by
      clear y
      induction n generalizing j with
      | zero => rfl
      | succ n ih => exact ih (d+j))) ≫ (p d _).hom ≫ (x ⊗ₘ y) ≫ (λ_ M).hom)

/-- In degree j every class is y/xⁿ with y in degree j+nd. Equality
is exactly equality after passing to some common denominator. -/
def Fractions [Preadditive C] {M N : C} (i : M ⟶ N) : Prop :=
  ∀ j : ℤ, let D := numerators P p d x M j
    (∀ n, StructuredInversionSpec.deg d j n = j + n*d) ∧
    ∃ q : ∀ n, (P (StructuredInversionSpec.deg d j n) ⟶ M) →+ (P j ⟶ N),
      (∀ y, q 0 y = y ≫ i) ∧
      (∀ n y, q (n+1) (D.map (homOfLE (Nat.le_succ n)) y) = q n y) ∧
      (∀ z, ∃ n y, q n y = z) ∧
      ∀ n m y z, q n y = q m z ↔
        ∃ (k : ℕ) (f : n ⟶ k) (g : m ⟶ k), D.map f y = D.map g z
end

section
open StructuredInversionSpec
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
  (s : ConvenientSpectrum.{u})
  [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
  [(CofibrantObject.ι ⋙ underlying.{u}).Braided] [F.Braided]
  (a : Action A F V adj v s)

/-- Invert any class of the ordinary stable homotopy group of the
underlying ring. Its free-sphere representative is fixed by the adjunction.
The localized unit has a representative in the relative symmetric
monoidal model. Fractions compute the groups of every extended module. -/
def coefficients : Prop :=
  let P := fun j => F.obj (ModuleStabilitySpec.sphere s j)
  let p := fun i j => F.mapIso (a.prod i j) ≪≫ (Functor.Monoidal.μIso F _ _).symm
  let Q := CofibrantObject.ι ⋙ (W A).Q
  ∀ d : ℤ, Even d →
    ∃ (G : H.{u} ⥤ AddCommGrpCat.{u}) (g : L ⋙ G ≅ Sequential.stableGroupFunctor d)
      (r : ∀ Y, (ModuleStabilitySpec.sphere s d ⟶ Y) ≃+ G.obj Y)
      (e : (P d ⟶ R A) ≃+ (Sequential.stableGroupFunctor d).obj (OrthogonalSpec.restrict A)),
      (∀ {X Y} (f : X ⟶ Y) y, r Y (y ≫ f) = G.map f (r X y)) ∧
      (∀ y, e y = g.hom.app _ (G.map (v.hom.app (Mod.regular A)) (r _ (adj.homEquiv _ _ y)))) ∧
      ∀ z, let x := e.symm z ≫ a.unit.hom
        ∃ (B : (W A).Localization) (_ : MonObj B) (t : Presentation x Q η[B]),
          IsCommMonObj B ∧ IsIso μ[B] ∧ Smashing x η[B] ∧
          (∃ w : Q.obj (t.E.obj (𝟙_ _)) ≅ B,
            Functor.LaxMonoidal.ε Q ≫ Q.map (t.e.app (𝟙_ _)) ≫ w.hom = η[B]) ∧
          Fractions P p d x (a.unit.hom ≫ η[B]) ∧
          (∀ M, Fractions P p d x (StructuredInversionSpec.insert η[B] M)) ∧
          ∀ M, Local x M → ∀ j, Function.Bijective
            (fun y : P j ⟶ M => (p d j).hom ≫ (x ⊗ₘ y) ≫ (λ_ M).hom)
end

/-- A single transferred model, balanced smash, symmetric monoidal localization
and derived free adjunction for stability, homotopy colimits and inversion. -/
def Theory [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [(cofibrantObjects Sp.{u}).IsMonoidal] (A : Sp.{u}) [MonObj A] : Prop :=
  let E := CategoryTheory.Mod Sp A
  ∃ (_ : ModelCategory E) (_ : HasLimitsOfSize.{u,u} E) (_ : HasColimitsOfSize.{u,u} E)
    (_ : MonoidalCategory E) (_ : SymmetricCategory E) (_ : MonoidalClosed E)
    (_ : (cofibrantObjects E).IsMonoidal) (_ : Balanced A)
    (_ : MonoidalCategory (W A).Localization) (_ : SymmetricCategory (W A).Localization)
    (_ : (CofibrantObject.ι ⋙ (W A).Q).Braided)
    (F : H.{u} ⥤ (W A).Localization) (V : (W A).Localization ⥤ H.{u})
    (adj : F ⊣ V) (v : (W A).Q ⋙ V ≅ U A ⋙ underlying)
    (_ : Preadditive (W A).Localization) (_ : Preadditive H.{u})
    (s : ConvenientSpectrum.{u}) (S : Stable A F V adj v s)
    (_ : MonoidalCategory H.{u}) (_ : SymmetricCategory H.{u})
    (_ : (CofibrantObject.ι ⋙ underlying.{u}).Braided) (_ : F.Braided)
    (a : Action A F V adj v s),
    transferred A ∧ generated (C := E) ∧ weakEquivalences E = W A ∧
    pushoutProduct E ∧ SmashSpec.exactModels (C := E) ∧
    (∀ M : (W A).Localization, (tensorLeft M).IsLeftAdjoint) ∧
    preservesCofibers (W A).Q ∧ preservesColimits (W A) ∧
    V.ReflectsIsomorphisms ∧ shiftedMaps A F V adj v s S ∧
    StructuredInversionSpec.Result A F V adj v s S a ∧ coefficients A F V adj v s a

open scoped OnePoint
def Expected.theory : Prop :=
  ∀ [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (d : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y))
    (s : ∀ n, OrthogonalSpec.homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n),
    (∀ n, s n ⟨∞⟩ = ((𝟙_ Sp.{u}).val.level n).point) →
    (∀ m n (j : OrthogonalSpec.J m n) k, (𝟙_ Sp.{u}).val.act j (s m ⟨k⟩) =
      s n ⟨OrthogonalSpec.compose j k⟩) →
    (∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g)) →
    weakEquivalences Sp.{u} = orthWeak → cofibrations Sp.{u} = cof orth →
    ∀ (A : Sp.{u}) [MonObj A] [IsCommMonObj A], Theory A

open StructuredBordismSpec
/-- The prime-local coefficient model is related to the Thom tower by
multiplicative comparison maps, with the prescribed products on cubical
representatives and the localization isomorphisms on every group. -/
def Bordism [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, OrthogonalSpec.homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (p : ℕ) (hp : p.Prime) (A : Sp.{0}) [MonObj A] : Prop :=
  ∃ (T : Thom) (B : Middle) (f : B.E ⟶ T.E) (g : B.E ⟶ OrthogonalSpec.restrict A),
    first B T f ∧ second d s A B g ∧
    (∀ [Preadditive H.{0}], Localizes (LocalizationSpec.away p hp) f g) ∧
    ∃ (P : PiMul T.E) (Q : PiMul (OrthogonalSpec.restrict A)) (U : PiMul B.E),
      Induced (X := T.A.level) (fun r => (T.stages r).1) T.R.mul P ∧
      Induced (X := orthLevels A) (fun _ => rfl) (orthMul d A) Q ∧
      Induced (X := B.X) (fun r => (B.stages r).1) B.mul U ∧
      Compatible U P f ∧ Compatible U Q g

def Expected.result : Prop :=
  ∃ (_ : ModelCategory Sp.{0}) (_ : MonoidalCategory Sp.{0})
    (_ : SymmetricCategory Sp.{0}) (_ : MonoidalClosed Sp.{0})
    (_ : (cofibrantObjects Sp.{0}).IsMonoidal)
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, OrthogonalSpec.homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
    Coherent d s ∧ weakEquivalences Sp.{0} = orthWeak ∧ cofibrations Sp.{0} = cof orth ∧
    ∀ (p : ℕ) (hp : p.Prime), ∃ (A : Sp.{0}) (_ : MonObj A) (_ : IsCommMonObj A),
      Bordism d s p hp A ∧ Theory A
end IndexGeometry.TOP05.ModulesSpec
