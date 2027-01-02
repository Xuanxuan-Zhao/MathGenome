import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Compactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableCones
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_1

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open HomotopicalAlgebra MonoidalCategory
universe u
namespace IndexGeometry.TOP05.TelescopeSpec
open TriangleSpec CompactSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec LevelSpec

abbrev H := stableCategory.{u}
abbrev J := ULift.{u} ℕ
def next (i : J.{u}) : J.{u} := ⟨i.down+1⟩
def step (i : J.{u}) : i ⟶ next i := homOfLE (Nat.le_succ i.down)

variable [Preadditive H.{u}] (D : J.{u} ⥤ H.{u})

/-- A cone presentation, allowing different strict representatives of the two wedges. -/
def Tel (c : Cocone D) : Prop :=
  ∃ (X Y : ConvenientSpectrum.{u}) (f : X ⟶ Y)
    (a : ∀ i, D.obj i ⟶ L.obj X) (b : ∀ i, D.obj i ⟶ L.obj Y)
    (t : L.obj (convenientMappingCofiber f) ≅ c.pt),
    Nonempty (IsColimit (Cofan.mk _ a)) ∧ Nonempty (IsColimit (Cofan.mk _ b)) ∧
    (∀ i, a i ≫ L.map f = b i - D.map (step i) ≫ b (next i)) ∧
    ∀ i, b i ≫ L.map (convenientCofiberInclusion f) ≫ t.hom = c.ι.app i

def existence : Prop :=
  ∀ D : J.{u} ⥤ H.{u}, ∃ c : Cocone D, Tel D c

def compactMaps : Prop :=
  ∀ (D : J.{u} ⥤ H.{u}) (c : Cocone D), Tel D c → ∀ A : H, Compact A →
    (∀ x : A ⟶ c.pt, ∃ i, ∃ y : A ⟶ D.obj i, y ≫ c.ι.app i = x) ∧
    ∀ i (y : A ⟶ D.obj i), y ≫ c.ι.app i = 0 →
      ∃ k, ∃ h : i ≤ k, y ≫ D.map (homOfLE h) = 0

def homotopy : Prop :=
  ∀ j : ℤ, ∃ P : H.{u} ⥤ AddCommGrpCat.{u},
    Nonempty (L ⋙ P ≅ Sequential.stableGroupFunctor j) ∧
    ∀ (D : J.{u} ⥤ H.{u}) (c : Cocone D), Tel D c → Nonempty (IsColimit (P.mapCocone c))

def delta (E : H.{u}) : (∀ i, D.obj i ⟶ E) →+ (∀ i, D.obj i ⟶ E) where
  toFun x i := x i - D.map (step i) ≫ x (next i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Preadditive.comp_add]; abel

def restrict (c : Cocone D) (E : H.{u}) : (c.pt ⟶ E) →+ (delta D E).ker where
  toFun x := ⟨fun i => c.ι.app i ≫ x, by
    apply AddMonoidHom.mem_ker.mpr
    funext i
    exact sub_eq_zero.mpr (c.w_assoc (step i) x).symm⟩
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Preadditive.comp_add]

/-- E represents degree q-1 and its suspension degree q. -/
def milnor : Prop :=
  ∀ (S : H.{u} ≌ H.{u}), Nonempty (suspensionFunctor ⋙ L ≅ L ⋙ S.functor) →
    ∀ (D : J.{u} ⥤ H.{u}) (c : Cocone D), Tel D c → ∀ E : H,
    ∃ l : ((∀ i, D.obj i ⟶ E) ⧸ (delta D E).range) →+ (c.pt ⟶ S.functor.obj E),
      Function.Injective l ∧ Function.Exact l (restrict D c (S.functor.obj E)) ∧
      Function.Surjective (restrict D c (S.functor.obj E)) ∧
      ((∀ i, Function.Surjective (fun x : D.obj (next i) ⟶ E => D.map (step i) ≫ x)) →
        Function.Surjective (delta D E))

def unions : Prop :=
  ∀ (F : J.{u} ⥤ ConvenientSpectrum.{u}) (c : Cocone F),
    (∀ n, Nonempty (StableConesSpec.CellUnion c n)) →
      Tel (F ⋙ L) (L.mapCocone c)

def smash : Prop :=
  ∀ [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] [ (cofibrantObjects Sp.{u}).IsMonoidal]
    (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B)),
    (∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j)) →
    weakEquivalences Sp.{u} = orthWeak → cofibrations Sp.{u} = cof orth →
    ∀ [MonoidalCategory orthWeak.{u}.Localization]
      [(CofibrantObject.ι ⋙ orthQ.{u}).Monoidal]
      (e : orthWeak.{u}.Localization ≌ H.{u}),
      Nonempty (orthQ ⋙ e.functor ≅ restriction ⋙ L) →
      ∀ (Z : orthWeak.Localization) (D : J.{u} ⥤ H.{u}) (c : Cocone D), Tel D c →
        let T := e.inverse ⋙ tensorLeft Z ⋙ e.functor
        Tel (D ⋙ T) (T.mapCocone c)


/-- A union of subcomplexes is a cover by closed embeddings with the
final topology. Only the unsuspended spaces need to satisfy these conditions. -/
def cwUnions : Prop :=
  ∀ (F : J.{u} ⥤ ConvenientSpectrum.{u}) (c : Cocone F),
    (∀ i, ∃ X : Spaces.Objects.{u}, F.obj i = Sequential.suspensionSpectrumOf X) →
    (∃ Y : Spaces.Objects.{u}, c.pt = Sequential.suspensionSpectrumOf Y) →
    (∀ i, Topology.IsClosedEmbedding ((c.ι.app i).hom.level 0).hom) →
    (∀ x : c.pt.obj.stage 0, ∃ i, x ∈ Set.range ((c.ι.app i).hom.level 0).hom) →
    (∀ s : Set (c.pt.obj.stage 0),
      (∀ i, IsClosed (((c.ι.app i).hom.level 0).hom ⁻¹' s)) → IsClosed s) →
    Tel (F ⋙ L) (L.mapCocone c)

namespace Expected
def existence : Prop := ∀ [p : Preadditive H.{u}], TelescopeSpec.existence.{u}
def compactMaps : Prop := ∀ [p : Preadditive H.{u}], TelescopeSpec.compactMaps.{u}
def homotopy : Prop := ∀ [p : Preadditive H.{u}], TelescopeSpec.homotopy.{u}
def milnor : Prop := ∀ [p : Preadditive H.{u}], TelescopeSpec.milnor.{u}
def unions : Prop := ∀ [p : Preadditive H.{u}], TelescopeSpec.unions.{u}
def smash : Prop := ∀ [p : Preadditive H.{u}], TelescopeSpec.smash.{u}
def cwUnions : Prop := ∀ [p : Preadditive H.{u}], TelescopeSpec.cwUnions.{u}
end Expected
end IndexGeometry.TOP05.TelescopeSpec
