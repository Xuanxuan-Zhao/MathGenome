import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Compactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SphereDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData
import Mathlib.RingTheory.Finiteness.Finsupp

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Homotopy.HLocalData.Spec
open scoped TensorProduct
universe u
namespace IndexGeometry.TOP05.FiniteGenerationSpec
open TriangleSpec Sequential

local instance : L.{u}.IsLocalization convenientStableEquivalence :=
  inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)

def groups (j : ℤ) : stableCategory.{u} ⥤ AddCommGrpCat.{u} :=
  Localization.lift (stableGroupFunctor j)
    (show convenientStableEquivalence.IsInvertedBy (stableGroupFunctor j) from
      fun _ _ _ h => h j) L

def FG (A : stableCategory.{u}) : Prop :=
  ∀ j : ℤ, Module.Finite ℤ ((groups j).obj A)

def Summand (B A : stableCategory.{u}) : Prop :=
  ∃ (i : B ⟶ A) (r : A ⟶ B), i ≫ r = 𝟙 B

def ShiftedSphere (j : ℤ) (A : stableCategory.{u}) : Prop :=
  ∃ S : ConvenientSpectrum.{u}, S.obj = sphereSpectrum ∧
    Nonempty (A ≅ L.obj (convenientShift j S))

/-- Finite strings of cell attachments of dimension d, allowing changes of model. -/
inductive Layer (d : ℤ) : {A B : stableCategory.{u}} → (A ⟶ B) → Prop
  | iso {A B} (i : A ≅ B) : Layer d i.hom
  | cell {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y) :
      ShiftedSphere (d-1) (L.obj X) → Layer d (L.map (convenientCofiberInclusion f))
  | comp {A B C} {f : A ⟶ B} {g : B ⟶ C} : Layer d f → Layer d g → Layer d (f ≫ g)

/-- Stable CW filtration starting at the zero spectrum. The cocone gives the
homotopy colimit via the sequential colimit formula for all stable groups. -/
def Model (b : ℤ) (A : stableCategory.{u}) : Prop :=
  ∃ (D : ℕ ⥤ stableCategory.{u}) (c : Cocone D),
    c.pt = A ∧ IsZero (D.obj 0) ∧
    (∀ n : ℕ, Layer (b+n) (D.map (homOfLE (Nat.le_succ n)))) ∧
    ∀ j : ℤ, Nonempty (IsColimit ((groups j).mapCocone c))

def serre : Prop :=
  ∀ m n : ℕ, 2 ≤ m → Group.FG (Spaces.pi (n+1) (sphereSpectrum.{u}.stage m))

def finite : Prop :=
  ∀ A B : stableCategory.{u}, CompactSpec.Cell A → Summand B A → FG B

def finiteType : Prop :=
  ∀ (b : ℤ) (A B : stableCategory.{u}), Model b A → Summand B A → FG B

/-- Localization of an integral spectrum, expressed on homotopy groups. -/
def Localizes (p : Nat.Primes) (A B : stableCategory.{u}) : Prop :=
  ∃ l : A ⟶ B, ∀ j : ℤ,
    ∃ e : (atPrime p ⊗[ℤ] ((groups j).obj A)) ≃+ ((groups j).obj B),
      ∀ x, e (1 ⊗ₜ[ℤ] x) = (groups j).map l x

inductive LocalCell (p : Nat.Primes) : stableCategory.{u} → Prop
  | localized {A B} : CompactSpec.Cell A → Localizes p A B → LocalCell p B
  | iso {A B} : LocalCell p A → (A ≅ B) → LocalCell p B
  | attach {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y) :
      LocalCell p (L.obj X) → LocalCell p (L.obj Y) →
      LocalCell p (L.obj (convenientMappingCofiber f))

def localFinite : Prop :=
  ∀ (p : Nat.Primes) (A B : stableCategory.{u}), LocalCell p A → Summand B A →
    ∀ j : ℤ, ∃ _ : Module (atPrime p) ((groups j).obj B),
      Module.Finite (atPrime p) ((groups j).obj B)

def converse : Prop :=
  ∀ A : stableCategory.{u}, (∀ j : ℤ, j < 0 → Subsingleton ((groups j).obj A)) →
    FG A → Model 0 A

end IndexGeometry.TOP05.FiniteGenerationSpec
