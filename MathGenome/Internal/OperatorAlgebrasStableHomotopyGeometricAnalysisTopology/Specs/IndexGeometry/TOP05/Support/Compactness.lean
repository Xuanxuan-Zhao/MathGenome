import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_4

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs JointGeometry.StableWedges.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
universe u
namespace IndexGeometry.TOP05.CompactSpec
open Spaces Sequential TriangleSpec FiniteMaps

def derivedWedge : Prop :=
  ∀ {J : Type u} (E : J → ConvenientSpectrum.{u}),
    ∃ (C : J → ConvenientSpectrum.{u}) (q : ∀ i, C i ⟶ E i),
      (∀ i, HasCWStructure (C i).obj ∧ convenientStableEquivalence (q i)) ∧
      (∀ j, Function.Bijective (wedgePiComparison C j)) ∧
      ∃ a : ∀ i, L.obj (E i) ⟶ L.obj (convenientWedge C),
        (∀ i, L.map (q i) ≫ a i = L.map (convenientWedgeSummand C i)) ∧
        Nonempty (IsColimit (Cofan.mk _ a))

/-- A map into a coproduct is supported on finitely many summands.
Test support by postcomposition with arbitrary pairs agreeing on those summands. -/
def Compact (A : stableCategory.{u}) : Prop :=
  ∀ {J : Type u} {D : J → stableCategory.{u}} (c : Cofan D), IsColimit c →
    ∀ f : A ⟶ c.pt, ∃ s : Finset J, ∀ {Z : stableCategory.{u}} (g h : c.pt ⟶ Z),
      (∀ i ∈ s, c.inj i ≫ g = c.inj i ≫ h) → f ≫ g = f ≫ h

def Sphere (A : stableCategory.{u}) : Prop :=
  ∃ (S : ConvenientSpectrum.{u}) (j : ℤ), S.obj = sphereSpectrum ∧
    Nonempty (A ≅ L.obj (convenientShift j S))

inductive Cell : stableCategory.{u} → Prop
  | zero {A} : IsZero A → Cell A
  | sphere {A} : Sphere A → Cell A
  | iso {A B} : Cell A → (A ≅ B) → Cell B
  | attach {X Y : ConvenientSpectrum.{u}} (f : X ⟶ Y) :
      Sphere (L.obj X) → Cell (L.obj Y) → Cell (L.obj (convenientMappingCofiber f))

def compactness : Prop :=
  ∀ A : stableCategory.{u}, Cell A → Compact A ∧
    ∀ (B : stableCategory.{u}) (i : B ⟶ A) (r : A ⟶ B), i ≫ r = 𝟙 B → Compact B

abbrev Term (X : Objects.{u}) (E : ConvenientSpectrum.{u}) (n : ℕ) :=
  Classes (S X.val n) (E.obj.stage n)

inductive Raise (X : Objects.{u}) (E : ConvenientSpectrum.{u}) :
    (Σ n, Term X E n) → (Σ n, Term X E n) → Prop
  | step (n : ℕ) (f : BasedMap (S X.val n) (E.obj.stage n)) :
    Raise X E ⟨n,⟦f⟧⟩ ⟨n+1,⟦(E.obj.structureMap n).comp (suspMap f)⟧⟩

abbrev Col (X : Objects.{u}) (E : ConvenientSpectrum.{u}) := Quot (Raise X E)
def stage {X : Objects.{u}} {E : ConvenientSpectrum.{u}} (n : ℕ) (a : Term X E n) :
    Col X E := Quot.mk _ ⟨n,a⟩

abbrev Fin (X : Objects.{u}) := ∃ C : basedCells X.val, finiteCells X.val C

def comparison : Prop :=
  ∃ e : ∀ X : Objects.{u}, Fin X → ∀ E : ConvenientSpectrum.{u},
    Col X E ≃ stableMap (suspensionSpectrumOf X) E,
    (∀ X hx E (f : BasedMap X.val (E.obj.stage 0)),
      e X hx E (stage 0 ⟦f⟧) = L.map ⟨suspensionSpectrumExtension f⟩) ∧
    ∀ X hx Y hy (a : BasedMap X.val Y.val) (E F : ConvenientSpectrum.{u}) (b : E ⟶ F)
      n (f : BasedMap (S Y.val n) (E.obj.stage n)),
      let g := freeMap (X := X) (Y := Y) a
      e X hx F (stage n ⟦((b.hom.level n).comp f).comp (g.hom.level n)⟧) =
        L.map g ≫ e Y hy E (stage n ⟦f⟧) ≫ L.map b
end IndexGeometry.TOP05.CompactSpec
