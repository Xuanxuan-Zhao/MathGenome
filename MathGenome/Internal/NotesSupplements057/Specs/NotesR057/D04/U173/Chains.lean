import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.PieceFaces
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C15.FinitePiecewiseStokes

/-! R057-D04-173. Integer chains of displayed mixed boundaries. -/
noncomputable section
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteManifoldBoundaryAssembly.Model
open Specs.D04.C15.FinitePiecewiseStokes.Model (plainPatch)
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece Face)

namespace Specs.NotesR057.D04.U173.Chains
namespace Model
variable {d n m : ℕ} {O : Set (E n)}

def signInt (s : PointSign) : ℤ := if s.val = 1 then 1 else -1

abbrev Owner (P : Fin m → Piece d O) := (j : Fin m) × Fin (P j).count

structure Occurrence (P : Fin m → Piece d O) where
  owner : Owner P
  multiplicity : ℤ
  orientation : PointSign
  weighted : WeightedPatch d O

def original (P : Fin m → Piece d O) (a : Fin m → ℤ) (i : Owner P) : Occurrence P :=
  ⟨i, a i.1, ((P i.1).face i.2).sign, plainPatch ((P i.1).face i.2).patch⟩

def chain {P : Fin m → Piece d O} {ι : Type} [Fintype ι]
    (L : ι → Occurrence P) : PatchChain d O :=
  ∑ i, Finsupp.single (L i).weighted ((L i).multiplicity * signInt (L i).orientation)

def boundary (P : Fin m → Piece d O) (a : Fin m → ℤ) : PatchChain d O :=
  ∑ j, ∑ t, Finsupp.single (plainPatch ((P j).face t).patch)
    (a j * signInt ((P j).face t).sign)

end Model
open Model

def signIntType := PointSign → ℤ
def OwnerType := {d n m : ℕ} → {O : Set (E n)} → (Fin m → Piece d O) → Type
def OccurrenceType := OwnerType
def OccurrenceValue : OccurrenceType := @Model.Occurrence
def originalType := {d n m : ℕ} → {O : Set (E n)} → (P : Fin m → Piece d O) →
  (Fin m → ℤ) → Owner P → Occurrence P
def chainType := {d n m : ℕ} → {O : Set (E n)} → {P : Fin m → Piece d O} →
  {ι : Type} → [Fintype ι] → (ι → Occurrence P) → PatchChain d O
def boundaryType := {d n m : ℕ} → {O : Set (E n)} → (Fin m → Piece d O) →
  (Fin m → ℤ) → PatchChain d O

def signInt_castType : Prop := ∀ s : PointSign, (signInt s : ℝ) = s.val

def original_chainType : Prop :=
  ∀ {d n m : ℕ} {O : Set (E n)} (P : Fin m → Piece d O) (a : Fin m → ℤ),
    chain (original P a) = boundary P a

def local_patchType : Prop :=
  ∀ {d n : ℕ} {O : Set (E n)}, IsOpen O → ∀ (S : Set (E d)) (f : E d → E n),
    Jordan S → MapsTo f (closure S) O →
    (∀ x ∈ closure S, ∃ (U : Set (E d)) (g : E d → E n),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 g U ∧ EqOn g f (closure S ∩ U)) →
    ∃ P : Patch d O, P.region = S ∧ EqOn P.map f (closure S) ∧
      ∀ s : PointSign, (d = 0 → (0 : E d) ∈ S) →
        ∃ F : Face d O, F.patch = P ∧ F.sign = s

def chart_transportType : Prop :=
  ∀ {d n : ℕ} {O B : Set (E n)} (o : PositiveManifoldOrientation 1 d B)
    (P : Patch d O) (f : E d → E n) (s : PointSign),
    EqOn P.map f (closure P.region) →
    (∀ u ∈ closure P.region,
      ∃ (U : Set (E d)) (c : EmbeddedChart 1 d n B),
        IsOpen U ∧ u ∈ U ∧ closure P.region ∩ U ⊆ c.source ∧
        EqOn f c.toFun (closure P.region ∩ U) ∧
        ∀ v : c.source, chartSign o.atPoint c v v.property = s.val) →
    RegularPiece o P s

def matching_transportType : Prop :=
  ∀ {d n : ℕ} {O : Set (E n)} (P Q : Patch d O) (f g : E d → E n)
    (w v : E n → ℝ) {δ : ℝ} (h : LocalReparametrization P.region Q.region δ),
    EqOn P.map f (closure P.region) → EqOn Q.map g (closure Q.region) →
    EqOn f (g ∘ h.map) P.region → EqOn w v (g '' Q.region) →
    EqOn P.map (Q.map ∘ h.map) P.region ∧ EqOn w v (Q.map '' Q.region)

end Specs.NotesR057.D04.U173.Chains
