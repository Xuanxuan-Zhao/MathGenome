import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Seams
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C15.FiniteManifoldBoundaryAssembly

/-! R057-D04-173. Geometric displays before any choice of boundary matching. -/
noncomputable section
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteManifoldBoundaryAssembly.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model

namespace NotesR057.D04.U173

abbrev MixedPiece (d n : ℕ) (O : Set (E n)) :=
  Cell 1 (d+1) O ⊕ CompactManifold d n O

variable {d n : ℕ} {O : Set (E n)}

namespace MixedPiece

def carrier : MixedPiece d n O → Set (E n)
  | .inl a => cellExtension a '' cube (d+1)
  | .inr m => m.carrier

def regular : MixedPiece d n O → Set (E n)
  | .inl a => cellExtension a '' interior (cube (d+1))
  | .inr m => m.carrier

def faces : MixedPiece d n O → Set (E n)
  | .inl a => cellExtension a '' frontier (cube (d+1))
  | .inr _ => ∅

def admissible : MixedPiece d n O → Prop
  | .inl a => InjOn (cellExtension a) (cube (d+1)) ∧
      ∀ x ∈ cube (d+1), Function.Injective (fderiv ℝ (cellExtension a) x)
  | .inr _ => True

def HasIntegral (p : MixedPiece d n O) (η : FormField n (d+1)) (v : ℝ) : Prop :=
  match p with
  | .inl a => cellIntegral a η = v
  | .inr m => ∀ P : SignedChartPartition m.orientation
      (topSupport (ambientRestriction (r := 1) (M := m.carrier) η)),
      orientedIntegral (ambientRestriction (r := 1) η) P = v

def Represents (p : MixedPiece d n O) {K M : Set (E n)}
    (o : PositiveManifoldOrientation 1 (d+1) M)
    (R : PieceRepresentation K M o O) : Prop :=
  match p with
  | .inl a => ∃ hi hr hK hM c hs hf hp,
      R = .cell a hi hr hK hM c hs hf hp
  | .inr m => HEq o m.orientation ∧ ∃ h hO, R = .manifold h hO

end MixedPiece

variable {ι : Type} [Fintype ι]

def MixedDisplay (p : ι → MixedPiece d n O) (D : GeometricDecomposition (d+1) n O)
    (e : Fin D.count ≃ ι) : Prop :=
  D.carrier = ⋃ i, (p i).carrier ∧
  D.seams.carrier = (⋃ i, ⋃ j : {j : ι // j ≠ i}, (p i).carrier ∩ (p j.val).carrier) ∪
    (⋃ i, (p i).faces) ∧
  ∀ i, D.piece i = (p (e i)).carrier ∧ D.regular i = (p (e i)).regular ∧
    (p (e i)).Represents (D.orientation i) (D.representation i) ∧
    ∀ η v, (D.representation i).HasIntegral η v ↔ (p (e i)).HasIntegral η v

/-- The overlap bound alone suffices, even without separate interior conditions. -/
def mixed_geometryType : Prop :=
  ∀ {d n : ℕ} {O : Set (E n)}, d+1 ≤ n → IsOpen O →
  ∀ {ι : Type} [Fintype ι] (p : ι → MixedPiece d n O),
    (∀ i, (p i).admissible) →
    (∀ i j, i ≠ j → ∃ T : Set (Set (E n)), T.Countable ∧
      (∀ B ∈ T, LowerPiece d n B) ∧ (p i).carrier ∩ (p j).carrier ⊆ ⋃₀ T) →
  ∃ D : GeometricDecomposition (d+1) n O, ∃ e : Fin D.count ≃ ι,
    MixedDisplay p D e ∧
    (∀ x, x ∉ D.seams.carrier →
      (∑ i, (p i).carrier.indicator (fun _ => (1 : ℝ)) x) =
        D.carrier.indicator (fun _ => (1 : ℝ)) x) ∧
    ∀ η : FormField n (d+1), IsCrForm (some 0) O η →
      (∀ i, ∃ v, (p i).HasIntegral η v) ∧
      (∀ v : ι → ℝ, (∀ i, (p i).HasIntegral η (v i)) →
        geometricUnionIntegral D η = ∑ i, v i) ∧
      (∃! v, HasGeometricUnionIntegral D η v) ∧
      ∀ F : GeometricDecomposition (d+1) n O,
        CompatibleRegularDecompositions D.toRegularDecomposition F.toRegularDecomposition →
        geometricUnionIntegral D η = geometricUnionIntegral F η

end NotesR057.D04.U173
