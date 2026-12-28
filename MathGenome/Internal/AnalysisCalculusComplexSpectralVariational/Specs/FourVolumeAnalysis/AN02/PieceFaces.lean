import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C15.FiniteManifoldBoundaryAssembly

/-! Finite piecewise Stokes data. The index d is the face dimension.
The common target O is also the ambient form domain. -/
noncomputable section
open Set
namespace Specs.FourVolumeAnalysis.AN02.PieceFaces
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteManifoldBoundaryAssembly.Model
open Specs.D04.C15.GeneralizedStokes.Model

namespace Model
variable {d n m : ℕ} {O : Set (E n)}

structure Face (d : ℕ) {n : ℕ} (O : Set (E n)) where
  patch : Patch d O
  sign : PointSign
  point : d = 0 → (0 : E d) ∈ patch.region

/-- Upper minus lower with alternating coordinate sign. The equivalence
counts even coincident or collapsed faces separately. -/
def CellDisplay (c : Cell 1 (d+1) O) (F : Fin m → Face d O) : Prop :=
  ∃ e : (Fin (d+1) × Bool) ≃ Fin m, ∀ i b,
    (F (e (i,b))).patch.region = cube d ∧
    EqOn (F (e (i,b))).patch.map (cellExtension (cellFace c i b)) (cube d) ∧
    (F (e (i,b))).sign.val = (-1 : ℝ) ^ i.val * (if b then 1 else -1)

/-- In a positive-dimensional boundary, both self-overlap and overlap
between different patches are confined to lower-dimensional seams.
The cover may omit seams, as in D04 regular_display_integral. -/
def RegularDisplay {B : Set (E n)} (o : PositiveManifoldOrientation 1 d B)
    (F : Fin m → Face d O) : Prop :=
  (∀ t, RegularPiece o (F t).patch (F t).sign) ∧
  ∃ Z : Seams n, (∀ i, Z.dim i < d) ∧
    (∀ t u, u ∈ (F t).patch.region → ∀ v, v ∈ (F t).patch.region → u ≠ v →
      (F t).patch.map u = (F t).patch.map v → (F t).patch.map u ∈ Z.carrier) ∧
    (∀ i j, i ≠ j → ((F i).patch.map '' (F i).patch.region) ∩
      ((F j).patch.map '' (F j).patch.region) ⊆ Z.carrier) ∧
    B ⊆ (⋃ t, (F t).patch.map '' (F t).patch.region) ∪ Z.carrier

def ManifoldDisplay : {d : ℕ} → CompactManifold d n O → (Fin m → Face d O) → Prop
  | 0, M, F =>
    ∃ o : ZeroManifoldOrientation (intrinsicBoundary 1 1 M.carrier),
      OutwardFirst 0 M.orientation o ∧
      ∃ e : Fin m ≃ intrinsicBoundary 1 1 M.carrier,
        ∀ i, (F i).patch.map 0 = (e i).val ∧ (F i).sign = o (e i)
  | d+1, M, F =>
    ∃ o : PositiveManifoldOrientation 1 (d+1) (intrinsicBoundary 1 (d+2) M.carrier),
      OutwardFirst (d+1) M.orientation o ∧ RegularDisplay o F

structure Piece (d : ℕ) {n : ℕ} (O : Set (E n)) where
  body : Cell 1 (d+1) O ⊕ CompactManifold d n O
  count : ℕ
  face : Fin count → Face d O
  induced : Sum.elim (fun c => CellDisplay c face) (fun M => ManifoldDisplay M face) body

structure Family (d n : ℕ) where
  domain : Set (E n)
  isOpen : IsOpen domain
  count : ℕ
  piece : Fin count → Piece d domain
  weight : Fin count → ℝ

abbrev Occurrence (A : Family d n) := (j : Fin A.count) × Fin (A.piece j).count

def faceAt (A : Family d n) (i : Occurrence A) : Face d A.domain :=
  (A.piece i.1).face i.2

def weightAt (A : Family d n) (i : Occurrence A) : ℝ := A.weight i.1

/-- With factor -1 this compares opposite induced orientations, and with
factor +1 it identifies an outer face with its prescribed orientation.
In dimension zero the unique parameter change has positive sign. -/
def Directed (factor : ℝ) (P Q : Face d O) : Prop :=
  if d = 0 then
    P.patch.map 0 = Q.patch.map 0 ∧ P.sign.val = factor * Q.sign.val
  else
    ∃ δ : PointSign, ∃ h : LocalReparametrization P.patch.region Q.patch.region δ.val,
      EqOn P.patch.map (Q.patch.map ∘ h.map) P.patch.region ∧
      P.sign.val * δ.val = factor * Q.sign.val

def Matched (A : Family d n) (i j : Occurrence A) : Prop :=
  weightAt A i = weightAt A j ∧ Directed (-1) (faceAt A i) (faceAt A j)

structure Outer (d : ℕ) {n : ℕ} (O : Set (E n)) where
  count : ℕ
  face : Fin count → Face d O
  weight : Fin count → ℝ

/-- The right summand enumerates two-element orbits. It suffices to
supply the directed change from the false side to the true side. -/
structure Assembly (A : Family d n) (B : Outer d A.domain) where
  pairs : ℕ
  index : (Fin B.count ⊕ (Fin pairs × Bool)) ≃ Occurrence A
  internal : ∀ i, Matched A (index (.inr (i,false))) (index (.inr (i,true)))
  external : ∀ t, weightAt A (index (.inl t)) = B.weight t ∧
    Directed 1 (faceAt A (index (.inl t))) (B.face t)

/-- Transport the involution exchanging the two sides, fixing outer indices. -/
def pairing {A : Family d n} {B : Outer d A.domain} (D : Assembly A B) :
    Equiv.Perm (Occurrence A) :=
  D.index.symm.trans ((Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩)).trans D.index)

end Model

abbrev FaceType := (d : ℕ) → {n : ℕ} → Set (E n) → Type
def FaceValue : FaceType := @Model.Face

abbrev CellDisplayType := {d n m : ℕ} → {O : Set (E n)} → Cell 1 (d+1) O → (Fin m → Model.Face d O) → Prop
def CellDisplayValue : CellDisplayType := @Model.CellDisplay

abbrev RegularDisplayType := {d n m : ℕ} → {O B : Set (E n)} → PositiveManifoldOrientation 1 d B → (Fin m → Model.Face d O) → Prop
def RegularDisplayValue : RegularDisplayType := @Model.RegularDisplay

abbrev ManifoldDisplayType := {n m : ℕ} → {O : Set (E n)} → {d : ℕ} → CompactManifold d n O → (Fin m → Model.Face d O) → Prop
def ManifoldDisplayValue : ManifoldDisplayType := @Model.ManifoldDisplay

abbrev PieceType := (d : ℕ) → {n : ℕ} → Set (E n) → Type
def PieceValue : PieceType := @Model.Piece

abbrev FamilyType := ℕ → ℕ → Type
def FamilyValue : FamilyType := @Model.Family

abbrev OccurrenceType := {d n : ℕ} → Model.Family d n → Type
def OccurrenceValue : OccurrenceType := @Model.Occurrence

abbrev faceAtType := {d n : ℕ} → (A : Model.Family d n) → Model.Occurrence A → Model.Face d A.domain
def faceAtValue : faceAtType := @Model.faceAt

abbrev weightAtType := {d n : ℕ} → (A : Model.Family d n) → Model.Occurrence A → ℝ
def weightAtValue : weightAtType := @Model.weightAt

abbrev DirectedType := {d n : ℕ} → {O : Set (E n)} → ℝ → Model.Face d O → Model.Face d O → Prop
def DirectedValue : DirectedType := @Model.Directed

abbrev MatchedType := {d n : ℕ} → (A : Model.Family d n) → Model.Occurrence A → Model.Occurrence A → Prop
def MatchedValue : MatchedType := @Model.Matched

abbrev OuterType := (d : ℕ) → {n : ℕ} → Set (E n) → Type
def OuterValue : OuterType := @Model.Outer

abbrev AssemblyType := {d n : ℕ} → (A : Model.Family d n) → Model.Outer d A.domain → Type
def AssemblyValue : AssemblyType := @Model.Assembly

abbrev pairingType := {d n : ℕ} → {A : Model.Family d n} → {B : Model.Outer d A.domain} → Model.Assembly A B → Equiv.Perm (Model.Occurrence A)
def pairingValue : pairingType := @Model.pairing

open Model

def pairing_involutiveType : Prop :=
  ∀ {d n : ℕ} {A : Family d n} {B : Outer d A.domain} (D : Assembly A B),
    Function.Involutive (pairing D)

def pairing_fixedType : Prop :=
  ∀ {d n : ℕ} {A : Family d n} {B : Outer d A.domain} (D : Assembly A B)
    (i : Occurrence A), pairing D i = i ↔ ∃ t, D.index (.inl t) = i

end Specs.FourVolumeAnalysis.AN02.PieceFaces
