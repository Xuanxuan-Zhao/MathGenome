import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Forms
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open MeasureTheory
open scoped ContDiff ComplexConjugate
namespace FourVolumes.AN05

/-- Derivatives taken in the open set extend continuously to its closure.
No differentiability of the given exterior values is required. -/
def UpToClosure : {n : ℕ} → {F : Type} → [NormedAddCommGroup F] → [NormedSpace ℝ F] → WithTop ℕ∞ → Set (Cn n) → (Cn n → F) → Prop :=
  fun {n} {F} _ _ k G f =>
    ContinuousOn f (closure G) ∧ ContDiffOn ℝ k f G ∧
    ∀ j : ℕ, j ≤ k → ∃ A : Cn n → (Cn n [×j]→L[ℝ] F),
      ContinuousOn A (closure G) ∧ Set.EqOn A (iteratedFDeriv ℝ j f) G

def C1UpToClosure : {n : ℕ} → {F : Type} → [NormedAddCommGroup F] → [NormedSpace ℝ F] → Set (Cn n) → (Cn n → F) → Prop :=
  fun G f => UpToClosure 1 G f

def FormUpToClosure : {n : ℕ} → WithTop ℕ∞ → Set (Cn n) → FunctionForm n → Prop :=
  fun k G α => ∀ I J, UpToClosure k G (α I J)

/-- Local defining function, negative inside. -/
def DefinesBoundaryAt : {n : ℕ} → WithTop ℕ∞ → Set (Cn n) → (Cn n → ℝ) → Cn n → Prop :=
  fun k G r x => r x = 0 ∧ fderiv ℝ r x ≠ 0 ∧
    ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ k r U ∧
      ∀ y ∈ U, y ∈ G ↔ r y < 0

def HasRegularBoundary : {n : ℕ} → WithTop ℕ∞ → Set (Cn n) → Prop :=
  fun k G => IsOpen G ∧ ∀ x ∈ frontier G, ∃ r, DefinesBoundaryAt k G r x

def IsDefiningFunction : {n : ℕ} → WithTop ℕ∞ → Set (Cn n) → (Cn n → ℝ) → Prop :=
  fun k G r => IsOpen G ∧ ∀ x ∈ frontier G, DefinesBoundaryAt k G r x

def SmoothBoundedDomain : {n : ℕ} → Set (Cn n) → Prop :=
  fun G => IsDomain G ∧ Bornology.IsBounded G ∧ HasRegularBoundary ∞ G

abbrev FaceSpace : ℕ → Type :=
  fun n => Fin (n * 2 - 1) → ℝ

structure BoundaryFace (n : ℕ) where
  source : Set (FaceSpace n)
  param : FaceSpace n → Cn n

structure BoundaryAtlas (n : ℕ) where
  count : ℕ
  face : Fin count → BoundaryFace n

def faceFrame : {n : ℕ} → BoundaryFace n → FaceSpace n → Fin (n * 2 - 1) → Cn n :=
  fun F t j => fderiv ℝ F.param t (Pi.single j 1)

/-- Square root of the real Euclidean Gram determinant. -/
def faceArea : {n : ℕ} → BoundaryFace n → FaceSpace n → ℝ :=
  fun F t => Real.sqrt (Matrix.of fun i j =>
    ∑ a, ((conj (faceFrame F t i a)) * faceFrame F t j a).re).det

/-- An outward transverse direction followed by the parameter frame
must be positive for dx₁ ∧ dy₁ ∧ ... ∧ dxₙ ∧ dyₙ. -/
def OutwardFace : {n : ℕ} → Set (Cn n) → BoundaryFace n → Prop :=
  fun {n} G F =>
    IsOpen F.source ∧ ContDiffOn ℝ 1 F.param F.source ∧
    Set.InjOn F.param F.source ∧ F.param '' F.source ⊆ frontier G ∧
    IntegrableOn (faceArea F) F.source ∧
    ∀ t ∈ F.source, ∃ r v, DefinesBoundaryAt 1 G r (F.param t) ∧
      0 < fderiv ℝ r (F.param t) v ∧
      0 < (evalForm (volumeForm n) (Fin.cons v (faceFrame F t))).re

def boundarySeams : {n : ℕ} → Set (Cn n) → BoundaryAtlas n → Set (Cn n) :=
  fun G A => frontier G \ ⋃ i, (A.face i).param '' (A.face i).source

/-- Finite geometric cover as in AN02 RegularDisplay and D04 C15 Seams.
Each parametrization admits local C¹ extensions at its compact parameter set. -/
def HasSeamCover : {n : ℕ} → Set (Cn n) → Prop :=
  fun {n} S => ∃ (m : ℕ) (d : Fin m → ℕ)
    (K : ∀ i, Set (Fin (d i) → ℝ)) (p : ∀ i, (Fin (d i) → ℝ) → Cn n),
    (∀ i, d i < n * 2 - 1) ∧ (∀ i, IsCompact (K i)) ∧
    (∀ i, ∀ x ∈ K i, ∃ g, ContDiffAt ℝ 1 g x ∧
      p i =ᶠ[nhdsWithin x (K i)] g) ∧
    S ⊆ ⋃ i, p i '' K i

/-- The more general measure-only convention retained for comparison. -/
def NullSeamAtlas : {n : ℕ} → Set (Cn n) → BoundaryAtlas n → Prop :=
  fun {n} G A => (∀ i, OutwardFace G (A.face i)) ∧
    Pairwise (fun i j => Disjoint ((A.face i).param '' (A.face i).source)
      ((A.face j).param '' (A.face j).source)) ∧
    Measure.hausdorffMeasure ((n * 2 - 1 : ℕ) : ℝ) (boundarySeams G A) = 0

def NullSeamOpen : {n : ℕ} → Set (Cn n) → Prop :=
  fun G => IsOpen G ∧ ∃ A, NullSeamAtlas G A

def NullSeamDomain : {n : ℕ} → Set (Cn n) → Prop :=
  fun G => IsDomain G ∧ Bornology.IsBounded G ∧ NullSeamOpen G

/-- Open regular faces are disjoint once seams have been removed. -/
def IsOutwardAtlas : {n : ℕ} → Set (Cn n) → BoundaryAtlas n → Prop :=
  fun G A => (∀ i, OutwardFace G (A.face i)) ∧
    Pairwise (fun i j => Disjoint ((A.face i).param '' (A.face i).source)
      ((A.face j).param '' (A.face j).source)) ∧
    HasSeamCover (boundarySeams G A)

def PiecewiseSmoothOpen : {n : ℕ} → Set (Cn n) → Prop :=
  fun G => IsOpen G ∧ ∃ A, IsOutwardAtlas G A

def PiecewiseSmoothDomain : {n : ℕ} → Set (Cn n) → Prop :=
  fun G => IsDomain G ∧ Bornology.IsBounded G ∧ PiecewiseSmoothOpen G

def facePullback : {n : ℕ} → BoundaryFace n → FunctionForm n → FaceSpace n → ℂ :=
  fun F α t => evalForm (fun I J => α I J (F.param t)) (faceFrame F t)

def boundaryIntegral : {n : ℕ} → BoundaryAtlas n → FunctionForm n → ℂ :=
  fun A α => ∑ i, ∫ t in (A.face i).source, facePullback (A.face i) α t

def surfaceIntegral : {n : ℕ} → {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → [CompleteSpace E] → BoundaryAtlas n → (Cn n → E) → E :=
  fun A f => ∑ i, ∫ t in (A.face i).source,
    faceArea (A.face i) t • f ((A.face i).param t)

namespace Expected

def HasSeamCoverType := {n : ℕ} → Set (Cn n) → Prop

def atlasToNullSeam : Prop :=
  ∀ {n : ℕ} {G : Set (Cn n)} {A : BoundaryAtlas n}, IsOutwardAtlas G A → NullSeamAtlas G A

def UpToClosureType := {n : ℕ} → {F : Type} → [NormedAddCommGroup F] → [NormedSpace ℝ F] → WithTop ℕ∞ → Set (Cn n) → (Cn n → F) → Prop

def C1UpToClosureType := {n : ℕ} → {F : Type} → [NormedAddCommGroup F] → [NormedSpace ℝ F] → Set (Cn n) → (Cn n → F) → Prop

def FormUpToClosureType := {n : ℕ} → WithTop ℕ∞ → Set (Cn n) → FunctionForm n → Prop

def DefinesBoundaryAtType := {n : ℕ} → WithTop ℕ∞ → Set (Cn n) → (Cn n → ℝ) → Cn n → Prop

def HasRegularBoundaryType := {n : ℕ} → WithTop ℕ∞ → Set (Cn n) → Prop

def IsDefiningFunctionType := {n : ℕ} → WithTop ℕ∞ → Set (Cn n) → (Cn n → ℝ) → Prop

def SmoothBoundedDomainType := {n : ℕ} → Set (Cn n) → Prop

def FaceSpaceType := ℕ → Type

def faceFrameType := {n : ℕ} → BoundaryFace n → FaceSpace n → Fin (n * 2 - 1) → Cn n

def faceAreaType := {n : ℕ} → BoundaryFace n → FaceSpace n → ℝ

def OutwardFaceType := {n : ℕ} → Set (Cn n) → BoundaryFace n → Prop

def boundarySeamsType := {n : ℕ} → Set (Cn n) → BoundaryAtlas n → Set (Cn n)

def NullSeamAtlasType := {n : ℕ} → Set (Cn n) → BoundaryAtlas n → Prop

def IsOutwardAtlasType := {n : ℕ} → Set (Cn n) → BoundaryAtlas n → Prop

def NullSeamOpenType := {n : ℕ} → Set (Cn n) → Prop

def PiecewiseSmoothOpenType := {n : ℕ} → Set (Cn n) → Prop

def NullSeamDomainType := {n : ℕ} → Set (Cn n) → Prop

def PiecewiseSmoothDomainType := {n : ℕ} → Set (Cn n) → Prop

def facePullbackType := {n : ℕ} → BoundaryFace n → FunctionForm n → FaceSpace n → ℂ

def boundaryIntegralType := {n : ℕ} → BoundaryAtlas n → FunctionForm n → ℂ

def surfaceIntegralType := {n : ℕ} → {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → [CompleteSpace E] → BoundaryAtlas n → (Cn n → E) → E

def BoundaryFaceValue := BoundaryFace

def BoundaryFaceType := ℕ → Type

def BoundaryAtlasValue := BoundaryAtlas

def BoundaryAtlasType := ℕ → Type

end Expected
end FourVolumes.AN05
