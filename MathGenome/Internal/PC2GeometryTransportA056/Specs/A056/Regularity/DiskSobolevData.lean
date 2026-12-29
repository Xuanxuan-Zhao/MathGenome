import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Holder

noncomputable section
open MeasureTheory
open scoped ContDiff NNReal InnerProductSpace

namespace A056

/-- An open disk in Euclidean coordinates. -/
structure Disk (m : ℕ) where
  dim_pos : 0 < m
  center : E m
  radius : ℝ
  radius_pos : 0 < radius

namespace Disk

def domain {m : ℕ} (D : Disk m) : Set (E m) :=
  Metric.ball D.center D.radius

def measure {m : ℕ} (D : Disk m) : Measure (E m) :=
  (euclideanVolume m).restrict D.domain

/-- The plane is the range of the affine orthonormal chart. -/
def inPlane {m n : ℕ} (D : Disk m) (chart : E m →ᵃⁱ[ℝ] E n) : Set (E n) :=
  chart '' D.domain

def IsTest {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Disk m) (φ : E m → F) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D.domain

/-- Columns of a q by m matrix, with the Hilbert–Schmidt norm. -/
abbrev Jacobian (m q : ℕ) := PiLp 2 (fun _ : Fin m => E q)

def partialD {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E m → F) (i : Fin m) (x : E m) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def jacobian {m q : ℕ} (f : E m → E q) (x : E m) : Jacobian m q :=
  WithLp.toLp 2 (fun i => partialD f i x)

/-- Both coordinates are already taken modulo equality a.e. on the disk. -/
abbrev Pair {m : ℕ} (D : Disk m) (q : ℕ) :=
  WithLp 2 (Lp (E q) 2 D.measure × Lp (Jacobian m q) 2 D.measure)

def W12 {m : ℕ} (D : Disk m) (q : ℕ) : Set (D.Pair q) :=
  {u | ∀ (i : Fin m) (j : Fin q) (φ : E m → ℝ), D.IsTest φ →
    (∫ x, u.fst x j * partialD φ i x ∂D.measure) =
      -(∫ x, u.snd x i j * φ x ∂D.measure)}

def normSq {m : ℕ} (D : Disk m) {q : ℕ} (u : D.Pair q) : ℝ :=
  ∫ x, ‖u.fst x‖ ^ 2 + ‖u.snd x‖ ^ 2 ∂D.measure

def testPairs {m : ℕ} (D : Disk m) (q : ℕ) : Set (D.Pair q) :=
  {u | ∃ φ : E m → E q, D.IsTest φ ∧
    u.fst =ᵐ[D.measure] φ ∧ u.snd =ᵐ[D.measure] jacobian φ}

def W012 {m : ℕ} (D : Disk m) (q : ℕ) : Set (D.Pair q) :=
  D.W12 q ∩ closure (D.testPairs q)

/-- Scalar solution, using the unique row of the weak Jacobian. -/
def SolvesDiv {m : ℕ} (D : Disk m) (A : E m → E m →L[ℝ] E m)
    (F : E m → E m) (w : D.Pair 1) : Prop :=
  w ∈ D.W12 1 ∧ ∀ φ : E m → ℝ, D.IsTest φ →
    (∫ x, ⟪A x (WithLp.toLp 2 (fun i => w.snd x i 0)),
      WithLp.toLp 2 (fun i => partialD φ i x)⟫_ℝ ∂D.measure) =
    (∫ x, ⟪F x, WithLp.toLp 2 (fun i => partialD φ i x)⟫_ℝ ∂D.measure)

def IsHarmonic {m q : ℕ} (D : Disk m) (u : E m → E q) : Prop :=
  ContDiffOn ℝ ∞ u D.domain ∧ ∀ x ∈ D.domain, ∀ j : Fin q,
    ∑ i : Fin m, partialD (partialD (fun y => u y j) i) i x = 0

def HasHarmonicRep {m : ℕ} (D : Disk m) {q : ℕ} (w : D.Pair q) : Prop :=
  w ∈ D.W12 q ∧ ∃ u : E m → E q, D.IsHarmonic u ∧ w.fst =ᵐ[D.measure] u

def LocalHolder {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Disk m) (k : ℕ) (α : ℝ≥0) (u : E m → F) : Prop :=
  ContDiffOn ℝ k u D.domain ∧ ∀ B : Disk m, closure B.domain ⊆ D.domain →
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k u) B.domain

end Disk

namespace DiskSobolevDataSpec
open Disk

def DiskType := ℕ → Type
def DiskValue : DiskType := @A056.Disk

def domainType := ∀ {m : ℕ}, Disk m → Set (E m)
def domainValue : domainType := @A056.Disk.domain

def measureType := ∀ {m : ℕ}, Disk m → Measure (E m)
def measureValue : measureType := @A056.Disk.measure

def inPlaneType := ∀ {m n : ℕ}, Disk m → (E m →ᵃⁱ[ℝ] E n) → Set (E n)
def inPlaneValue : inPlaneType := @A056.Disk.inPlane

def IsTestType := ∀ {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], Disk m → (E m → F) → Prop
def IsTestValue : IsTestType := @A056.Disk.IsTest

def JacobianType := ℕ → ℕ → Type
def JacobianValue : JacobianType := @A056.Disk.Jacobian

def partialDType := ∀ {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], (E m → F) → Fin m → E m → F
def partialDValue : partialDType := @A056.Disk.partialD

def jacobianType := ∀ {m q : ℕ}, (E m → E q) → E m → Jacobian m q
def jacobianValue : jacobianType := @A056.Disk.jacobian

def PairType := ∀ {m : ℕ}, Disk m → ℕ → Type
def PairValue : PairType := @A056.Disk.Pair

def W12Type := ∀ {m : ℕ} (D : Disk m) (q : ℕ), Set (D.Pair q)
def W12Value : W12Type := @A056.Disk.W12

def normSqType := ∀ {m : ℕ} (D : Disk m) {q : ℕ}, D.Pair q → ℝ
def normSqValue : normSqType := @A056.Disk.normSq

def testPairsType := ∀ {m : ℕ} (D : Disk m) (q : ℕ), Set (D.Pair q)
def testPairsValue : testPairsType := @A056.Disk.testPairs

def W012Type := ∀ {m : ℕ} (D : Disk m) (q : ℕ), Set (D.Pair q)
def W012Value : W012Type := @A056.Disk.W012

def SolvesDivType := ∀ {m : ℕ} (D : Disk m), (E m → E m →L[ℝ] E m) → (E m → E m) → D.Pair 1 → Prop
def SolvesDivValue : SolvesDivType := @A056.Disk.SolvesDiv

def IsHarmonicType := ∀ {m q : ℕ}, Disk m → (E m → E q) → Prop
def IsHarmonicValue : IsHarmonicType := @A056.Disk.IsHarmonic

def HasHarmonicRepType := ∀ {m : ℕ} (D : Disk m) {q : ℕ}, D.Pair q → Prop
def HasHarmonicRepValue : HasHarmonicRepType := @A056.Disk.HasHarmonicRep

def LocalHolderType := ∀ {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], Disk m → ℕ → ℝ≥0 → (E m → F) → Prop
def LocalHolderValue : LocalHolderType := @A056.Disk.LocalHolder

def normSq_eq : Prop := ∀ {m q : ℕ} (D : Disk m) (u : D.Pair q), D.normSq u = ‖u‖ ^ 2

end DiskSobolevDataSpec
end A056
