import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.Sobolev
variable {M : Manifold} {K : Type} [RCLike K] (E : SmoothBundle M K)
abbrev X (M : Manifold) := Fin M.dim → ℝ
abbrev chart (a : M) := extChartAt M.model a
def patch (a : M) := (chart a).source ∩ E.patch a
def domain (a : M) (U : Set M) := chart a '' (patch E a ∩ U)
def rho (d : PositiveDensity M) (a x : M) : ℝ :=
  d.value x (Pi.basisFun ℝ (Fin M.dim)) /
    |(tangentCoordChange M.model x a x).toLinearMap.det|

/-- Coefficients of density-valued dual sections relative to d. -/
abbrev DualField := ∀ x, Module.Dual K (E.fiber x)
abbrev Field := ∀ x, E.fiber x
def supp {F : M → Type} [∀ x, Zero (F x)] (f : ∀ x, F x) :=
  closure {x | f x ≠ 0}

def Test (U : Set M) (f : DualField E) : Prop :=
  IsCompact (supp f) ∧ supp f ⊆ U ∩ M.model.interior M ∧
  ∀ a v, ScalarOn M (E.patch a) (fun x => f x ((E.coord a x).symm v))

open scoped Classical in
def liftTest (d : PositiveDensity M) (a : M) (i : Fin E.rank)
    (χ : M → ℝ) (φ : X M → K) : DualField E :=
  fun x => if x ∈ patch E a then
    (((χ x / rho d a x : ℝ) : K) * φ (chart a x)) •
      ((LinearMap.proj i).comp (E.coord a x).toLinearMap)
    else 0

def TestOn (D : Set (X M)) (φ : X M → K) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- A single action on global tests enforces agreement of all local distributions
on overlaps. Continuity is the finite-order bound on each compact subset. -/
structure Distribution (d : PositiveDensity M) (U : Set M) where
  act : DualField E → K
  outside : ∀ f, ¬ Test E U f → act f = 0
  add : ∀ f g, Test E U f → Test E U g → act (f + g) = act f + act g
  linear : ∀ c : K, ∀ f, Test E U f → act (c • f) = c * act f
  bound : ∀ a i, ∀ L : Set (X M), IsCompact L →
    L ⊆ domain E a (U ∩ M.model.interior M) →
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : X M → K, TestOn L φ →
      ∀ B : ℝ, 0 ≤ B → (∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j φ y‖ ≤ B) →
        ‖act (liftTest E d a i (fun _ => 1) φ)‖ ≤ C * B

structure Partition (U : Set M) where
  count : ℕ
  center : Fin count → M
  cut : Fin count → M → ℝ
  smooth : ∀ j, ScalarOn M univ (cut j)
  nonneg : ∀ j x, x ∈ U → 0 ≤ cut j x
  subordinate : ∀ j, tsupport (cut j) ⊆ patch E (center j)
  unity : ∀ x ∈ U, ∑ j, cut j x = 1

variable {E} {d : PositiveDensity M} {U : Set M}
def frequency (ξ y : X M) := ∑ i, y i * ξ i
def complexify (z : K) : ℂ := ⟨RCLike.re z, RCLike.im z⟩

/-- Angular frequency convention, applied separately to the real and imaginary
parts of the exponential so real distributions are allowed. For H, U is compact
and open in a Hausdorff manifold, hence clopen. Extending the restricted cutoff
by zero is smooth and keeps the test supported in U. -/
def transform (P : Partition E U) (u : Distribution E d U)
    (j : Fin P.count) (i : Fin E.rank) (ξ : X M) : ℂ :=
  let χ := U.indicator (P.cut j)
  let A := fun φ => complexify (u.act (liftTest E d (P.center j) i χ φ))
  A (fun y => (Real.cos (frequency ξ y) : K)) -
    Complex.I * A (fun y => (Real.sin (frequency ξ y) : K))

def weighted (P : Partition E U) (s : ℝ) (u : Distribution E d U)
    (j : Fin P.count) (i : Fin E.rank) (ξ : X M) : ℂ :=
  ((1 + ∑ l, ξ l ^ 2 : ℝ) ^ (s / 2) : ℝ) * transform P u j i ξ

def hNorm (P : Partition E U) (s : ℝ) (u : Distribution E d U) : ℝ≥0∞ :=
  (∑ j, ∑ i, eLpNorm (weighted P s u j i) 2 volume ^ 2) ^ (1/2 : ℝ)

def H (P : Partition E U) (s : ℝ) : Set (Distribution E d U) :=
  {u | IsOpen U ∧ IsCompact U ∧ U ⊆ M.model.interior M ∧
    ∀ j i, MemLp (weighted P s u j i) 2 volume}

abbrev Word (M : Manifold) (n : ℕ) := Fin n → Fin M.dim

def partialD {n : ℕ} (w : Word M n) (φ : X M → K) (y : X M) : K :=
  iteratedFDeriv ℝ n φ y (fun j => Pi.single (w j) 1)

abbrev Action (E : SmoothBundle M K) := DualField E → K

def weakCost (d : PositiveDensity M) (P : Partition E U) (p : ℝ≥0∞)
    (A : Action E) (j : Fin P.count) (i : Fin E.rank) {n : ℕ} (w : Word M n) : ℝ≥0∞ :=
  let a := P.center j
  let D := domain E a (U ∩ M.model.interior M)
  ⨅ g : X M → K, ⨅ _ : MemLp g p (volume.restrict D) ∧
    ∀ φ : X M → K, TestOn D φ →
      (∫ y in D, g y * φ y) =
        (-1 : K)^n * A (liftTest E d a i (P.cut j) (partialD w φ)),
    eLpNorm g p (volume.restrict D)

def wNorm (d : PositiveDensity M) (P : Partition E U) (k : ℕ) (p : ℝ≥0∞)
    (A : Action E) : ℝ≥0∞ :=
  ∑ j, ∑ i, ∑ n ∈ Finset.range (k+1), ∑ w : Word M n, weakCost d P p A j i w

def W (P : Partition E U) (k : ℕ) (p : ℝ≥0∞) : Set (Distribution E d U) :=
  {u | IsOpen U ∧ 1 ≤ p ∧ wNorm d P k p u.act < ⊤}

local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

/-- Coordinate characterization of the measure associated to a positive density. -/
structure DensityMeasure (d : PositiveDensity M) where
  μ : Measure M
  formula : ∀ a : M, Measure.map (chart a) (μ.restrict (chart a).source) =
    (volume.restrict (chart a).target).withDensity
      (fun y => ENNReal.ofReal (rho d a ((chart a).symm y)))

def regularAction (ν : DensityMeasure d) (U : Set M) (v : Field E) : Action E :=
  fun f => ∫ x in U, f x (v x) ∂ν.μ

def MeasSection (ν : DensityMeasure d) (U : Set M) (v : Field E) :=
  ∀ a i, AEStronglyMeasurable (fun x => E.coord a x (v x) i)
    (ν.μ.restrict (U ∩ E.patch a))

def length (h : E.Metric) (v : Field E) (x : M) :=
  Real.sqrt (RCLike.re (h.h x (v x) (v x)))

def L2 (ν : DensityMeasure d) (h : E.Metric) (U : Set M) : Set (Distribution E d U) :=
  {u | IsOpen U ∧ ∃ v : Field E, MeasSection ν U v ∧
    MemLp (length h v) 2 (ν.μ.restrict U) ∧
    ∀ f, Test E U f → u.act f = regularAction ν U v f}

def l2Pair (ν : DensityMeasure d) (h : E.Metric) (U : Set M) (v w : Field E) : K :=
  ∫ x in U, h.h x (v x) (w x) ∂ν.μ

def InteriorTest (U : Set M) (v : Field E) :=
  E.SectionOn univ v ∧ IsCompact (supp v) ∧ supp v ⊆ U ∩ M.model.interior M

def WZero (ν : DensityMeasure d) (P : Partition E U) (k : ℕ) (p : ℝ≥0∞) :
    Set (Distribution E d U) :=
  {u | u ∈ W P k p ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ v : Field E, InteriorTest U v ∧
    wNorm d P k p (u.act - regularAction ν U v) < ε}

def HZero (ν : DensityMeasure d) (P : Partition E U) (k : ℕ) :=
  WZero ν P k 2

def Restricts (u : Distribution E d U) {V : Set M} (v : Distribution E d V) :=
  V ⊆ U ∧ ∀ f, Test E V f → v.act f = u.act f

def localSpace (S : (V : Set M) → Set (Distribution E d V)) (U : Set M) :
    Set (Distribution E d U) :=
  {u | IsOpen U ∧ ∀ V : Set M, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
    ∃ v ∈ S V, Restricts u v}

def WLoc (k : ℕ) (p : ℝ≥0∞) (U : Set M) : Set (Distribution E d U) :=
  localSpace (fun V => {v | ∃ P : Partition E V, v ∈ W P k p}) U

def HLoc (s : ℝ) (U : Set M) : Set (Distribution E d U) :=
  {u | IsOpen U ∧ ∀ a i, ∀ χ : M → ℝ, ScalarOn M univ χ → HasCompactSupport χ →
    tsupport χ ⊆ patch E a ∩ (U ∩ M.model.interior M) →
    let A := fun φ => complexify (u.act (liftTest E d a i χ φ))
    MemLp (fun ξ : X M =>
      ((1 + ∑ l, ξ l ^ 2 : ℝ) ^ (s / 2) : ℝ) *
      (A (fun y => (Real.cos (frequency ξ y) : K)) -
       Complex.I * A (fun y => (Real.sin (frequency ξ y) : K)))) 2 volume}

def component (P : Partition E U) (v : Field E) (j : Fin P.count)
    (i : Fin E.rank) (y : X M) : K :=
  let a := P.center j
  let x := (chart a).symm y
  (P.cut j x : K) * E.coord a x (v x) i

def holderCost (D : Set (X M)) (k : ℕ) (α : ℝ) (f : X M → K) : ℝ≥0∞ :=
  let F := fun n => iteratedFDerivWithin ℝ n f D
  (∑ n ∈ Finset.range (k+1), ⨆ x ∈ D, ENNReal.ofReal ‖F n x‖) +
    ⨆ x ∈ D, ⨆ y ∈ D, ⨆ _ : x ≠ y,
      ENNReal.ofReal (‖F k x - F k y‖ / dist x y ^ α)

def holderNorm (P : Partition E U) (k : ℕ) (α : ℝ) (v : Field E) : ℝ≥0∞ :=
  ∑ j, ∑ i, holderCost (domain E (P.center j) U) k α (component P v j i)

def Holder (P : Partition E U) (k : ℕ) (α : ℝ) : Set (Field E) :=
  {v | IsOpen U ∧ 0 < α ∧ α ≤ 1 ∧ holderNorm P k α v < ⊤ ∧
    ∀ j i, ContDiffOn ℝ k (component P v j i) (domain E (P.center j) U)}

end IndexGeometry.GEO12.Sobolev

namespace Specs.IndexGeometry.GEO12.Sobolev
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Sobolev
def DistributionType := {M : Manifold} → {K : Type} → [RCLike K] → (E : SmoothBundle M K) → PositiveDensity M → Set M → Type
def DistributionValue := @_root_.IndexGeometry.GEO12.Sobolev.Distribution
def PartitionType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → Set M → Type
def PartitionValue := @_root_.IndexGeometry.GEO12.Sobolev.Partition
def DensityMeasureType := {M : Manifold} → PositiveDensity M → Type
def DensityMeasureValue := @_root_.IndexGeometry.GEO12.Sobolev.DensityMeasure
def HType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {d : PositiveDensity M} → {U : Set M} → Partition E U → ℝ → Set (Distribution E d U)
def HValue := @_root_.IndexGeometry.GEO12.Sobolev.H
def hNormType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {d : PositiveDensity M} → {U : Set M} → Partition E U → ℝ → Distribution E d U → ℝ≥0∞
def hNormValue := @_root_.IndexGeometry.GEO12.Sobolev.hNorm
def WType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {d : PositiveDensity M} → {U : Set M} → Partition E U → ℕ → ℝ≥0∞ → Set (Distribution E d U)
def WValue := @_root_.IndexGeometry.GEO12.Sobolev.W
def wNormType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {U : Set M} → PositiveDensity M → Partition E U → ℕ → ℝ≥0∞ → Action E → ℝ≥0∞
def wNormValue := @_root_.IndexGeometry.GEO12.Sobolev.wNorm
def WZeroType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {d : PositiveDensity M} → {U : Set M} → DensityMeasure d → Partition E U → ℕ → ℝ≥0∞ → Set (Distribution E d U)
def WZeroValue := @_root_.IndexGeometry.GEO12.Sobolev.WZero
def HZeroType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {d : PositiveDensity M} → {U : Set M} → DensityMeasure d → Partition E U → ℕ → Set (Distribution E d U)
def HZeroValue := @_root_.IndexGeometry.GEO12.Sobolev.HZero
def WLocType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {d : PositiveDensity M} → ℕ → ℝ≥0∞ → (U : Set M) → Set (Distribution E d U)
def WLocValue := @_root_.IndexGeometry.GEO12.Sobolev.WLoc
def HLocType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {d : PositiveDensity M} → ℝ → (U : Set M) → Set (Distribution E d U)
def HLocValue := @_root_.IndexGeometry.GEO12.Sobolev.HLoc
def L2Type := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {d : PositiveDensity M} → DensityMeasure d → E.Metric → (U : Set M) → Set (Distribution E d U)
def L2Value := @_root_.IndexGeometry.GEO12.Sobolev.L2
def l2PairType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {d : PositiveDensity M} → DensityMeasure d → E.Metric → Set M → Field E → Field E → K
def l2PairValue := @_root_.IndexGeometry.GEO12.Sobolev.l2Pair
def HolderType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {U : Set M} → Partition E U → ℕ → ℝ → Set (Field E)
def HolderValue := @_root_.IndexGeometry.GEO12.Sobolev.Holder
def holderNormType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} → {U : Set M} → Partition E U → ℕ → ℝ → Field E → ℝ≥0∞
def holderNormValue := @_root_.IndexGeometry.GEO12.Sobolev.holderNorm
end Specs.IndexGeometry.GEO12.Sobolev
