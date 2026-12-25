import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomIso
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

noncomputable section

open Geo0702.CoverComplex (column)
open Geo0702.CoverComplex.Spec (Tuple intersection pairOn simplexInclusion)
open P202Specs.SmallChainHomology (OpenCover)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.CohomologyPairs (relativeCochains)
open P202Specs.RelativeCupProduct (relativeCocycleValue)
open P202Specs.SingularChains (Simplex)
open Geo0702.Cohomology.Spec (Relative)

namespace JointGeometry.ThomIso.Specs

universe u v

variable {P : Pair.{u}} {ι : Type v} [LinearOrder ι]

abbrev ColumnCycleCoordinates (U : OpenCover P.space ι) (p q : ℕ) :=
  (column F₂ (P := P) U p).cycles q → ∀ t : Tuple ι p,
    (relativeCochains F₂ F₂ (pairOn P (intersection (P := P) U t))).cycles (q : ℤ)

abbrev ColumnClassEquivalence (U : OpenCover P.space ι) (p q : ℕ) :=
  (column F₂ (P := P) U p).homology q ≃
    ∀ t : Tuple ι p, Relative F₂ (pairOn P (intersection (P := P) U t)) (q : ℤ)

def CycleEvaluation (U : OpenCover P.space ι) (p q : ℕ)
    (cycleAt : ColumnCycleCoordinates (P := P) U p q) : Prop :=
  ∀ (a : (column F₂ (P := P) U p).cycles q) (t : Tuple ι p)
    (σ : Simplex (pairOn P (intersection (P := P) U t)).space q),
    relativeCocycleValue F₂ (pairOn P (intersection (P := P) U t)) q
        (cycleAt a t) (Finsupp.single σ 1) =
      ((column F₂ (P := P) U p).iCycles q a t).val
        (simplexInclusion P (intersection (P := P) U t) q σ)

def ClassCoordinates (U : OpenCover P.space ι) (p q : ℕ)
    (cycleAt : ColumnCycleCoordinates (P := P) U p q)
    (e : ColumnClassEquivalence (P := P) U p q) : Prop :=
  ∀ (a : (column F₂ (P := P) U p).cycles q) (t : Tuple ι p),
    e ((column F₂ (P := P) U p).homologyπ q a) t =
      (relativeCochains F₂ F₂ (pairOn P (intersection (P := P) U t))).homologyπ
        (q : ℤ) (cycleAt a t)

/-- The unrestricted product comparison, specified by singular simplex evaluations
and passage to the classes of the resulting local cycles. -/
def columnCoordinates_type : Prop :=
  ∀ {P : Pair.{u}} {ι : Type v} [LinearOrder ι] (U : OpenCover P.space ι) (p q : ℕ),
    ∃ (cycleAt : ColumnCycleCoordinates (P := P) U p q)
      (e : ColumnClassEquivalence (P := P) U p q),
      CycleEvaluation U p q cycleAt ∧ ClassCoordinates U p q cycleAt e

end JointGeometry.ThomIso.Specs
