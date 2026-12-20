import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ChernNormalization
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

noncomputable section

open CategoryTheory
open P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec Geo0702.Augmentation.Spec
open Geo0702.LogClass.Spec Geo0702.ChernNormalization.Spec
open Specs.Geo0702.Spin.Lines
open scoped BigOperators

namespace Geo0702.CircleBundles.Spec

universe u v w
variable {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] {U : OpenCover X ι}

/-- The oriented evaluation of a nerve cochain on an arbitrary ordered list
of indices, with zero on repetitions. -/
def alternating {n : ℕ} (a : NerveCochain U n) (s : Fin (n+1) → ι) : ℤ :=
  if h : Function.Injective s then
    ((Equiv.Perm.sign (sortingPerm s h) : ℤˣ) : ℤ) * a.val (sorted s h)
  else 0

def partitionLog (ρ : PartitionOfUnity ι X Set.univ) (a : NerveCochain U 2)
    (i j : ι) (x : X) : ℝ :=
  ∑ᶠ l : ι, ρ l x * (alternating a ![l, i, j] : ℝ)

def realizeType : Prop :=
  ∀ {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] (U : OpenCover X ι)
    (ρ : PartitionOfUnity ι X Set.univ),
    ρ.IsSubordinate U.sets →
    ∀ a : NerveCochain U 2, nerveD (P := AbsolutePair X) ℤ U 2 a = 0 →
    ∃ (T : Presentation U) (t : Logarithms T),
      t.value = partitionLog ρ a ∧ IsDefect t a

def trivializeType : Prop :=
  ∀ {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] (U : OpenCover X ι)
    (ρ : PartitionOfUnity ι X Set.univ),
    ρ.IsSubordinate U.sets →
    ∀ {T : Presentation U} (t : Logarithms T) (b : NerveCochain U 1),
      IsDefect t (nerveD (P := AbsolutePair X) ℤ U 1 b) →
      ∃ s : ι → X → ℝ, (∀ i, ContinuousOn (s i) (U.sets i)) ∧
        ∀ i j x, x ∈ U.sets i → x ∈ U.sets j →
          T.val.g i j x = Specs.Geo0702.Spin.UnitCircle.unitExpValue (s j x - s i x)

open Specs.Geo0702.Spin.LineBundles in
abbrev LineClasses (X : Type u) [TopologicalSpace X] :=
  Classes (ContinuousRegularity (G := Circle) (X := X))

open Specs.Geo0702.Spin.LineBundles in
def ofLine {X : Type u} [TopologicalSpace X] {ι : Type v} (L : HermitianLine X ι) :
    LineClasses X :=
  Quot.mk _ ⟨reindex L, (reindex L).continuousOn_g⟩

/-- A map on the existing quotient of Hermitian lines, characterized on
every good cover by restriction of the positive Thom class. -/
structure IsClassification {X : TopCat.{u}} (c : LineClasses X → Class X) : Prop where
  bijective : Function.Bijective c
  thom : ∀ {ι : Type v} [LinearOrder ι] {U : OpenCover X ι}, GoodCover U →
    ∀ (T : Presentation U) (h : ∃ t, IsComplexThom T.val t),
      c (ofLine T.val) = firstChern T.val h
  tensor : ∀ {ι κ : Type u} (L : HermitianLine X ι) (N : HermitianLine X κ),
    c (ofLine (Specs.Geo0702.Spin.Lines.tensor L N)) = c (ofLine L) + c (ofLine N)

def classificationType : Prop :=
  ∀ (X : TopCat.{u}) [TopologicalSpace.MetrizableSpace X] [LocallyPathConnectedSpace X],
    (∃ (ι : Type v) (_ : LinearOrder ι) (U : OpenCover X ι), GoodCover U ∧
      LocallyFinite U.sets) →
    ∃ c : LineClasses X → Class X, IsClassification.{u,v} c

def naturalityType : Prop :=
  ∀ {X Y : TopCat.{u}} {cX : LineClasses X → Class X} {cY : LineClasses Y → Class Y},
    ∀ [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y],
    (∃ (ι : Type v) (_ : LinearOrder ι) (U : OpenCover X ι), GoodCover U ∧
      LocallyFinite U.sets) →
    (∃ (κ : Type w) (_ : LinearOrder κ) (V : OpenCover Y κ), GoodCover V ∧
      LocallyFinite V.sets) →
    IsClassification.{u,v} cX → IsClassification.{u,w} cY →
    ∀ (f : X ⟶ Y) {ι : Type u} (L : HermitianLine Y ι),
      cX (ofLine (Specs.Geo0702.Spin.LineBundles.pull L f f.hom.continuous)) =
        Geo0702.Cohomology.Spec.pullback ℤ f 2 (cY (ofLine L))

end Geo0702.CircleBundles.Spec
