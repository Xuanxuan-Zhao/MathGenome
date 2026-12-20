import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.LogClass
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TriangleThom

noncomputable section

open CategoryTheory HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.UniversalCoefficientsCohomology P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec Geo0702.Cohomology.Spec
open Geo0702.Augmentation.Spec (GoodCover)
open Geo0702.TriangleThom.Spec Geo0702.LogClass.Spec
open Specs.Geo0702.Spin.Lines

namespace Geo0702.ChernNormalization.Spec

universe u v
variable {M : Type u} [TopologicalSpace M] {ι : Type v}

def zeroSection (L : HermitianLine M ι) : TopCat.of M ⟶ (linePair L).space :=
  TopCat.ofHom ⟨fun p => ⟨p, (0 : ℂ)⟩, by
    let Z := lineVectorCore L
    exact Bundle.Trivialization.continuous_zeroSection (F := ℂ) (E := Z.Fiber) ℂ⟩

def representedClass (L : HermitianLine M ι) (T : Cochain L)
    (hT : (relativeCochains ℤ ℤ (linePair L)).d 2 3 T = 0) :
    Geo0702.Cohomology.Spec.Relative ℤ (linePair L) 2 :=
  cycleClass ℤ (relativeCochains ℤ ℤ (linePair L)) 2 ⟨T, by
    change (relativeCochains ℤ ℤ (linePair L)).d 2 ((ComplexShape.up ℤ).next 2) T = 0
    rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 2 3 by simp)]
    exact hT⟩

/-- The positive integral Thom class, tested on the ordered enclosing
triangles in the unitary frames, with real ordered coordinates (1, i). -/
def IsComplexThom (L : HermitianLine M ι)
    (c : Geo0702.Cohomology.Spec.Relative ℤ (linePair L) 2) : Prop :=
  ∃ (T : Cochain L) (hT : (relativeCochains ℤ ℤ (linePair L)).d 2 3 T = 0),
    Normalized T ∧ representedClass L T hT = c

def thomExistenceType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {ι : Type v} [LinearOrder ι]
    (L : HermitianLine M ι), GoodCover (lineCover L) → ∃! c, IsComplexThom L c

/-- First Chern class by restriction of the complex-oriented Thom class
to the zero section. The existence premise is supplied by the Thom theorem. -/
def firstChern (L : HermitianLine M ι) (h : ∃ c, IsComplexThom L c) :
    Class (TopCat.of M) :=
  Geo0702.Cohomology.Spec.pullback ℤ (zeroSection L) 2
    (forgetRelative ℤ (linePair L) 2 (Classical.choose h))

abbrev firstChernType := type_of% (@firstChern)
abbrev firstChernValue := @firstChern

variable {X Y : TopCat.{u}} {κ : Type v} [LinearOrder ι] [LinearOrder κ]
  {U : OpenCover X ι} {V : OpenCover Y κ}

def normalizationType : Prop :=
  ∀ {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] {U : OpenCover X ι},
    GoodCover U → ∀ (B : Comparison U) {L : Presentation U} (t : Logarithms L)
    {a : NerveCochain U 2}, IsDefect t a →
    ∀ h : ∃ c, IsComplexThom L.val c, Represents B a (firstChern L.val h)

def naturalityType : Prop :=
  ∀ {X Y : TopCat.{u}} [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover X ι} {V : OpenCover Y κ},
    GoodCover U → GoodCover V →
    ∀ (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V)
      {L : Presentation U} {N : Presentation V},
    FrameChange L (pullPresentation f N) →
    ∀ (hL : ∃ c, IsComplexThom L.val c) (hN : ∃ c, IsComplexThom N.val c),
      firstChern L.val hL =
        Geo0702.Cohomology.Spec.pullback ℤ f.map.map 2 (firstChern N.val hN)

def refinementType : Prop :=
  ∀ {X : TopCat.{u}} [LocallyPathConnectedSpace X] {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover X ι} {V : OpenCover X κ},
    GoodCover U → GoodCover V →
    ∀ (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair X) U V),
    f.map.map = 𝟙 X → ∀ {L : Presentation U} {N : Presentation V},
    FrameChange L (pullPresentation f N) →
    ∀ (hL : ∃ c, IsComplexThom L.val c) (hN : ∃ c, IsComplexThom N.val c),
      firstChern L.val hL = firstChern N.val hN

def tensorType : Prop :=
  ∀ {X : TopCat.{u}} [LocallyPathConnectedSpace X] {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι}, GoodCover U → ∀ {L N P : Presentation U},
    (∀ i j x, x ∈ U.sets i → x ∈ U.sets j →
      P.val.g i j x = L.val.g i j x * N.val.g i j x) →
    ∀ (hL : ∃ c, IsComplexThom L.val c) (hN : ∃ c, IsComplexThom N.val c)
      (hP : ∃ c, IsComplexThom P.val c),
    firstChern P.val hP = firstChern L.val hL + firstChern N.val hN

end Geo0702.ChernNormalization.Spec
