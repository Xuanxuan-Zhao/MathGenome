import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.LineBundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.HomotopyTransport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverComparison
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open CategoryTheory HomologicalComplex
open P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec Geo0702.Augmentation.Spec Geo0702.CoverComparison.Spec
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.UnitCircle Specs.Geo0702.Core.Principal
open scoped Manifold ContDiff

namespace Geo0702.LogClass.Spec

universe u v w z
variable {X Y : TopCat.{w}} {ι κ : Type v} [LinearOrder ι] [LinearOrder κ]

/-- Hermitian line transitions in frames on the specified cover. -/
abbrev Presentation (U : OpenCover X ι) :=
  {T : HermitianLine X ι // T.baseSet = U.sets}

structure Logarithms {U : OpenCover X ι} (T : Presentation U) where
  value : ι → ι → X → ℝ
  continuousOn : ∀ i j, ContinuousOn (value i j) (U.sets i ∩ U.sets j)
  exp_eq : ∀ i j x, x ∈ U.sets i → x ∈ U.sets j → unitExpValue (value i j x) = T.val.g i j x
  self : ∀ i x, value i i x = 0
  swap : ∀ i j x, value j i x = -value i j x

def defect {U : OpenCover X ι} {T : Presentation U} (t : Logarithms T)
    (i j k : ι) (x : X) : ℝ :=
  t.value j k x - t.value i k x + t.value i j x

abbrev NerveCochain (U : OpenCover X ι) (n : ℕ) := Nerve ℤ (AbsolutePair X) U n
abbrev Class (X : TopCat.{w}) := Geo0702.Cohomology.Spec.Absolute ℤ X 2

/-- The integral defect, written in the increasing-tuple coordinates of the nerve. -/
def IsDefect {U : OpenCover X ι} {T : Presentation U} (t : Logarithms T)
    (a : NerveCochain U 2) : Prop :=
  ∀ (s : Tuple ι 2) (x : intersection (P := AbsolutePair X) U s),
    (a.val s : ℝ) = defect t (s 0) (s 1) (s 2) x

structure Comparison (U : OpenCover X ι) where
  grid : CoverGrid (P := AbsolutePair X) U ℤ
  relative : Relative grid
  nerve : NerveModel grid
  emptyIso : IsIso (emptyToAbsolute ℤ X)

/-- The singular class whose image in the comparison is represented by this cocycle. -/
def Represents {U : OpenCover X ι} (M : Comparison U)
    (a : NerveCochain U 2) (c : Class X) : Prop :=
  letI := M.emptyIso
  ∃ z : (Extend M.nerve.complex).cycles 2,
    M.nerve.coords 2 ((extendComponent M.nerve.complex 2).hom
        ((Extend M.nerve.complex).iCycles 2 z)) = a ∧
    (ordinaryToNerve M.relative M.nerve 2).hom (ULift.up c) =
      (Extend M.nerve.complex).homologyπ 2 z

/-- A change of frames given by the local unitary coefficients of the isomorphism. -/
def FrameChange {U : OpenCover X ι} (T S : Presentation U) : Prop :=
  ∃ g : ι → X → Circle, (∀ i, ContinuousOn (g i) (U.sets i)) ∧
    ∀ i j x, x ∈ U.sets i → x ∈ U.sets j →
      g i x * T.val.g i j x = S.val.g i j x * g j x

def logarithmsType : Prop :=
  ∀ {X : TopCat.{w}} [LocallyPathConnectedSpace X] {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι}, GoodCover U → ∀ T : Presentation U, Nonempty (Logarithms T)

/-- A frame family on the specified cover inducing the given circle transitions. -/
def Induces {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]
    {B : PrincipalBundle (ULift.{u} Circle) X P}
    {U : OpenCover (TopCat.of X) ι} (T : Presentation U)
    (A : ι → PrincipalChart B.proj B.action) : Prop :=
  (∀ i, (A i).baseSet = U.sets i) ∧
  ∀ i j x (hi : x ∈ (A i).baseSet) (hj : x ∈ (A j).baseSet),
    PrincipalChart.transition (A i) (A j) ⟨x, hi, hj⟩ = ULift.up (T.val.g i j x)

def framesType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {P : Type u} [TopologicalSpace P] (B : PrincipalBundle (ULift.{u} Circle) X P)
    {ι : Type v} [LinearOrder ι] (U : OpenCover (TopCat.of X) ι), GoodCover U →
    ∃ (A : ι → PrincipalChart B.proj B.action) (T : Presentation U), Induces T A

/-- A Hermitian line given on any trivializing cover admits frames on the chosen good cover. -/
def lineFramesType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {J : Type z} (L : HermitianLine X J)
    {ι : Type v} [LinearOrder ι] (U : OpenCover (TopCat.of X) ι), GoodCover U →
    ∃ (P : Type u) (τ : TopologicalSpace P),
      letI := τ
      ∃ (B : PrincipalBundle (ULift.{u} Circle) X P)
        (T : Presentation U) (A : ι → PrincipalChart B.proj B.action),
        Specs.Geo0702.Spin.LineBundles.Presents
          (Specs.Geo0702.Spin.LineBundles.reindex L) B ∧ Induces T A

def frameChangesType : Prop :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]
    (B : PrincipalBundle (ULift.{u} Circle) X P) {ι : Type v} [LinearOrder ι]
    {U : OpenCover (TopCat.of X) ι} {T S : Presentation U}
    {A C : ι → PrincipalChart B.proj B.action},
    Induces T A → Induces S C → FrameChange T S

/-- Smoothness in the intrinsic project atlas, including base charts at the boundary. -/
def intrinsicSmoothLiftType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {n : ℕ} {a : _root_.SmoothManifolds.ModelKind}
    (S : _root_.SmoothManifolds.AtlasData.SmoothManifold n a X)
    (V : Set X), IsOpen V → ∀ (t : X → ℝ) (g : X → Circle),
    ContinuousOn t V →
    _root_.SmoothManifolds.BundleData.SmoothOnBase S (fun x => (g x : ℂ)) V →
    (∀ x ∈ V, unitExpValue (t x) = g x) →
    _root_.SmoothManifolds.BundleData.SmoothOnBase S t V

def smoothLiftType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
    (V : Set M), IsOpen V → ∀ (t : M → ℝ) (g : M → Circle),
    ContinuousOn t V → ContMDiffOn I (𝓡 1) ∞ g V →
    (∀ x ∈ V, unitExpValue (t x) = g x) → ContMDiffOn I 𝓘(ℝ, ℝ) ∞ t V

def cocycleType : Prop :=
  ∀ {X : TopCat.{w}} {ι : Type v} [LinearOrder ι] {U : OpenCover X ι}, GoodCover U →
    ∀ {T : Presentation U} (t : Logarithms T),
      ∃ a : NerveCochain U 2, IsDefect t a ∧ nerveD (P := AbsolutePair X) ℤ U 2 a = 0

def comparisonType : Prop :=
  ∀ {X : TopCat.{w}} {ι : Type v} [LinearOrder ι] (U : OpenCover X ι), GoodCover U →
    Nonempty (Comparison U)

def classType : Prop :=
  ∀ {X : TopCat.{w}} {ι : Type v} [LinearOrder ι] {U : OpenCover X ι}
    (a : NerveCochain U 2), nerveD (P := AbsolutePair X) ℤ U 2 a = 0 →
    ∀ M : Comparison U, ∃! c : Class X, Represents M a c

def frameIndependenceType : Prop :=
  ∀ {X : TopCat.{w}} [LocallyPathConnectedSpace X] {ι : Type v} [LinearOrder ι]
    {U : OpenCover X ι}, GoodCover U →
    ∀ {T S : Presentation U} (_h : FrameChange T S) (t : Logarithms T) (s : Logarithms S)
      {a b : NerveCochain U 2}, IsDefect t a → IsDefect s b →
      ∃ k : NerveCochain U 1, a - b = nerveD (P := AbsolutePair X) ℤ U 1 k

def additivityType : Prop :=
  ∀ {X : TopCat.{w}} {ι : Type v} [LinearOrder ι] {U : OpenCover X ι}
    (M : Comparison U) {T S W : Presentation U}
    (t : Logarithms T) (s : Logarithms S) (r : Logarithms W)
    (_h : ∀ i j x, x ∈ U.sets i → x ∈ U.sets j →
      W.val.g i j x = T.val.g i j x * S.val.g i j x)
    (_hU : GoodCover U) [LocallyPathConnectedSpace X]
    {a b d : NerveCochain U 2} {c e : Class X},
    IsDefect t a → IsDefect s b → IsDefect r d →
    Represents M a c → Represents M b e → Represents M d (c + e)

def naturalityType : Prop :=
  ∀ {X Y : TopCat.{w}} [LocallyPathConnectedSpace X] {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover X ι} {V : OpenCover Y κ},
    GoodCover U → ∀ (M : Comparison U) (N : Comparison V)
      (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V)
      {T : Presentation U} {S : Presentation V} (t : Logarithms T) (s : Logarithms S),
    (∀ i j x, x ∈ U.sets i → x ∈ U.sets j →
      T.val.g i j x = S.val.g (f.index i) (f.index j) (f.map.map x)) →
    ∀ {a : NerveCochain U 2} {b : NerveCochain V 2} {c : Class Y},
      IsDefect t a → IsDefect s b → Represents N b c →
      Represents M a (Geo0702.Cohomology.Spec.pullback ℤ f.map.map 2 c)

/-- The transitions of the pulled-back local frames on a subordinate cover. -/
def pullPresentation {U : OpenCover X ι} {V : OpenCover Y κ}
    (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V)
    (S : Presentation V) : Presentation U := by
  have mem (i : ι) (x : X) (hx : x ∈ U.sets i) :
      f.map.map x ∈ S.val.baseSet (f.index i) :=
    (congrFun S.property (f.index i)).symm ▸ f.mapsTo i hx
  refine ⟨⟨U.sets, U.isOpen, U.covers, fun i j x => S.val.g (f.index i) (f.index j) (f.map.map x),
    ?_, ?_, ?_⟩, rfl⟩
  · intro i j
    exact (S.val.continuousOn_g (f.index i) (f.index j)).comp f.map.map.hom.continuous.continuousOn
      (fun x hx => ⟨mem i x hx.1, mem j x hx.2⟩)
  · exact fun i x hx => S.val.self (f.index i) (f.map.map x) (mem i x hx)
  · exact fun i j k x hi hj hk => S.val.comp (f.index i) (f.index j) (f.index k) (f.map.map x)
      (mem i x hi) (mem j x hj) (mem k x hk)

def naturalityOfFrameChangeType : Prop :=
  ∀ {X Y : TopCat.{w}} [LocallyPathConnectedSpace X] {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover X ι} {V : OpenCover Y κ},
    GoodCover U → ∀ (M : Comparison U) (N : Comparison V)
      (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V)
      {T : Presentation U} {S : Presentation V} (t : Logarithms T) (s : Logarithms S),
    FrameChange T (pullPresentation f S) →
    ∀ {a : NerveCochain U 2} {b : NerveCochain V 2} {c : Class Y},
      IsDefect t a → IsDefect s b → Represents N b c →
      Represents M a (Geo0702.Cohomology.Spec.pullback ℤ f.map.map 2 c)

def refinementFrameChangeType : Prop :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]
    (B : PrincipalBundle (ULift.{u} Circle) X P) {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover (TopCat.of X) ι}
    {V : OpenCover (TopCat.of X) κ}
    (f : Subordinate (P := AbsolutePair (TopCat.of X)) (Q := AbsolutePair (TopCat.of X)) U V),
    f.map.map = 𝟙 (TopCat.of X) → ∀ {T : Presentation U} {S : Presentation V}
      {A : ι → PrincipalChart B.proj B.action} {C : κ → PrincipalChart B.proj B.action},
      Induces T A → Induces S C → FrameChange T (pullPresentation f S)

def refinementType : Prop :=
  ∀ {X : TopCat.{w}} [LocallyPathConnectedSpace X] {ι κ : Type v}
    [LinearOrder ι] [LinearOrder κ] {U : OpenCover X ι} {V : OpenCover X κ},
    GoodCover U → ∀ (M : Comparison U) (N : Comparison V)
      (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair X) U V),
    f.map.map = 𝟙 X → ∀ {T : Presentation U} {S : Presentation V}
      (t : Logarithms T) (s : Logarithms S), FrameChange T (pullPresentation f S) →
    ∀ {a : NerveCochain U 2} {b : NerveCochain V 2} {c e : Class X},
      IsDefect t a → IsDefect s b → Represents M a c → Represents N b e → c = e

def coboundaryClassType : Prop :=
  ∀ {X : TopCat.{w}} {ι : Type v} [LinearOrder ι] {U : OpenCover X ι}
    (M : Comparison U) {a b : NerveCochain U 2} {c : Class X},
    (∃ k : NerveCochain U 1, a - b = nerveD (P := AbsolutePair X) ℤ U 1 k) →
    (Represents M a c ↔ Represents M b c)

end Geo0702.LogClass.Spec
