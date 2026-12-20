import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverLift
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverComparison
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.PrincipalGluing
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Metrizable.Basic

set_option autoImplicit false
noncomputable section

namespace Geo0702.DoubleObstruction.Spec

open Set CategoryTheory HomologicalComplex TopologicalSpace
open P202Specs.SmallChainHomology
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Spin.Lifts
open CoverComplex.Spec Augmentation.Spec CoverComparison.Spec

universe u

/-- The sign identifies the additive two-element group with the central kernel. -/
structure CentralDoubleCover {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (κ : G →* H) where
  continuous_hom : Continuous κ
  evenlyCovered : ∀ h, IsEvenlyCovered κ h (Fin 2)
  sign : Multiplicative (ZMod 2) →* G
  injective_sign : Function.Injective sign
  range_sign : sign.range = κ.ker
  central_sign : ∀ a g, Commute (sign a) g

variable {G H Y P : Type u} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [TopologicalSpace Y] [TopologicalSpace P]
  {κ : G →* H} {I : Type u} [LinearOrder I]

def gluingCover (U : OpenCover (TopCat.of Y) I) : Cover I Y :=
  ⟨U.sets, U.isOpen, U.covers⟩

/-- Local sections and their transitions, with the right action convention
`section j = section i · g i j`. -/
structure Presentation (B : PrincipalBundle H Y P) (U : OpenCover (TopCat.of Y) I) where
  sectionMap : (i : I) → C(U.sets i, P)
  over_base : ∀ i x, B.proj (sectionMap i x) = x.val
  transitions : Cocycle (gluingCover U) H
  section_transition : ∀ i j x (hi : x ∈ U.sets i) (hj : x ∈ U.sets j),
    sectionMap j ⟨x, hj⟩ =
      B.action.act (sectionMap i ⟨x, hi⟩) (transitions.g i j ⟨x, hi, hj⟩)

variable {U : OpenCover (TopCat.of Y) I}

/-- Lifts of the individual transitions. Their multiplicativity is the
obstruction to be tested. -/
structure LiftedTransitions (C : Cocycle (gluingCover U) H) (κ : G →* H) where
  s : (i j : I) → C(↥(U.sets i ∩ U.sets j), G)
  projects : ∀ i j x, κ (s i j x) = C.g i j x
  one : ∀ i x (hi : x ∈ U.sets i), s i i ⟨x, hi, hi⟩ = 1
  reverse : ∀ i j x (hi : x ∈ U.sets i) (hj : x ∈ U.sets j),
    s j i ⟨x, hj, hi⟩ = (s i j ⟨x, hi, hj⟩)⁻¹

abbrev Cochain (U : OpenCover (TopCat.of Y) I) :=
  Nerve (ZMod 2) (AbsolutePair (TopCat.of Y)) U

variable {C : Cocycle (gluingCover U) H}

def IsDefect (D : CentralDoubleCover κ) (L : LiftedTransitions C κ)
    (z : Cochain U 2) : Prop :=
  ∀ (t : Tuple I 2) (x : intersection (P := AbsolutePair (TopCat.of Y)) U t),
    let h := Set.mem_iInter.mp x.property
    L.s (t 0) (t 1) ⟨x.val, h 0, h 1⟩ * L.s (t 1) (t 2) ⟨x.val, h 1, h 2⟩ =
      D.sign (Multiplicative.ofAdd (z.val t)) * L.s (t 0) (t 2) ⟨x.val, h 0, h 2⟩

abbrev SingularClass (Y : Type u) [TopologicalSpace Y] :=
  Geo0702.Cohomology.Spec.Absolute (ZMod 2) (TopCat.of Y) 2

/-- The class is read via the ordinary-to-nerve comparison in degree two.
The equation with `iCycles` says that the homology representative is
precisely the given nerve cochain. -/
def Represents (z : Cochain U 2) (o : SingularClass Y) : Prop :=
  ∀ (K : CoverGrid (P := AbsolutePair (TopCat.of Y)) U (ZMod 2))
    (B : Relative K) (N : NerveModel K)
    [IsIso (emptyToAbsolute (ZMod 2) (TopCat.of Y))],
    ∃ a : (Extend N.complex).cycles (2 : ℤ),
      N.coords 2 ((extendComponent N.complex 2).hom ((Extend N.complex).iCycles (2 : ℤ) a)) = z ∧
      (ordinaryToNerve B N (2 : ℤ)).hom (ULift.up o) =
        (Extend N.complex).homologyπ (2 : ℤ) a

variable [MetrizableSpace Y] [LocallyPathConnectedSpace Y] {B : PrincipalBundle H Y P}

def IsObstruction (D : CentralDoubleCover κ) (B : PrincipalBundle H Y P)
    (U : OpenCover (TopCat.of Y) I) (o : SingularClass Y) : Prop :=
  (Nonempty (Presentation B U)) ∧
  (∀ A : Presentation B U, Nonempty (LiftedTransitions A.transitions κ) ∧
    ∀ L : LiftedTransitions A.transitions κ,
      ∃ z : Cochain U 2, IsDefect D L z ∧ nerveD (P := AbsolutePair (TopCat.of Y)) (ZMod 2) U 2 z = 0 ∧ Represents z o)

def defectType : Prop :=
  ∀ {G H Y I : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [TopologicalSpace Y] [LinearOrder I]
    {κ : G →* H} (D : CentralDoubleCover κ) {U : OpenCover (TopCat.of Y) I},
    GoodCover U → ∀ {C : Cocycle (gluingCover U) H} (L : LiftedTransitions C κ),
      ∃! z : Cochain U 2, IsDefect D L z ∧ nerveD (P := AbsolutePair (TopCat.of Y)) (ZMod 2) U 2 z = 0

def obstructionType : Prop :=
  ∀ {G H Y P I : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [TopologicalSpace Y] [TopologicalSpace P]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y] [LinearOrder I]
    {κ : G →* H} (D : CentralDoubleCover κ) (B : PrincipalBundle H Y P)
    (U : OpenCover (TopCat.of Y) I), GoodCover U →
    ∃! o : SingularClass Y, IsObstruction D B U o

def vanishesType : Prop :=
  ∀ {G H Y P I : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [TopologicalSpace Y] [TopologicalSpace P]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y] [LinearOrder I]
    {κ : G →* H} (D : CentralDoubleCover κ) (B : PrincipalBundle H Y P)
    (U : OpenCover (TopCat.of Y) I), GoodCover U →
    ∀ o : SingularClass Y, IsObstruction D B U o → (o = 0 ↔ Nonempty (LiftObject κ B))

def isoInvariantType : Prop :=
  ∀ {G H Y P Q I : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y] [LinearOrder I]
    {κ : G →* H} (D : CentralDoubleCover κ) {B : PrincipalBundle H Y P}
    {B' : PrincipalBundle H Y Q} (_ : PrincipalIso B B')
    (U : OpenCover (TopCat.of Y) I), GoodCover U →
    ∀ o o' : SingularClass Y, IsObstruction D B U o → IsObstruction D B' U o' → o = o'

def naturalityType : Prop :=
  ∀ {G H X Y P I J : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    [MetrizableSpace X] [LocallyPathConnectedSpace X] [LinearOrder I]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y] [LinearOrder J]
    {κ : G →* H} (D : CentralDoubleCover κ) (B : PrincipalBundle H Y P)
    {U : OpenCover (TopCat.of X) I} {V : OpenCover (TopCat.of Y) J},
    GoodCover U → GoodCover V →
    ∀ (f : Subordinate (P := AbsolutePair (TopCat.of X)) (Q := AbsolutePair (TopCat.of Y)) U V)
      (o : SingularClass Y) (o' : SingularClass X),
      IsObstruction D B V o →
      IsObstruction D (pullback B f.map.map f.map.map.hom.continuous) U o' →
      Geo0702.Cohomology.Spec.pullback (ZMod 2) f.map.map 2 o = o'

def commonRefinementType : Prop :=
  ∀ {G H Y P I J K : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [TopologicalSpace Y] [TopologicalSpace P]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    [LinearOrder I] [LinearOrder J] [LinearOrder K]
    {κ : G →* H} (D : CentralDoubleCover κ) (B : PrincipalBundle H Y P)
    {U : OpenCover (TopCat.of Y) I} {V : OpenCover (TopCat.of Y) J}
    {W : OpenCover (TopCat.of Y) K},
    GoodCover U → GoodCover V → GoodCover W →
    ∀ (i : K → I) (j : K → J),
      (∀ k, W.sets k ⊆ U.sets (i k)) → (∀ k, W.sets k ⊆ V.sets (j k)) →
      ∀ o o' : SingularClass Y, IsObstruction D B U o → IsObstruction D B V o' → o = o'

end Geo0702.DoubleObstruction.Spec
