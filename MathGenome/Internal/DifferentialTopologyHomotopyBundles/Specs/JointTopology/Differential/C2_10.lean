import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTorus
import Mathlib.Topology.Algebra.Module.Equiv.Pi

noncomputable section
namespace JointTopology.TorusExample
open DTorus CupPairing CountData SmoothManifolds ModelData TangentData
  TangentBundleData OrientationData P202Specs.CupProduct Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev Y := U × U
def horizontal : Set Y := {z | z.2 = 0}
def vertical : Set Y := {z | z.1 = 0}
abbrev x₀ : horizontal := ⟨0,rfl⟩
abbrev y₀ : vertical := ⟨0,rfl⟩
abbrev pair : Euclidean 2 ≃L[ℝ] Plane := ContinuousLinearEquiv.finTwoArrow ℝ ℝ

/-- An inverse branch at the origin, in x,y order. -/
structure Origin (M : Manifold 2 .euclidean Y) where
  d : ModelChart 2 .euclidean Y
  hd : d ∈ M.smoothStructure.val
  mem : (0 : Y) ∈ d.source
  branch : ∀ᶠ z in 𝓝 (0 : Plane), (d (square unitProj z)).val = pair.symm z
  K : FiberCoordinates M

variable {M : Manifold 2 .euclidean Y} {R : Type} [CommRing R]
  {G : Fundamental R M} {s : Set Y} {p : s} {L : ℝ →L[ℝ] Plane}

def Origin.coords (O : Origin M) : TangentSpace M 0 ≃ₗ[ℝ] Plane :=
  (O.K.equiv O.d O.hd 0 O.mem).trans pair.toLinearEquiv

/-- The increasing quotient coordinate on an axis. -/
structure Axis (S : Sheet G s 1 1) (p : s) (L : ℝ →L[ℝ] Plane) where
  c : ModelChart 1 .euclidean s
  hc : c ∈ S.M.smoothStructure.val
  mem : p ∈ c.source
  center : (c p).val = 0
  branch : ∀ᶠ x in 𝓝 p, x.val = square unitProj (L ((c x).val 0))
  K : FiberCoordinates S.M

def Axis.unit {S : Sheet G s 1 1} (a : Axis S p L) : TangentSpace S.M p :=
  (a.K.equiv a.c a.hc p a.mem).symm (fun _ => 1)

def line {V : Type} [AddCommGroup V] [Module ℝ V] (v : V) : ⋀[ℝ]^1 V :=
  (exteriorPower.oneEquiv ℝ V).symm v

variable {F : Fundamental ℤ M} {S : Sheet F s 1 1}
/-- A lift of the positive normal ray. Present a vector by a linear
image of a degree-one multivector from a curve tangent, with scalar c.
By naturality of exterior degree one, the last test is precisely positivity
of the projected vector. The positive factor r allows any ray representative. -/
def positiveLift (b : Signed S) (p : s) (v : TangentSpace M p.val) : Prop :=
  ∃ (t : Set Y) (A : Manifold 1 .euclidean t) (x : t)
    (f : TangentSpace A x →ₗ[ℝ] TangentSpace M p.val)
    (ξ : ⋀[ℝ]^1 (TangentSpace A x)) (c r : ℝ), 0 < r ∧
    r • v = c • f (exteriorPower.oneEquiv ℝ _ ξ) ∧
    IsPositive (b.ν.val p) (c • exteriorPower.map (2-1)
      ((Submodule.mkQ (R := ℝ) (M := TangentSpace M p.val) (S.N.differential p).range).comp f) ξ)

/-- Coordinate description of the chosen orientations at the hit.
A positive normal lift followed by the positive tangent must give
positive area. No particular normal lift is prescribed. -/
def oriented (C : TangentSpace M p.val ≃ₗ[ℝ] Plane) (a : Axis S p L)
    (b : Signed S) : Prop :=
  IsPositive (b.v.val p) (line a.unit) ∧
  ∀ v, positiveLift b p v → 0 < area (C v) (C (S.N.differential p a.unit))

/-- Every presentation used in positiveLift certifies positivity of the
actual projected vector in the ordinary degree-one identification. -/
def liftSound : Prop :=
  ∀ {V W Q : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Q] [Module ℝ Q] (q : W →ₗ[ℝ] Q) (o : Module.Ray ℝ (⋀[ℝ]^1 Q))
    (v : W) (f : V →ₗ[ℝ] W) (ξ : ⋀[ℝ]^1 V) (c r : ℝ), 0 < r →
    r • v = c • f (exteriorPower.oneEquiv ℝ V ξ) →
    IsPositive o (c • exteriorPower.map 1 (q.comp f) ξ) → IsPositive o (line (q v))

def result : Prop :=
  liftSound ∧
  horizontal ∩ vertical = {(0 : Y)} ∧
  FlatAtlas unitProj ∧ FlatAtlas (square unitProj) ∧ Axes unitProj 0 ∧
  area (ex 1) (ey 1) = 1 ∧ area (-(ey 1)) (ex 1) = 1 ∧
  ∀ {M : Manifold 2 .euclidean Y} (O : Origin M),
  (∀ {F : Fundamental ℤ M} (S : Sheet F horizontal 1 1) (T : Sheet F vertical 1 1)
    (a : Axis S x₀ ex) (b : Axis T y₀ ey) (u : Signed S) (v : Signed T),
    oriented O.coords a u → oriented O.coords b v →
    positiveLift v y₀ (O.coords.symm (ex 1)) ∧
    positiveLift u x₀ (O.coords.symm (-(ey 1))) ∧
    ∃ (h : HasFiniteTransversePreimageValue S.M M T.M Subtype.val)
      (j : HasFiniteTransversePreimageValue T.M M S.M Subtype.val),
      signedCountValue S.M M T.M u.v v.ν Subtype.val h = 1 ∧
      signedCountValue T.M M S.M v.v u.ν Subtype.val j = -1 ∧
      ∀ A : CohomologyRing ℤ (TopCat.of Y), formula S T A 1 ∧ formula T S A (-1)) ∧
  (∀ {F : Fundamental (ZMod 2) M} (S : Sheet F horizontal 1 1) (T : Sheet F vertical 1 1)
    (_ : Axis S x₀ ex) (_ : Axis T y₀ ey),
    ∃ (h : HasFiniteTransversePreimageValue S.M M T.M Subtype.val)
      (j : HasFiniteTransversePreimageValue T.M M S.M Subtype.val),
      modTwoCountValue S.M M T.M Subtype.val h = 1 ∧
      modTwoCountValue T.M M S.M Subtype.val j = 1 ∧
      ∀ A : CohomologyRing (ZMod 2) (TopCat.of Y), formula S T A 1 ∧ formula T S A 1)

namespace Direct
open scoped unitInterval

/-- Ordered simplex in cumulative barycentric coordinates (t₁+t₂,t₂). -/
def triangle : Set Plane := {z | 0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ 1}
abbrev Edge := C(I,Y)
abbrev Face := C(↥triangle,Y)
def e01 : C(I,↥triangle) :=
  ⟨fun t => ⟨(t,0),le_rfl,t.property.1,t.property.2⟩,by fun_prop⟩
def e12 : C(I,↥triangle) :=
  ⟨fun t => ⟨(1,t),t.property.1,t.property.2,le_rfl⟩,by fun_prop⟩
def e02 : C(I,↥triangle) :=
  ⟨fun t => ⟨(t,t),t.property.1,le_rfl,t.property.2⟩,by fun_prop⟩

def q : C(ℝ,U) := ⟨unitProj,AddCircle.continuous_mk' 1⟩
def loopX : Edge := ⟨fun t => (q t,0), by fun_prop⟩
def loopY : Edge := ⟨fun t => (0,q t), by fun_prop⟩
def lowerFace : Face := ⟨fun z => (q z.val.1,q z.val.2),by fun_prop⟩
def upperFace : Face := ⟨fun z => (q z.val.2,q z.val.1),by fun_prop⟩

def inside (z : ↥triangle) : Prop :=
  0 < z.val.2 ∧ z.val.2 < z.val.1 ∧ z.val.1 < 1
def faceMap (p : Bool × ↥triangle) : Y :=
  if p.1 then lowerFace p.2 else upperFace p.2
def openFaces : Prop :=
  Set.BijOn faceMap {p | inside p.2}
    {z | z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 ≠ z.2}

/-- The oriented square with opposite edges identified. The upper
simplex has reversed orientation. The half-open square is a transversal. -/
def triangulation : Prop :=
  IsQuotientMap (fun z : I × I => (q z.1,q z.2)) ∧
  (∀ x : U, ∃! t : ℝ, t ∈ Set.Ico 0 1 ∧ q t = x) ∧
  Set.range lowerFace ∪ Set.range upperFace = Set.univ ∧
  lowerFace.comp e01 = loopX ∧ lowerFace.comp e12 = loopY ∧
  upperFace.comp e01 = loopY ∧ upperFace.comp e12 = loopX ∧
  lowerFace.comp e02 = upperFace.comp e02 ∧
  Set.range loopX = horizontal ∧ Set.range loopY = vertical ∧
  loopX 0 = loopX 1 ∧ loopY 0 = loopY 1

variable (D : Type) [CommRing D]
def boundary (f : Face) : Edge →₀ D :=
  Finsupp.single (f.comp e12) 1 - Finsupp.single (f.comp e02) 1 +
  Finsupp.single (f.comp e01) 1
def cocycle (a : Edge → D) : Prop :=
  ∀ f : Face, a (f.comp e12) - a (f.comp e02) + a (f.comp e01) = 0
def cap (a : Edge → D) (f : Face) : Edge →₀ D :=
  Finsupp.single (f.comp e12) (a (f.comp e01))
def cup (a b : Edge → D) (f : Face) : D := a (f.comp e01) * b (f.comp e12)

/-- Poincaré duality at the level of representatives. Capping with
the oriented sum of the two faces yields the actual axis cycle. -/
def dual (a : Edge → D) (s : Edge) : Prop :=
  cocycle D a ∧ cap D a lowerFace - cap D a upperFace = Finsupp.single s 1

/-- Cap duality modulo arbitrary singular boundaries. -/
def dualInHomology (a : Edge → D) (s : Edge) : Prop :=
  cocycle D a ∧ cap D a lowerFace - cap D a upperFace - Finsupp.single s 1 ∈
    Submodule.span D (Set.range (boundary D))

def allDualEvaluations : Prop :=
  ∀ a b : Edge → D, dualInHomology D a loopX → dualInHomology D b loopY →
    b loopX = 1 ∧ a loopY = -1 ∧
    cup D a b lowerFace - cup D a b upperFace = 1 ∧
    cup D b a lowerFace - cup D b a upperFace = -1

/-- Increasing normal segments through arbitrary points of the two axes. -/
def sliceS (x : U) (δ : ℝ) : Edge :=
  ⟨fun t => (x,q ((1 - 2*t.val)*δ)),by fun_prop⟩
def sliceT (y : U) (δ : ℝ) : Edge :=
  ⟨fun t => (q ((2*t.val - 1)*δ),y),by fun_prop⟩

def evaluations : Prop :=
  allDualEvaluations D ∧
  boundary D lowerFace - boundary D upperFace = 0 ∧
  ∃ a b : Edge → D, dual D a loopX ∧ dual D b loopY ∧
    (∀ (x : U) (δ : ℝ), 0 < δ → δ < 1 → a (sliceS x δ) = 1 ∧ b (sliceT x δ) = 1) ∧
    (∀ g : Edge, (∀ t, g t ∉ horizontal) → a g = 0) ∧
    (∀ g : Edge, (∀ t, g t ∉ vertical) → b g = 0) ∧
    b loopX = 1 ∧ a loopY = -1 ∧
    cup D a b lowerFace - cup D a b upperFace = 1 ∧
    cup D b a lowerFace - cup D b a upperFace = -1

/-- In increasing quotient coordinates the normal quotient of the
oriented line t is measured by v ↦ det(v,t). -/
def normal (t v : Plane) : ℝ := area v t
def localIndex (s t : Plane) : ℤ := if 0 < normal t s then 1 else -1
open scoped Classical in
def count (s t : Plane) (A B : Set Y) (h : (A ∩ B).Finite) : ℤ :=
  ∑ _z ∈ h.toFinset, localIndex s t
def parity (A B : Set Y) (h : (A ∩ B).Finite) : ZMod 2 := h.toFinset.card

def computation : Prop :=
  horizontal ∩ vertical = {(0 : Y)} ∧ openFaces ∧ triangulation ∧
  FlatAtlas unitProj ∧ FlatAtlas (square unitProj) ∧ Axes unitProj 0 ∧
  (∀ v : Plane, normal (ey 1) v = v.1 ∧ normal (ex 1) v = -v.2) ∧
  normal (ey 1) (ex 1) = 1 ∧ normal (ex 1) (-(ey 1)) = 1 ∧
  (∀ z : Plane, ∃ a b : ℝ, ex a + ey b = z) ∧
  (∃ h : (horizontal ∩ vertical).Finite, ∃ j : (vertical ∩ horizontal).Finite,
    count (ex 1) (ey 1) horizontal vertical h = 1 ∧
    count (ey 1) (ex 1) vertical horizontal j = -1 ∧
    parity horizontal vertical h = 1 ∧ parity vertical horizontal j = 1) ∧
  evaluations ℤ ∧ evaluations (ZMod 2) ∧ (-1 : ZMod 2) = 1

end Direct
end JointTopology.TorusExample
