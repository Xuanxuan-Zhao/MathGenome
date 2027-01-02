import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Forms
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section
open scoped Manifold ContDiff Matrix
namespace IndexGeometry.GEO12.Gauge
open Geometry
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Form (M : Manifold) (r k : ℕ) := ∀ x : M, FormAt x (Mat r) k
variable {M : Manifold} {r p q : ℕ}

def SmoothMatrix (U : Set M) (g : M → Mat r) : Prop :=
  ∀ i j, ScalarOn M U (fun x => g x i j)

def SmoothOnForm (U : Set M) (a : Form M r p) : Prop :=
  ∀ V, IsOpen V → V ⊆ U → ∀ X : Fin p → TangentField M,
    (∀ i, VectorFieldOn M V (X i)) →
    SmoothMatrix V (fun x => a x (fun i => X i x))

def Unitary (g : Mat r) := gᴴ * g = 1 ∧ g * gᴴ = 1
def FrameChange (U : Set M) (g : M → Mat r) :=
  SmoothMatrix U g ∧ ∀ x ∈ U, Unitary (g x)

def Potential (U : Set M) (A : Form M r 1) :=
  SmoothOnForm U A ∧ ∀ x ∈ U, ∀ v, (A x v)ᴴ = -A x v

def part (A : Form M r 1) (x : M) (v : Tangent M x) := A x (fun _ => v)

def diff (g : M → Mat r) (x : M) (v : Tangent M x) : Mat r :=
  Matrix.of fun i j => @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => g y i j) x v)

def transform (A : Form M r 1) (g : M → Mat r) (x : M) (v : Tangent M x) :=
  (g x)ᴴ * part A x v * g x + (g x)ᴴ * diff g x v

def wedge (a : Form M r p) (b : Form M r q) (x : M)
    (v : Fin (p+q) → Tangent M x) : Mat r :=
  ((Nat.factorial p : ℝ) * Nat.factorial q)⁻¹ •
    ∑ σ : Equiv.Perm (Fin (p+q)), (Equiv.Perm.sign σ : ℤ) •
      (a x (fun i => v (σ (Fin.castAdd q i))) *
       b x (fun j => v (σ (Fin.natAdd p j))))

def gradedBracket (a : Form M r p) (b : Form M r q) (x : M)
    (v : Fin (p+q) → Tangent M x) : Mat r :=
  wedge a b x v - ((-1 : ℝ)^(p*q)) • wedge b a x (v ∘ Fin.cast (Nat.add_comm q p))

def exteriorD (b : Form M r q) (x : M) (v : Fin (q+1) → Tangent M x) : Mat r :=
  ∑ i : Fin (q+1), ((-1 : ℝ)^i.val) •
    diff (fun y => b y (fun j => extend x (v (i.succAbove j)) y)) x (v i)

def dA (A : Form M r 1) (b : Form M r q) (x : M)
    (v : Fin (q+1) → Tangent M x) : Mat r :=
  exteriorD b x v + gradedBracket A b x (v ∘ Fin.cast (Nat.add_comm 1 q))

/-- Columns are local sections differentiated simultaneously. -/
def derivative (A : Form M r 1) (X : TangentField M) (s : M → Mat r) (x : M) :=
  diff s x (X x) + part A x (X x) * s x

def curvatureAt (A : Form M r 1) (x : M) (u v : Tangent M x) :=
  let X := extend x u
  let Y := extend x v
  let s : M → Mat r := fun _ => 1
  derivative A X (derivative A Y s) x - derivative A Y (derivative A X s) x -
    derivative A (Geometry.bracket X Y) s x

def Curvature (U : Set M) (A : Form M r 1) (F : Form M r 2) :=
  SmoothOnForm U F ∧ ∀ x ∈ U, ∀ v, F x v = curvatureAt A x (v 0) (v 1)

def tracePair (a b : Mat r) : ℝ := -(a * b).trace.re

/-- Full contraction counts each increasing multi-index q! times. -/
def formPair (g : RiemannianMetric M) (h : Mat r → Mat r → ℝ)
    (a b : Form M r q) (x : M) : ℝ :=
  let e := basis x
  let G := (gram g x e)⁻¹
  (Nat.factorial q : ℝ)⁻¹ *
    ∑ I : Fin q → Fin M.dim, ∑ J : Fin q → Fin M.dim,
      (∏ k, G (I k) (J k)) * h (a x (fun k => e (I k))) (b x (fun k => e (J k)))

def integral (g : RiemannianMetric M) (P : ChartPartition M) (f : M → ℝ) : ℝ :=
  ∑' i : P.indices,
    let a := P.center i
    let e := extChartAt M.model a
    ∫ z in e '' P.piece i, f (e.symm z) * Real.sqrt
      (Matrix.of (fun j k => g.g (e.symm z) (chartFrame a (e.symm z) j)
        (chartFrame a (e.symm z) k))).det

/-- Negative metric contraction of the covariant derivative of a two-form,
the interior formal adjoint with the exterior-power normalization. -/
def adjointTwo (g : RiemannianMetric M) (A : Form M r 1) (F : Form M r 2)
    (x : M) (w : Tangent M x) : Mat r :=
  let e := basis x
  let G := (gram g x e)⁻¹
  let term (i j : Fin M.dim) : Mat r :=
    let Y := extend x (e j)
    let Z := extend x w
    let b := F x ![e j, w]
    let a := part A x (e i)
    diff (fun y => F y ![Y y, Z y]) x (e i) + a*b - b*a -
      F x ![leviCivita g Y x (e i), w] - F x ![e j, leviCivita g Z x (e i)]
  Neg.neg (∑ i, ∑ j, G i j • term i j)

def YangMillsOn (U : Set M) (g : RiemannianMetric M) (A : Form M r 1) :=
  ∃ F, Curvature U A F ∧ ∀ x ∈ U, ∀ w, adjointTwo g A F x w = 0

def Split (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (x : M) (F plus minus : FormAt x (Mat r) 2) : Prop :=
  ∃ S : FormAt x (Mat r) 2, hodgeStar g o x (show 2+2 = M.dim from dim.symm) F S ∧
    plus = (2 : ℝ)⁻¹ • (F + S) ∧ minus = (2 : ℝ)⁻¹ • (F - S)

variable {E : SmoothBundle M ℂ}
def UnitaryConnection (h : E.Metric) (D : E.Connection) :=
  ∀ U, IsOpen U → ∀ s t, E.SectionOn U s → E.SectionOn U t →
    ∀ x ∈ U, ∀ v : Tangent M x,
      @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => h.h y (s y) (t y)) x v) =
        h.h x (covD D s x v) (t x) + h.h x (s x) (covD D t x v)

structure UnitaryFrame (h : E.Metric) (U : Set M) where
  opened : IsOpen U
  coord : ∀ x, E.fiber x ≃ₗ[ℂ] (Fin E.rank → ℂ)
  smooth : ∀ v, E.SectionOn U (fun x => (coord x).symm v)
  metric : ∀ x ∈ U, ∀ s t, h.h x s t = ∑ i, coord x s i * star (coord x t i)

def Represents {h : E.Metric} {U : Set M} (e : UnitaryFrame h U)
    (D : E.Connection) (A : Form M E.rank 1) :=
  Potential U A ∧ ∀ V, IsOpen V → V ⊆ U → ∀ s, E.SectionOn V s →
    ∀ x ∈ V, ∀ v i, e.coord x (covD D s x v) i =
      @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => e.coord y (s y) i) x v) +
        ∑ j, part A x v i j * e.coord x (s x) j

/-- Compact matrix image, with orthogonal groups included as real matrices.
The real Lie algebra is the velocity space at the identity. The pairing
may be extended arbitrarily away from this subspace. -/
structure StructureGroup (r : ℕ) where
  carrier : Set (Mat r)
  compact : IsCompact carrier
  one : 1 ∈ carrier
  mul : ∀ a ∈ carrier, ∀ b ∈ carrier, a*b ∈ carrier
  inv : ∀ a ∈ carrier, aᴴ ∈ carrier
  unitary : ∀ a ∈ carrier, Unitary a
  lie : Submodule ℝ (Mat r)
  velocity : ∀ a, a ∈ lie ↔ ∃ c : ℝ → Mat r, c 0 = 1 ∧ (∀ t, c t ∈ carrier) ∧
    ∀ i j, ContDiff ℝ ∞ (fun t => c t i j) ∧ HasDerivAt (fun t => c t i j) (a i j) 0
  inner : Mat r →ₗ[ℝ] Mat r →ₗ[ℝ] ℝ
  symm : ∀ a ∈ lie, ∀ b ∈ lie, inner a b = inner b a
  positive : ∀ a ∈ lie, a ≠ 0 → 0 < inner a a
  invariant : ∀ g ∈ carrier, ∀ a ∈ lie, ∀ b ∈ lie,
    inner (gᴴ*a*g) (gᴴ*b*g) = inner a b

/-- Transition from the b-coordinates to the a-coordinates. -/
structure Principal (M : Manifold) (G : StructureGroup r) where
  patch : M → Set M
  opened : ∀ a, IsOpen (patch a)
  covers : ∀ a, a ∈ patch a
  t : M → M → M → Mat r
  smooth : ∀ a b, SmoothMatrix (patch a ∩ patch b) (t a b)
  group : ∀ a b x, x ∈ patch a ∩ patch b → t a b x ∈ G.carrier
  diagonal : ∀ a x, x ∈ patch a → t a a x = 1
  cocycle : ∀ a b c x, x ∈ patch a ∩ patch b ∩ patch c → t a b x * t b c x = t a c x

variable {G : StructureGroup r}
def PrincipalConnection (B : Principal M G) (A : M → Form M r 1) :=
  (∀ a, SmoothOnForm (B.patch a) (A a) ∧
    ∀ x ∈ B.patch a, ∀ v, part (A a) x v ∈ G.lie) ∧
  ∀ a b x, x ∈ B.patch a ∩ B.patch b → ∀ v,
    part (A b) x v = transform (A a) (B.t a b) x v

def AdjointForm (B : Principal M G) (f : M → Form M r q) :=
  (∀ a, SmoothOnForm (B.patch a) (f a) ∧
    ∀ x ∈ B.patch a, ∀ v, f a x v ∈ G.lie) ∧
  ∀ a b x, x ∈ B.patch a ∩ B.patch b → ∀ v,
    f b x v = (B.t a b x)ᴴ * f a x v * B.t a b x

def YangMills (B : Principal M G) (g : RiemannianMetric M) (A : M → Form M r 1) :=
  PrincipalConnection B A ∧ ∀ a, YangMillsOn (B.patch a) g (A a)

def energy (g : RiemannianMetric M) (P : ChartPartition M) (h : Mat r → Mat r → ℝ)
    (F : M → Form M r 2) :=
  (2 : ℝ)⁻¹ * integral g P (fun x => formPair g h (F x) (F x) x)

def PrincipalEnergy (B : Principal M G) (g : RiemannianMetric M) (P : ChartPartition M)
    (A : M → Form M r 1) (z : ℝ) :=
  PrincipalConnection B A ∧ ∃ F, AdjointForm B F ∧
    (∀ a, Curvature (B.patch a) (A a) (F a)) ∧
    z = energy g P (fun a b => G.inner a b) F

structure LocalData (h : E.Metric) (D : E.Connection) where
  patch : M → Set M
  covers : ∀ a, a ∈ patch a
  frame : ∀ a, UnitaryFrame h (patch a)
  A : M → Form M E.rank 1
  represents : ∀ a, Represents (frame a) D (A a)

def UnitaryEnergy (h : E.Metric) (D : E.Connection) (g : RiemannianMetric M)
    (P : ChartPartition M) (z : ℝ) :=
  UnitaryConnection h D ∧ ∃ L : LocalData h D, ∃ F : M → Form M E.rank 2,
    (∀ a, Curvature (L.patch a) (L.A a) (F a)) ∧ z = energy g P tracePair F

def UnitaryYangMills (h : E.Metric) (D : E.Connection) (g : RiemannianMetric M) :=
  UnitaryConnection h D ∧ ∃ L : LocalData h D, ∀ a, YangMillsOn (L.patch a) g (L.A a)

end IndexGeometry.GEO12.Gauge

namespace Specs.IndexGeometry.GEO12.Gauge
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.Geometry

def MatType := ℕ → Type
def MatValue : MatType := @_root_.IndexGeometry.GEO12.Gauge.Mat

def FormType := Manifold → ℕ → ℕ → Type
def FormValue : FormType := @_root_.IndexGeometry.GEO12.Gauge.Form

def SmoothMatrixType := {M : Manifold} → {r : ℕ} → Set M.carrier → (M.carrier → Mat r) → Prop
def SmoothMatrixValue : SmoothMatrixType := @_root_.IndexGeometry.GEO12.Gauge.SmoothMatrix

def SmoothOnFormType := {M : Manifold} → {r p : ℕ} → Set M.carrier → Form M r p → Prop
def SmoothOnFormValue : SmoothOnFormType := @_root_.IndexGeometry.GEO12.Gauge.SmoothOnForm

def UnitaryType := {r : ℕ} → Mat r → Prop
def UnitaryValue : UnitaryType := @_root_.IndexGeometry.GEO12.Gauge.Unitary

def FrameChangeType := {M : Manifold} → {r : ℕ} → Set M.carrier → (M.carrier → Mat r) → Prop
def FrameChangeValue : FrameChangeType := @_root_.IndexGeometry.GEO12.Gauge.FrameChange

def PotentialType := {M : Manifold} → {r : ℕ} → Set M.carrier → Form M r 1 → Prop
def PotentialValue : PotentialType := @_root_.IndexGeometry.GEO12.Gauge.Potential

def partType := {M : Manifold} → {r : ℕ} → Form M r 1 → (x : M.carrier) → Tangent M x → Mat r
def partValue : partType := @_root_.IndexGeometry.GEO12.Gauge.part

def diffType := {M : Manifold} → {r : ℕ} → (M.carrier → Mat r) → (x : M.carrier) → Tangent M x → Mat r
def diffValue : diffType := @_root_.IndexGeometry.GEO12.Gauge.diff

def transformType := {M : Manifold} →
  {r : ℕ} → Form M r 1 → (M.carrier → Mat r) → (x : M.carrier) → Tangent M x → Matrix (Fin r) (Fin r) ℂ
def transformValue : transformType := @_root_.IndexGeometry.GEO12.Gauge.transform

def wedgeType := {M : Manifold} → {r p q : ℕ} → Form M r p → Form M r q → (x : M.carrier) → (Fin (p + q) → Tangent M x) → Mat r
def wedgeValue : wedgeType := @_root_.IndexGeometry.GEO12.Gauge.wedge

def gradedBracketType := {M : Manifold} →
  {r p q : ℕ} → Form M r p → Form M r q → (x : M.carrier) → (Fin (p + q) → Tangent M x) → Mat r
def gradedBracketValue : gradedBracketType := @_root_.IndexGeometry.GEO12.Gauge.gradedBracket

def exteriorDType := {M : Manifold} → {r q : ℕ} → Form M r q → (x : M.carrier) → (Fin (q + 1) → Tangent M x) → Mat r
def exteriorDValue : exteriorDType := @_root_.IndexGeometry.GEO12.Gauge.exteriorD

def dAType := {M : Manifold} → {r q : ℕ} → Form M r 1 → Form M r q → (x : M.carrier) → (Fin (q + 1) → Tangent M x) → Mat r
def dAValue : dAType := @_root_.IndexGeometry.GEO12.Gauge.dA

def derivativeType := {M : Manifold} → {r : ℕ} → Form M r 1 → TangentField M → (M.carrier → Mat r) → M.carrier → Mat r
def derivativeValue : derivativeType := @_root_.IndexGeometry.GEO12.Gauge.derivative

def curvatureAtType := {M : Manifold} → {r : ℕ} → Form M r 1 → (x : M.carrier) → Tangent M x → Tangent M x → Mat r
def curvatureAtValue : curvatureAtType := @_root_.IndexGeometry.GEO12.Gauge.curvatureAt

def CurvatureType := {M : Manifold} → {r : ℕ} → Set M.carrier → Form M r 1 → Form M r 2 → Prop
def CurvatureValue : CurvatureType := @_root_.IndexGeometry.GEO12.Gauge.Curvature

def tracePairType := {r : ℕ} → Mat r → Mat r → ℝ
def tracePairValue : tracePairType := @_root_.IndexGeometry.GEO12.Gauge.tracePair

def formPairType := {M : Manifold} →
  {r q : ℕ} → RiemannianMetric M → (Mat r → Mat r → ℝ) → Form M r q → Form M r q → M.carrier → ℝ
def formPairValue : formPairType := @_root_.IndexGeometry.GEO12.Gauge.formPair

def integralType := {M : Manifold} → RiemannianMetric M → ChartPartition M → (M.carrier → ℝ) → ℝ
def integralValue : integralType := @_root_.IndexGeometry.GEO12.Gauge.integral

def adjointTwoType := {M : Manifold} →
  {r : ℕ} → RiemannianMetric M → Form M r 1 → Form M r 2 → (x : M.carrier) → Tangent M x → Mat r
def adjointTwoValue : adjointTwoType := @_root_.IndexGeometry.GEO12.Gauge.adjointTwo

def YangMillsOnType := {M : Manifold} → {r : ℕ} → Set M.carrier → RiemannianMetric M → Form M r 1 → Prop
def YangMillsOnValue : YangMillsOnType := @_root_.IndexGeometry.GEO12.Gauge.YangMillsOn

def SplitType := {M : Manifold} →
  {r : ℕ} →
    RiemannianMetric M →
      _root_.IndexGeometry.GEO12.Orientation M →
        M.dim = 4 → (x : M.carrier) → FormAt x (Mat r) 2 → FormAt x (Mat r) 2 → FormAt x (Mat r) 2 → Prop
def SplitValue : SplitType := @_root_.IndexGeometry.GEO12.Gauge.Split

def UnitaryConnectionType := {M : Manifold} → {E : SmoothBundle M ℂ} → E.Metric → E.Connection → Prop
def UnitaryConnectionValue : UnitaryConnectionType := @_root_.IndexGeometry.GEO12.Gauge.UnitaryConnection

def UnitaryFrameType := {M : Manifold} → {E : SmoothBundle M ℂ} → E.Metric → Set M.carrier → Type
def UnitaryFrameValue : UnitaryFrameType := @_root_.IndexGeometry.GEO12.Gauge.UnitaryFrame

def RepresentsType := {M : Manifold} →
  {E : SmoothBundle M ℂ} →
    {h : E.Metric} → {U : Set M.carrier} → UnitaryFrame h U → E.Connection → Form M E.rank 1 → Prop
def RepresentsValue : RepresentsType := @_root_.IndexGeometry.GEO12.Gauge.Represents

def StructureGroupType := ℕ → Type
def StructureGroupValue : StructureGroupType := @_root_.IndexGeometry.GEO12.Gauge.StructureGroup

def PrincipalType := {r : ℕ} → Manifold → StructureGroup r → Type
def PrincipalValue : PrincipalType := @_root_.IndexGeometry.GEO12.Gauge.Principal

def PrincipalConnectionType := {M : Manifold} →
  {r : ℕ} → {G : StructureGroup r} → Principal M G → (M.carrier → Form M r 1) → Prop
def PrincipalConnectionValue : PrincipalConnectionType := @_root_.IndexGeometry.GEO12.Gauge.PrincipalConnection

def AdjointFormType := {M : Manifold} → {r q : ℕ} → {G : StructureGroup r} → Principal M G → (M.carrier → Form M r q) → Prop
def AdjointFormValue : AdjointFormType := @_root_.IndexGeometry.GEO12.Gauge.AdjointForm

def YangMillsType := {M : Manifold} →
  {r : ℕ} → {G : StructureGroup r} → Principal M G → RiemannianMetric M → (M.carrier → Form M r 1) → Prop
def YangMillsValue : YangMillsType := @_root_.IndexGeometry.GEO12.Gauge.YangMills

def energyType := {M : Manifold} →
  {r : ℕ} → RiemannianMetric M → ChartPartition M → (Mat r → Mat r → ℝ) → (M.carrier → Form M r 2) → ℝ
def energyValue : energyType := @_root_.IndexGeometry.GEO12.Gauge.energy

def PrincipalEnergyType := {M : Manifold} →
  {r : ℕ} →
    {G : StructureGroup r} → Principal M G → RiemannianMetric M → ChartPartition M → (M.carrier → Form M r 1) → ℝ → Prop
def PrincipalEnergyValue : PrincipalEnergyType := @_root_.IndexGeometry.GEO12.Gauge.PrincipalEnergy

def LocalDataType := {M : Manifold} → {E : SmoothBundle M ℂ} → E.Metric → E.Connection → Type
def LocalDataValue : LocalDataType := @_root_.IndexGeometry.GEO12.Gauge.LocalData

def UnitaryEnergyType := {M : Manifold} →
  {E : SmoothBundle M ℂ} → E.Metric → E.Connection → RiemannianMetric M → ChartPartition M → ℝ → Prop
def UnitaryEnergyValue : UnitaryEnergyType := @_root_.IndexGeometry.GEO12.Gauge.UnitaryEnergy

def UnitaryYangMillsType := {M : Manifold} → {E : SmoothBundle M ℂ} → E.Metric → E.Connection → RiemannianMetric M → Prop
def UnitaryYangMillsValue : UnitaryYangMillsType := @_root_.IndexGeometry.GEO12.Gauge.UnitaryYangMills

end Specs.IndexGeometry.GEO12.Gauge
