import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Forms
import Mathlib.LinearAlgebra.Trace

noncomputable section
open scoped Manifold TensorProduct
namespace IndexGeometry.GEO12.Spin
open Geometry
variable {M : Manifold} {g : RiemannianMetric M} {E W T : SmoothBundle M ℂ}

def diff (f : M → ℂ) (x : M) (v : Tangent M x) : ℂ :=
  mfderiv M.model 𝓘(ℝ, ℂ) f x v

def Unitary (h : E.Metric) (D : E.Connection) : Prop :=
  ∀ U, IsOpen U → ∀ s t, E.SectionOn U s → E.SectionOn U t →
    ∀ x ∈ U, ∀ v, diff (fun y => h.h y (s y) (t y)) x v =
      h.h x (covD D s x v) (t x) + h.h x (s x) (covD D t x v)

abbrev Action (E : SmoothBundle M ℂ) :=
  ∀ x, Tangent M x →ₗ[ℝ] Module.End ℂ (E.fiber x)
abbrev EndField (E : SmoothBundle M ℂ) := ∀ x, Module.End ℂ (E.fiber x)

structure CliffordModule (g : RiemannianMetric M) (E : SmoothBundle M ℂ) where
  closed : Closed M
  h : E.Metric
  D : E.Connection
  unitary : Unitary h D
  c : Action E
  smooth : ∀ U, IsOpen U → ∀ X s, VectorFieldOn M U X → E.SectionOn U s →
    E.SectionOn U (fun x => c x (X x) (s x))
  clifford : ∀ x v w, c x v * c x w + c x w * c x v =
    ((-2 : ℂ) * (g.g x v w : ℂ)) • (1 : Module.End ℂ (E.fiber x))
  skew : ∀ x v s t, h.h x (c x v s) t = -h.h x s (c x v t)
  compatible : ∀ U, IsOpen U → ∀ X s, VectorFieldOn M U X → E.SectionOn U s →
    ∀ x ∈ U, ∀ v, covD D (fun y => c y (X y) (s y)) x v =
      c x (leviCivita g X x v) (s x) + c x (X x) (covD D s x v)

structure Grading (C : CliffordModule g E) where
  gamma : EndField E
  smooth : ∀ U, IsOpen U → ∀ s, E.SectionOn U s → E.SectionOn U (fun x => gamma x (s x))
  square : ∀ x, gamma x * gamma x = 1
  symmetric : ∀ x s t, C.h.h x (gamma x s) t = C.h.h x s (gamma x t)
  parallel : ∀ U, IsOpen U → ∀ s, E.SectionOn U s → ∀ x ∈ U, ∀ v,
    covD C.D (fun y => gamma y (s y)) x v = gamma x (covD C.D s x v)
  odd : ∀ x v, gamma x * C.c x v = -(C.c x v * gamma x)

/-- Metric contraction in the coordinate basis. -/
def contraction (g : RiemannianMetric M) (c : Action E) (D : E.Connection)
    (s : Sec E) : Sec E := fun x =>
  ∑ i, ∑ j, ((gram g x (basis x))⁻¹ i j : ℂ) •
    c x (basis x i) (covD D s x (basis x j))

def dirac (C : CliffordModule g E) := contraction g C.c C.D

variable {C : CliffordModule g E}

def ChiralSection (G : Grading C) (plus : Bool) (s : Sec E) : Prop :=
  E.SectionOn Set.univ s ∧ ∀ x, G.gamma x (s x) = if plus then s x else -s x

def chiral (G : Grading C) (plus : Bool) (s : {s // ChiralSection G plus s}) :=
  dirac C s.val

def supertrace (G : Grading C) (x : M) (A : Module.End ℂ (E.fiber x)) :=
  LinearMap.trace ℂ _ (G.gamma x * A)

abbrev TensorFrame (E W T : SmoothBundle M ℂ) :=
  ∀ x, (E.fiber x ⊗[ℂ] W.fiber x) ≃ₗ[ℂ] T.fiber x

def pureSection (F : TensorFrame E W T) (s : Sec E) (t : Sec W) : Sec T :=
  fun x => F x (s x ⊗ₜ[ℂ] t x)

/-- Graph of the Hermitian tensor product with connection and action. -/
def Twist (C : CliffordModule g E) (h : W.Metric) (D : W.Connection)
    (F : TensorFrame E W T) (k : T.Metric) (P : T.Connection) (a : Action T) : Prop :=
  Unitary h D ∧
  (∀ x s t u w, k.h x (F x (s ⊗ₜ[ℂ] t)) (F x (u ⊗ₜ[ℂ] w)) = C.h.h x s u * h.h x t w) ∧
  (∀ x v s t, a x v (F x (s ⊗ₜ[ℂ] t)) = F x (C.c x v s ⊗ₜ[ℂ] t)) ∧
  ∀ U, IsOpen U → ∀ s t, E.SectionOn U s → W.SectionOn U t →
    T.SectionOn U (pureSection F s t) ∧ ∀ x ∈ U, ∀ v,
      covD P (pureSection F s t) x v =
        F x (covD C.D s x v ⊗ₜ[ℂ] t x + s x ⊗ₜ[ℂ] covD D t x v)

def twistedDirac (C : CliffordModule g E) (h : W.Metric) (D : W.Connection)
    (F : TensorFrame E W T) (k : T.Metric) (P : T.Connection) (a : Action T)
    (_ : Twist C h D F k P a) := contraction g a P

def twistedGamma (G : Grading C) (F : TensorFrame E W T) : EndField T :=
  fun x => (F x).toLinearMap.comp ((TensorProduct.map (G.gamma x) LinearMap.id).comp
    (F x).symm.toLinearMap)

/-- Increasing wedge monomials in floor(n/2) generators. -/
abbrev Word (n : ℕ) := Finset (Fin (n / 2))
abbrev Spinor (n : ℕ) := Word n → ℂ
abbrev Mat (n : ℕ) := Matrix (Word n) (Word n) ℂ
abbrev Rotation (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def creation (n j : ℕ) : Mat n := Matrix.of fun I J =>
  if h : j < n / 2 then
    let k : Fin (n / 2) := ⟨j,h⟩
    if k ∉ J ∧ I = insert k J then (-1 : ℂ) ^ (J.filter (· < k)).card else 0
  else 0

def paired (n i : ℕ) : Mat n :=
  let A := creation n (i / 2)
  if i % 2 = 0 then A - A.conjTranspose else Complex.I • (A + A.conjTranspose)

/-- The even volume element, used internally also in odd dimension. -/
def volumeMatrix (n : ℕ) : Mat n :=
  Complex.I ^ (n / 2) • ((List.range (2 * (n / 2))).map (paired n)).prod

def generator (n : ℕ) (i : Fin n) : Mat n :=
  if i.val < 2 * (n / 2) then paired n i.val else Complex.I • volumeMatrix n

def vectorMatrix {n : ℕ} (v : Fin n → ℝ) : Mat n :=
  ∑ i, (v i : ℂ) • generator n i

def reflection {n : ℕ} (v : Fin n → ℝ) : Rotation n :=
  1 - Matrix.of (fun i j => 2 * v i * v j)

/-- Concrete joint vector and spin representation by even Clifford words.
The central sign is explicit also for the double cover in rank zero. -/
inductive SpinPair (n : ℕ) : Rotation n → Mat n → Prop
  | one : SpinPair n 1 1
  | central : SpinPair n 1 (-1)
  | step {R A} (v w : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) (hw : ∑ i, w i ^ 2 = 1)
      (prev : SpinPair n R A) :
      SpinPair n (reflection v * reflection w * R) (vectorMatrix v * vectorMatrix w * A)

/-- Image model of the diagonal sign quotient. The two representatives
(B,z) and (-B,-z) give the same triple (R,zB,z²). -/
def LiftElement (complexLift : Bool) {n : ℕ} (R : Rotation n) (A : Mat n) (d : ℂ) :=
  ∃ B : Mat n, ∃ z : ℂ, SpinPair n R B ∧ ‖z‖ = 1 ∧
    (complexLift = false → z = 1) ∧ A = z • B ∧ d = z ^ 2

/-- Čech presentation. Transition ab converts coordinates in b to a. -/
structure FrameLift (g : RiemannianMetric M) (o : Orientation M) (complexLift : Bool) where
  closed : Closed M
  U : M → Set M
  opened : ∀ a, IsOpen (U a)
  covers : ∀ a, a ∈ U a
  e : M → ∀ x, Frame M x
  smooth : ∀ a, FrameOn M (U a) (e a)
  orth : ∀ a x, x ∈ U a → orthonormal g x (e a x)
  oriented : ∀ a x, x ∈ U a → M.dim ≠ 0 → o.sign x (e a x) = 1
  A : M → M → M → Mat M.dim
  det : M → M → M → ℂ
  lift : ∀ a b x, x ∈ U a ∩ U b →
    LiftElement complexLift ((e a x).toMatrix (e b x)) (A a b x) (det a b x)
  smoothA : ∀ a b i j, ScalarOn M (U a ∩ U b) (fun x => A a b x i j)
  smoothDet : ∀ a b, ScalarOn M (U a ∩ U b) (det a b)
  identity : ∀ a x, x ∈ U a → A a a x = 1 ∧ det a a x = 1
  cocycle : ∀ a b c x, x ∈ U a ∩ U b ∩ U c →
    A a b x * A b c x = A a c x ∧ det a b x * det b c x = det a c x

variable {o : Orientation M} {b : Bool} {L : SmoothBundle M ℂ}
abbrev LocalForm (M : Manifold) := M → ∀ x, Tangent M x → ℂ

/-- In the Spin case the central term vanishes. In the Spinᶜ case
the local one-form is that of the determinant connection itself. -/
def Determinant (P : FrameLift g o b) (h : L.Metric) (D : L.Connection)
    (α : LocalForm M) : Prop :=
  Unitary h D ∧ ∃ f : M → ∀ x, L.fiber x ≃ₗ[ℂ] ℂ,
    (∀ a c x, x ∈ P.U a ∩ P.U c → ∀ u, f a x u = P.det a c x * f c x u) ∧
    (∀ a x, x ∈ P.U a → ∀ u v, h.h x u v = f a x u * star (f a x v)) ∧
    (∀ a u, L.SectionOn (P.U a) (fun x => (f a x).symm u)) ∧
    (∀ a x, x ∈ P.U a → ∀ v,
      α a x v = f a x (covD D (fun y => (f a y).symm 1) x v) ∧
      (b = false → α a x v = 0))

abbrev SpinCoordinates (E : SmoothBundle M ℂ) :=
  M → ∀ x, E.fiber x ≃ₗ[ℂ] Spinor M.dim

def Associated (P : FrameLift g o b) (f : SpinCoordinates E) : Prop :=
  (∀ a c x, x ∈ P.U a ∩ P.U c → ∀ u,
    f a x u = (P.A a c x).mulVec (f c x u)) ∧
  ∀ a u, E.SectionOn (P.U a) (fun x => (f a x).symm u)

def SpinMetric (P : FrameLift g o b) (f : SpinCoordinates E) (h : E.Metric) : Prop :=
  ∀ a x, x ∈ P.U a → ∀ u v,
    h.h x u v = ∑ I, f a x u I * star (f a x v I)

def SpinAction (P : FrameLift g o b) (f : SpinCoordinates E) (c : Action E) : Prop :=
  ∀ a x, x ∈ P.U a → ∀ i u,
    f a x (c x (P.e a x i) u) = (generator M.dim i).mulVec (f a x u)

/-- In positive dimension the lifted frames have sign +1. In dimension zero
the unique empty frame carries the orientation sign of the point. -/
def Chirality (P : FrameLift g o b) (f : SpinCoordinates E) (Γ : EndField E) : Prop :=
  Even M.dim ∧ ∀ a x, x ∈ P.U a → ∀ u,
    f a x (Γ x u) =
      (o.sign x (P.e a x) : ℂ) • (volumeMatrix M.dim).mulVec (f a x u)

def spinMatrix (P : FrameLift g o b) (a x : M) (v : Tangent M x) : Mat M.dim :=
  (1/4 : ℂ) • ∑ i, ∑ j,
    (g.g x (leviCivita g (fun y => P.e a y i) x v) (P.e a x j) : ℂ) •
      (generator M.dim i * generator M.dim j)

def SpinConnection (P : FrameLift g o b) (f : SpinCoordinates E)
    (α : LocalForm M) (D : E.Connection) : Prop :=
  (if b then ∃ (K : SmoothBundle M ℂ) (h : K.Metric) (B : K.Connection),
      Determinant P h B α
    else ∀ a x, x ∈ P.U a → ∀ v, α a x v = 0) ∧
  ∀ a U, IsOpen U → U ⊆ P.U a → ∀ s, E.SectionOn U s → ∀ x ∈ U, ∀ v I,
    f a x (covD D s x v) I =
      diff (fun y => f a y (s y) I) x v +
      (spinMatrix P a x v).mulVec (f a x (s x)) I +
      α a x v / 2 * f a x (s x) I

end IndexGeometry.GEO12.Spin

namespace Specs.IndexGeometry.GEO12.Spin
open _root_.IndexGeometry.GEO12

/-- Keep all dependent arguments of the canonical definitions, including
the implicit bundle and metric parameters. -/
def signature {α : Sort u} (_ : α) := α

def unitaryConnectionType := signature (@Spin.Unitary)
def unitaryConnectionValue : unitaryConnectionType := @Spin.Unitary
def cliffordModuleType := signature (@Spin.CliffordModule)
def cliffordModuleValue : cliffordModuleType := @Spin.CliffordModule
def gradingType := signature (@Spin.Grading)
def gradingValue : gradingType := @Spin.Grading
def contractionType := signature (@Spin.contraction)
def contractionValue : contractionType := @Spin.contraction
def diracType := signature (@Spin.dirac)
def diracValue : diracType := @Spin.dirac
def chiralSectionType := signature (@Spin.ChiralSection)
def chiralSectionValue : chiralSectionType := @Spin.ChiralSection
def chiralType := signature (@Spin.chiral)
def chiralValue : chiralType := @Spin.chiral
def supertraceType := signature (@Spin.supertrace)
def supertraceValue : supertraceType := @Spin.supertrace
def twistType := signature (@Spin.Twist)
def twistValue : twistType := @Spin.Twist
def twistedDiracType := signature (@Spin.twistedDirac)
def twistedDiracValue : twistedDiracType := @Spin.twistedDirac
def twistedGammaType := signature (@Spin.twistedGamma)
def twistedGammaValue : twistedGammaType := @Spin.twistedGamma
def spinorType := signature (@Spin.Spinor)
def spinorValue : spinorType := @Spin.Spinor
def creationType := signature (@Spin.creation)
def creationValue : creationType := @Spin.creation
def pairedType := signature (@Spin.paired)
def pairedValue : pairedType := @Spin.paired
def volumeMatrixType := signature (@Spin.volumeMatrix)
def volumeMatrixValue : volumeMatrixType := @Spin.volumeMatrix
def generatorType := signature (@Spin.generator)
def generatorValue : generatorType := @Spin.generator
def vectorMatrixType := signature (@Spin.vectorMatrix)
def vectorMatrixValue : vectorMatrixType := @Spin.vectorMatrix
def reflectionType := signature (@Spin.reflection)
def reflectionValue : reflectionType := @Spin.reflection
def spinPairType := signature (@Spin.SpinPair)
def spinPairValue : spinPairType := @Spin.SpinPair
def liftElementType := signature (@Spin.LiftElement)
def liftElementValue : liftElementType := @Spin.LiftElement
def frameLiftType := signature (@Spin.FrameLift)
def frameLiftValue : frameLiftType := @Spin.FrameLift
def determinantConnectionType := signature (@Spin.Determinant)
def determinantConnectionValue : determinantConnectionType := @Spin.Determinant
def associatedSpinorsType := signature (@Spin.Associated)
def associatedSpinorsValue : associatedSpinorsType := @Spin.Associated
def spinMetricType := signature (@Spin.SpinMetric)
def spinMetricValue : spinMetricType := @Spin.SpinMetric
def spinActionType := signature (@Spin.SpinAction)
def spinActionValue : spinActionType := @Spin.SpinAction
def chiralityType := signature (@Spin.Chirality)
def chiralityValue : chiralityType := @Spin.Chirality
def spinMatrixType := signature (@Spin.spinMatrix)
def spinMatrixValue : spinMatrixType := @Spin.spinMatrix
def spinConnectionType := signature (@Spin.SpinConnection)
def spinConnectionValue : spinConnectionType := @Spin.SpinConnection

end Specs.IndexGeometry.GEO12.Spin
