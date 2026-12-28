import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAlgebra
import Mathlib.LinearAlgebra.Finsupp.LSum

noncomputable section
namespace JointTopology.Homotopy.Interval
open Finsupp
variable (A : CDGA)

abbrev Poly := ℕ →₀ A.Carrier
/-- Cochain coordinates p(t) + dt q(t), with dt on the left. -/
abbrev Form := Poly A × Poly A

def coeffD : Poly A →ₗ[ℚ] Poly A :=
  lsum ℚ fun n => (lsingle n).comp A.d

def deriv : Poly A →ₗ[ℚ] Poly A :=
  lsum ℚ fun n => (n : ℚ) • (lsingle (n-1) : A →ₗ[ℚ] Poly A)

def integral : Poly A →ₗ[ℚ] Poly A :=
  lsum ℚ fun n => ((n : ℚ)+1)⁻¹ • (lsingle (n+1) : A →ₗ[ℚ] Poly A)

def atOne : Poly A →ₗ[ℚ] A := lsum ℚ fun _ => LinearMap.id

def D : Form A →ₗ[ℚ] Form A :=
  ((coeffD A).comp (LinearMap.fst ..)).prod
    ((deriv A).coprod (-(coeffD A)))

def evZero : Form A →ₗ[ℚ] A := (lapply 0).comp (LinearMap.fst ..)
def evOne : Form A →ₗ[ℚ] A := (atOne A).comp (LinearMap.fst ..)
def constForm : A →ₗ[ℚ] Form A := (lsingle 0).prod 0

def K : Form A →ₗ[ℚ] Form A :=
  ((integral A).comp (LinearMap.snd ..)).prod 0
def H : Form A →ₗ[ℚ] A := (evOne A).comp (K A)

inductive Homogeneous (i : ℕ) : Poly A → Prop
  | zero : Homogeneous i 0
  | mono (n : ℕ) (a : A) : a ∈ A.grade i → Homogeneous i (single n a)
  | add {x y} : Homogeneous i x → Homogeneous i y → Homogeneous i (x+y)

def Grade (i : ℕ) (x : Form A) : Prop :=
  Homogeneous A i x.1 ∧ match i with
    | 0 => x.2 = 0
    | j+1 => Homogeneous A j x.2

def ComplexLaws : Prop :=
  (∀ x, D A (D A x) = 0) ∧
  (∀ i x, Grade A i x → Grade A (i+1) (D A x)) ∧
  (∀ x, evZero A (D A x) = A.d (evZero A x)) ∧
  (∀ x, evOne A (D A x) = A.d (evOne A x)) ∧
  (∀ i x, Grade A i x → evZero A x ∈ A.grade i ∧ evOne A x ∈ A.grade i)

def EndpointHomotopy : Prop :=
  (∀ x, A.d (H A x) + H A (D A x) = evOne A x - evZero A x) ∧
  (∀ i x, Grade A (i+1) x → H A x ∈ A.grade i) ∧
  (∀ x, Grade A 0 x → H A x = 0)

def KernelContraction : Prop :=
  (∀ x, D A (K A x) + K A (D A x) = x - constForm A (evZero A x)) ∧
  (∀ i x, Grade A (i+1) x → Grade A i (K A x)) ∧
  (∀ x, Grade A 0 x → K A x = 0) ∧
  (∀ x, evZero A (K A x) = 0) ∧
  (∀ x, evZero A x = 0 → evZero A (D A x) = 0 ∧ D A (K A x) + K A (D A x) = x)

universe u
def ComplexLawsType : Prop := ∀ B : CDGA.{u}, ComplexLaws B

def EndpointHomotopyType : Prop := ∀ B : CDGA.{u}, EndpointHomotopy B

def KernelContractionType : Prop := ∀ B : CDGA.{u}, KernelContraction B

end JointTopology.Homotopy.Interval
