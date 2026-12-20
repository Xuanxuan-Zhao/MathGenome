import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.PfaffianAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Affine variation and transgression for the normalized Euler form. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Euler.PfaffianVariation

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.Geo0702.BundleData (IsMetricCompatible)
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.ConnectionData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.PfaffianAlgebra
open scoped BigOperators

universe u v

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The affine path of connection matrices in a fixed frame. -/
def affineMatrix {r : ℕ} (A₀ A₁ : SquareForms S r 1) (t : ℝ) :
    SquareForms S r 1 :=
  A₀ + t • (A₁ - A₀)

/-- Parameter derivatives tested by real linear functionals. The space of
smooth forms is used as an algebraic real vector space, without choosing a norm. -/
def curvatureVariationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} (A₀ A₁ : SquareForms S r 1),
    ∃ c : Fin 3 → SquareForms S r 2,
      (∀ t : ℝ, curvatureMatrixValue (affineMatrix A₀ A₁ t) =
        ∑ j : Fin 3, t ^ j.val • c j) ∧
      ∀ (t : ℝ) (L : SquareForms S r 2 →ₗ[ℝ] ℝ),
        HasDerivAt (fun s => L (curvatureMatrixValue (affineMatrix A₀ A₁ s)))
          (L (covariantDValue (affineMatrix A₀ A₁ t) (A₁ - A₀))) t

/-- The first slot is the connection difference; the other slots have
curvature degree two. -/
def transgressionDegrees (m : ℕ) : Fin (m+1) → ℕ :=
  Fin.cases 1 (fun _ => 2)

def transgressionIntegrand {m : ℕ} (B : SquareForms S (2*(m+1)) 1)
    (Ω : SquareForms S (2*(m+1)) 2) : smoothFormValue S (2*(m+1)-1) :=
  cast (congrArg (smoothFormValue S) (by
    rw [Fin.sum_univ_succ]
    simp [transgressionDegrees, Nat.mul_comm]
    omega))
    (polarizedPfaffianValue (transgressionDegrees m)
      (Fin.cases B fun _ => Ω))

/-- Interval integration of a polynomial family of smooth forms, defined on
its finite expansion by integrating the real monomials. -/
def IsPolynomialIntegral {V : Type u} [AddCommMonoid V] [Module ℝ V]
    (d : ℕ) (f : ℝ → V) (I : V) : Prop :=
  ∃ c : Fin d → V,
    (∀ t : ℝ, f t = ∑ j : Fin d, t ^ j.val • c j) ∧
    I = ∑ j : Fin d, ((j.val : ℝ) + 1)⁻¹ • c j

section Bundle

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- The bundle-level affine combination, characterized on all smooth fields
and sections. -/
def IsAffineConnection (C₀ C₁ C : Connection B) (t : ℝ) : Prop :=
  ∀ (X : Field S) (s : Section B), C.cov X s = C₀.cov X s + t • (C₁.cov X s - C₀.cov X s)

def affineConnectionType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C₀ C₁ : Connection B),
    IsMetricCompatible C₀ g.form → IsMetricCompatible C₁ g.form →
    ∀ t : ℝ, ∃ C : Connection B,
      IsAffineConnection C₀ C₁ C t ∧ IsMetricCompatible C g.form ∧
      ∀ {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU),
        connectionMatrixValue C e =
          affineMatrix (connectionMatrixValue C₀ e) (connectionMatrixValue C₁ e) t

end Bundle

/-- The globally defined transgression has the normalized polynomial integral
in every positive orthonormal frame. Its exterior derivative is the difference
of Euler forms, and their closed-form classes agree. -/
def transgressionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {m : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C₀ C₁ : Connection B) (h₀ : IsMetricCompatible C₀ g.form)
    (h₁ : IsMetricCompatible C₁ g.form),
    ∃ (e₀ e₁ : smoothFormValue S (2*m))
      (z₀ : exteriorDerivativeValue S (2*m) e₀ = 0)
      (z₁ : exteriorDerivativeValue S (2*m) e₁ = 0)
      (Ψ : smoothFormValue S (2*m-1)),
      IsEulerForm hm g o C₀ h₀ e₀ ∧ IsEulerForm hm g o C₁ h₁ e₁ ∧
      (∀ (U : Set M) (hU : IsOpen U) (b : LocalFrame B U hU),
        isPositiveOrthonormalValue g o b →
        IsPolynomialIntegral (2*m-1) (fun t =>
          let A₀ := connectionMatrixValue C₀ b
          let A₁ := connectionMatrixValue C₁ b
          let Ω := curvatureMatrixValue (affineMatrix A₀ A₁ t)
          (m * ((2 * Real.pi)^m)⁻¹ : ℝ) •
            (match m, hm, A₁ - A₀, Ω with
            | k+1, _, D, F => transgressionIntegrand (m := k) D F))
          (pullbackValue Subtype.val (frameDomainValue S U hU).smooth_inclusion (2*m-1) Ψ)) ∧
      (cast (congrArg (smoothFormValue S) (by omega : (2*m-1)+1 = 2*m))
        (exteriorDerivativeValue S (2*m-1) Ψ)) = e₁ - e₀ ∧
      deRhamClassValue S (2*m) ⟨e₀, z₀⟩ = deRhamClassValue S (2*m) ⟨e₁, z₁⟩

end Specs.Geo0702.Euler.PfaffianVariation
