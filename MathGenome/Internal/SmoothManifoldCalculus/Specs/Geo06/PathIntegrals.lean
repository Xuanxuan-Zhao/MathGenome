import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch07.PathIntegration

/-! Integration of smooth exterior one-forms along piecewise smooth paths (GEO-06 C04.06).
Paths and time changes are represented by total functions, restricted to the named closed
interval. A smooth piece uses ambient coordinate extensions, with one-sided time at its ends.
-/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.PathIntegrals

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.PartitionData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.CovectorData _root_.SmoothManifolds.ExteriorData
open _root_.SmoothManifolds.PathIntegrationData (Subdivision SmoothOnInterval PiecewiseSmoothOn
  sideAt velocity concatenate reverse IsReparametrization)
open scoped Interval

universe u

section Manifold

variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  (S : SmoothManifold n k M)

/-- Exterior degree one has the original cotangent fibers. -/
def covectorValue (ω : Field S 1) : CovectorField S :=
  fun p => exteriorPower.oneEquiv ℝ (CotangentFiber S p) (ω p)

/-- The form evaluated on the time derivative in the specified direction. -/
def coefficientValue (ω : Field S 1) (γ : ℝ → M) (side : CurveSide) (t : ℝ) : ℝ :=
  covectorValue S ω (γ t) (velocity S γ side t)

/-- Away from the finitely many breakpoints the ordinary two-sided coefficient
computes the integral. The piecewise formula below uses one-sided endpoints. -/
def pathIntegralValue (ω : Field S 1) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, coefficientValue S ω γ .twoSided t

def pieceIntegralValue (ω : Field S 1) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, coefficientValue S ω γ (sideAt a b t) t

def subdivisionIntegralValue (ω : Field S 1) (γ : ℝ → M) {a b : ℝ}
    (s : Subdivision a b) : ℝ :=
  ∑ i ∈ Finset.range s.count, pieceIntegralValue S ω γ (s.point i) (s.point (i + 1))

end Manifold

abbrev covectorType := type_of% @covectorValue
abbrev coefficientType := type_of% @coefficientValue
abbrev pathIntegralType := type_of% @pathIntegralValue
abbrev pieceIntegralType := type_of% @pieceIntegralValue
abbrev subdivisionIntegralType := type_of% @subdivisionIntegralValue

def smooth_covector_iffType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} (C : CotangentBundle S) (B : FormBundle C 1)
    (ω : Field S 1),
    IsForm B ω ↔ IsOneForm C (covectorValue S ω)

def evaluate_oneType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n k M) (ω : Field S 1) (p : M) (v : TangentSpace S p),
    evaluate (TangentSpace S p) 1 (ω p) (fun _ => v) = covectorValue S ω p v

abbrev velocity_specType := Specs.SmoothManifolds.Ch07.PathIntegration.velocity_specType.{u}

section Statements

def coefficient_integrableType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B) (γ : ℝ → M) (a b : ℝ),
    PiecewiseSmoothOn S γ a b →
    IntervalIntegrable (coefficientValue S ω.field γ .twoSided) MeasureTheory.volume a b

def integral_eq_sumType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B) (γ : ℝ → M) {a b : ℝ} (s : Subdivision a b),
    (∀ i < s.count, SmoothOnInterval S γ (s.point i) (s.point (i + 1))) →
    pathIntegralValue S ω.field γ a b = subdivisionIntegralValue S ω.field γ s

def subdivision_independentType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B) (γ : ℝ → M) {a b : ℝ} (s r : Subdivision a b),
    (∀ i < s.count, SmoothOnInterval S γ (s.point i) (s.point (i + 1))) →
    (∀ i < r.count, SmoothOnInterval S γ (r.point i) (r.point (i + 1))) →
    subdivisionIntegralValue S ω.field γ s = subdivisionIntegralValue S ω.field γ r

def concatenationType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B) (γ η : ℝ → M) (a b c : ℝ),
    PiecewiseSmoothOn S γ a b → PiecewiseSmoothOn S η b c → γ b = η b →
    PiecewiseSmoothOn S (concatenate γ η b) a c ∧
      pathIntegralValue S ω.field (concatenate γ η b) a c =
        pathIntegralValue S ω.field γ a b + pathIntegralValue S ω.field η b c

def reversalType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B) (γ : ℝ → M) (a b : ℝ), PiecewiseSmoothOn S γ a b →
    PiecewiseSmoothOn S (reverse γ a b) a b ∧
      pathIntegralValue S ω.field (reverse γ a b) a b = -pathIntegralValue S ω.field γ a b

def reparametrizationType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} {C : CotangentBundle S} {B : FormBundle C 1}
    (ω : Form B) (γ : ℝ → M) (φ : ℝ → ℝ) (a b c d : ℝ),
    PiecewiseSmoothOn S γ a b → IsReparametrization φ c d a b →
    PiecewiseSmoothOn S (γ ∘ φ) c d ∧
      pathIntegralValue S ω.field (γ ∘ φ) c d = pathIntegralValue S ω.field γ a b

def integral_dFunctionType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n k M} (C : CotangentBundle S)
    (f : M → ℝ) (_hf : ScalarSmooth S.smoothStructure.val f) (γ : ℝ → M) (a b : ℝ),
    PiecewiseSmoothOn S γ a b →
    pathIntegralValue S (ExteriorDerivative.exteriorDerivativeValue C 0
      (_root_.SmoothManifolds.FormPullbackData.scalarField S f)) γ a b = f (γ b) - f (γ a)

def integral_sameType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n k M) (ω : Field S 1) (γ : ℝ → M) (a : ℝ),
    pathIntegralValue S ω γ a a = 0

def integral_congrType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n k M) (ω : Field S 1) (γ η : ℝ → M) {a b : ℝ},
    a ≤ b → Set.EqOn γ η (Set.Icc a b) →
    pathIntegralValue S ω γ a b = pathIntegralValue S ω η a b

end Statements

end Specs.Geo06.PathIntegrals
