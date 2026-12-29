import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierData
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Finprod

/-! Form graphs on an open fundamental cell or an open partition cube.
Periodic functions are represented by lifts and L² vectors by a.e. classes
on the cell. Boundary faces have zero volume. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Spectral

inductive Boundary where
  | periodic (L : ℝ)
  | dirichlet
  | neumann

/-- Common data for the two constructors below. -/
structure FormData (n : ℕ) where
  region : Set (E n)
  bc : Boundary
  h : ℝ
  potential : E n → ℝ

def periodicLift : {n : ℕ} → {F : Type} → ℝ → (E n → F) → Prop :=
  fun {n} {_} L f => ∀ (x : E n) (k : Fin n → ℤ),
    f (x + WithLp.toLp 2 (fun i => L * (k i : ℝ))) = f x

def Expected.periodicLiftType := {n : ℕ} → {F : Type} → ℝ → (E n → F) → Prop

def torus : {n : ℕ} → 1 ≤ n → (L h : ℝ) → 0 < L → 0 < h → (V : E n → ℝ) → Continuous V → periodicLift L V → FormData n :=
  fun _ L h _ _ V _ _ =>
    ⟨{x | ∀ i, 0 < x i ∧ x i < L}, .periodic L, h, V⟩

def Expected.torusType := {n : ℕ} → 1 ≤ n → (L h : ℝ) → 0 < L → 0 < h → (V : E n → ℝ) → Continuous V → periodicLift L V → FormData n

/-- The Boolean is true for Dirichlet and false for Neumann. The constant v can be either extremum. -/
def cube : {n : ℕ} → 1 ≤ n → (L h : ℝ) → 0 < L → 0 < h → (M : ℕ) → 0 < M → (Fin n → Fin M) → Bool → ℝ → FormData n :=
  fun _ L h _ _ M _ k dirichlet v =>
    let ℓ := L / (M : ℝ)
    ⟨{x | ∀ i, ((k i).val : ℝ) * ℓ < x i ∧ x i < ((k i).val + 1 : ℝ) * ℓ},
      if dirichlet then .dirichlet else .neumann, h, fun _ => v⟩

def Expected.cubeType := {n : ℕ} → 1 ≤ n → (L h : ℝ) → 0 < L → 0 < h → (M : ℕ) → 0 < M → (Fin n → Fin M) → Bool → ℝ → FormData n

def cellMeasure : {n : ℕ} → FormData n → Measure (E n) :=
  fun {n} p => (euclideanVolume n).restrict p.region

def Expected.cellMeasureType := {n : ℕ} → FormData n → Measure (E n)

abbrev Space : {n : ℕ} → FormData n → Type :=
  fun p => Lp ℂ 2 (cellMeasure p)

def Expected.SpaceType := {n : ℕ} → FormData n → Type

abbrev Grad : {n : ℕ} → FormData n → Type :=
  fun {n} p => Fin n → Space p

def Expected.GradType := {n : ℕ} → FormData n → Type

def partialDeriv : {n : ℕ} → Fin n → (E n → ℂ) → E n → ℂ :=
  fun j φ x => fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))

def Expected.partialDerivType := {n : ℕ} → Fin n → (E n → ℂ) → E n → ℂ

def interiorTest : {n : ℕ} → FormData n → (E n → ℂ) → Prop :=
  fun p φ => ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ p.region

def Expected.interiorTestType := {n : ℕ} → FormData n → (E n → ℂ) → Prop

def weakGradient : {n : ℕ} → (p : FormData n) → Space p → Grad p → Prop :=
  fun p u g => ∀ φ : E _ → ℂ,
    (match p.bc with
     | .periodic L => ContDiff ℝ ∞ φ ∧ periodicLift L φ
     | _ => interiorTest p φ) →
    ∀ j, (∫ x, g j x * φ x ∂cellMeasure p) =
      -(∫ x, u x * partialDeriv j φ x ∂cellMeasure p)

def Expected.weakGradientType := {n : ℕ} → (p : FormData n) → Space p → Grad p → Prop

/-- Closure of compact smooth jets in the finite product of L² spaces. -/
def zeroBoundary : {n : ℕ} → (p : FormData n) → Space p → Grad p → Prop :=
  fun p u g => (u, g) ∈ closure {w : Space p × Grad p |
    ∃ φ, interiorTest p φ ∧
      (∀ᵐ x ∂cellMeasure p, w.1 x = φ x) ∧
      ∀ j, ∀ᵐ x ∂cellMeasure p, w.2 j x = partialDeriv j φ x}

def Expected.zeroBoundaryType := {n : ℕ} → (p : FormData n) → Space p → Grad p → Prop

def formJet : {n : ℕ} → (p : FormData n) → Space p → Grad p → Prop :=
  fun p u g => weakGradient p u g ∧ (p.bc = .dirichlet → zeroBoundary p u g)

def Expected.formJetType := {n : ℕ} → (p : FormData n) → Space p → Grad p → Prop

def formDomain : {n : ℕ} → (p : FormData n) → Set (Space p) :=
  fun p => {u | ∃ g, formJet p u g}

def Expected.formDomainType := {n : ℕ} → (p : FormData n) → Set (Space p)

/-- Sesquilinear form on form jets, linear in the first argument. -/
def pairing : {n : ℕ} → (p : FormData n) → Space p → Grad p → Space p → Grad p → ℂ :=
  fun p u g v r =>
    ∫ x, (p.h : ℂ)^2 * (∑ j, hermitian (g j x) (r j x)) +
      (p.potential x : ℂ) * hermitian (u x) (v x) ∂cellMeasure p

def Expected.pairingType := {n : ℕ} → (p : FormData n) → Space p → Grad p → Space p → Grad p → ℂ

def energy : {n : ℕ} → (p : FormData n) → Space p → Grad p → ℝ :=
  fun p u g => (pairing p u g u g).re

def Expected.energyType := {n : ℕ} → (p : FormData n) → Space p → Grad p → ℝ

/-- Variational realization Pu = f. No inverse or spectral data are presumed. -/
def operatorGraph : {n : ℕ} → (p : FormData n) → Space p → Space p → Prop :=
  fun p u f => ∃ g, formJet p u g ∧
    ∀ v r, formJet p v r → pairing p u g v r = hermitian f v

def Expected.operatorGraphType := {n : ℕ} → (p : FormData n) → Space p → Space p → Prop

/-- Equality with the adjoint graph includes maximality. Existence is a separate assertion. -/
def selfAdjointRealization : {n : ℕ} → (p : FormData n) → (Space p → Space p → Prop) → Prop :=
  fun p A => A = operatorGraph p ∧
    Dense {u | ∃ f, A u f} ∧
    (∀ u f g, A u f → A u g → f = g) ∧
    ∀ u f, A u f ↔ ∀ v g, A v g → hermitian f v = hermitian u g

def Expected.selfAdjointRealizationType := {n : ℕ} → (p : FormData n) → (Space p → Space p → Prop) → Prop

/-- Span of all solutions, including zero, at one real spectral parameter. -/
def eigenSpace : {n : ℕ} → (p : FormData n) → ℝ → Submodule ℂ (Space p) :=
  fun p t => Submodule.span ℂ {u | operatorGraph p u ((t : ℂ) • u)}

def Expected.eigenSpaceType := {n : ℕ} → (p : FormData n) → ℝ → Submodule ℂ (Space p)

/-- Finite multiplicities and locally finite spectral sums are used in the discrete, bounded-below setting. -/
def multiplicity : {n : ℕ} → FormData n → ℝ → ℕ :=
  fun p t => Module.finrank ℂ (eigenSpace p t)

def Expected.multiplicityType := {n : ℕ} → FormData n → ℝ → ℕ

def countBelow : {n : ℕ} → FormData n → ℝ → ℕ :=
  fun p a => ∑ᶠ t : ℝ, if t < a then multiplicity p t else 0

def Expected.countBelowType := {n : ℕ} → FormData n → ℝ → ℕ

def countThrough : {n : ℕ} → FormData n → ℝ → ℕ :=
  fun p a => ∑ᶠ t : ℝ, if t ≤ a then multiplicity p t else 0

def Expected.countThroughType := {n : ℕ} → FormData n → ℝ → ℕ

/-- Discrete trace for summable spectral weights, in particular compactly supported continuous tests. -/
def spectralTrace : {n : ℕ} → FormData n → (ℝ → ℂ) → ℂ :=
  fun p f => ∑' t : ℝ, (multiplicity p t : ℂ) * f t

def Expected.spectralTraceType := {n : ℕ} → FormData n → (ℝ → ℂ) → ℂ

end JointExpansions.AN19.Spectral
