import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
import Mathlib.Topology.Order.Lattice

namespace ArithmeticShiftLaws.ScaleDataSpec

open CoreSpec MeasureTheory

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Span of the values at positive integers supported on the finite prime set. -/
def supportedValueSpan (V : ℕ → A) (Q : Finset ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ s : ℕ, 0 < s ∧ SupportedOnPrimes s Q ∧ V s = x}

/-- A basis of the supported-value span, with a positive integer for every basis vector. -/
structure SupportedValueBasis (V : ℕ → A) (Q : Finset ℕ) where
  count : ℕ
  label : Fin count → ℕ
  label_pos : ∀ i, 0 < label i
  label_supported : ∀ i, SupportedOnPrimes (label i) Q
  independent : LinearIndependent ℂ (V ∘ label)
  span_eq : Submodule.span ℂ (Set.range (V ∘ label)) = supportedValueSpan V Q

def exists_supportedValueBasisStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset ℕ), Nonempty (SupportedValueBasis V Q)

variable {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}

/-- Clip the magnitude at one. -/
def scaleClip (x : ℝ) : ℝ := min 1 x

/-- The observation on one supported basis value and one local idempotent.
Use the idempotent family of the local decomposition in positive dimension,
and the empty family in dimension zero. -/
def scaleComponent (B : SupportedValueBasis V Q) (e : Fin m → W)
    (G : ℕ → W) (L : A →ₗ[ℂ] ℂ) (i : Fin B.count) (j : Fin m) (n : ℕ) : ℂ :=
  L (V (B.label i) * (e j : A) * (G n : A))

/-- Clipped expectation for the indicated component under the common prefix law. -/
def scaleMean (B : SupportedValueBasis V Q) (e : Fin m → W)
    (G : ℕ → W) (N : ℕ) (L : A →ₗ[ℂ] ℂ) (i : Fin B.count) (j : Fin m) : ℝ :=
  prefixAverage N (fun n => scaleClip ‖scaleComponent B e G L i j n‖)

/-- The maximum clipped component mean. The extra zero handles the empty family. -/
def clippedScale (B : SupportedValueBasis V Q) (e : Fin m → W)
    (G : ℕ → W) (N : ℕ) (L : A →ₗ[ℂ] ℂ) : ℝ :=
  (Finset.univ : Finset (Option (Fin B.count × Fin m))).sup'
    ⟨none, Finset.mem_univ _⟩
    (fun ij => ij.elim 0 (fun p => scaleMean B e G N L p.1 p.2))

/-- Forms with the topology of pointwise evaluation, the weak topology for the
canonical pairing of the algebraic dual with the original vector space. -/
abbrev ScaleForm (A : Type*) [AddCommMonoid A] [Module ℂ A] :=
  WeakBilin (LinearMap.id : (A →ₗ[ℂ] ℂ) →ₗ[ℂ] A →ₗ[ℂ] ℂ)

abbrev supportedValueSpanType := type_of% @supportedValueSpan
abbrev SupportedValueBasisType := type_of% @SupportedValueBasis
abbrev supportedValueBasis := @SupportedValueBasis
abbrev scaleClipType := type_of% scaleClip
abbrev scaleComponentType := type_of% @scaleComponent
abbrev scaleMeanType := type_of% @scaleMean
abbrev clippedScaleType := type_of% @clippedScale
abbrev ScaleFormType := type_of% @ScaleForm


def scaleMean_eq_integralStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (N : ℕ) (hN : 0 < N) (L : A →ₗ[ℂ] ℂ) (i : Fin B.count) (j : Fin m),
    scaleMean B e G N L i j =
      ∫ n, scaleClip ‖scaleComponent B e G L i j n‖ ∂(uniformPrefix N hN : Measure ℕ)

def clippedScale_le_iffStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (N : ℕ) (L : A →ₗ[ℂ] ℂ) (r : ℝ),
    clippedScale B e G N L ≤ r ↔ 0 ≤ r ∧ ∀ i j, scaleMean B e G N L i j ≤ r

def clippedScale_emptyStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (N : ℕ) (L : A →ₗ[ℂ] ℂ),
    IsEmpty (Fin B.count × Fin m) → clippedScale B e G N L = 0

def clippedScale_eq_maxStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W) (N : ℕ)
    (L : A →ₗ[ℂ] ℂ) (h : (Finset.univ : Finset (Fin B.count × Fin m)).Nonempty),
    clippedScale B e G N L = Finset.univ.sup' h (fun p => scaleMean B e G N L p.1 p.2)

def clippedScale_of_finrank_zeroStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} [FiniteDimensional ℂ W] {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W) (N : ℕ)
    (L : A →ₗ[ℂ] ℂ), Module.finrank ℂ W = 0 → clippedScale B e G N L = 0

def clippedScale_zeroStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (N : ℕ), clippedScale B e G N 0 = 0

def clippedScale_continuousStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (N : ℕ), Continuous (fun L : ScaleForm A => clippedScale B e G N L)

def clippedScale_add_leStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (N : ℕ) (L M : A →ₗ[ℂ] ℂ),
    clippedScale B e G N (L + M) ≤ clippedScale B e G N L + clippedScale B e G N M

def clippedScale_smul_leStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (N : ℕ) (L : A →ₗ[ℂ] ℂ) (c : ℂ), ‖c‖ ≤ 1 → clippedScale B e G N (c • L) ≤ clippedScale B e G N L

def clippedScale_smul_eqStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
    (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
    (N : ℕ) (L : A →ₗ[ℂ] ℂ) (c : ℂ), ‖c‖ = 1 → clippedScale B e G N (c • L) = clippedScale B e G N L

end

end ArithmeticShiftLaws.ScaleDataSpec
