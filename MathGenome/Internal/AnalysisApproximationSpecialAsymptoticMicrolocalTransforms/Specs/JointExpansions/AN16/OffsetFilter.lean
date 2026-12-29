import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OrthogonalCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TemperedTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierScale

noncomputable section
open MeasureTheory Filter Complex JointExpansions.AN19
open scoped Topology ContDiff
open P102.Specs.U3.TemperedFourier (Induces)
open Specs.AN06.Fourier (integralFourier integralFourierInv L2 Schwartz)
namespace JointExpansions.AN16.OffsetFilter

def Expected.fiberFourierType := {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℝ H] → [FiniteDimensional ℝ H] →
    [MeasurableSpace H] → [BorelSpace H] → (H → ℂ) → H → ℂ

def Expected.fiberFourier : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℝ H] → [FiniteDimensional ℝ H] →
    [MeasurableSpace H] → [BorelSpace H] → (H → ℂ) → H → ℂ :=
  fun {_} _ _ _ _ _ f ξ =>
    ∫ x, exp (-I * ↑(inner ℝ x ξ)) * f x

def Expected.fiberInverseType := {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℝ H] → [FiniteDimensional ℝ H] →
    [MeasurableSpace H] → [BorelSpace H] → (H → ℂ) → H → ℂ

def Expected.fiberInverse : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℝ H] → [FiniteDimensional ℝ H] →
    [MeasurableSpace H] → [BorelSpace H] → (H → ℂ) → H → ℂ :=
  fun {H} _ _ _ _ _ f ξ =>
    ((2 * (Real.pi : ℂ)) ^ Module.finrank ℝ H)⁻¹ *
      ∫ x, exp (I * ↑(inner ℝ ξ x)) * f x

def Expected.weightedType := {H : Type} → [NormedAddCommGroup H] → ℝ → (H → ℂ) → H → ℂ

/-- Frequency representative. Values at a null origin are immaterial for regular distributions. -/
def Expected.weighted : {H : Type} → [NormedAddCommGroup H] → ℝ → (H → ℂ) → H → ℂ :=
  fun a F η => ((‖η‖ ^ a : ℝ) : ℂ) * F η

def Expected.filteredIntegralType := {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℝ H] → [FiniteDimensional ℝ H] →
    [MeasurableSpace H] → [BorelSpace H] → ℝ → (H → ℂ) → H → ℂ

/-- Pointwise integral formula for use when the two integrals converge. -/
def Expected.filteredIntegral : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℝ H] → [FiniteDimensional ℝ H] →
    [MeasurableSpace H] → [BorelSpace H] → ℝ → (H → ℂ) → H → ℂ :=
  fun a f => Expected.fiberInverse (Expected.weighted a (Expected.fiberFourier f))

def Expected.powerProductType := {n : ℕ} → ℝ → Tempered n → Tempered n → Prop

/-- A fixed smooth profile, dilated towards the singular frequency.
There is no radiality, positivity or symmetry restriction. -/
def Expected.profile {n : ℕ} (χ : E n → ℂ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝 (0 : E n), χ x = 0) ∧
    HasCompactSupport (fun x => χ x - 1)

/-- Cut out the singularity before transposing. Both limits are weak
Schwartz dual limits, independent of the profile. Recovery of U itself
prevents this prescription from simply deleting a point mass at zero. -/
def Expected.cutoffProduct {n : ℕ} (a : ℝ) (U V : Tempered n) : Prop :=
  (∃ χ : E n → ℂ, Expected.profile χ) ∧
  ∀ χ : E n → ℂ, Expected.profile χ → ∀ φ : SchwartzTests n,
    ∃ p q : ℝ → SchwartzTests n,
      (∀ t : ℝ, 0 < t →
        (∀ x, p t x = χ (t⁻¹ • x) * φ x) ∧
        ⇑(q t) = Expected.weighted a (p t)) ∧
      Tendsto (fun t => U (p t)) (𝓝[>] 0) (𝓝 (U φ)) ∧
      Tendsto (fun t => U (q t)) (𝓝[>] 0) (𝓝 (V φ))

/-- Radial excision respects tangential derivatives even when a
nonradial cutoff differentiates in a direction transverse to the support.
Only jets of order strictly below a can be ignored in recovering U.
Require recovery on tests whose jets of orders j < a vanish at zero. Such
jets of |x|^a φ are zero. For a ≤ 0 this requires full recovery of U.
The output is always recovered in full, independently of the profile. -/
def Expected.radialProfile {n : ℕ} (χ : E n → ℂ) : Prop :=
  Expected.profile χ ∧ ∀ x y, ‖x‖ = ‖y‖ → χ x = χ y

def Expected.radialCutoff {n : ℕ} (a : ℝ) (U V : Tempered n) : Prop :=
  (∃ χ : E n → ℂ, Expected.radialProfile χ) ∧
  ∀ χ : E n → ℂ, Expected.radialProfile χ → ∀ φ : SchwartzTests n,
    ∃ p q : ℝ → SchwartzTests n,
      (∀ t : ℝ, 0 < t →
        (∀ x, p t x = χ (t⁻¹ • x) * φ x) ∧
        ⇑(q t) = Expected.weighted a (p t)) ∧
      ((∀ j : ℕ, (j : ℝ) < a → iteratedFDeriv ℝ j (⇑φ) 0 = 0) →
        Tendsto (fun t => U (p t)) (𝓝[>] 0) (𝓝 (U φ))) ∧
      Tendsto (fun t => U (q t)) (𝓝[>] 0) (𝓝 (V φ))

/-- For each compact test φ, represent the pushforward of φU by squared
radius as a finite complex measure, written as the image of F dμ by s.
The parameterization lets us integrate directly on a ray, or take s = id.
Smooth compact scalar tests determine this measure. Integrate the actual
radial power against it, with absolute convergence and no evaluation of
a negative power at zero. Testing locally avoids growth restrictions on
the representing measures at infinity. -/
def Expected.radialProduct {n : ℕ} (a : ℝ) (U V : Tempered n) : Prop :=
  ∀ φ : SchwartzTests n, HasCompactSupport (⇑φ) →
    ∃ (μ : Measure ℝ) (s : ℝ → ℝ) (F : ℝ → ℂ),
      Measurable s ∧ (∀ᵐ t ∂μ, 0 ≤ s t ∧ (0 ≤ a ∨ 0 < s t)) ∧ Integrable F μ ∧
      (∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        ∃ ψ : SchwartzTests n, (∀ x, ψ x = h (‖x‖ ^ 2) * φ x) ∧
          U ψ = ∫ t, h (s t) * F t ∂μ) ∧
      Integrable (fun t => ((Real.sqrt (s t) ^ a : ℝ) : ℂ) * F t) μ ∧
      V φ = ∫ t, ((Real.sqrt (s t) ^ a : ℝ) : ℂ) * F t ∂μ

/-- Smooth radial powers for positive ε. -/
def Expected.smoothWeight {n : ℕ} (a ε : ℝ) (φ : E n → ℂ) (x : E n) : ℂ :=
  (((‖x‖ ^ 2 + ε ^ 2) ^ (a / 2) : ℝ) : ℂ) * φ x

/-- Weak multiplication by the common smooth radial powers. Only compact
tests are needed to identify a tempered limit. This prescription uses the
whole spectrum, including its part supported at zero. -/
def Expected.smoothProduct {n : ℕ} (a : ℝ) (U V : Tempered n) : Prop :=
  ∀ φ : SchwartzTests n, HasCompactSupport (⇑φ) →
    ∃ ψ : ℝ → SchwartzTests n,
      (∀ ε : ℝ, 0 < ε → ⇑(ψ ε) = Expected.smoothWeight a ε φ) ∧
      Tendsto (fun ε => U (ψ ε)) (𝓝[>] 0) (𝓝 (V φ))

/-- Stability under changes of the smooth approximant at the singular
scale. The perturbation can be asymmetric and have arbitrary jets at zero.
In particular the symmetric limit alone cannot assign a derivative to
the absolute value at the origin. -/
def Expected.stableProduct {n : ℕ} (a : ℝ) (U V : Tempered n) : Prop :=
  Expected.smoothProduct a U V ∧
  ∀ b : SchwartzTests n, HasCompactSupport (⇑b) →
    ∀ φ : SchwartzTests n, HasCompactSupport (⇑φ) →
      ∃ ψ : ℝ → SchwartzTests n,
        (∀ ε : ℝ, 0 < ε → ∀ x,
          ψ ε x = Expected.smoothWeight a ε φ x +
            ((ε ^ a : ℝ) : ℂ) * b (ε⁻¹ • x) * φ x) ∧
        Tendsto (fun ε => U (ψ ε)) (𝓝[>] 0) (𝓝 (V φ))

-- Auxiliary operations below keep their restriction set explicit.
/-- U descends to the quotient of Schwartz tests by equality on S.
The descended action is continuous for the quotient topology since U is
continuous. No derivatives at boundary points are chosen separately. -/
def Expected.descends {n : ℕ} (S : Set (E n)) (U : Tempered n) : Prop :=
  ∀ φ ψ : SchwartzTests n, Set.EqOn (⇑φ) (⇑ψ) S → U φ = U ψ

/-- Exact transposition on restrictions. Each weighted restriction must
have a Schwartz representative. The domain S is fixed for all tests.
For a negative exponent the origin itself cannot be evaluated. -/
def Expected.restrictedProduct {n : ℕ} (S : Set (E n)) (a : ℝ)
    (U V : Tempered n) : Prop :=
  (0 ≤ a ∨ 0 ∉ S) ∧ Expected.descends S U ∧
    ∀ φ : SchwartzTests n, ∃ ψ : SchwartzTests n,
      Set.EqOn (⇑ψ) (Expected.weighted a φ) S ∧ V φ = U ψ

/-- A measure and a series of point jets. The order is uniformly bounded
and the directions are normalized. Absolute summability of the coefficients
on compacts allows accumulation at the origin. This prescription alone
does not ensure agreement with smooth regularization. -/
structure Expected.JetData (n : ℕ) where
  μ : Measure (E n)
  F : E n → ℂ
  x : ℕ → E n
  k : ℕ → ℕ
  c : ℕ → ℂ
  d : (i : ℕ) → Fin (k i) → E n
  order : ∃ m, ∀ i, k i ≤ m
  bounded : ∀ i j, ‖d i j‖ ≤ 1
  localSum : ∀ R : ℝ, Summable (fun i => if ‖x i‖ ≤ R then ‖c i‖ else 0)

def Expected.JetData.acts {n : ℕ} (J : Expected.JetData n) (f : E n → ℂ) (z : ℂ) : Prop :=
  Integrable (fun y => J.F y * f y) J.μ ∧
  HasSum (fun i => J.c i * iteratedFDeriv ℝ (J.k i) f (J.x i) (J.d i))
    (z - ∫ y, J.F y * f y ∂J.μ)

/-- The power must have all the derivatives used at each atom.
At zero only classical jets of the power are allowed. -/
def Expected.JetData.admissible {n : ℕ} (J : Expected.JetData n) (a : ℝ) : Prop :=
  (0 ≤ a ∨ J.μ {0} = 0) ∧ ∀ i, J.x i ≠ 0 ∨
    (0 ≤ a ∧ ContDiffAt ℝ (J.k i) (fun x : E n => ‖x‖ ^ a) 0)

/-- Exact transposition by the same measure and absolutely convergent
jet action on both tests. No extension of the symbol across zero is used. -/
def Expected.jetProduct {n : ℕ} (a : ℝ) (U V : Tempered n) : Prop :=
  ∃ J : Expected.JetData n, J.admissible a ∧
    ∀ φ : SchwartzTests n, J.acts φ (U φ) ∧ J.acts (Expected.weighted a φ) (V φ)

/-- A test confined to a neighborhood of the possible singularity. -/
def Expected.inside {n : ℕ} (r : ℝ) (φ : SchwartzTests n) : Prop :=
  ∀ x, r ≤ ‖x‖ → φ x = 0

/-- Ordinary products, determined before considering any singular extension.
Includes transposition whenever the weighted tests are Schwartz, also modulo
a ball on which the input vanishes. Radius zero means exact equality. -/
def Expected.classicalProduct {n : ℕ} (a : ℝ) (U V : Tempered n) : Prop :=
  ((0 ≤ a ∨ 0 < n) ∧ ∃ F : E n → ℂ, Induces U F ∧ Induces V (Expected.weighted a F)) ∨
  ∃ r : ℝ, (0 ≤ a ∨ 0 < n ∨ 0 < r) ∧
    (∀ φ : SchwartzTests n, Expected.inside r φ → U φ = 0) ∧
    ∀ φ : SchwartzTests n, ∃ ψ : SchwartzTests n,
      (∀ x, r ≤ ‖x‖ → ψ x = Expected.weighted a φ x) ∧ V φ = U ψ

/-- Smooth symbols act by exact transposition, including the constant power. -/
def Expected.exactSymbol {n : ℕ} (a : ℝ) : Prop :=
  ∀ φ : SchwartzTests n, ∃ ψ : SchwartzTests n, ⇑ψ = Expected.weighted a φ

/-- Replace the power on a shrinking ball by a smooth profile at its own
scale. Profiles may have arbitrary jets and need not be even. The bound
and local C^k convergence record the approximation properties used for
measure and finite-order actions. All conditions are independent of U.
For smooth multipliers use the exact symbol at every scale. -/
def Expected.approximation {n : ℕ} (a : ℝ) (φ : SchwartzTests n)
    (p : ℝ → SchwartzTests n) : Prop :=
  (Expected.exactSymbol (n := n) a → ∀ t : ℝ, 0 < t → ⇑(p t) = Expected.weighted a φ) ∧
  (∀ t : ℝ, 0 < t → ∀ x, t ≤ ‖x‖ → p t x = Expected.weighted a φ x) ∧
  (∃ b : E n → ℂ, ContDiff ℝ ∞ b ∧ ∀ t : ℝ, 0 < t → ∀ x, ‖x‖ < t →
    p t x = ((t ^ a : ℝ) : ℂ) * b (t⁻¹ • x) * φ x) ∧
  (∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, 0 ≤ a ∨ x ≠ 0 →
    ‖p t x‖ ≤ C * (‖φ x‖ + ‖Expected.weighted a φ x‖)) ∧
  (∀ x, 0 ≤ a ∨ x ≠ 0 → Tendsto (fun t => p t x) (𝓝[>] 0) (𝓝 (Expected.weighted a φ x))) ∧
  ∀ k : ℕ, (k : ℝ) < a →
    TendstoUniformly (fun t => iteratedFDeriv ℝ k (⇑(p t)))
      (iteratedFDeriv ℝ k (Expected.weighted a φ)) (𝓝[>] 0)

/-- Intrinsic weak multiplication uses every smooth replacement, with a
nonempty family for each test. The single test family is common to the
entire domain. In particular no restriction set is selected by the input. -/
def Expected.extension {n : ℕ} (a : ℝ) (U V : Tempered n) : Prop :=
  (0 ≤ a ∨ 0 < n ∨ U = 0) ∧
  ∀ φ : SchwartzTests n, (∃ p, Expected.approximation a φ p) ∧
    ∀ p, Expected.approximation a φ p →
      Tendsto (fun t => U (p t)) (𝓝[>] 0) (𝓝 (V φ))

/-- Direct transposition of a point jet by a power with vanishing jet.
The action may be any continuous linear combination of order m derivatives. -/
def Expected.pointProduct {n : ℕ} (a : ℝ) (U V : Tempered n) : Prop :=
  V = 0 ∧ ∃ m : ℕ, (m : ℝ) < a ∧ ∃ L : ((E n) [×m]→L[ℝ] ℂ) →L[ℂ] ℂ,
    ∀ φ : SchwartzTests n, U φ = L (iteratedFDeriv ℝ m (⇑φ) 0) ∧
      L (iteratedFDeriv ℝ m (Expected.weighted a φ) 0) = 0

/-- The direct ordinary formulas and their common weak extension. -/
def Expected.powerProduct : {n : ℕ} → ℝ → Tempered n → Tempered n → Prop :=
  fun a U V => Expected.classicalProduct a U V ∨ Expected.pointProduct a U V ∨ Expected.extension a U V

def Expected.absDType := {n : ℕ} → ℝ → Tempered n → Tempered n → Prop

/-- Graph of |D|^a in Euclidean coordinates. -/
def Expected.absD : {n : ℕ} → ℝ → Tempered n → Tempered n → Prop :=
  fun a u v => ∃ V, Expected.powerProduct a (fourierDual u) V ∧ v = inverseFourierDual V

def Expected.offsetType := {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℝ H] →
    {n : ℕ} → (E n ≃ₗᵢ[ℝ] H) → ℝ → (SchwartzMap H ℂ →L[ℂ] ℂ) →
    (SchwartzMap H ℂ →L[ℂ] ℂ) → Prop

/-- Graph of Λ in any orthonormal frame, including H = ℝ. -/
def Expected.offset : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℝ H] →
    {n : ℕ} → (E n ≃ₗᵢ[ℝ] H) → ℝ → (SchwartzMap H ℂ →L[ℂ] ℂ) →
    (SchwartzMap H ℂ →L[ℂ] ℂ) → Prop :=
  fun {_} _ _ {_} e a u v =>
    let pull := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
    Expected.absD a (u.comp pull) (v.comp pull)

namespace Expected

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

def coordinates : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
    Nonempty (E (Module.finrank ℝ H) ≃ₗᵢ[ℝ] H) ∧
    ∀ {n : ℕ} (e : E n ≃ₗᵢ[ℝ] H),
      MeasurePreserving e ∧
      (∀ f : H → ℂ, fourier (f ∘ e) = fiberFourier f ∘ e ∧
        inverseFourier (f ∘ e) = fiberInverse f ∘ e ∧
        (∀ a, weighted a (f ∘ e) = weighted a f ∘ e) ∧
        (∀ a, filteredIntegral a f ∘ e = inverseFourier (weighted a (fourier (f ∘ e))))) ∧
      (∀ f g : H → ℂ, ∀ x, (∫ y, f (e y) * g (e (x - y))) =
        ∫ y, f y * g (e x - y)) ∧
      (∀ f : SchwartzMap H ℂ, ∃ g : Schwartz n, ⇑g = f ∘ e ∧
        ∀ j x, D j g x = -I * fderiv ℝ f (e x) (e (EuclideanSpace.single j (1 : ℝ)))) ∧
      ∃ L : Lp ℂ 2 (volume : Measure H) ≃ₗᵢ[ℂ] L2 n,
        ∀ f, ⇑(L f) =ᵐ[volume] f ∘ e

def symbol : Prop :=
  ∀ {n : ℕ} (a : ℝ) (u v : Tempered n),
    absD a u v ↔ powerProduct a (fourierDual u) (fourierDual v)

/-- A Schwartz multiplier cut off inside a spectral gap can be
transposed without any regularity of the spectrum outside the gap. -/
def spectralGap : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U : Tempered n) (r : ℝ), 0 < r →
    (∀ φ : SchwartzTests n, inside r φ → U φ = 0) →
    ∀ M : SchwartzTests n →L[ℂ] SchwartzTests n,
      (∀ φ x, r ≤ ‖x‖ → M φ x = weighted a φ x) →
      absD a (inverseFourierDual U) (inverseFourierDual (U.comp M))

/-- Inversion for a specified auxiliary prescription. This is separate
from absD, since a one-sided restriction or a single regularization
can impose extra boundary data at the origin. -/
def auxiliaryInverse {n : ℕ} (P : ℝ → Tempered n → Tempered n → Prop)
    (a : ℝ) (u v : Tempered n) : Prop :=
  ∃ V, P a (fourierDual u) V ∧ v = inverseFourierDual V

/-- The cutoff prescription determines a unique inverse transform. -/
def cutoffInversion : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V : Tempered n), cutoffProduct a U V →
    auxiliaryInverse cutoffProduct a (inverseFourierDual U) (inverseFourierDual V) ∧
    ∀ W : Tempered n, cutoffProduct a U W → W = V

/-- Radial limits alone need not be independent of asymmetric changes
at zero. Neither radial prescription is a criterion for powerProduct. -/
def radialCutoffInversion : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V : Tempered n), radialCutoff a U V →
    auxiliaryInverse radialCutoff a (inverseFourierDual U) (inverseFourierDual V) ∧
    ∀ W : Tempered n, radialCutoff a U W ∨ cutoffProduct a U W → W = V

/-- Finite radial pushforwards define an auxiliary prescription on inverse transforms. -/
def radialInversion : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V : Tempered n), radialProduct a U V →
    auxiliaryInverse radialProduct a (inverseFourierDual U) (inverseFourierDual V)

def stableInversion : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V : Tempered n), stableProduct a U V →
    auxiliaryInverse stableProduct a (inverseFourierDual U) (inverseFourierDual V)

def jetInversion : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V : Tempered n), jetProduct a U V →
    auxiliaryInverse jetProduct a (inverseFourierDual U) (inverseFourierDual V)

/-- A lift need only agree almost everywhere for the measure and locally
at the jet sites. In particular on the positive half-line the coordinate
lifts the absolute value at every positive site, however close to zero. -/
def jetLift : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U : Tempered n) (J : JetData n), J.admissible a →
    (∀ φ : SchwartzTests n, J.acts φ (U φ)) →
    ∀ M : SchwartzTests n →L[ℂ] SchwartzTests n,
      (∀ φ, ⇑(M φ) =ᵐ[J.μ] weighted a φ) →
      (∀ φ i, ⇑(M φ) =ᶠ[𝓝 (J.x i)] weighted a φ) →
      auxiliaryInverse jetProduct a (inverseFourierDual U) (inverseFourierDual (U.comp M))

def positiveJets : Prop :=
  ∀ (U : Tempered 1) (J : JetData 1), (∀ᵐ x ∂J.μ, 0 ≤ x 0) →
    (∀ i, 0 < J.x i 0) → (∀ φ : SchwartzTests 1, J.acts φ (U φ)) →
    auxiliaryInverse jetProduct 1 (inverseFourierDual U) (inverseFourierDual (U.comp (P102.U3.coordinateMul 0)))

def productUnique : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V W : Tempered n), powerProduct a U V → powerProduct a U W → V = W

def filterUnique : Prop :=
  ∀ {n : ℕ} (a : ℝ) (u v w : Tempered n), absD a u v → absD a u w → v = w

def compatibleInversion : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V : Tempered n), extension a U V →
    absD a (inverseFourierDual U) (inverseFourierDual V)

def commonLimit : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V : Tempered n), powerProduct a U V →
    ∀ φ : SchwartzTests n, ∀ p, approximation a φ p →
      Tendsto (fun t => U (p t)) (𝓝[>] 0) (𝓝 (V φ))

def productAdd : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V W Z : Tempered n), powerProduct a U V → powerProduct a W Z →
    (∀ φ : SchwartzTests n, ∃ p, approximation a φ p) →
    powerProduct a (U + W) (V + Z)

/-- A distribution acting continuously on C^m tests near the origin.
Only differences supported in the unit ball need the finite order bound.
A is the extended action, with no continuity required at infinity. -/
def finiteOrderInversion : Prop :=
  ∀ {n m : ℕ} (a : ℝ) (U V : Tempered n), (m : ℝ) < a →
    (∀ φ : SchwartzTests n, ∃ p, approximation a φ p) →
    ∀ A : (E n → ℂ) → ℂ,
      (∀ φ : SchwartzTests n, A φ = U φ ∧ A (weighted a φ) = V φ) →
      (∀ f : E n → ℂ, ContDiff ℝ m f → ∀ q : ℝ → SchwartzTests n,
        (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, 1 ≤ ‖x‖ → q t x = f x) →
        (∀ k ≤ m, TendstoUniformly (fun t => iteratedFDeriv ℝ k (⇑(q t)))
          (iteratedFDeriv ℝ k f) (𝓝[>] 0)) →
        Tendsto (fun t => A (q t)) (𝓝[>] 0) (𝓝 (A f))) →
      (∀ φ : SchwartzTests n, ContDiff ℝ m (weighted a φ)) →
      absD a (inverseFourierDual U) (inverseFourierDual V)

def originJet : Prop :=
  ∀ {n m : ℕ} (a : ℝ) (U : Tempered n), (m : ℝ) < a →
    ∀ L : ((E n) [×m]→L[ℝ] ℂ) →L[ℂ] ℂ,
    (∀ φ : SchwartzTests n, U φ = L (iteratedFDeriv ℝ m (⇑φ) 0)) →
    (∀ φ : SchwartzTests n, L (iteratedFDeriv ℝ m (weighted a φ) 0) = 0) →
    absD a (inverseFourierDual U) (inverseFourierDual (0 : Tempered n))

def firstJet : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U : Tempered n), 1 < a →
    ∀ d : E n, (∀ φ : SchwartzTests n, U φ = fderiv ℝ (⇑φ) 0 d) →
    absD a (inverseFourierDual U) (inverseFourierDual (0 : Tempered n))

/-- A common lift acts on an arbitrary weakly convergent sum. No summability
of the separate coefficients of an atomic expansion is needed. -/
def sumLift : Prop :=
  ∀ {n : ℕ} (S : Set (E n)) (a : ℝ) (U : Tempered n) (T : ℕ → Tempered n),
    (0 ≤ a ∨ 0 ∉ S) → (∀ i, descends S (T i)) →
    (∀ φ, HasSum (fun i => T i φ) (U φ)) →
    ∀ M : SchwartzTests n →L[ℂ] SchwartzTests n,
      (∀ φ, Set.EqOn (⇑(M φ)) (weighted a φ) S) →
      restrictedProduct S a U (U.comp M) ∧
      (∀ φ, HasSum (fun i => T i (M φ)) ((U.comp M) φ)) ∧
      (extension a U (U.comp M) →
       absD a (inverseFourierDual U) (inverseFourierDual (U.comp M)))

def restrictedInversion : Prop :=
  ∀ {n : ℕ} (S : Set (E n)) (a : ℝ) (U V : Tempered n),
    restrictedProduct S a U V →
    auxiliaryInverse (restrictedProduct S) a (inverseFourierDual U) (inverseFourierDual V) ∧
    (∀ φ ψ : SchwartzTests n, Set.EqOn (⇑ψ) (weighted a φ) S → V φ = U ψ) ∧
    ∀ W : Tempered n, restrictedProduct S a U W → W = V

/-- A continuous lift of multiplication constructs the output directly. -/
def restrictedLift : Prop :=
  ∀ {n : ℕ} (S : Set (E n)) (a : ℝ) (U : Tempered n),
    (0 ≤ a ∨ 0 ∉ S) → descends S U →
    ∀ M : SchwartzTests n →L[ℂ] SchwartzTests n,
      (∀ φ, Set.EqOn (⇑(M φ)) (weighted a φ) S) →
      auxiliaryInverse (restrictedProduct S) a (inverseFourierDual U) (inverseFourierDual (U.comp M))

def smoothInversion : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V : Tempered n), smoothProduct a U V →
    auxiliaryInverse smoothProduct a (inverseFourierDual U) (inverseFourierDual V)

def smoothAdd : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V W Z : Tempered n),
    smoothProduct a U V → smoothProduct a W Z →
    smoothProduct a (U + W) (V + Z)

/-- Integrals of test actions, for example signed derivatives evaluated
at nonzero atoms with counting measure. Only the individual integrands
need to converge under regularization. -/
def dominatedProduct : Prop :=
  ∀ {n : ℕ} {ι : Type} [MeasurableSpace ι] (μ : Measure ι)
    (a : ℝ) (U V : Tempered n) (A : (E n → ℂ) → ι → ℂ),
    (∀ ψ : SchwartzTests n, HasCompactSupport (⇑ψ) →
      Integrable (A ψ) μ ∧ U ψ = ∫ i, A ψ i ∂μ) →
    (∀ φ : SchwartzTests n, HasCompactSupport (⇑φ) →
      Integrable (A (weighted a φ)) μ ∧ V φ = (∫ i, A (weighted a φ) i ∂μ) ∧
      (∀ᵐ i ∂μ, Tendsto (fun ε => A (smoothWeight a ε φ) i) (𝓝[>] 0)
        (𝓝 (A (weighted a φ) i))) ∧
      ∃ b : ι → ℝ, Integrable b μ ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ i ∂μ, ‖A (smoothWeight a ε φ) i‖ ≤ b i) →
    smoothProduct a U V

/-- Ordinary multiplication on regular spectra, without an L¹ assumption
on the spectrum or on its weighted representative. -/
def regularInversion : Prop :=
  ∀ {n : ℕ} (a : ℝ) (U V : Tempered n) (F : E n → ℂ),
    (0 ≤ a ∨ 0 < n) → Induces U F → Induces V (weighted a F) →
    absD a (inverseFourierDual U) (inverseFourierDual V)

def filteredIntegral_induces : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (e : E n ≃ₗᵢ[ℝ] H) (a : ℝ) (f : H → ℂ),
    (0 ≤ a ∨ 0 < n) → Integrable (f ∘ e) →
    Integrable (weighted a (fourier (f ∘ e))) →
    ∃ u v : Tempered n, Induces u (f ∘ e) ∧ absD a u v ∧
      Induces v (filteredIntegral a f ∘ e)

def offsetSymbol : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (e : E n ≃ₗᵢ[ℝ] H) (a : ℝ) (u v : SchwartzMap H ℂ →L[ℂ] ℂ),
    let pull := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv
    offset e a u v ↔ powerProduct a (fourierDual (u.comp pull)) (fourierDual (v.comp pull))

-- All formulas below are in frame coordinates. In particular both L²
-- classes and test functions use the pullbacks in coordinates above.
def scaling : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
  ∀ {n : ℕ}, ∀ (frame : E n ≃ₗᵢ[ℝ] H),
  let F := fun f : E n → ℂ => fiberFourier (f ∘ frame.symm) ∘ frame
  let G := fun f : E n → ℂ => fiberInverse (f ∘ frame.symm) ∘ frame
  ∀ (f : E n → ℂ) (x : E n),
  F f x = integralFourier f ((2 * Real.pi)⁻¹ • x) ∧
  G f x = integralFourierInv (fun y => f ((2 * Real.pi) • y)) x

def zeroDim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
  ∀ (frame : E 0 ≃ₗᵢ[ℝ] H),
  let F := fun f : E 0 → ℂ => fiberFourier (f ∘ frame.symm) ∘ frame
  let G := fun f : E 0 → ℂ => fiberInverse (f ∘ frame.symm) ∘ frame
  (volume : Measure (E 0)) = Measure.dirac 0 ∧
  ∀ (f : E 0 → ℂ) (x : E 0), F f x = f 0 ∧ G f x = f 0

def l1 : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
  ∀ {n : ℕ}, ∀ (frame : E n ≃ₗᵢ[ℝ] H),
  let F := fun f : E n → ℂ => fiberFourier (f ∘ frame.symm) ∘ frame
  let G := fun f : E n → ℂ => fiberInverse (f ∘ frame.symm) ∘ frame
  ∀ (f : E n → ℂ), Integrable f →
  Continuous (F f) ∧ (∀ x, ‖F f x‖ ≤ ∫ y, ‖f y‖) ∧
  Tendsto (F f) (cocompact (E n)) (𝓝 0) ∧
  (Integrable (F f) → (f =ᵐ[volume] G (F f)) ∧
    ∀ x, ContinuousAt f x → f x = G (F f) x)

def schwartz : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
  ∀ {n : ℕ}, ∀ (frame : E n ≃ₗᵢ[ℝ] H),
  let F := fun f : E n → ℂ => fiberFourier (f ∘ frame.symm) ∘ frame
  let G := fun f : E n → ℂ => fiberInverse (f ∘ frame.symm) ∘ frame
  ∀ (f : Schwartz n),
  (∃ g : Schwartz n, ⇑g = F f) ∧
  (∃ g : Schwartz n, ⇑g = G f) ∧
  G (F f) = ⇑f ∧ F (G f) = ⇑f ∧
  (∀ j ξ, F (D j f) ξ = (ξ j : ℂ) * F f ξ) ∧
  (∀ j ξ, F (fun x : E n => (x j : ℂ) * f x) ξ = -D j (F f) ξ) ∧
  ∀ (g : Schwartz n) ξ, F (fun x => ∫ y, f y * g (x - y)) ξ =
    F f ξ * F g ξ

def plancherel : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
  ∀ n, ∀ (frame : E n ≃ₗᵢ[ℝ] H),
  let F := fun f : E n → ℂ => fiberFourier (f ∘ frame.symm) ∘ frame
  let G := fun f : E n → ℂ => fiberInverse (f ∘ frame.symm) ∘ frame
  ∃ T : L2 n ≃L[ℂ] L2 n,
  (∀ (f : E n → ℂ) (hf : MemLp f 2 volume), Integrable f →
    (⇑(T hf.toLp) =ᵐ[volume] F f) ∧
    (⇑(T.symm hf.toLp) =ᵐ[volume] G f)) ∧
  ∀ f g, hermitian f g = ((2 * (Real.pi : ℂ)) ^ n)⁻¹ * hermitian (T f) (T g)

def realCoordinates : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
  ∀ (frame : E 1 ≃ₗᵢ[ℝ] H),
  let F := fun f : E 1 → ℂ => fiberFourier (f ∘ frame.symm) ∘ frame
  let G := fun f : E 1 → ℂ => fiberInverse (f ∘ frame.symm) ∘ frame
  ∀ (f : ℝ → ℂ) (ξ : E 1),
  F (fun x => f (x 0)) ξ = (∫ x : ℝ, exp (-I * ↑(x * ξ 0)) * f x) ∧
  G (fun x => f (x 0)) ξ =
    (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, exp (I * ↑(x * ξ 0)) * f x

def productCoordinates : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H],
  ∀ m n, ∀ (frame : E (m+n) ≃ₗᵢ[ℝ] H),
  let F := fun f : E (m+n) → ℂ => fiberFourier (f ∘ frame.symm) ∘ frame
  let G := fun f : E (m+n) → ℂ => fiberInverse (f ∘ frame.symm) ∘ frame
  ∃ e : E (m+n) ≃ᵐ (E m × E n),
  MeasurePreserving e ∧
  (∀ x y, dot x y = dot (e x).1 (e y).1 + dot (e x).2 (e y).2) ∧
  ∀ (f : E m × E n → ℂ) ξ,
    F (f ∘ e) ξ =
      (∫ x : E m × E n, exp (-I * ↑(dot x.1 (e ξ).1 + dot x.2 (e ξ).2)) * f x) ∧
    G (f ∘ e) ξ = ((2 * (Real.pi : ℂ)) ^ (m+n))⁻¹ *
      ∫ x : E m × E n, exp (I * ↑(dot x.1 (e ξ).1 + dot x.2 (e ξ).2)) * f x

end Expected
end JointExpansions.AN16.OffsetFilter
