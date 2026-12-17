import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleData
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Order.Filter.ENNReal

namespace ArithmeticShiftLaws.ScaleGaugeSpec

open Filter Set ScaleDataSpec
open scoped ComplexOrder ENNReal Pointwise Topology
universe u

noncomputable section

variable {A : Type u} [CommRing A] [Algebra ℂ A]
variable {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A} {m : ℕ}
variable (B : SupportedValueBasis V Q) (e : Fin m → W) (G : ℕ → W)
variable (estimate : ℕ → ℕ → ScaleForm A → ℝ)

def scaleTolerance (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

def scaleEstimateAccurate (N k : ℕ) : Prop :=
  ∀ L, |estimate N k L - clippedScale B e G N L| ≤ scaleTolerance k / 4

def scaleAccepted (N k : ℕ) : Set (ScaleForm A) :=
  {L | estimate N k L ≤ scaleTolerance k / 2}

def scalePhasePoints (N k : ℕ) : Set (ScaleForm A) :=
  {L | L = 0 ∨ ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ M ∈ scaleAccepted estimate N k, c • M = L}

/-- At cutoffs where the uniform error bound fails, include a neighborhood of zero. -/
def scaleHull (N k : ℕ) : Set (ScaleForm A) := by
  classical
  exact absConvexHull ℂ
    (if scaleEstimateAccurate B e G estimate N k then scaleAccepted estimate N k
     else scaleAccepted estimate N k ∪ {L | clippedScale B e G N L ≤ scaleTolerance k / 4})

def scaleGauge (N k : ℕ) (L : ScaleForm A) : ℝ :=
  gauge (scaleHull B e G estimate N k) L

abbrev scaleToleranceType := type_of% scaleTolerance
abbrev scaleEstimateAccurateType := type_of% @scaleEstimateAccurate
abbrev scaleAcceptedType := type_of% @scaleAccepted
abbrev scalePhasePointsType := type_of% @scalePhasePoints
abbrev scaleHullType := type_of% @scaleHull
abbrev scaleGaugeType := type_of% @scaleGauge

def scaleHull_mem_nhdsStatement : Prop :=
  ∀ N k, scaleHull B e G estimate N k ∈ 𝓝 0

def scaleGauge_isSeminormStatement : Prop :=
  ∀ N k, ∃ q : Seminorm ℂ (ScaleForm A), ∀ L,
    q L = scaleGauge B e G estimate N k L ∧
    q L = sInf {r : ℝ | 0 < r ∧ L ∈ r • scaleHull B e G estimate N k}

def scaleHull_boundsStatement : Prop :=
  ∀ [FiniteDimensional ℂ A] N k, scaleEstimateAccurate B e G estimate N k →
    let C := scaleHull B e G estimate N k
    let τ := scaleTolerance k
    C = absConvexHull ℂ (scaleAccepted estimate N k) ∧
    {L | clippedScale B e G N L ≤ τ / 4} ⊆ C ∧
    C ⊆ {L | clippedScale B e G N L ≤
      (Module.finrank ℝ (ScaleForm A) + 1 : ℕ) * (3 * τ / 4)}

def scaleHull_convexCombinationStatement : Prop :=
  ∀ [FiniteDimensional ℂ A] N k, scaleEstimateAccurate B e G estimate N k →
    ∀ L ∈ scaleHull B e G estimate N k,
      ∃ (ι : Type u) (_inst : Fintype ι) (z : ι → ScaleForm A) (w : ι → ℝ),
        Fintype.card ι ≤ Module.finrank ℝ (ScaleForm A) + 1 ∧
        Set.range z ⊆ scalePhasePoints estimate N k ∧
        AffineIndependent ℝ z ∧ (∀ i, 0 < w i) ∧
        (∑ i, w i) = 1 ∧ (∑ i, w i • z i) = L

def scaleGauge_finite_limsup_iffStatement : Prop :=
  ∀ (N : ℕ → ℕ) (L : ℕ → ScaleForm A) k,
    limsup (fun j => ENNReal.ofReal (scaleGauge B e G estimate (N j) k (L j))) atTop < ⊤ ↔
      ∃ M : ℝ, ∀ᶠ j in atTop, scaleGauge B e G estimate (N j) k (L j) ≤ M

def scaleGauge_criterionStatement : Prop :=
  ∀ [FiniteDimensional ℂ A] (N : ℕ → ℕ) (L : ℕ → ScaleForm A),
    (∀ k, 0 < k → ∀ᶠ j in atTop, scaleEstimateAccurate B e G estimate (N j) k) →
    (Tendsto (fun a : ℝ => limsup
      (fun j => ENNReal.ofReal (clippedScale B e G (N j) (a • L j))) atTop)
      (𝓝[>] 0) (𝓝 0) ↔
    ∀ k, 0 < k → limsup
      (fun j => ENNReal.ofReal (scaleGauge B e G estimate (N j) k (L j))) atTop < ⊤)

def scaleHull_mem_nhdsType : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} {m : ℕ} (B : SupportedValueBasis V Q)
    (e : Fin m → W) (G : ℕ → W) (estimate : ℕ → ℕ → ScaleForm A → ℝ),
    scaleHull_mem_nhdsStatement B e G estimate

def scaleGauge_isSeminormType : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} {m : ℕ} (B : SupportedValueBasis V Q)
    (e : Fin m → W) (G : ℕ → W) (estimate : ℕ → ℕ → ScaleForm A → ℝ),
    scaleGauge_isSeminormStatement B e G estimate

def scaleHull_boundsType : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} {m : ℕ} (B : SupportedValueBasis V Q)
    (e : Fin m → W) (G : ℕ → W) (estimate : ℕ → ℕ → ScaleForm A → ℝ),
    scaleHull_boundsStatement B e G estimate

def scaleHull_convexCombinationType : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} {m : ℕ} (B : SupportedValueBasis V Q)
    (e : Fin m → W) (G : ℕ → W) (estimate : ℕ → ℕ → ScaleForm A → ℝ),
    scaleHull_convexCombinationStatement B e G estimate

def scaleGauge_finite_limsup_iffType : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} {m : ℕ} (B : SupportedValueBasis V Q)
    (e : Fin m → W) (G : ℕ → W) (estimate : ℕ → ℕ → ScaleForm A → ℝ),
    scaleGauge_finite_limsup_iffStatement B e G estimate

def scaleGauge_criterionType : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {Q : Finset ℕ}
    {W : Subalgebra ℂ A} {m : ℕ} (B : SupportedValueBasis V Q)
    (e : Fin m → W) (G : ℕ → W) (estimate : ℕ → ℕ → ScaleForm A → ℝ),
    scaleGauge_criterionStatement B e G estimate

end

end ArithmeticShiftLaws.ScaleGaugeSpec
