import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyFoundation
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Cusp
import Mathlib.Analysis.Meromorphic.IsolatedZeros

namespace LocalUniformity.Eisenstein.ZContinuationCutoffSpec

open MeasureTheory Topology Filter
open scoped ContDiff
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec
open KubSpec (Group)

noncomputable section

local instance orbitBorel (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) :=
  borel (OrbitSpace H)

def eigenvalue (s : ℂ) : ℂ := s * (2 - s)

/-- A real smooth cutoff with a collar on the zero side. -/
def IsHeightCutoff (T : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ y, χ y ∈ Set.Icc 0 1) ∧
    (∃ t ∈ Set.Ioo T (2 * T), ∀ y ≤ t, χ y = 0) ∧
    ∀ y ≥ 2 * T, χ y = 1

def exists_height_cutoffStatement : Prop :=
  ∀ {T : ℝ}, 0 < T → ∃ χ, IsHeightCutoff T χ

def endHeightFunction {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (f : ℝ → ℂ) (x : OrbitSpace H) : ℂ := by
  classical
  exact if hx : x ∈ cuspRegion H e.representative T then f (e.coord.symm ⟨x, hx⟩).2.val else 0

def heightForcing (χ : ℝ → ℝ) (r : ℂ) (y : ℝ) : ℂ :=
  ((y : ℂ) ^ 2 * Complex.ofReal (deriv (deriv χ) y) +
    (2 * r - 1) * (y : ℂ) * Complex.ofReal (deriv χ y)) * (y : ℂ) ^ r

def endHeightFunctionType :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ},
    End H m T → (ℝ → ℂ) → OrbitSpace H → ℂ

def heightForcingType := (ℝ → ℝ) → ℂ → ℝ → ℂ

def endHeightFunction_coordStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (f : ℝ → ℂ) (z : ℂ ⧸ e.lattice) (y : Set.Ioi T),
    endHeightFunction e f (e.coord (z,y)).val = f y.val

def endHeightFunction_at_liftStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (f : ℝ → ℂ) {h : Group} (hh : h ∈ H) (x : Upper)
    (hx : T < integralAction (e.representative⁻¹ * h) x.val 2),
    endHeightFunction e f (project H x) = f (integralAction (e.representative⁻¹ * h) x.val 2)

def endHeightFunction_local_profileStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (hChart : QuotientCharts H) (f : ℝ → ℂ)
    {x : Coordinates} (hx : x ∈ upper)
    (hp : project H ⟨x,hx⟩ ∈ cuspRegion H e.representative T),
    ∃ g : Group, T < integralAction g x 2 ∧
      (e.coord.symm ⟨project H ⟨x,hx⟩,hp⟩).2.val = integralAction g x 2 ∧
      liftScalar (endHeightFunction e f) =ᶠ[𝓝 x] (fun w => f (integralAction g w 2))

def endHeightFunction_local_zeroStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (hChart : QuotientCharts H) (f : ℝ → ℂ)
    {t : ℝ} (ht : T < t) (hzero : ∀ y ≤ t, f y = 0)
    {x : Coordinates} (hx : x ∈ upper)
    (hp : project H ⟨x,hx⟩ ∉ cuspRegion H e.representative T),
    liftScalar (endHeightFunction e f) =ᶠ[𝓝 x] (fun _ => 0)

def endHeightFunction_smoothStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (hChart : QuotientCharts H)
    (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi T))
    {t : ℝ} (ht : T < t) (hzero : ∀ y ≤ t, f y = 0),
    ContDiffOn ℝ ∞ (liftScalar (endHeightFunction e f)) upper

/-- The prescribed sum of the cutoff horizontal means extended by zero. -/
def cutoffMean {H : Subgroup Group} {m : Integer} {T : ℝ} (e : Ends H m T)
    (χ : ℝ → ℝ) (c : Fin e.count → ℂ) (b : Fin e.count → ℂ → ℂ)
    (s : ℂ) (x : OrbitSpace H) : ℂ :=
  ∑ i, endHeightFunction (e.endAt i)
    (fun y => (χ y : ℂ) *
      (c i * (y : ℂ) ^ s + (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s))) x

/-- The pointwise function that represents the forcing in scalar L². -/
def cutoffForcing {H : Subgroup Group} {m : Integer} {T : ℝ} (e : Ends H m T)
    (χ : ℝ → ℝ) (c : Fin e.count → ℂ) (b : Fin e.count → ℂ → ℂ)
    (s : ℂ) (x : OrbitSpace H) : ℂ :=
  ∑ i, endHeightFunction (e.endAt i)
    (fun y => c i * heightForcing χ s y +
      (b i s / (s - criticalParameter)) * heightForcing χ (2 - s) y) x

def cutoffMeanType :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ} (e : Ends H m T),
    (ℝ → ℝ) → (Fin e.count → ℂ) → (Fin e.count → ℂ → ℂ) → ℂ → OrbitSpace H → ℂ

def cutoffForcingType := cutoffMeanType

/-- The coefficient functions come from the observed cusp means in the parent result. -/
def cutoffStatement : Prop :=
  ∀ {H : Subgroup Group} {m : Integer} {T : ℝ}, QuotientCharts H → 2 ≤ T →
    ∀ (d : VolumeFrame H) (e : Ends H m T)
      (c : Fin e.count → ℂ) (b : Fin e.count → ℂ → ℂ),
      (∀ i, AnalyticOnNhd ℂ (b i) CuspSpec.continuationDomain) →
      ∃ (χ : ℝ → ℝ) (B : ℂ → ScalarL2 d),
        IsHeightCutoff T χ ∧ MeromorphicOn B CuspSpec.continuationDomain ∧
        ∀ s ∈ CuspSpec.continuationDomain, s ≠ criticalParameter →
          (∀ i z (y : Set.Ioi T), cutoffMean e χ c b s ((e.endAt i).coord (z,y)).val =
            (χ y : ℂ) * (c i * (y.val : ℂ) ^ s +
              (b i s / (s - criticalParameter)) * (y.val : ℂ) ^ (2 - s))) ∧
          (∀ x ∉ tail e T, cutoffMean e χ c b s x = 0) ∧
          ContDiffOn ℝ ∞ (liftScalar (cutoffMean e χ c b s)) upper ∧
          (fun x => B s x) =ᵐ[d.measure] cutoffForcing e χ c b s ∧
          Function.support (cutoffForcing e χ c b s) ⊆ tail e T \ tail e (2 * T) ∧
          HasCompactSupport (cutoffForcing e χ c b s) ∧
          ∀ p : Upper, cutoffForcing e χ c b s (project H p) =
            -(laplacian (liftScalar (cutoffMean e χ c b s)) p.val -
              eigenvalue s * cutoffMean e χ c b s (project H p))

end

end LocalUniformity.Eisenstein.ZContinuationCutoffSpec
