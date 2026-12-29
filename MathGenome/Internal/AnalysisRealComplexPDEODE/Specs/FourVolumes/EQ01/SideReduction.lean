import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SobolevPatch
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PhaseChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open P102.U4 Filter MeasureTheory Set
open scoped ContDiff Topology
namespace FourVolumes.EQ01.SideReduction.Spec
open Spatial.Spec hiding Space MultiIndex multiPartial
open Symbols.Spec

variable {d m N : ℕ} {U : Domain d}

abbrev Coef (U : Domain d) := SmoothCoefficient ℂ U
abbrev Dist (U : Domain d) := DistributionSpace ℂ U
abbrev Field (U : Domain d) := Fin d → Coef U
abbrev Level (U : Domain d) := SmoothCoefficient ℝ U
abbrev System (d N m : ℕ) := Coefficients ℂ d N N m
abbrev SectionW (U : Domain d) (N m : ℕ) := Fin N → W ℂ U m 2

def along (Y : Field U) (F : Dist U) : Dist U :=
  ∑ i, distributionMultiplier (Y i) (distributionPartial {i} F)

def ramp (k : ℕ) (t : ℝ) := Real.smoothTransition ((k : ℝ) * t)

def layer (φ : Level U) (k : ℕ) : Coef U :=
  ⟨fun x => Complex.ofReal (deriv (ramp k) (φ.val x)), by
    have h : ContDiff ℝ ∞ (ramp k) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((contDiff_infty_iff_deriv.mp h).2).comp_contDiffOn φ.property)⟩

/-- Distributional trace from the positive side. The derivative of the
smooth step in the level coordinate tests the trace with the coarea
weight 1/|∇φ|. Only vanishing is used. -/
def ZeroTrace (φ : Level U) (F : Dist U) : Prop :=
  ∀ ψ : TestSpace ℂ U, Tendsto (fun k => distributionMultiplier (layer φ k) F ψ)
    atTop (𝓝 0)

def transverse (φ : Level U) (Y : Field U) : Prop :=
  ∀ x ∈ U, (∑ i, (Y i).val x * (fderiv ℝ φ.val x (coordinateVector d i) : ℂ)) ≠ 0

def idx (a : Index d m) : SobolevIndex d m :=
  ⟨a.2.val, a.2.property.le.trans (Nat.le_of_lt_succ a.1.isLt)⟩

def solves (A : System d N m) (u : SectionW U N m) : Prop :=
  ∀ᵐ x ∂domainMeasure U, (∑ a, (A x a).mulVec
    (fun i => sobolevDerivative (u i) (idx a) x)) = 0

def base (u : W ℂ U m 2) : Dist U := regularDistribution U (sobolevUnderlying u)

/-- On any open patch of transversality, with either orientation of φ.
Take W representatives on a relatively compact patch for H^m_loc data. -/
def Extension : Prop :=
  ∀ {d N m : ℕ} {U : Domain d} (φ : Level U) (Y : Field U),
    transverse φ Y → ∀ (A : System d N m) (u : SectionW U N m),
    solves A u → (∀ i, ∀ j < m, ZeroTrace φ ((along Y)^[j] (base (u i)))) →
    (∀ i (α : MultiIndex d), α.card < m →
      ZeroTrace φ (distributionPartial α (base (u i)))) ∧
    ∃ v : SectionW U N m, solves A v ∧ ∀ i α,
      sobolevDerivative (v i) α =ᵐ[domainMeasure U]
        {x | 0 < φ.val x}.indicator (sobolevDerivative (u i) α)

def radiusSq {n : ℕ} (x : Space (n+1)) := ∑ j : Fin n, (x j.succ)^2

def shear {n : ℕ} (b : ℝ) (x : Space (n+1)) : Space (n+1) :=
  x + (b * radiusSq x) • coordinateVector (n+1) 0

def analyticSystem (A : System d N m) (U : Domain d) :=
  ∀ a i j, AnalyticOnNhd ℝ (fun x => A x a i j) (U : Set (Space d))

/-- R chooses oriented rigid coordinates. The local graph bound is
stated just on the selected side, so any defining function works.
The conormal is the pullback of the rigid height covector. -/
def Cap : Prop :=
  ∀ {n N m : ℕ} {U : Domain (n+1)} (p : Space (n+1)) (_hp : p ∈ U)
    (R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1)) (C : ℝ)
    (A : System (n+1) N m) (v : SectionW U N m),
    IsCompact (closure (U : Set (Space (n+1)))) → analyticSystem A U →
    Noncharacteristic A p (PhaseChart.Spec.pull R 0 (coordinateVector _ 0)) →
    solves A v →
    (∀ i, ∀ᵐ x ∂domainMeasure U, (R (x-p)) 0 < -C * radiusSq (R (x-p)) →
      sobolevUnderlying (v i) x = 0) →
    let κ := fun x => shear (C+1) (R (x-p))
    let g := fun y => p + R.symm (shear (-(C+1)) y)
    ∃ (V : Domain (n+1)) (B : System (n+1) N m) (w : SectionW V N m),
      0 ∈ V ∧ (V : Set (Space (n+1))) = g ⁻¹' U ∧
      Function.LeftInverse g κ ∧ Function.LeftInverse κ g ∧
      analyticSystem B V ∧ Noncharacteristic B 0 (coordinateVector _ 0) ∧
      (∀ x ∈ U, ∀ f : Space (n+1) → Fin N → ℂ,
        (∀ i, ContDiffAt ℝ m (fun y => f y i) (κ x)) →
        action B f (κ x) = action A (f ∘ κ) x) ∧
      solves B w ∧ ∀ i,
        sobolevUnderlying (w i) =ᵐ[domainMeasure V] (sobolevUnderlying (v i) ∘ g) ∧
        ∀ᵐ y ∂domainMeasure V, y 0 < radiusSq y → sobolevUnderlying (w i) y = 0

open P102.Trace.Ordinary

/-- The one-sided H¹ representative agrees with the ambient field on
the overlap. Its ordinary L² trace vanishes on the indicated open patch. -/
def TraceOn {n : ℕ} {U : Domain (n+1)} (L O : Domain (n+1))
    (T : W ℂ L 1 2 →L[ℂ] BoundaryLp ℂ L 2) (F : Dist U) : Prop :=
  ∃ (w : W ℂ U 1 2) (q : W ℂ L 1 2), base w = F ∧
    sobolevUnderlying q =ᵐ[domainMeasure (L ⊓ U)] sobolevUnderlying w ∧
    ∀ᵐ x ∂P201.boundaryMeasure L, x ∈ O → T q x = 0

/-- L is the chosen Lipschitz piece on the working neighborhood U.
Trace data are given near its closure. On smaller patches B the
conclusion uses local representatives matching on L ∩ B. The two
extensions partition U, assigning the interface to the second piece. -/
def OrdinaryExtension : Prop :=
  ∀ {n N m : ℕ} {U L O : Domain (n+1)} (φ : Level U) (Y : Field U),
    transverse φ Y → P201.IsBoundedLipschitzOpen L → CompactlyContained U O →
    (∀ x ∈ U, x ∈ L ↔ 0 < φ.val x) →
    ∀ (T : W ℂ L 1 2 →L[ℂ] BoundaryLp ℂ L 2), IsTrace T →
    ∀ (A : System (n+1) N m) (u : SectionW U N m), solves A u →
    (∀ i, ∀ j < m, TraceOn L O T ((along Y)^[j] (base (u i)))) →
    (∀ i (α : SobolevIndex (n+1) m), α.val.card < m →
      ∀ B : Domain (n+1), CompactlyContained B U →
        ∃ q : W ℂ L 1 2,
          sobolevUnderlying q =ᵐ[domainMeasure (L ⊓ B)] sobolevDerivative (u i) α ∧
          T q = 0) ∧
    ∀ s ∈ ({ {x | 0 < φ.val x}, {x | φ.val x ≤ 0} } : Set (Set (Space (n+1)))),
      ∃ v : SectionW U N m, solves A v ∧ ∀ i α,
        sobolevDerivative (v i) α =ᵐ[domainMeasure U]
          s.indicator (sobolevDerivative (u i) α)

end FourVolumes.EQ01.SideReduction.Spec
