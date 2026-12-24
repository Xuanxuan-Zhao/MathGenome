import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtNoParabolic
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlowData

open Filter Set Metric
open scoped Topology

noncomputable section

namespace YeChenII.RtDiskCaseSpec

open DiskSpec (sphereFinite sphereInfty unitDisk)
open DegreeDefsSpec (criticalSet)
open CoefficientSpec (SphereCoefficient SphereRegularPatch)
open FieldsSpec (NormalizedJuliaField)
open LimitSpec (FreeUltrafilter freeFilter TendstoLocallyUniformlyOn ScaleIsLittleO)
open KoebeSpec (NormalizedUnivalent)
open RatdefsSpec (Rat)
open RtRadiusDefSpec (iterateUnivalenceRadius)
open RtShiftSpec (SmallReturnShift largestDiskReturn smallReturnAffineChart
  smallReturnAffineConjugate smallReturnAffineDomain)
open RtFlowDataSpec (DiskFlowInput FlowMicroscopic FlowDomain)

/-- A normalized nonidentity limit has a first nonlinear Taylor term. -/
def nonlinearReturnExpansion_type : Prop :=
  ∀ g : ℂ → ℂ, NormalizedUnivalent g → ¬ EqOn g id unitDisk →
    ∃ (m : ℕ) (c : ℂ), 2 ≤ m ∧ c ≠ 0 ∧
      ∃ K r : ℝ, 0 < r ∧ ∀ z ∈ ball (0 : ℂ) r,
        ‖g z - z - c * z ^ m‖ ≤ K * ‖z‖ ^ (m + 1)

/-- At a nonidentity largest-disk limit, a smaller affine chart gives
the disk and microscopic inputs of Lemma 7.1 with direction `v`. -/
def nonidentityReturnDiskProp (l : Filter ℕ) : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d) (hi : sphereInfty ∈ criticalSet univ f.val)
    (μ : SphereCoefficient univ) (x ℓ : ℕ → ℂ) (h : ℕ → ℕ)
    (η : ℕ → ℝ) (v : ℂ) (hh : ∀ n, 1 ≤ h n),
    NormalizedJuliaField hd f μ →
    SmallReturnShift l f x ℓ h η v →
    (∃ D : Set ℂ, 0 ∈ D ∧ SphereRegularPatch l (fun _ => univ)
      (fun n => sphereFinite ∘ smallReturnAffineChart (x n) (ℓ n)) μ D) →
    let R := fun n => iterateUnivalenceRadius f (h n) hd hi (hh n) (x n)
    let H := fun n => largestDiskReturn f (h n) hd hi (hh n) (x n)
    ∀ (g : ℂ → ℂ) (m : ℕ) (c : ℂ), NormalizedUnivalent g →
      TendstoLocallyUniformlyOn l dist
        (fun n => smallReturnAffineDomain f (h n) (x n) (R n : ℂ)) H unitDisk g →
      2 ≤ m → c ≠ 0 →
      (∃ K r : ℝ, 0 < r ∧ ∀ z ∈ ball (0 : ℂ) r,
        ‖g z - z - c * z ^ m‖ ≤ K * ‖z‖ ^ (m + 1)) →
      ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ Tendsto α l (𝓝 0) ∧
        ScaleIsLittleO l (fun n => ‖ℓ n‖ / R n) α ∧
        ScaleIsLittleO l η (fun n => α n ^ (m - 1)) ∧
        ScaleIsLittleO l
          (fun n => sSup ((fun z => ‖H n z - g z‖) '' closedBall (0 : ℂ) (1 / 2)))
          (fun n => α n ^ m) ∧
        let W := fun n => smallReturnAffineChart (x n) (↑(α n * R n))
        let Δ := fun n z => smallReturnAffineConjugate f (h n) (x n) (↑(α n * R n)) z - z
        let σ := fun n => ℓ n / (↑(α n * R n) : ℂ)
        (∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) 2,
          ‖Δ n z / ((α n ^ (m - 1) : ℝ) : ℂ) - c * z ^ m‖ < ε) ∧
        DiskFlowInput l (fun _ => f.val) h W Δ η ∧
        FlowMicroscopic l (fun n => FlowDomain.disk (W n) (Δ n)) η x ℓ σ v

/-- The smaller disk construction for an ordinary compact-open limit. -/
def nonidentityReturnDisk_type : Prop :=
  nonidentityReturnDiskProp atTop

/-- The smaller disk construction in the fixed ultrafilter of the selected
limit, on the original sequence of indices. -/
def nonidentityReturnDiskUltrafilter_type : Prop :=
  ∀ u : FreeUltrafilter, nonidentityReturnDiskProp (freeFilter u)

end YeChenII.RtDiskCaseSpec
