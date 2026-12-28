import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D02_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.IteratedOperators
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C01_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D02_07

open MeasureTheory Filter Topology
open scoped ContDiff
namespace FourVolumeAnalysis.AN02
open IteratedOperators

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set P}

private theorem regularAtOrder (hU : IsOpen U) {f : P → Y} {m : ℕ}
    (hf : ContDiffOn ℝ m f U) (j n : ℕ) (hle : j + n ≤ m) :
    ContDiffOn ℝ n (operatorDerivative f j) U := by
  induction j generalizing n with
  | zero =>
    rw [zero_add] at hle
    exact hf.of_le (by exact_mod_cast hle)
  | succ j ih =>
    have h := ih (n+1) (by omega)
    rw [Nat.cast_succ] at h
    exact ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp h).2.2

private theorem regularOfOrders (hU : IsOpen U) {f : P → Y} {m : ℕ}
    (hc : ContinuousOn (operatorDerivative f m) U)
    (hd : ∀ j < m, DifferentiableOn ℝ (operatorDerivative f j) U)
    (n j : ℕ) (he : j + n = m) : ContDiffOn ℝ n (operatorDerivative f j) U := by
  induction n generalizing j with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero, show j = m by omega]
    exact hc
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hd j (by omega), by simp, ih (j+1) (by omega)⟩

theorem repeatedDominatedDifferentiation
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (U : Set P) (m : ℕ) (f : P → S → Y) :
    IsOpen U →
    (∀ᵐ s ∂μ, ContDiffOn ℝ m (fun p => f p s) U) →
    (∀ j ≤ m, ∀ p ∈ U, AEStronglyMeasurable
      (fun s => operatorDerivative (fun q => f q s) j p) μ) →
    (∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U ∧
      ∀ j ≤ m, ∃ M : S → ℝ, Integrable M μ ∧
        ∀ᵐ s ∂μ, 0 ≤ M s ∧ ∀ p ∈ Metric.ball x r,
          ‖operatorDerivative (fun q => f q s) j p‖ ≤ M s) →
    ContDiffOn ℝ m (fun p => ∫ s, f p s ∂μ) U ∧
    ∀ j ≤ m, ∀ p ∈ U,
      Integrable (fun s => operatorDerivative (fun q => f q s) j p) μ ∧
      operatorDerivative (fun q => ∫ s, f q s ∂μ) j p =
        ∫ s, operatorDerivative (fun q => f q s) j p ∂μ := by
  intro hU hf hmeas hloc
  let F (j : ℕ) (p : P) (s : S) : Operators P Y j :=
    operatorDerivative (fun q => f q s) j p
  let I (j : ℕ) (p : P) := ∫ s, F j p s ∂μ
  let Φ (p : P) := ∫ s, f p s ∂μ
  have hint (j : ℕ) (hj : j ≤ m) (x : P) (hx : x ∈ U) : Integrable (F j x) μ := by
    obtain ⟨r, hr, _, h⟩ := hloc x hx
    obtain ⟨M, hM, hb⟩ := h j hj
    exact hM.mono' (hmeas j hj x hx) (hb.mono fun s hs => hs.2 x (Metric.mem_ball_self hr))
  have hstep (j : ℕ) (hj : j < m) (x : P) (hx : x ∈ U) :
      HasFDerivAt (I j) (show P →L[ℝ] Operators P Y j from I (j+1) x) x := by
    let := IteratedOperators.complete P Y j
    obtain ⟨r, hr, hsub, h⟩ := hloc x hx
    obtain ⟨M, hM, hb⟩ := h (j+1) hj
    let L : S → P →L[ℝ] Operators P Y j := F (j+1) x
    have hx' := Metric.mem_ball_self (x := x) hr
    refine (dominatedFDerivAt_integral μ (Metric.ball x r) x (F j) L M Metric.isOpen_ball
      hx' (hmeas (j+1) hj x hx) (fun p hp => hmeas j hj.le p (hsub hp))
      (hint j hj.le x hx) hM ?_).2.2
    filter_upwards [hf, hb] with s hs hsM
    have hd (p : P) (hp : p ∈ Metric.ball x r) :
        DifferentiableAt ℝ (fun q => F j q s) p :=
      ((regularAtOrder hU hs j 1 hj).differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hsub hp))
    refine ⟨hsM.1, (hd x hx').hasFDerivAt, ?_⟩
    intro p hp
    have hseg := (convex_ball x r).segment_subset hx' hp
    exact segment_norm_sub_le (f := fun q => F j q s) Metric.isOpen_ball hseg
      (fun z hz => hd z (hseg hz)) hsM.1 (fun z hz => hsM.2 z (hseg hz))
  have heq (j : ℕ) (hj : j ≤ m) : Set.EqOn (operatorDerivative Φ j) (I j) U := by
    induction j with
    | zero => intro x _; rfl
    | succ j ih =>
      intro x hx
      have he : operatorDerivative Φ j =ᶠ[𝓝 x] I j :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hp => ih (by omega) hp
      exact (he.hasFDerivAt_iff.mpr (hstep j hj x hx)).fderiv
  refine ⟨?_, fun j hj p hp => ⟨hint j hj p hp, heq j hj hp⟩⟩
  have hc : ContinuousOn (I m) U := by
    intro x hx
    obtain ⟨r, hr, hsub, h⟩ := hloc x hx
    obtain ⟨M, hM, hb⟩ := h m le_rfl
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_of_dominated (F := F m) _ _ hM
    · filter_upwards [hf] with s hs
      exact (regularAtOrder hU hs m 0 (by simp)).continuousOn.continuousAt (hU.mem_nhds hx)
    · filter_upwards [hU.mem_nhds hx] with p hp
      exact hmeas m le_rfl p hp
    · filter_upwards [Metric.ball_mem_nhds x hr] with p hp
      exact hb.mono fun s hs => hs.2 p hp
  apply regularOfOrders (f := Φ) hU (hc.congr (heq m le_rfl)) _ m 0 (zero_add m)
  intro j hj
  have hd : DifferentiableOn ℝ (I j) U :=
    fun x hx => (hstep j hj x hx).differentiableAt.differentiableWithinAt
  exact hd.congr (heq j hj.le)

end FourVolumeAnalysis.AN02
