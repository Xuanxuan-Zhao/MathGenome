import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatTrace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_02
import MathGenome.Internal.FourierSobolev.P102.Trace.FlatTraceLift
import MathGenome.Internal.FourierSobolev.P102.Trace.FlatZeroTrace

/-! AN11-C05-04 on the open upper half-space, including the half-line. -/
open Set MeasureTheory Filter P102.U4 P102.Trace
open scoped ENNReal
namespace JointAnalysis.AN11

theorem flatTrace_exists : Expected.FlatTraceExists := by
  intro m 𝕜 _ p _ hp
  have control := exists_slice_representative_with_control (m := m) (𝕜 := 𝕜) hp
  obtain ⟨T, -, he⟩ := trace_of_slice_representatives
    (fun u => (control u).imp fun _ h => h.1) 1 (by
      intro u F hF
      obtain ⟨G, hG, -, -, h0⟩ := control u
      rw [slice_unique m 𝕜 p u F G hF hG (by simp), one_mul]
      exact (slice_endpoint_norm_le hp hG h0).trans
        (underlying_add_verticalDerivative_norm_le u))
  refine ⟨T, fun u => ?_⟩
  obtain ⟨F, hF, -⟩ := control u
  exact ⟨F, hF, (he u F hF).symm⟩

variable {m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {T : HalfSobolev m 𝕜 p →L[𝕜] BoundaryLp m 𝕜 p}

theorem flatTrace_vertical (hp : p ≠ ∞) (hT : IsFlatTrace T) (u : HalfSobolev m 𝕜 p) :
    HasVerticalBoundaryValues u (T u) := by
  obtain ⟨F, hF, he⟩ := hT u
  rw [← he]
  exact slice_hasVerticalBoundaryValues hp hF

theorem flatTrace_restriction : Expected.FlatTraceRestriction := by
  intro m 𝕜 _ p _ hp T hT u f
  exact vertical_boundary_compatibility m 𝕜 p u (T u) f (flatTrace_vertical hp hT u)

private theorem trace_zero_of_closure (hp : p ≠ ∞) (hT : IsFlatTrace T)
    (u : HalfSobolev m 𝕜 p) (hu : u ∈ sobolevZeroSubmodule 𝕜 (halfSpace m) 1 p) :
    T u = 0 := by
  change u ∈ (sobolevZeroSubmodule 𝕜 (halfSpace m) 1 p : Set _) at hu
  rw [sobolevZero_closure] at hu
  refine closure_minimal (t := {v | T v = 0}) ?_
    (isClosed_eq T.continuous continuous_const) hu
  rintro v ⟨φ, hv⟩
  change T v = 0
  apply Lp.ext
  refine (flatTrace_restriction m 𝕜 p hp T hT v φ φ.continuous.continuousOn
    (by rw [hv]; exact testToDomainLp_ae _ _ φ)).trans ?_
  refine EventuallyEq.trans (Eventually.of_forall fun z => ?_) (Lp.coeFn_zero _ _ _).symm
  apply φ.zero_on_compl
  change ¬0 < point m z 0 (Fin.last m)
  simp

private theorem closure_of_extension (hp : p ≠ ∞) (u : HalfSobolev m 𝕜 p)
    (hu : HasFlatZeroExtension u) : u ∈ sobolevZeroSubmodule 𝕜 (halfSpace m) 1 p := by
  obtain ⟨w, hw⟩ := hu
  have hneg : ∀ᵐ x ∂volume, x (Fin.last m) < 0 → sobolevUnderlying w x = 0 := by
    rw [hw]
    filter_upwards [flatZeroExtension_ae (sobolevUnderlying u)] with x hx hn
    rw [hx]
    apply indicator_of_notMem
    exact not_lt.mpr hn.le
  change u ∈ (sobolevZeroSubmodule 𝕜 (halfSpace m) 1 p : Set _)
  rw [sobolevZero_closure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨φ, v, hv, he⟩ := halfSpace_approximation_of_wholeSpace hp w hneg hε
  refine ⟨restrictWholeSobolev (halfSpace m) v, ⟨φ, ?_⟩, ?_⟩
  · apply Lp.ext
    refine (restrictWholeLp_ae (halfSpace m) (sobolevUnderlying v)).trans ?_
    refine EventuallyEq.trans ?_ (testToDomainLp_ae _ _ φ).symm
    have hzero := hv (zeroSobolevIndex (m+1) 1)
    simp only [zeroSobolevIndex, multiPartial, Multiset.sort_zero, partialWord] at hzero
    exact hzero.filter_mono (ae_mono Measure.restrict_le_self)
  · rw [dist_comm, dist_eq_norm, ← restrict_flatZeroExtension u w hw]
    exact (restrictWholeSobolev_norm_sub_le _ v w).trans_lt he

theorem flatTrace_kernel : Expected.FlatTraceKernel := by
  intro m 𝕜 _ p _ hp T hT u
  have hforward : T u = 0 → HasFlatZeroExtension u := by
    intro h
    have hv := flatTrace_vertical hp hT u
    rw [h] at hv
    obtain ⟨w, hw⟩ := zero_trace_extension_tuple hp u hv
    exact ⟨w, hw (zeroSobolevIndex (m+1) 1)⟩
  have hback := trace_zero_of_closure hp hT u
  have hc := closure_of_extension hp u
  exact ⟨⟨hc ∘ hforward, hback⟩, ⟨hforward, hback ∘ hc⟩⟩

/-- On the half-line the boundary has just one point. Every datum therefore
has a constant, compactly supported smooth representative. -/
private theorem halfLine_smooth (g : BoundaryLp 0 𝕜 1) :
    g ∈ ExpandedFA.PartIV.TraceEndpointOne.compactSmoothBoundary (Fin.last 0) := by
  have hs : Subsingleton (Boundary 0) := by
    constructor
    intro x y
    funext j
    exact (j.property (by omega)).elim
  refine ⟨fun _ => g 0, Eventually.of_forall fun z => congrArg (fun w => g w)
    (Subsingleton.elim z 0), ?_, contDiff_const⟩
  exact HasCompactSupport.of_compactSpace _

theorem flatTrace_endpoint : Expected.FlatTraceEndpoint := by
  intro m
  cases m with
  | succ n =>
    obtain ⟨C, hC, h⟩ := flat_trace_lift.2 (n+1) (Nat.succ_pos n)
    exact ⟨C, hC, fun 𝕜 _ => (h 𝕜).2⟩
  | zero =>
    obtain ⟨B, hB, hb⟩ := ExpandedFA.PartIV.TraceEndpointOne.thin_profiles
    refine ⟨(Fintype.card (SobolevIndex (0+1) 1) : ℝ) * (B+1), by positivity, ?_⟩
    intro 𝕜 _ S hS g
    exact EndpointLift.smooth_lift_bound S
      (flatTrace_restriction 0 𝕜 1 (by norm_num) S hS) B hB hb g (halfLine_smooth g)

end JointAnalysis.AN11
