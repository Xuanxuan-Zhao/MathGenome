import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ShiftSpectrum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Shift
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C01_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C01_02

noncomputable section
namespace FourVolumeAnalysis.AN09
open scoped ComplexConjugate InnerProductSpace

private abbrev A (z : ℂ) := forwardShift - z • ContinuousLinearMap.id ℂ ShiftSpace
private abbrev B (z : ℂ) := backwardShift - conj z • ContinuousLinearMap.id ℂ ShiftSpace

private theorem perp (z : ℂ) : (A z).rangeᗮ = (B z).ker := by
  rw [ContinuousLinearMap.orthogonal_range]
  unfold A B
  rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id, adjoint_forwardShift]

private theorem dense_iff (z : ℂ) : DenseRange (A z) ↔ (B z).ker = ⊥ := by
  change Dense ((A z).range : Set ShiftSpace) ↔ _
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    perp]

private theorem recurrence (z : ℂ) (x : ShiftSpace) :
    x ∈ (B z).ker ↔ ∀ n : ℕ, x (n+1) = conj z * x n := by
  change backwardShift x - conj z • x = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h n
    rw [← backwardShift_apply, h]
    rfl
  · intro h
    apply lp.ext
    funext n
    exact (backwardShift_apply x n).trans (h n)

private theorem coords (z : ℂ) {x : ShiftSpace} (hx : x ∈ (B z).ker) (n : ℕ) :
    x n = x 0 * conj z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [(recurrence z x).mp hx n, ih, pow_succ, ← mul_assoc (x 0), mul_comm (conj z)]

theorem shiftSub_injective (z : ℂ) :
    Function.Injective (fun x : ShiftSpace => forwardShift x - z • x) := by
  change Function.Injective (A z)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change forwardShift x - z • x = 0 at hx
  have e := sub_eq_zero.mp hx
  by_cases hz : z = 0
  · exact isometry_forwardShift.injective (by simpa [hz] using e)
  apply lp.ext
  funext n
  change x n = 0
  induction n with
  | zero =>
    apply (mul_eq_zero.mp _).resolve_left hz
    change (z • x) 0 = 0
    rw [← e, forwardShift_zero]
  | succ n ih =>
    apply (mul_eq_zero.mp _).resolve_left hz
    change (z • x) (n+1) = 0
    rw [← e, forwardShift_succ, ih]


theorem shiftInterior (z : ℂ) (hz : ‖z‖ < 1) :
    (∀ x : ShiftSpace, (1 - ‖z‖) * ‖x‖ ≤ ‖forwardShift x - z • x‖) ∧
    (∃ v : ShiftSpace, (∀ n : ℕ, v n = conj z ^ n) ∧
      (∀ x : ShiftSpace, inner ℂ v (forwardShift x - z • x) = 0) ∧
      (backwardShift - conj z • ContinuousLinearMap.id ℂ ShiftSpace).ker =
        Submodule.span ℂ {v}) ∧
    z ∈ residualSpectrum forwardShift := by
  have hm : Memℓp (fun n : ℕ => conj z ^ n) 2 := by
    apply memℓp_gen
    have hs := summable_geometric_of_lt_one (sq_nonneg ‖z‖)
      (pow_lt_one₀ (norm_nonneg z) hz (by decide : 2 ≠ 0))
    simpa [norm_pow, pow_right_comm ‖z‖ _ 2] using hs
  let v : ShiftSpace := ⟨_, hm⟩
  have hv : ∀ n : ℕ, v n = conj z ^ n := fun _ => rfl
  have hk : v ∈ (B z).ker := (recurrence z v).mpr fun n => by rw [hv, hv, pow_succ']
  refine ⟨?_, ⟨v, hv, ?_, ?_⟩, shiftSub_injective z, ?_⟩
  · intro x
    simpa [norm_smul, sub_mul] using norm_sub_norm_le (forwardShift x) (z • x)
  · intro x
    rw [← perp] at hk
    exact (Submodule.mem_orthogonal' _ _).mp hk _ ⟨x, rfl⟩
  · refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hk))
    intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x 0, ?_⟩
    apply lp.ext
    funext n
    exact (coords z hx n).symm
  · intro hd
    rw [(dense_iff z).mp hd] at hk
    have he : v = 0 := hk
    have h := hv 0
    rw [he, pow_zero] at h
    exact zero_ne_one h

private theorem circleKer (z : ℂ) (hz : ‖z‖ = 1) : (B z).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have hs := (lp.memℓp x).summable (by simp : 0 < (2 : ENNReal).toReal)
  have hc : Summable (fun _ : ℕ => ‖x 0‖ ^ 2) := by
    refine hs.congr fun n => ?_
    simp [coords z hx n, norm_pow, hz]
  have h0 : x 0 = 0 := by simpa using (summable_const_iff _).mp hc
  change x = 0
  apply lp.ext
  funext n
  rw [coords z hx n, h0, zero_mul]
  rfl

theorem shiftCircle (z : ℂ) (hz : ‖z‖ = 1) :
    (backwardShift - conj z • ContinuousLinearMap.id ℂ ShiftSpace).ker = ⊥ ∧
    z ∈ continuousSpectrum forwardShift := by
  have hk := circleKer z hz
  have hd := (dense_iff z).mpr hk
  have hi := shiftSub_injective z
  have : Nontrivial ShiftSpace := by
    refine ⟨lp.single 2 0 (1 : ℂ), 0, fun h => ?_⟩
    have hn := congrArg norm h
    rw [lp.norm_single (by simp), norm_one, norm_zero] at hn
    exact one_ne_zero hn
  have part := (spectrumPartition forwardShift).1
  have sub : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ forwardShift := by
    rw [part]
    intro w hw
    exact Or.inl (Or.inr (shiftInterior w (by simpa [Metric.mem_ball] using hw)).2.2)
  have hs := closure_minimal sub (spectrum.isClosed forwardShift)
  rw [closure_ball _ one_ne_zero] at hs
  have hm := hs (show z ∈ Metric.closedBall (0 : ℂ) 1 by simp [Metric.mem_closedBall, hz])
  rw [part] at hm
  refine ⟨hk, ?_⟩
  rcases hm with ((hp | hr) | hc)
  · exact (hp hi).elim
  · exact (hr.2 hd).elim
  · exact hc

theorem shiftExterior (z : ℂ) (hz : 1 < ‖z‖) : z ∈ resolventSet ℂ forwardShift := by
  exact (resolventSeries forwardShift z (by rwa [norm_forwardShift])).1

end FourVolumeAnalysis.AN09
