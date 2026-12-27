import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_DEF
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IsLUB

open Filter Topology
namespace JointAnalysis.AN08.BM
universe u v w
variable {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F]

theorem one_le_distortion [Nontrivial E] (T : E ≃L[K] F) :
    1 ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ := by
  have h : T.symm.toContinuousLinearMap.comp T.toContinuousLinearMap =
      ContinuousLinearMap.id K E := by
    ext x
    exact T.symm_apply_apply x
  have b := T.symm.toContinuousLinearMap.opNorm_comp_le T.toContinuousLinearMap
  rw [h, ContinuousLinearMap.norm_id, mul_comm] at b
  exact b

private theorem normalize [Nontrivial E] (T : E ≃L[K] F) :
    ∃ U : E ≃L[K] F, ‖U.toContinuousLinearMap‖ = 1 ∧
      ‖U.symm.toContinuousLinearMap‖ =
        ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ := by
  have hn : ‖T.toContinuousLinearMap‖ ≠ 0 := by
    intro h
    have b := one_le_distortion T
    rw [h, zero_mul] at b
    exact not_le_of_gt zero_lt_one b
  let a : Kˣ := (Units.mk0 (‖T.toContinuousLinearMap‖ : K)
    (RCLike.ofReal_ne_zero.mpr hn))⁻¹
  obtain ⟨ha, _, hb⟩ := rescale T a
  have hu : ‖(a • T).toContinuousLinearMap‖ = 1 := by
    rw [ha]
    change ‖(‖T.toContinuousLinearMap‖ : K)⁻¹‖ * _ = _
    rw [norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]
  rw [hu, one_mul] at hb
  exact ⟨_, hu, hb⟩

theorem attainment {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [Nontrivial E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F] [Nontrivial F]
    (hdim : Module.finrank K E = Module.finrank K F) :
    1 ≤ distance K E F ∧ ∃ T : E ≃L[K] F,
      ‖T.toContinuousLinearMap‖ = 1 ∧ ‖T.symm.toContinuousLinearMap‖ = distance K E F := by
  let S := Set.range fun T : E ≃L[K] F =>
    ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖
  let e : E ≃L[K] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  have hne : S.Nonempty := ⟨_, e, rfl⟩
  have hl : 1 ∈ lowerBounds S := by
    rintro _ ⟨T, rfl⟩
    exact one_le_distortion T
  have hb : BddBelow S := ⟨1, hl⟩
  have hd : 1 ≤ distance K E F := le_csInf hne hl
  refine ⟨hd, ?_⟩
  obtain ⟨u, _, hu, hm⟩ := exists_seq_tendsto_sInf hne hb
  have hn (n : ℕ) : ∃ U : E ≃L[K] F, ‖U.toContinuousLinearMap‖ = 1 ∧
      ‖U.symm.toContinuousLinearMap‖ = u n := by
    obtain ⟨T, hT⟩ := hm n
    rw [← hT]
    exact normalize T
  choose U hU hi using hn
  let A (n : ℕ) := (U n).toContinuousLinearMap
  have hs (n : ℕ) : A n ∈ Metric.sphere (0 : E →L[K] F) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact hU n
  have : ProperSpace (E →L[K] F) := FiniteDimensional.proper_rclike K _
  obtain ⟨L, hL, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hs
  rw [Metric.mem_sphere, dist_zero_right] at hL
  have lower (x : E) : ‖x‖ ≤ distance K E F * ‖L x‖ := by
    have hx : Tendsto (fun n => A (φ n) x) atTop (𝓝 (L x)) :=
      ((ContinuousLinearMap.apply K F x).continuous.tendsto L).comp hlim
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ((hu.comp hφ.tendsto_atTop).mul hx.norm)
    exact Eventually.of_forall fun n =>
      (bounds (U (φ n)) (hU _).le (hi _).le x).2
  have inj : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change L x = 0 at hx
    have b := lower x
    rw [hx, norm_zero, mul_zero] at b
    exact norm_le_zero_iff.mp b
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) hdim).mp inj
  let T := (LinearEquiv.ofBijective L.toLinearMap ⟨inj, surj⟩).toContinuousLinearEquiv
  have ht : ‖T.toContinuousLinearMap‖ = 1 := hL
  refine ⟨T, ht, le_antisymm ?_ ?_⟩
  · apply T.symm.toContinuousLinearMap.opNorm_le_bound (zero_le_one.trans hd)
    intro y
    have b : ‖T.symm y‖ ≤ distance K E F * ‖T (T.symm y)‖ := lower _
    rw [T.apply_symm_apply] at b
    exact b
  · have b : distance K E F ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ :=
      csInf_le hb ⟨T, rfl⟩
    rwa [ht, one_mul] at b

end JointAnalysis.AN08.BM
