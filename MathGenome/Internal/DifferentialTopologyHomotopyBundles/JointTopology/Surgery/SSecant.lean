import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSecant
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPlanes
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Asymptotics.Lemmas

namespace JointTopology.Whitney
open Filter Topology Asymptotics ContDiff SecantContracts
local notation "E" n:max => EuclideanSpace ℝ (Fin n)

theorem secantExpansion : secantExpansionType := by
  intro n m g a u v hg hu hv
  exact ((hg.hasStrictFDerivAt (by simp)).isLittleO.comp_tendsto
    (hu.prodMk_nhds hv)).norm_right

/-- Correct the derivative by a rank-one operator taking the displacement
to the Taylor remainder. The correction goes to zero in operator norm. -/
private theorem secantMaps {n m : ℕ} {g : E n → E m} {a : E n} {u v : ℕ → E n}
    (hg : ContDiffAt ℝ ∞ g a) (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 a)) :
    ∃ A : ℕ → E n →L[ℝ] E m, Tendsto A atTop (𝓝 (fderiv ℝ g a)) ∧
      ∀ i, A i (u i - v i) = g (u i) - g (v i) := by
  let d := fun i => u i - v i
  let B := fderiv ℝ g a
  let r := fun i => g (u i) - g (v i) - B (d i)
  let w := fun i => ‖d i‖⁻¹ • r i
  have hw : Tendsto w atTop (𝓝 0) :=
    (secantExpansion hg hu hv).tendsto_inv_smul_nhds_zero
  choose f hf he using fun i => exists_dual_vector'' ℝ (d i)
  let C : ℕ → E n →L[ℝ] E m := fun i => (f i).smulRight (w i)
  have hc : Tendsto C atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun i => ‖w i‖) _ (by simpa using hw.norm)
    intro i
    rw [show C i = (f i).smulRight (w i) from rfl, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf i)
  refine ⟨fun i => B + C i, ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := B)).add hc
  intro i
  change (B + C i) (d i) = _
  rw [add_apply, show C i = (f i).smulRight (w i) from rfl,
    ContinuousLinearMap.smulRight_apply, he i]
  by_cases h : d i = 0
  · have huv : u i = v i := sub_eq_zero.mp h
    simp [h, huv]
  · simp only [RCLike.ofReal_real_eq_id, id_eq, w, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
    exact add_sub_cancel _ _

theorem secantTransport : secantTransportType := by
  intro n g a u v L hg hu hv hL hb
  obtain ⟨A, ha, he⟩ := secantMaps hg hu hv
  simpa only [Submodule.map_span, Set.image_singleton, ContinuousLinearMap.coe_coe, he] using
    mapLimit hL ha hb

theorem secantKernel : secantKernelType := by
  intro n m g a u v L hg hu hv hL hsame
  obtain ⟨A, ha, he⟩ := secantMaps hg hu hv
  intro x hx
  let P : ℕ → Plane n := fun i => Submodule.span ℝ {u i - v i}
  have hp : Tendsto (fun i => (P i).starProjection x) atTop (𝓝 x) := projectLimit hL hx
  have hc : Continuous (fun p : (E n →L[ℝ] E m) × E n => p.1 p.2) := by fun_prop
  apply tendsto_nhds_unique ((hc.tendsto _).comp (ha.prodMk_nhds hp))
  apply (tendsto_const_nhds (x := (0 : E m))).congr'
  filter_upwards [hsame] with i hi
  have hk : P i ≤ LinearMap.ker (A i).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro y (rfl : y = u i - v i)
    exact LinearMap.mem_ker.mpr ((he i).trans (sub_eq_zero.mpr hi))
  exact (LinearMap.mem_ker.mp (hk ((P i).starProjection_apply_mem x))).symm

end JointTopology.Whitney
