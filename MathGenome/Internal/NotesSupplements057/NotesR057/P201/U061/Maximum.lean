import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U061.Rayleigh
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Energy

open MeasureTheory P201 P201Specs.Dirichlet P201.Elliptic.Nonsymmetric
open scoped ENNReal Matrix.Norms.Elementwise ComplexConjugate
namespace NotesR057.P201.U061
open NotesR057.P201.U059
set_option maxHeartbeats 1000000

private theorem maximum_on_rays {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (q : V → ℝ) (scale : ∀ c : ℂ, c ≠ 0 → ∀ u, q (c • u) = q u)
    (cont : ContinuousOn q {x | x ≠ 0}) (k : ℕ) (W : Submodule ℂ V)
    (hw : Module.finrank ℂ W = k + 1) :
    ∃ r : ℝ, (∃ u ∈ W, u ≠ 0 ∧ q u = r) ∧ ∀ z ∈ W, z ≠ 0 → q z ≤ r := by
  have hp : 0 < Module.finrank ℂ W := hw.symm ▸ Nat.succ_pos k
  have := Module.finite_of_finrank_pos hp
  have := Module.nontrivial_of_finrank_pos hp
  have := FiniteDimensional.proper ℂ W
  have nz (u : W) (hu : u ∈ Metric.sphere (0 : W) 1) : (u : V) ≠ 0 := by
    intro he
    have hz : u = 0 := Subtype.ext he
    simp [hz] at hu
  have cq : ContinuousOn (fun u : W => q u) (Metric.sphere (0 : W) 1) :=
    cont.comp continuous_subtype_val.continuousOn (fun u hu => nz u hu)
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : W) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) cq
  refine ⟨q u, ⟨u, u.property, nz u hu, rfl⟩, ?_⟩
  intro z hz hn
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  have hs : c • (⟨z, hz⟩ : W) ∈ Metric.sphere (0 : W) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul]
    change ‖(‖z‖ : ℂ)⁻¹‖ * ‖z‖ = 1
    rw [norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  rw [← scale c hc z]
  exact hmax hs

private theorem maximum_form {V H : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (T : V →L[ℂ] V →L⋆[ℂ] ℂ)
    (J : V →L[ℂ] H) (hj : Function.Injective J)
    (q : V → ℝ) (hq : ∀ u, q u = (T u u).re / ‖J u‖ ^ 2)
    (k : ℕ) (W : Submodule ℂ V) (hw : Module.finrank ℂ W = k + 1) :
    ∃ r : ℝ, (∃ u ∈ W, u ≠ 0 ∧ q u = r) ∧ ∀ z ∈ W, z ≠ 0 → q z ≤ r := by
  refine maximum_on_rays q ?_ ?_ k W hw
  · intro c hc u
    rw [hq, hq, map_smul T c u, smul_apply, map_smulₛₗ (T u) c u,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, map_smul J, norm_smul, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))
  · have ct : Continuous (fun u : V => T u u) :=
      T.flip.continuous.clm_apply continuous_id
    rw [funext hq]
    apply (Complex.continuous_re.comp ct).continuousOn.div
      (J.continuous.norm.pow 2).continuousOn
    intro u hu
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (fun he => hu (hj (he.trans (map_zero J).symm))))

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
/-- R057-P2-01-061. Use the Sobolev sphere and normalize along complex rays. -/
theorem exists_maximumC {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1))
    (hA : MemLp A ∞ (domainMeasure Ω)) (k : ℕ) (W : Submodule ℂ (Vℂ Ω))
    (hw : Module.finrank ℂ W = k + 1) : ∃ r : ℝ, MaximumC Ω A W r := by
  obtain ⟨T, hT⟩ := B_bounded Ω A hA
  refine maximum_form T (Jℂ Ω) (sobolev_injective ℂ Ω) (Q Ω A) ?_ k W hw
  intro u
  rw [hT]
  rfl

end NotesR057.P201.U061
