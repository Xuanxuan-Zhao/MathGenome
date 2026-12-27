import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_PROJECTIONS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SubspaceBlocks

open Filter ExpandedFA.P1
namespace JointAnalysis.AN08.Bases

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {e : ℕ → E}

private theorem unitAtCutoff (h : IsSchauderBasis (𝕜 := 𝕜) e)
    (Y : Submodule 𝕜 E) (hi : ¬ FiniteDimensional 𝕜 Y) (n : ℕ) :
    ∃ z : E, z ∈ Y ∧ ‖z‖ = 1 ∧ initialSum h n z = 0 := by
  let L : Y →ₗ[𝕜] (Fin n → 𝕜) :=
    LinearMap.pi fun i => (C15Basis.rawCoordinateLinearMap h i.val).comp Y.subtype
  have hn : ¬ Function.Injective L := fun hinj => hi (FiniteDimensional.of_injective L hinj)
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp hn
  let v := x - y
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let t : Y := (‖v‖⁻¹ : 𝕜) • v
  have ht : L t = 0 := by simp [t, v, map_smul, map_sub, heq]
  refine ⟨t, t.property, norm_smul_inv_norm (𝕜 := 𝕜) (x := v) hv, ?_⟩
  change (∑ i ∈ Finset.range n, coordinates h t i • e i) = 0
  apply Finset.sum_eq_zero
  intro i hi'
  have hc : coordinates h t i = 0 := congrFun ht ⟨i, Finset.mem_range.mp hi'⟩
  rw [hc, zero_smul]

private theorem normalizeError {w z : E} (hw : w ≠ 0) (hz : ‖z‖ = 1) :
    ‖(‖w‖⁻¹ : 𝕜) • w - z‖ ≤ 2 * ‖w - z‖ := by
  let u := (‖w‖⁻¹ : 𝕜) • w
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hw
  have he : (‖w‖ : 𝕜) • u = w := by
    unfold u
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hw), one_smul]
  have hd : ‖w - u‖ ≤ ‖w - z‖ := by
    have eq : w - u = ((‖w‖ : 𝕜) - 1) • u := by rw [sub_smul, he, one_smul]
    rw [eq, norm_smul, hu, mul_one, ← RCLike.ofReal_one (K := 𝕜),
      ← RCLike.ofReal_sub, RCLike.norm_ofReal]
    simpa only [hz] using abs_norm_sub_norm_le w z
  rw [norm_sub_rev w u] at hd
  have htri := dist_triangle u w z
  simp only [dist_eq_norm] at htri
  exact htri.trans (by rw [two_mul]; exact add_le_add hd le_rfl)

/-- Successive normalized approximations from an infinite-dimensional subspace. -/
theorem subspaceBlocks [CompleteSpace E] {e : ℕ → E} (h : IsSchauderBasis (𝕜 := 𝕜) e)
    (Y : Submodule 𝕜 E) (_hc : IsClosed (Y : Set E)) (hi : ¬ FiniteDimensional 𝕜 Y)
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j) :
    ∃ (m : ℕ → ℕ) (z u : ℕ → E), m 0 = 0 ∧ StrictMono m ∧
      ∀ j, z j ∈ Y ∧ ‖z j‖ = 1 ∧ ‖u j‖ = 1 ∧ ‖u j - z j‖ < η j ∧
        ∃ a : ℕ → 𝕜, u j = ∑ i ∈ Finset.Ico (m j) (m (j+1)), a i • e i := by
  have step (j n : ℕ) : ∃ (k : ℕ) (z u : E), n < k ∧ z ∈ Y ∧ ‖z‖ = 1 ∧
      ‖u‖ = 1 ∧ ‖u - z‖ < η j ∧ ∃ a : ℕ → 𝕜, u = ∑ i ∈ Finset.Ico n k, a i • e i := by
    obtain ⟨z, hy, hz, hzero⟩ := unitAtCutoff h Y hi n
    have ht := (Metric.tendsto_nhds.mp (C15Basis.rawPartialSum_tendsto h z))
      (min 1 (η j / 2)) (lt_min one_pos (half_pos (hη j)))
    obtain ⟨k, hnk, hk⟩ := ((eventually_gt_atTop n).and ht).exists
    let w := initialSum h k z
    rw [dist_eq_norm, lt_min_iff] at hk
    have hw : w ≠ 0 := by
      intro he
      have he' : ‖w - z‖ < 1 := hk.1
      simp [he, hz] at he'
    refine ⟨k, z, (‖w‖⁻¹ : 𝕜) • w, hnk, hy, hz, norm_smul_inv_norm hw,
      (normalizeError (𝕜 := 𝕜) hw hz).trans_lt ?_, ?_⟩
    · have hl : ‖w - z‖ < η j / 2 := hk.2
      linarith
    · have hs : (∑ i ∈ Finset.Ico n k, coordinates h z i • e i) = w := by
        rw [Finset.sum_Ico_eq_sub _ hnk.le]
        change w - initialSum h n z = w
        rw [hzero, sub_zero]
      refine ⟨fun i => (‖w‖⁻¹ : 𝕜) * coordinates h z i, ?_⟩
      simp only [mul_smul, ← Finset.smul_sum, hs]
  choose K Z U H using step
  let m : ℕ → ℕ := Nat.rec 0 (fun j n => K j n)
  exact ⟨m, fun j => Z j (m j), fun j => U j (m j), rfl,
    strictMono_nat_of_lt_succ (fun j => (H j (m j)).1), fun j => (H j (m j)).2⟩

end JointAnalysis.AN08.Bases
