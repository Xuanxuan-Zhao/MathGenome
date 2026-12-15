import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

open scoped BigOperators

namespace OrdinaryV89.AffineCubeCs

open LocalUniformity (CubeVertex conjugate finiteAverage)
open LocalUniformity.CubeSpec

private theorem eq_ofReal_root_pow {z : ℂ} (hi : z.im = 0) (hr : 0 ≤ z.re)
    (s : ℕ) : z = (((z.re ^ ((2 ^ s : ℝ)⁻¹)) ^ (2 ^ s : ℕ) : ℝ) : ℂ) := by
  have hpow := Real.rpow_inv_natCast_pow (n := 2 ^ s) hr (by positivity)
  push_cast at hpow
  rw [hpow]
  exact Complex.ext rfl (by simpa using hi)

theorem groupCube_power : AffineCubeCsSpec.groupCubePowerStatement := by
  intro G _ _ s f hs
  obtain ⟨hi, hr⟩ := LocalUniformity.Box.groupCube_nonneg f hs
  exact ⟨hi, hr, eq_ofReal_root_pow hi hr s⟩

theorem intervalCube_power : AffineCubeCsSpec.intervalCubePowerStatement := by
  intro s I f hs
  obtain ⟨hi, hr⟩ := LocalUniformity.Box.intervalCube_nonneg I f hs
  exact ⟨hi, hr, eq_ofReal_root_pow hi hr s⟩

theorem norm_groupCubeMean_le : AffineCubeCsSpec.groupCubeMixedStatement :=
  LocalUniformity.Box.norm_groupCubeMean_le

theorem norm_intervalCubeMean_le : AffineCubeCsSpec.intervalCubeMixedStatement :=
  LocalUniformity.Box.norm_intervalCubeMean_le

private theorem norm_conjugateAt {s : ℕ} (ω : CubeVertex s) (z : ℂ) :
    ‖conjugateAt ω z‖ = ‖z‖ := by
  unfold conjugateAt
  split <;> simp [conjugate]

private theorem conjugateAt_involutive {s : ℕ} (ω : CubeVertex s) (z : ℂ) :
    conjugateAt ω (conjugateAt ω z) = z := by
  by_cases h : Even ω.card <;> simp [conjugateAt, h, conjugate]

private theorem norm_cornerProduct_le_one {G : Type*} [AddCommMonoid G] {s : ℕ}
    (f : CubeVertex s → G → ℂ) (x : G) (h : Fin s → G)
    (hf : ∀ ω, ‖f ω (position x h ω)‖ ≤ 1) : ‖cornerProduct f x h‖ ≤ 1 := by
  unfold cornerProduct
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun ω _ => (norm_conjugateAt ω _).trans_le (hf ω))

private theorem re_finiteAverage_le_one {α : Type*} (S : Finset α) (f : α → ℂ)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) : (finiteAverage S f).re ≤ 1 := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp [finiteAverage]
  calc
    (finiteAverage S f).re ≤ ‖finiteAverage S f‖ := Complex.re_le_norm _
    _ ≤ 𝔼 x ∈ S, ‖f x‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 _x ∈ S, (1 : ℝ) := Finset.expect_le_expect hf
    _ = 1 := Finset.expect_const hS 1

theorem groupGowers_bounds : AffineCubeCsSpec.groupGowersBoundsStatement := by
  intro G _ _ s f hs hf
  have hr := (LocalUniformity.Box.groupCube_nonneg f hs).2
  have hle : (groupCubeMean (j := s) (fun _ => f)).re ≤ 1 :=
    re_finiteAverage_le_one _ _ fun c _ =>
      norm_cornerProduct_le_one (fun _ => f) c.1 c.2 (fun ω => hf (position c.1 c.2 ω))
  exact ⟨Real.rpow_nonneg hr _, Real.rpow_le_one hr hle (by positivity)⟩

theorem intervalGowers_bounds : AffineCubeCsSpec.intervalGowersBoundsStatement := by
  intro s I f hs hf
  have hr := (LocalUniformity.Box.intervalCube_nonneg I f hs).2
  have hle : (intervalCubeMean (j := s) I (fun _ => f)).re ≤ 1 :=
    re_finiteAverage_le_one _ _ fun c hc =>
      norm_cornerProduct_le_one (fun _ => f) c.1 c.2
        (fun ω => hf _ (LocalUniformity.Cube.mem_intervalCubes.mp hc ω))
  exact ⟨Real.rpow_nonneg hr _, Real.rpow_le_one hr hle (by positivity)⟩

theorem norm_groupCornerMean_le : AffineCubeCsSpec.groupCornerBoundStatement := by
  classical
  intro G _ _ s f hs hf
  let g (ω : CubeVertex s) (x : G) := conjugateAt ω (f ω x)
  have hmean : groupCubeMean g =
      finiteAverage Finset.univ (fun c : G × (Fin s → G) =>
        ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω)) := by
    simp [groupCubeMean, cornerProduct, g, conjugateAt_involutive]
  rw [← hmean]
  have h0 : g ∅ = f ∅ := by
    funext x
    simp [g, conjugateAt]
  have hrest : ∏ ω ∈ Finset.univ.erase (∅ : CubeVertex s), groupGowers s (g ω) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun ω _ => ?_) (fun ω hω => ?_)
    · exact Real.rpow_nonneg (LocalUniformity.Box.groupCube_nonneg (g ω) hs).2 _
    · refine (groupGowers_bounds (g ω) hs (fun x => ?_)).2
      exact (norm_conjugateAt ω (f ω x)).trans_le (hf ω (Finset.mem_erase.mp hω).1 x)
  calc
    ‖groupCubeMean g‖ ≤ ∏ ω, groupGowers s (g ω) :=
      norm_groupCubeMean_le g hs
    _ = (∏ ω ∈ Finset.univ.erase (∅ : CubeVertex s), groupGowers s (g ω)) *
        groupGowers s (g ∅) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ (∅ : CubeVertex s))).symm
    _ ≤ groupGowers s (g ∅) := mul_le_of_le_one_left
      (Real.rpow_nonneg (LocalUniformity.Box.groupCube_nonneg (g ∅) hs).2 _) hrest
    _ = groupGowers s (f ∅) := by rw [h0]

end OrdinaryV89.AffineCubeCs
