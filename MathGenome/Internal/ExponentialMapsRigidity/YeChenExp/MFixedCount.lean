import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MFixedCount
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.UniformSpace.UniformApproximation

open Filter Function Metric Set TopologicalSpace
open scoped Topology

namespace YeChenExp

/-- Fixed points of nonidentity holomorphic limits of rescaled iterates on disks. -/
def limitFixedPoints := Specs.YeChenExp.MFixedCount.limitFixedPoints

private theorem exists_isolating_disk {a z : ℂ} {R : ℝ} {G : ℂ → ℂ}
    (hz : z ∈ disk a R) (hG : D12Complex.HolomorphicOn (disk a R) G)
    (hne : ¬ EqOn G id (disk a R)) :
    ∃ ε > 0, disk z ε ⊆ disk a R ∧ ∀ w ∈ disk z ε, G w = w → w = z := by
  have hanalytic : AnalyticOnNhd ℂ G (disk a R) :=
    (show DifferentiableOn ℂ G (disk a R) from
      fun w hw => (hG.2 w hw).differentiableWithinAt).analyticOnNhd hG.1
  have hid : AnalyticOnNhd ℂ (id : ℂ → ℂ) (disk a R) := fun w _ => analyticAt_id
  rcases (hanalytic z hz).eventually_eq_or_eventually_ne (hid z hz) with heq | hne'
  · exact (hne (hanalytic.eqOn_of_preconnected_of_eventuallyEq hid isPreconnected_ball hz heq)).elim
  · have hnhds := eventually_nhdsWithin_iff.mp hne'
    have hmem : ∀ᶠ w in 𝓝 z, w ∈ disk a R := hG.1.mem_nhds hz
    have hev : ∀ᶠ w in 𝓝 z, w ∈ disk a R ∧ (w ≠ z → G w ≠ w) :=
      (hmem.and hnhds).mono fun w hw =>
        ⟨hw.1, fun hwz => hw.2 (by simpa using hwz)⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hev
    exact ⟨ε, hε, fun w hw => (hsub hw).1,
      fun w hw heqw => by by_contra hwz; exact (hsub hw).2 hwz heqw⟩

private theorem tendsto_at_moving_point {l : Filter ℕ} {S : Set ℂ}
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {x : ℂ} {v : ℕ → ℂ}
    (hG : HolomorphicConvergesOn l (fun _ => univ) S F G)
    (hx : x ∈ S) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun n => F n (v n)) l (𝓝 (G x)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hG.1.1.mem_nhds hx)
  have hsub : closedBall x (ε / 2) ⊆ S :=
    (closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball
  have hnhds : closedBall x (ε / 2) ∈ 𝓝 x := closedBall_mem_nhds x (by positivity)
  have hcont := (hG.1.2 x hx).continuousAt.continuousWithinAt
    (s := closedBall x (ε / 2))
  exact (hG.2.2 (isCompact_closedBall x (ε / 2)) hsub).2.tendsto_comp hcont
    (by simpa only [nhdsWithin_eq_nhds.2 hnhds] using hv)

private theorem limits_commute_at {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    (hr : IsScale U r) {i j : ℕ → ℕ} {S T : Set ℂ} {G H : ℂ → ℂ} {z : ℂ}
    (hG : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) S
      (rescaledIterate c r i) G)
    (hH : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) T
      (rescaledIterate c r j) H)
    (hzS : z ∈ S) (hzT : z ∈ T) (hHz : H z ∈ S) (hGz : G z ∈ T) :
    G (H z) = H (G z) := by
  have : (freeFilter U).NeBot := U.1.neBot
  have hGi := (hG.2.2 (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hzS)).2.tendsto_at
    (mem_singleton z)
  have hHi := (hH.2.2 (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hzT)).2.tendsto_at
    (mem_singleton z)
  have hcomm : (fun n => rescaledIterate c r i n (rescaledIterate c r j n z))
      =ᶠ[freeFilter U] (fun n => rescaledIterate c r j n (rescaledIterate c r i n z)) := by
    refine Eventually.of_forall fun n => ?_
    have heq : (fun k => i k + j k) = (fun k => j k + i k) := funext fun k => Nat.add_comm _ _
    exact congrFun ((rescaledIterate_add c r i j n (hr.1 n).ne').symm.trans
      (heq ▸ rescaledIterate_add c r j i n (hr.1 n).ne')) z
  exact tendsto_nhds_unique ((tendsto_at_moving_point hG hHz hHi).congr' hcomm)
    (tendsto_at_moving_point hH hGz hGi)

/-- The union over all times and all disks is countable at fixed scales and ultrafilter. -/
theorem limitFixedPoints_countable (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (hr : IsScale U r) : (limitFixedPoints c U r).Countable := by
  -- Two members of a countable basis suffice as neighborhoods of each fixed point.
  let B := countableBasis ℂ
  let points (D E : B) : Set ℂ :=
    {z | z ∈ (E : Set ℂ) ∧ ∃ (S : Set ℂ) (i : ℕ → ℕ) (G : ℂ → ℂ),
      (D : Set ℂ) ⊆ S ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) S (rescaledIterate c r i) G ∧
      G z = z ∧ MapsTo G (E : Set ℂ) (D : Set ℂ) ∧
      ∀ w ∈ (D : Set ℂ), G w = w → w = z}
  have hcount (D E : B) : (points D E).Countable := by
    refine Set.Subsingleton.countable ?_
    rintro x ⟨hx, S, i, G, hDS, hG, hGx, hmapsG, hfixG⟩
      y ⟨hy, T, j, H, hDT, hH, hHy, hmapsH, hfixH⟩
    have hxD : x ∈ (D : Set ℂ) := hGx ▸ hmapsG hx
    have hHxD := hmapsH hx
    have hcomm := limits_commute_at hr hG hH (hDS hxD) (hDT hxD) (hDS hHxD)
      (hDT (hGx.symm ▸ hxD))
    have hHx : H x = x := hfixG _ hHxD (by simpa only [hGx] using hcomm)
    exact hfixH x hxD hHx
  refine (countable_iUnion fun D => countable_iUnion (hcount D)).mono ?_
  rintro z ⟨a, R, i, G, hz, hG, hfix, hne⟩
  obtain ⟨ε, hε, hsub, hisol⟩ := exists_isolating_disk hz hG.1 hne
  obtain ⟨D, hDB, hzD, hD⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
    (mem_ball_self hε) isOpen_ball
  have hpre : G ⁻¹' D ∈ 𝓝 z :=
    (hG.1.2 z hz).continuousAt ((isOpen_of_mem_countableBasis hDB).mem_nhds
      (show G z ∈ D by rwa [hfix]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨E, hEB, hzE, hE⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
    (mem_ball_self hδ) isOpen_ball
  exact mem_iUnion.2 ⟨⟨D, hDB⟩, mem_iUnion.2 ⟨⟨E, hEB⟩,
    ⟨hzE, disk a R, i, G, hD.trans hsub, hG, hfix, hE.trans hball,
      fun w hw => hisol w (hD hw)⟩⟩⟩

end YeChenExp
