import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClExact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClLattes
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClLattice
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal

open Set Filter
open scoped Topology

namespace YeChenII

private theorem affine_iterate_add {G : Type*} [AddCommGroup G] (m : ℤ)
    (beta u v : G) (n : ℕ) :
    (fun t : G => m • t + beta)^[n] (u + v) =
      m ^ n • u + (fun t : G => m • t + beta)^[n] v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [smul_add, smul_smul, pow_succ', add_assoc]

/-- A lifted disk eventually projects onto the whole torus after each affine iterate. -/
theorem flexiblePresentation_eventually_image_eq_univ {d : ℕ} {f : Rat d}
    (P : FlexiblePresentation f) (V : Set S) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ratIterate f n '' V = univ := by
  let q := flatProjection P.lattice
  let T : FlatTorus P.lattice → FlatTorus P.lattice := fun u => P.m • u + P.beta
  have hπ : Continuous (P.projection ∘ q) := by
    apply continuousOn_univ.mp
    exact D12Complex.planeSphereHolomorphicOn_continuousOn _ _ (by
      have h := P.signQuotient.holomorphic
      change D12Complex.PlaneSphereHolomorphicOn (q ⁻¹' univ) (P.projection ∘ q) at h
      simpa only [preimage_univ] using h)
  obtain ⟨x, hx⟩ := hVne
  obtain ⟨u, rfl⟩ := P.signQuotient.surjective x
  have hq : Function.Surjective q := QuotientAddGroup.mk_surjective
  obtain ⟨c, rfl⟩ := hq u
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV.preimage hπ) c hx
  obtain ⟨b, hb⟩ := exists_flatLatticeBasis P.lattice
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp
    (flatFundamentalDomain_bounded b)
  have hm : 1 < (P.m : ℝ) := by
    exact_mod_cast (show 1 < P.m from lt_of_lt_of_le (by decide : (1 : ℤ) < 2) P.m_ge_two)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hm).eventually_gt_atTop (R / r))
  refine ⟨N, fun n hn => eq_univ_of_forall fun y => ?_⟩
  obtain ⟨v, rfl⟩ := P.signQuotient.surjective y
  obtain ⟨z, ⟨hz, hqz⟩, _⟩ :=
    flatFundamentalDomain_unique P.lattice b hb (v - T^[n] (q c))
  have hznorm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hR hz
  let a : ℝ := (P.m : ℝ) ^ n
  have ha : 0 < a := pow_pos (zero_lt_one.trans hm) _
  have hRa : R < r * a := by
    rw [mul_comm]
    exact (div_lt_iff₀ hr).mp (hN n hn)
  let w : ℂ := a⁻¹ • z
  have hw : ‖w‖ < r := by
    rw [show w = a⁻¹ • z from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      ← div_eq_inv_mul]
    exact (div_lt_iff₀ ha).mpr (hznorm.trans hRa)
  have hscale : P.m ^ n • w = z := by
    rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow]
    change a • (a⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  refine ⟨P.projection (q (w + c)), hball ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_eq_norm] using hw
  change (f.val^[n]) (P.projection (q (w + c))) = P.projection v
  rw [← (P.semiconj.iterate_right n) (q (w + c))]
  congr 1
  rw [map_add]
  change T^[n] (q w + q c) = v
  rw [affine_iterate_add P.m P.beta (q w) (q c) n, ← map_zsmul, hscale]
  change q z + T^[n] (q c) = v
  rw [hqz, sub_add_cancel]

/-- Eventual surjectivity on open sets rules out local normality of the iterates. -/
theorem flexibleLattes_juliaSet_eq_univ {d : ℕ} {f : Rat d} (hf : FlexibleLattes f) :
    juliaSet f = univ := by
  obtain ⟨P⟩ := hf
  obtain ⟨m, hm, hd, _⟩ := sphericalMetric
  let : MetricSpace S := m.replaceTopology hm.symm
  have hdist (y z : S) : dist y z = sphericalDist y z := hd y z
  apply eq_univ_of_forall
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
  change NormalSpec.NormalOn U (iterateFamily f) at hU
  obtain ⟨σ, g, hσ, hg, _, hlim⟩ := hU.2 (ratIterate f) (fun n => mem_range_self n)
  obtain ⟨y, hy⟩ := exists_ne (g x)
  let ε := dist y (g x) / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hy)
  have hpre : g ⁻¹' Metric.ball (g x) ε ∈ 𝓝 x :=
    ((hg x hxU).continuousAt (hU.1.mem_nhds hxU)) (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.1.mem_nhds hxU) hpre)
  let K := Metric.closedBall x (δ / 2)
  let W := Metric.ball x (δ / 2)
  have hWK : W ⊆ K := Metric.ball_subset_closedBall
  have hKsub : K ⊆ U ∩ g ⁻¹' Metric.ball (g x) ε :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδsub
  have hK : IsCompact K := Metric.isClosed_closedBall.isCompact
  obtain ⟨N, hN⟩ := flexiblePresentation_eventually_image_eq_univ P W
    Metric.isOpen_ball ⟨x, Metric.mem_ball_self (half_pos hδ)⟩
  obtain ⟨n, hn, hconv⟩ := ((eventually_ge_atTop N).and
    (hlim K hK (hKsub.trans inter_subset_left) ε hε)).exists
  have hyIm : y ∈ ratIterate f (σ n) '' W := by
    rw [hN _ (hn.trans (hσ.id_le n))]
    exact mem_univ y
  obtain ⟨z, hz, hzy⟩ := hyIm
  have h₁ := hconv z (hWK hz)
  change sphericalDist (ratIterate f (σ n) z) (g z) < ε at h₁
  rw [← hdist, hzy] at h₁
  have h₂ : dist (g z) (g x) < ε := (hKsub (hWK hz)).2
  have ht := dist_triangle y (g z) (g x)
  dsimp [ε] at h₁ h₂
  linarith

end YeChenII
