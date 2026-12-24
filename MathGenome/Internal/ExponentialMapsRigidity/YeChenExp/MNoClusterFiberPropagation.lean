import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoClusterFiberPropagation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

noncomputable section

open Filter Set Metric
open scoped Topology
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)

namespace YeChenExp

/-- Koebe estimates transport a lift across a half-disk with a uniform bound
on its distance to the omitted point. -/
theorem lift_near_boundary {W X : Set ℂ} {H : ℂ → ℂ} {p x : ℂ} {R : ℝ}
    (hH : PlaneHolomorphicCover W X H) (hp : p ∉ W)
    (hR : 0 < R) (hball : ball x R ⊆ X) :
    ∃ K : ℝ, 0 < K ∧
      ∀ y ∈ ball x (R / 2), ∀ y' ∈ ball x (R / 2), ∀ z ∈ W, H z = y →
        ∃ z' ∈ W, H z' = y' ∧ dist z' p ≤ K * dist z p := by
  obtain ⟨C₀, C, hC₀, hC, hkoebe⟩ :=
    koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  refine ⟨8 * C + 1, by positivity, ?_⟩
  intro y hy y' hy' z hz hzH
  have hhalf : ball x (R / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  have hsimple : IsSimplyConnected (ball x R) := by
    let : ContractibleSpace (↥(ball x R)) := Metric.contractibleSpace_ball hR
    exact inferInstanceAs (SimplyConnectedSpace (↥(ball x R)))
  obtain ⟨V, g, hV, hVW, hgz, hg, hgV, _, _, hHg⟩ :=
    Cover.holomorphic_sheet Cover.plane_atlas Cover.plane_atlas hH isOpen_ball hsimple
      hball (hhalf hy) hz hzH
  have hun : Specs.YeChenExp.Base.UnivalentOn (ball x R) g :=
    ⟨(Cover.plane_holomorphic_iff _ _).mp hg, hHg.injOn⟩
  have hsmall : ball y (R / 2) ⊆ ball x R :=
    ball_subset_ball' (by
      have := mem_ball.mp hy
      linarith)
  have hquarter := quarter g y (R / 2) (by positivity)
    ⟨⟨isOpen_ball, fun a ha => hun.1.2 a (hsmall ha)⟩, hun.2.mono hsmall⟩
  have hderiv : R * ‖deriv g y‖ ≤ 8 * dist z p := by
    have hnot : p ∉ ball (g y) ((R / 2) * ‖deriv g y‖ / 4) := by
      intro h
      obtain ⟨a, ha, hap⟩ := hquarter h
      exact hp (hap ▸ hVW (hgV (hsmall ha)))
    have hd := le_of_not_gt (fun hd => hnot (mem_ball.mpr hd))
    rw [hgz, dist_comm p z] at hd
    linarith
  refine ⟨g y', hVW (hgV (hhalf hy')), hHg (hhalf hy'), ?_⟩
  have hdist : dist (g y') z ≤ C * (R * ‖deriv g y‖) := by
    by_cases he : y = y'
    · rw [← he, hgz, dist_self]
      positivity
    have hclose : R / 2 = 1 / 2 * R := by ring
    have hq := (hkoebe g x R hR hun
      y (ball_subset_closedBall (hclose ▸ hy))
      y' (ball_subset_closedBall (hclose ▸ hy'))).2 he |>.2
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, hgz] at hq
    have hpos : 0 < dist y' y := dist_pos.mpr (Ne.symm he)
    have hys : dist y' y ≤ R := by
      have ha := mem_ball.mp hy
      have hb := mem_ball.mp hy'
      have ht := dist_triangle y' x y
      rw [dist_comm x y] at ht
      linarith
    exact ((div_le_iff₀ hpos).mp hq).trans (by
      calc
        C * ‖deriv g y‖ * dist y' y ≤ C * ‖deriv g y‖ * R :=
          mul_le_mul_of_nonneg_left hys (by positivity)
        _ = C * (R * ‖deriv g y‖) := by ring)
  calc
    dist (g y') p ≤ dist (g y') z + dist z p := dist_triangle _ _ _
    _ ≤ C * (R * ‖deriv g y‖) + dist z p := add_le_add_left hdist _
    _ ≤ C * (8 * dist z p) + dist z p :=
      add_le_add_left (mul_le_mul_of_nonneg_left hderiv hC.le) _
    _ = (8 * C + 1) * dist z p := by ring

/-- For a connected planar holomorphic covering, a boundary cluster value
forces every fiber to approach the same boundary point. -/
theorem covering_fibers_approach_boundary {W X : Set ℂ} {H : ℂ → ℂ} {p w : ℂ}
    (hW : IsConnected W) (hH : PlaneHolomorphicCover W X H) (hp : p ∉ W)
    (hw : w ∈ X) (s : ℕ → ℂ) (hs : ∀ n, s n ∈ W)
    (hsp : Tendsto s atTop (𝓝 p)) (hsw : Tendsto (H ∘ s) atTop (𝓝 w)) :
    ∀ v ∈ X, ∀ ε : ℝ, 0 < ε → ∃ z ∈ W, H z = v ∧ dist z p < ε := by
  -- Reachability arbitrarily near p is constant on each small disk in X.
  let approximatelyReached : Set ℂ := {v | ∀ ε : ℝ, 0 < ε →
    ∃ z ∈ W, H z = v ∧ dist z p < ε}
  obtain ⟨hmap, hsurj, _⟩ := hH.2.2.1
  have hImage : H '' W = X := by
    apply Subset.antisymm (hmap.image_subset)
    intro v hv
    obtain ⟨z, hz⟩ := hsurj ⟨v, hv⟩
    exact ⟨z, z.property, congrArg Subtype.val hz⟩
  have hX : IsPreconnected X :=
    hImage ▸ hW.isPreconnected.image H hH.2.1.2.1
  have hloc : ∀ x ∈ X, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ X ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ y ∈ ball x r, ∀ y' ∈ ball x r, ∀ z ∈ W, H z = y →
          ∃ z' ∈ W, H z' = y' ∧ dist z' p ≤ K * dist z p := by
    intro x hx
    obtain ⟨R, hR, hRx⟩ := Metric.isOpen_iff.mp hH.1 x hx
    obtain ⟨K, hK, hb⟩ := lift_near_boundary hH hp hR hRx
    exact ⟨R / 2, by positivity, (ball_subset_ball (by linarith)).trans hRx, K, hK, hb⟩
  have hmove {x : ℂ} (hx : x ∈ X) :
      ∃ r : ℝ, 0 < r ∧ ball x r ⊆ X ∧
        ∀ y ∈ ball x r, ∀ y' ∈ ball x r, y ∈ approximatelyReached →
          y' ∈ approximatelyReached := by
    obtain ⟨r, hr, hsub, K, hK, hlift⟩ := hloc x hx
    refine ⟨r, hr, hsub, fun y hy y' hy' hyE ε hε => ?_⟩
    obtain ⟨z, hz, hzy, hzε⟩ := hyE (ε / K) (by positivity)
    obtain ⟨z', hz', hz'y', hdist⟩ := hlift y hy y' hy' z hz hzy
    exact ⟨z', hz', hz'y', hdist.trans_lt (by
      rw [mul_comm, ← lt_div_iff₀ hK]
      exact hzε)⟩
  have hwE : w ∈ approximatelyReached := by
    intro ε hε
    obtain ⟨r, hr, _, K, hK, hlift⟩ := hloc w hw
    have hy : ∀ᶠ n in atTop, H (s n) ∈ ball w r :=
      hsw.eventually_mem (isOpen_ball.mem_nhds (mem_ball_self hr))
    have hz := Metric.tendsto_nhds.mp hsp (ε / K) (by positivity)
    obtain ⟨n, hn, hnε⟩ := (hy.and hz).exists
    obtain ⟨z, hz, hzw, hdist⟩ :=
      hlift (H (s n)) hn w (mem_ball_self hr) (s n) (hs n) rfl
    exact ⟨z, hz, hzw, hdist.trans_lt (by
      rw [mul_comm, ← lt_div_iff₀ hK]
      exact hnε)⟩
  have hEX : approximatelyReached ⊆ X := by
    intro x hx
    obtain ⟨z, hz, rfl, _⟩ := hx 1 zero_lt_one
    exact hmap hz
  have hEopen : IsOpen approximatelyReached := Metric.isOpen_iff.mpr fun x hx => by
    obtain ⟨r, hr, _, hm⟩ := hmove (hEX hx)
    exact ⟨r, hr, fun y hy => hm x (mem_ball_self hr) y hy hx⟩
  have hRestOpen : IsOpen (X \ approximatelyReached) := Metric.isOpen_iff.mpr fun x hx => by
    obtain ⟨r, hr, hsub, hm⟩ := hmove hx.1
    exact ⟨r, hr, fun y hy => ⟨hsub hy, fun hyE => hx.2 (hm y hy x (mem_ball_self hr) hyE)⟩⟩
  have htotal : X ⊆ approximatelyReached ∪ (X \ approximatelyReached) := by
    intro x hx
    by_cases hxE : x ∈ approximatelyReached
    · exact Or.inl hxE
    · exact Or.inr ⟨hx, hxE⟩
  have hdisjoint : X ∩ (approximatelyReached ∩ (X \ approximatelyReached)) = ∅ := by
    ext x
    exact ⟨fun hx => False.elim (hx.2.2.2 hx.2.1), fun hx => False.elim hx⟩
  exact ((isPreconnected_iff_subset_of_disjoint.mp hX _ _ hEopen hRestOpen
    htotal hdisjoint).resolve_right fun hm => (hm hw).2 hwE)

/-- An open region whose intersection with the covering domain omits a value
in the base has no boundary cluster values in the base. -/
theorem no_cluster_of_omitted_value {W X A : Set ℂ} {H : ℂ → ℂ} {v : ℂ}
    (hWopen : IsOpen W) (hWconn : IsConnected W)
    (hH : PlaneHolomorphicCover W X H) (hA : IsOpen A)
    (hvX : v ∈ X) (hv : v ∉ H '' (W ∩ A)) :
    ∀ p ∈ frontier W ∩ A, ∀ w ∈ X, ∀ s : ℕ → ℂ,
      (∀ n, s n ∈ W) → Tendsto s atTop (𝓝 p) →
      ¬ Tendsto (H ∘ s) atTop (𝓝 w) := by
  intro p hp w hw s hs hsp hsw
  have hpW : p ∉ W := fun hpW =>
    Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hWopen) hp.1 hpW
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.mp hA p hp.2
  obtain ⟨q, hqW, hqv, hqp⟩ :=
    covering_fibers_approach_boundary hWconn hH hpW hw s hs hsp hsw v hvX ε hε
  exact hv ⟨q, ⟨hqW, hεA (mem_ball.mpr hqp)⟩, hqv⟩

end YeChenExp
