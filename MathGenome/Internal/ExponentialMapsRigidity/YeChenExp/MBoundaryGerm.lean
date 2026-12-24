import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MBoundaryGerm
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRepresentatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import Mathlib.Analysis.Convex.Contractible

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeSum
noncomputable section

open Filter Set Function Metric D12Complex
open scoped Topology ENNReal BigOperators

namespace YeChenExp

open Specs.YeChenExp.MRegime (univalenceRadius)

private theorem firstDiskVisit (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (t : ℕ → ℕ) (w : ℂ) (R : ℝ)
    (hmeet : (ball w R ∩ singularSet c U r t).Nonempty)
    (hboundary : Disjoint (sphere w R) (singularSet c U r t)) :
    ∃ (j : ℕ → ℕ) (p : ℂ), p ∈ ball w R ∩ singularSet c U r t ∧
      (∀ᶠ n in freeFilter U, 1 ≤ j n ∧ j n ≤ t n ∧
        rescaledOrbit c r j n ∈ closedBall w R ∧
        ∀ k : ℕ, 1 ≤ k → k < j n →
          rescaledOrbit c r (fun _ => k) n ∉ closedBall w R) ∧
      Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 p) := by
  classical
  obtain ⟨x, hx, hxs⟩ := hmeet
  obtain ⟨i, hi, hilim⟩ := (mem_singularSet_iff_exists_orbit_tendsto c U r t x).mp hxs
  let P (n k : ℕ) := 1 ≤ k ∧ k ≤ t n ∧
    rescaledOrbit c r (fun _ => k) n ∈ closedBall w R
  let j (n : ℕ) := if h : ∃ k, P n k then Nat.find h else 0
  have hj : ∀ᶠ n in freeFilter U, 1 ≤ j n ∧ j n ≤ t n ∧
      rescaledOrbit c r j n ∈ closedBall w R ∧
      ∀ k : ℕ, 1 ≤ k → k < j n →
        rescaledOrbit c r (fun _ => k) n ∉ closedBall w R := by
    filter_upwards [hi, hilim.eventually (isOpen_ball.mem_nhds hx)] with n hn h
    have hex : ∃ k, P n k := ⟨i n, hn.1, hn.2, ball_subset_closedBall h⟩
    have he : j n = Nat.find hex := dite_eq_left hex
    obtain ⟨hpos, hle, hmem⟩ : P n (j n) := he.symm ▸ Nat.find_spec hex
    refine ⟨hpos, hle, hmem, fun k hk hkj hkball => ?_⟩
    exact (not_le_of_gt hkj) (he ▸ Nat.find_min' hex ⟨hk, hkj.le.trans hle, hkball⟩)
  obtain ⟨p, hp, hlim⟩ := (isCompact_closedBall w R).ultrafilter_le_nhds'
    (U.1.map (rescaledOrbit c r j)) (hj.mono fun _ h => h.2.2.1)
  change Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 p) at hlim
  have hps := (mem_singularSet_iff_exists_orbit_tendsto c U r t p).mpr
    ⟨j, hj.mono fun _ h => ⟨h.1, h.2.1⟩, hlim⟩
  refine ⟨j, p, ⟨?_, hps⟩, hj, hlim⟩
  exact lt_of_le_of_ne hp (fun h => Set.disjoint_left.mp hboundary h hps)

private theorem norm_rescaledOrbit (c : ℂ) (r : ℕ → ℝ) (j : ℕ → ℕ) (n : ℕ)
    (hr : 0 < r n) : ‖rescaledOrbit c r j n‖ = ‖a c (j n)‖ / r n := by
  simp [rescaledOrbit, Real.norm_of_nonneg hr.le]

private theorem scaleDisk_mem {q x : ℂ} {s t : ℝ} (ht : 0 < t) :
    (t : ℂ) * x ∈ ball ((t : ℂ) * q) (t * s) ↔ x ∈ ball q s := by
  simp only [mem_ball, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  exact mul_lt_mul_iff_right₀ ht

private theorem univalent_below_radius {g : ℂ → ℂ} {u v : ℝ}
    (hu : 0 < u) (huv : u < v)
    (hr : ENNReal.ofReal v ≤ univalenceRadius g) :
    UnivalentOn (ball 0 u) g := by
  have ht : ENNReal.ofReal u < univalenceRadius g :=
    ((ENNReal.ofReal_lt_ofReal_iff (hu.trans huv)).mpr huv).trans_le hr
  obtain ⟨_, ⟨s, hs, rfl, h⟩, hlt⟩ := lt_sSup_iff.mp ht
  have hsub := ball_subset_ball (x := (0 : ℂ)) (le_of_lt ((ENNReal.ofReal_lt_ofReal_iff hs).mp hlt))
  exact ⟨⟨isOpen_ball, fun z hz => h.1.2 z (hsub hz)⟩, h.2.mono hsub⟩

private theorem rescaled_univalent {c : ℂ} {r : ℕ → ℝ} {j : ℕ → ℕ} {n : ℕ}
    {ρ : ℝ} (hr : 0 < r n)
    (h : UnivalentOn (ball 0 (r n * ρ)) ((f c)^[j n])) :
    UnivalentOn (ball 0 ρ) (rescaledIterate c r j n) := by
  have hr' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hmem {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) :
      (r n : ℂ) * z ∈ ball (0 : ℂ) (r n * ρ) := by
    simpa only [mul_zero] using (scaleDisk_mem hr).mpr hz
  refine ⟨⟨isOpen_ball, fun z hz => ?_⟩, fun x hx y hy he => ?_⟩
  · exact ((h.1.2 _ (hmem hz)).comp z
      ((hasDerivAt_id z).const_mul (r n : ℂ)).differentiableAt).div_const _
  · exact mul_left_cancel₀ hr' (h.2 (hmem hx) (hmem hy) ((div_left_inj' hr').mp he))

private theorem inverseInCentralPiece {c : ℂ} {Γ V : Set ℂ} {m j : ℕ}
    {g : ℂ → ℂ} (hV : V ⊆ centralPiece c Γ m) (hpre : IsPreconnected V)
    (hg : MarkedLog.IsMarkedInverseBranch c V j (a c j) 0 g) :
    MapsTo g V (centralPiece c Γ (m + j)) := by
  apply mapsTo_iff_image_subset.mpr
  have himage := hpre.image g (fun z hz => (hg.2.2.1.1.2 z hz).continuousAt.continuousWithinAt)
  exact himage.subset_connectedComponentIn (x := (0 : ℂ))
    (by exact ⟨_, hg.1, hg.2.1⟩) (by
      rintro _ ⟨z, hz, rfl⟩
      change (f c)^[m + j] (g z) ∉ Γ
      rw [iterate_add_apply]
      have he : (f c)^[j] (g z) = z := hg.2.2.2 hz
      rw [he]
      exact connectedComponentIn_subset _ _ (hV hz))

private theorem markedBranch_deriv_bound {c : ℂ} {Γ V : Set ℂ} {m j : ℕ}
    {g : ℂ → ℂ} {t : ℝ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) (ht : 0 < t)
    (htV : ball (a c j) t ⊆ V)
    (hg : MarkedLog.IsMarkedInverseBranch c V j (a c j) 0 g)
    (hmap : MapsTo g V (centralPiece c Γ (m + j))) :
    t ≤ ‖deriv ((f c)^[j]) 0‖ * centralRadius c Γ (m + j) := by
  let A (z : ℂ) := a c j + (t : ℂ) * z
  let G := g ∘ A
  have hA0 : A 0 = a c j := by simp [A]
  have hA (z : ℂ) : HasDerivAt A (t : ℂ) z := by
    simpa [A] using ((hasDerivAt_id z).const_mul (t : ℂ)).const_add (a c j)
  have hmapsA : MapsTo A unitDisk V := by
    intro z hz
    apply htV
    rw [mem_ball, dist_eq_norm]
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [show A z - a c j = (t : ℂ) * z by simp [A], norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hz' ht
  have hG0 : G 0 = 0 := by simpa only [G, comp_apply, hA0] using hg.2.1
  have hGhol : HolomorphicOn unitDisk G :=
    ⟨isOpen_ball, fun z hz =>
      (hg.2.2.1.1.2 _ (hmapsA hz)).comp z (hA z).differentiableAt⟩
  let W := centralPiece c Γ (m + j)
  have hW0 : (0 : ℂ) ∈ W := by simpa only [hg.2.1] using hmap hg.1
  obtain ⟨hW, hWs, hWp⟩ := puzzlePiece_domain (n := m + j) (z := 0) hΓ (havoid (m + j))
  have hcompW : connectedComponentIn W 0 = W :=
    hW.2.2.connectedComponentIn hW0
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hU := isRiemannComponent_of_domain (U := unitDisk) isOpen_ball
    (by
      let : ContractibleSpace (↥unitDisk) := Metric.contractibleSpace_ball zero_lt_one
      exact inferInstanceAs (SimplyConnectedSpace (↥unitDisk)))
    (by
      intro he
      have h : (1 : ℂ) ∈ unitDisk := he ▸ mem_univ _
      change dist (1 : ℂ) 0 < 1 at h
      simp at h) h0
  have hcompU : connectedComponentIn unitDisk (0 : ℂ) = unitDisk :=
    (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn h0
  have hW' : IsRiemannComponent W (G 0) := by
    rw [hG0]
    exact isRiemannComponent_of_domain hW.2.1 hWs hWp hW0
  have hSchwarz := conformalRadius_comp_le hU hW'
    (by rwa [hcompU]) (by simpa only [hcompU, hG0, hcompW] using hmap.comp hmapsA)
  rw [hG0, conformalRadius_unitDisk h0] at hSchwarz
  have hgLe : ‖deriv G 0‖ ≤ centralRadius c Γ (m + j) := by
    change _ ≤ centralRadius c Γ (m + j) at hSchwarz
    simpa using hSchwarz
  have heq : ((f c)^[j] ∘ G) =ᶠ[𝓝 (0 : ℂ)] A := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact hg.2.2.2 (hmapsA hz)
  have hFdiff : DifferentiableAt ℂ ((f c)^[j]) (G 0) :=
    (hasDerivAt_iterate c j (G 0)).differentiableAt
  have hmul : deriv ((f c)^[j]) 0 * deriv G 0 = (t : ℂ) := by
    have hchain := (hFdiff.hasDerivAt.comp 0 (hGhol.2 0 h0).hasDerivAt).deriv
    rwa [heq.deriv_eq, (hA 0).deriv, hG0, eq_comm] at hchain
  have hnorm := congrArg norm hmul
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at hnorm
  exact hnorm.symm.le.trans (mul_le_mul_of_nonneg_left hgLe (norm_nonneg _))

private theorem tendsto_on_moving_orbit {U : FreeUltrafilter} {a : ℕ → ℂ}
    {F : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {x : ℂ} {ρ : ℝ} (hx : x ∈ ball 0 ρ)
    (ha : Tendsto a (freeFilter U) (𝓝 x))
    (hH : HolomorphicConvergesOn (freeFilter U) (fun _ => ball 0 ρ) (ball 0 ρ) F H) :
    Tendsto (fun n => F n (a n)) (freeFilter U) (𝓝 (H x)) := by
  obtain ⟨ε, hε, hsub⟩ := exists_ball_subset_ball hx
  let K := closedBall x (ε / 2)
  have hKV : K ⊆ ball 0 ρ := (closedBall_subset_ball (half_lt_self hε)).trans hsub
  have hKn : K ∈ 𝓝 x := closedBall_mem_nhds _ (half_pos hε)
  have hu := (hH.2.2 (isCompact_closedBall x (ε / 2)) hKV).2
  have hc := (hH.1.2 x hx).continuousAt.tendsto.comp ha
  apply Metric.tendsto_nhds.mpr
  intro d hd
  filter_upwards [ha.eventually hKn, Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hd),
    Metric.tendsto_nhds.mp hc _ (half_pos hd)] with n hn hF hlim
  have hdist := dist_triangle (F n (a n)) (H (a n)) (H x)
  have hclose := hF (a n) hn
  rw [dist_comm] at hclose
  change dist (H (a n)) (H x) < d / 2 at hlim
  linarith

private theorem scaledDisk_eventually_in_piece {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {w p : ℂ} {R s : ℝ}
    (hΓ : PuzzleBoundary c Γ) (havoid : CentralOrbitAvoids c Γ) (hr : IsScale U r)
    (hsub : ball p s ⊆ ball w R) (hR : 0 < R) :
    ∀ᶠ n in freeFilter U,
      ball ((r n : ℂ) * p) (r n * s) ⊆ centralPiece c Γ m := by
  have hdom := (puzzlePiece_domain (n := m) (z := 0) hΓ (havoid m)).1
  have h0 : (0 : ℂ) ∈ centralPiece c Γ m := mem_connectedComponentIn (havoid m)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hdom.2.1.mem_nhds h0)
  have hM : 0 < R + ‖w‖ := by positivity
  filter_upwards [hr.2.eventually_lt_const (div_pos hε hM)] with n hn
  intro z hz
  have hr' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 n).ne'
  have he : (r n : ℂ) * (z / (r n : ℂ)) = z := by field_simp
  have hx := hsub ((scaleDisk_mem (hr.1 n)).mp (he.symm ▸ hz))
  have hnorm : ‖z / (r n : ℂ)‖ ≤ R + ‖w‖ := by
    have ht := norm_le_norm_add_norm_sub w (z / (r n : ℂ))
    rw [mem_ball, dist_eq_norm] at hx
    rw [norm_sub_rev] at ht
    linarith
  apply hball
  rw [mem_ball_zero_iff, ← he, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hr.1 n).le]
  exact (mul_le_mul_of_nonneg_left hnorm (hr.1 n).le).trans_lt
    ((lt_div_iff₀ hM).mp hn)

private theorem eventually_marked_disk_branch {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {j : ℕ → ℕ} {p w : ℂ} {s R : ℝ}
    (hΓ : PuzzleBoundary c Γ) (havoid : CentralOrbitAvoids c Γ) (hr : IsScale U r)
    (hR : 0 < R) (hs : 0 < s) (hsub : ball p s ⊆ ball w R)
    (hzero : (0 : ℂ) ∉ closedBall w R)
    (hj : ∀ᶠ n in freeFilter U, ∀ k : ℕ, 1 ≤ k → k < j n →
          rescaledOrbit c r (fun _ => k) n ∉ closedBall w R)
    (hlim : Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 p)) :
    ∀ᶠ n in freeFilter U,
      let V := ball ((r n : ℂ) * p) (r n * s)
      ∃ g : ℂ → ℂ, MarkedLog.IsMarkedInverseBranch c V (j n) (a c (j n)) 0 g ∧
        MapsTo g V (centralPiece c Γ (m + j n)) := by
  filter_upwards [hj, hlim.eventually (ball_mem_nhds p hs),
    scaledDisk_eventually_in_piece (m := m) hΓ havoid hr hsub hR] with n hn hmark hpiece
  dsimp only
  let V := ball ((r n : ℂ) * p) (r n * s)
  have hrs := mul_pos (hr.1 n) hs
  have hpre : IsPreconnected V := (convex_ball _ _).isPreconnected
  have hdom : IsDomain V := ⟨⟨_, mem_ball_self hrs⟩, isOpen_ball, hpre⟩
  let : ContractibleSpace (↥V) := Metric.contractibleSpace_ball hrs
  have hscale (k : ℕ) : (r n : ℂ) * rescaledOrbit c r (fun _ => k) n = a c k := by
    dsimp [rescaledOrbit]
    field_simp [Complex.ofReal_ne_zero.mpr (hr.1 n).ne']
  have hmem (k : ℕ) : a c k ∈ V ↔ rescaledOrbit c r (fun _ => k) n ∈ ball p s := by
    rw [← hscale k]
    exact scaleDisk_mem (hr.1 n)
  have homit : ∀ k < j n, a c k ∉ V := by
    intro k hk h
    have hb := ball_subset_closedBall (hsub ((hmem k).mp h))
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hzero (by simpa [rescaledOrbit, a] using hb)
    · exact hn k hkpos hk hb
  obtain ⟨g, hg, -⟩ := MarkedLog.exists_markedInverseBranch hΓ.1 hdom inferInstance homit
    ((hmem (j n)).mpr hmark) (rfl : (f c)^[j n] 0 = a c (j n))
  exact ⟨g, hg, inverseInCentralPiece hpiece hpre hg⟩

theorem boundaryGerm_conditional
    (horbit : Specs.YeChenExp.M141.singular_orbit_scale_type)
    (hsum : Specs.YeChenExp.MTimeSum.sum_mem_effectiveTimes_type) :
    Specs.YeChenExp.MBoundaryGerm.boundaryGerm_type := by
  intro c μ Γ m U r δ w R hreg hΓ hr hR hzero hmeet hboundary
  have hδ : 0 < (δ.1 : ℝ) := by exact_mod_cast δ.2
  have hrec : Recurs c := hreg.2
  have havoid := recurs_centralOrbitAvoids hΓ hrec
  obtain ⟨j, p, hp, hj, hlim⟩ :=
    firstDiskVisit c U r (cutoffTime c r (δ.1 : ℝ)) w R hmeet hboundary
  have hlow : ∀ᶠ n in freeFilter U, (δ.1 : ℝ) * r n ≤ (b c (j n)).toReal := by
    filter_upwards [hj] with n hn
    have ht := (le_cutoffTime_iff c r (δ.1 : ℝ) n (j n) hrec (hr.1 n) hδ).mp hn.2.1
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hδ.le (hr.1 n).le)] using
      ENNReal.toReal_mono (b_finite c hn.1).ne ht
  let M := R + ‖w‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hsize : ∀ᶠ n in freeFilter U, ‖rescaledOrbit c r j n‖ ≤ M := by
    filter_upwards [hj] with n hn
    have hdist : dist (rescaledOrbit c r j n) w ≤ R := hn.2.2.1
    rw [dist_eq_norm] at hdist
    have htri := norm_le_norm_add_norm_sub w (rescaledOrbit c r j n)
    rw [norm_sub_rev w] at htri
    dsimp [M]
    linarith
  have hupp : ∀ᶠ n in freeFilter U, (b c (j n)).toReal ≤ M * r n := by
    filter_upwards [hj, hsize] with n hn hs
    have hb : b c (j n) ≤ ENNReal.ofReal ‖a c (j n)‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨hn.1, le_rfl⟩)
    have hbn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hbn
    rw [norm_rescaledOrbit c r j n (hr.1 n)] at hs
    exact hbn.trans ((div_le_iff₀ (hr.1 n)).mp hs)
  have hasymp : Asymp (freeFilter U) (fun n => (b c (j n)).toReal) r := by
    refine ⟨⟨M, hM, hupp⟩, ⟨(δ.1 : ℝ)⁻¹, inv_pos.mpr hδ, ?_⟩⟩
    filter_upwards [hlow] with n hn
    calc
      r n = (δ.1 : ℝ)⁻¹ * ((δ.1 : ℝ) * r n) := by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hδ.le)
  obtain ⟨s, hs, hsSub⟩ := exists_ball_subset_ball hp.1
  have hbranch := eventually_marked_disk_branch (m := m) hΓ havoid hr hR hs hsSub hzero
    (hj.mono fun _ hn => hn.2.2.2) hlim
  refine ⟨j, p, hp, hj, hlim, hasymp, s, hs, hsSub, hbranch, ?_⟩
  obtain ⟨d, K, β, hd, hK, _, hest, _⟩ := horbit c μ Γ hreg hΓ
  let ρ := d * (δ.1 : ℝ) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let L := (s / 2) / (K * M)
  have hL : 0 < L := by dsimp [L]; positivity
  let C := 4 * M / ρ
  have hC : 0 < C := by dsimp [C]; positivity
  have hf : ∀ᶠ n in freeFilter U,
      UnivalentOn (ball 0 ρ) (rescaledIterate c r j n) ∧
      L ≤ ‖deriv (rescaledIterate c r j n) 0‖ ∧
      ‖deriv (rescaledIterate c r j n) 0‖ ≤ C := by
    filter_upwards [hj, hlow, hupp, hsize, hbranch,
      hlim.eventually (ball_mem_nhds p (half_pos hs))] with n hn hbLow hbUp hnorm hg hnear
    let bₙ := (b c (j n)).toReal
    have hrn := hr.1 n
    have hrad : r n * ρ < d * bₙ := by
      calc
        r n * ρ = (d * ((δ.1 : ℝ) * r n)) / 2 := by dsimp [ρ]; ring
        _ < d * ((δ.1 : ℝ) * r n) := half_lt_self (mul_pos hd (mul_pos hδ hrn))
        _ ≤ d * bₙ := mul_le_mul_of_nonneg_left hbLow hd.le
    have hN := hest (j n) hn.1
    have hfu := rescaled_univalent hrn
      (univalent_below_radius (mul_pos hrn hρ) hrad hN.2.2.1)
    have homit : (0 : ℂ) ∉ rescaledIterate c r j n '' ball 0 ρ := by
      rintro ⟨z, hz, he⟩
      have hz' : (r n : ℂ) * z ∈ Specs.YeChenExp.Base.disk 0 (d * bₙ) := by
        apply ball_subset_ball hrad.le
        simpa only [mul_zero] using (scaleDisk_mem hrn).mpr hz
      have hz0 : (0 : ℂ) ∈ Specs.YeChenExp.Base.disk 0 (d * bₙ) :=
        mem_ball_self ((mul_pos hrn hρ).trans hrad)
      have he' : (f c)^[j n] ((r n : ℂ) * z) = 0 := by
        change (f c)^[j n] ((r n : ℂ) * z) / (r n : ℂ) = 0 at he
        exact (div_eq_zero_iff.mp he).resolve_right (Complex.ofReal_ne_zero.mpr hrn.ne')
      exact Set.disjoint_left.mp (hN.1 (j n) hn.1 le_rfl) ⟨_, hz', he'⟩ hz0
    have hupper : ‖deriv (rescaledIterate c r j n) 0‖ ≤ C := by
      have hq := fun h => homit (quarter (rescaledIterate c r j n) 0 ρ hρ hfu h)
      have hq' := le_of_not_gt (fun h => hq (mem_ball.mpr h))
      rw [dist_zero_left, rescaledIterate_zero] at hq'
      apply (le_div_iff₀ hρ).mpr
      nlinarith only [hq', hnorm]
    obtain ⟨g, hg, hmap⟩ := hg
    have hrNear : dist (a c (j n)) ((r n : ℂ) * p) < r n * (s / 2) := by
      have he : (r n : ℂ) * rescaledOrbit c r j n = a c (j n) := by
        dsimp [rescaledOrbit]
        field_simp [Complex.ofReal_ne_zero.mpr hrn.ne']
      rw [← he]
      exact mem_ball.mp ((scaleDisk_mem hrn).mpr hnear)
    have hball : ball (a c (j n)) (r n * (s / 2)) ⊆
        ball ((r n : ℂ) * p) (r n * s) := by
      apply ball_subset_ball'
      linarith only [hrNear]
    have hder := markedBranch_deriv_bound hΓ havoid (mul_pos hrn (half_pos hs)) hball hg hmap
    have hradBound : centralRadius c Γ (m + j n) ≤ K * (M * r n) := calc
      _ ≤ K * (b c (m + j n)).toReal := (hest (m + j n) (by omega)).2.2.2.2.2.2.1
      _ ≤ K * bₙ := mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (b_finite c hn.1).ne (b_antitone c (by omega))) hK.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hbUp hK.le
    have hprod := hder.trans (mul_le_mul_of_nonneg_left hradBound (norm_nonneg _))
    have hlower : L ≤ ‖deriv (rescaledIterate c r j n) 0‖ := by
      rw [deriv_rescaledIterate_zero c r j n hrn.ne']
      change L ≤ ‖deriv ((f c)^[j n]) 0‖
      apply (div_le_iff₀ (mul_pos hK hM)).mpr
      apply (mul_le_mul_iff_right₀ hrn).mp
      convert hprod using 1
      ring
    exact ⟨hfu, hlower, hupper⟩
  refine ⟨ρ, L, C, hρ, hL, hC, hf, ?_⟩
  have hA : IsCompact {z : ℂ | L ≤ ‖z‖ ∧ ‖z‖ ≤ C} := by
    have he : {z : ℂ | L ≤ ‖z‖ ∧ ‖z‖ ≤ C} =
        closedBall 0 C ∩ {z : ℂ | L ≤ ‖z‖} := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall, dist_zero_right]
      exact and_comm
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hA0 : (0 : ℂ) ∉ {z : ℂ | L ≤ ‖z‖ ∧ ‖z‖ ≤ C} := by
    simp [hL.not_ge]
  have hρ0 : (0 : ℂ) ∈ ball 0 ρ := mem_ball_self hρ
  obtain ⟨H, hH, _, _, hconv⟩ := koebe_marked_ultralimit U (fun _ => ball 0 ρ)
    (ball 0 ρ) (rescaledIterate c r j) (fun _ => 0) 0 (closedBall w R) _
    ⟨⟨0, hρ0⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩ hρ0 tendsto_const_nhds
    (isCompact_closedBall _ _) hA hA0
    (by
      filter_upwards [hf, hj] with n hn hnj
      exact ⟨hn.1, by rw [rescaledIterate_zero]; exact hnj.2.2.1, hn.2⟩)
    (fun _ _ hk => Eventually.of_forall fun _ => hk)
  have hH0 : H 0 = p := by
    let : (freeFilter U).NeBot := U.1.neBot
    apply tendsto_nhds_unique ((hconv.2.2 isCompact_singleton
      (singleton_subset_iff.mpr hρ0)).2.tendsto_at (mem_singleton 0))
    simpa only [rescaledIterate_zero] using hlim
  refine ⟨H, hH, hH0, hconv, ?_⟩
  have hjeff : j ∈ effectiveTimes c U r :=
    (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hrec hr).mpr
      ⟨δ.1, hδ, hj.mono fun _ hn => hn.2.1⟩
  change MapsTo H (ball 0 ρ ∩ singularCandidateSet c U r) (singularCandidateSet c U r)
  rw [singularCandidateSet_eq_effectiveLimits c U r hrec hr]
  intro z hz
  rcases mem_insert_iff.mp hz.2 with rfl | hzrep
  · exact mem_insert_of_mem _ ⟨j, hjeff, hj.mono fun _ hn => hn.1, hH0.symm ▸ hlim⟩
  · obtain ⟨i, hieff, hipos, hi⟩ := hzrep
    let t : ℕ → ℕ := fun n => j n + i n
    have hteff : t ∈ Specs.YeChenExp.Scales.effectiveTimes c U r := by
      simpa only [t, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        hsum c μ U r hreg hr 2 ![j, i] (by
          intro k
          fin_cases k
          · exact hjeff
          · exact hieff)
    refine mem_insert_of_mem _ ⟨t, hteff, hipos.mono (fun n hn => by dsimp [t]; omega), ?_⟩
    have hmove := tendsto_on_moving_orbit hz.1 hi hconv
    apply hmove.congr
    intro n
    rw [← rescaledIterate_zero c r t n]
    rw [show rescaledIterate c r t n = rescaledIterate c r j n ∘ rescaledIterate c r i n from
      rescaledIterate_add c r j i n (hr.1 n).ne']
    rw [comp_apply, rescaledIterate_zero]

end YeChenExp

theorem _root_.«YeChenExp».«boundaryGerm» : _root_.«Specs».«YeChenExp».«MBoundaryGerm».«boundaryGerm_type» :=
  @_root_.«YeChenExp».«boundaryGerm_conditional» (@_root_.«YeChenExp».«singular_orbit_scale») (@_root_.«YeChenExp».«sum_mem_effectiveTimes»)
