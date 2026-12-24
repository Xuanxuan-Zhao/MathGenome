import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCluster
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHistoryDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import Mathlib.Topology.ContinuousMap.Compact

open Filter Set Metric
open scoped Topology

namespace YeChenExp

private abbrev halfDisk : Set ℂ := closedBall 0 (1 / 2)

private theorem halfDisk_subset : halfDisk ⊆ unitDisk :=
  closedBall_subset_ball (by norm_num)

private theorem scale_mem_disk {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ∈ unitDisk) :
    (r : ℂ) * x ∈ disk 0 r := by
  change x ∈ ball 0 1 at hx
  change (r : ℂ) * x ∈ ball 0 r
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr

private theorem normalize_cluster_map {r s : ℝ} {z : ℂ} {h : ℂ → ℂ}
    (hr : 0 < r) (hs : 0 < s) (hh : UnivalentOn (disk 0 r) h) :
    UnivalentOn unitDisk (fun x => (h ((r : ℂ) * x) - z) / (s : ℂ)) ∧
    ‖deriv (fun x => (h ((r : ℂ) * x) - z) / (s : ℂ)) 0‖ =
      r * ‖deriv h 0‖ / s := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hmul (x : ℂ) : HasDerivAt (fun w : ℂ => (r : ℂ) * w) (r : ℂ) x := by
    simpa using (hasDerivAt_id x).const_mul (r : ℂ)
  have hd (x : ℂ) (hx : x ∈ unitDisk) :=
    ((((hh.1.2 _ (scale_mem_disk hr hx)).hasDerivAt).comp x (hmul x)).sub_const z).div_const (s : ℂ)
  refine ⟨⟨⟨isOpen_ball, fun x hx => (hd x hx).differentiableAt⟩, ?_⟩, ?_⟩
  · intro x hx y hy he
    have he' : h ((r : ℂ) * x) = h ((r : ℂ) * y) := by
      simpa using congrArg (· + z) ((div_left_inj' hs').mp he)
    exact mul_left_cancel₀ hr' (hh.2 (scale_mem_disk hr hx) (scale_mem_disk hr hy) he')
  · have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self (by norm_num)
    simpa [Function.comp_def, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos hs, mul_comm] using congrArg norm (hd 0 hzero).deriv

/-- Finite nets in the compact family of restrictions give a bound on the size
of any family whose members are pairwise separated. -/
private theorem close_in_marked_family {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (T : Finset ℕ) (f : ℕ → ℂ → ℂ), N < T.card →
      (∀ j ∈ T, UnivalentOn unitDisk (f j) ∧ ‖f j 0‖ ≤ 10 ∧
        a ≤ ‖deriv (f j) 0‖ ∧ ‖deriv (f j) 0‖ ≤ b) →
      ∃ i ∈ T, ∃ j ∈ T, i < j ∧
        ∀ x ∈ halfDisk, dist (f i x) (f j x) < ε := by
  classical
  let : CompactSpace halfDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let B : Set ℂ := closedBall 0 10
  let E : Set ℂ := {v | a ≤ ‖v‖ ∧ ‖v‖ ≤ b}
  have hE : IsCompact E := by
    apply (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro v hv
      exact mem_closedBall_zero_iff.mpr hv.2
  have hE0 : (0 : ℂ) ∉ E := fun h => ha.not_ge (by simpa using h.1)
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self (by norm_num)
  have hU : D12Complex.IsDomain unitDisk :=
    ⟨⟨0, hzero⟩, isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  let K : Set C(halfDisk, ℂ) := (fun u : C(unitDisk, ℂ) =>
      u.comp (⟨Set.inclusion halfDisk_subset, continuous_inclusion halfDisk_subset⟩ :
        C(halfDisk, unitDisk))) ''
      {u : C(unitDisk, ℂ) | ∃ g : ℂ → ℂ,
        (∀ x : unitDisk, g x = u x) ∧ UnivalentOn unitDisk g ∧
          g 0 ∈ B ∧ deriv g 0 ∈ E}
  have hK : IsCompact K :=
    koebe_marked_family_restrictions_compact halfDisk_subset hU hzero
      (isCompact_closedBall _ _) hE hE0
  obtain ⟨centers, _, hfinit, hcover⟩ := hK.finite_cover_balls (half_pos hε)
  refine ⟨hfinit.toFinset.card, ?_⟩
  intro T f hT hf
  have hcont (j : ℕ) (hj : j ∈ T) : Continuous (fun x : unitDisk => f j x) :=
    continuousOn_iff_continuous_domRestrict.mp
      (fun x hx => ((hf j hj).1.1.2 x hx).continuousAt.continuousWithinAt)
  let u (j : ℕ) (hj : j ∈ T) : C(unitDisk, ℂ) := ⟨fun x => f j x, hcont j hj⟩
  let v (j : ℕ) (hj : j ∈ T) : C(halfDisk, ℂ) :=
    (u j hj).comp ⟨Set.inclusion halfDisk_subset, continuous_inclusion halfDisk_subset⟩
  have hv (j : ℕ) (hj : j ∈ T) : v j hj ∈ K :=
    ⟨u j hj, ⟨f j, fun _ => rfl, (hf j hj).1, mem_closedBall_zero_iff.mpr (hf j hj).2.1,
      (hf j hj).2.2⟩, rfl⟩
  have hcenter (j : ℕ) (hj : j ∈ T) :
      ∃ c ∈ hfinit.toFinset, dist (v j hj) c < ε / 2 := by
    obtain ⟨c, hc, hvc⟩ := mem_iUnion₂.mp (hcover (hv j hj))
    exact ⟨c, hfinit.mem_toFinset.mpr hc, hvc⟩
  choose c hc hdist using hcenter
  let p (j : ℕ) : C(halfDisk, ℂ) := if hj : j ∈ T then c j hj else 0
  have hp (j : ℕ) (hj : j ∈ T) : p j ∈ hfinit.toFinset := by
    simpa [p, hj] using hc j hj
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hT hp
  have hd : dist (v i hi) (v j hj) < ε := by
    have hdi : dist (v i hi) (p i) < ε / 2 := by simpa [p, hi] using hdist i hi
    have hdj : dist (v j hj) (p i) < ε / 2 := by simpa [p, hj, heq] using hdist j hj
    linarith [dist_triangle_right (v i hi) (v j hj) (p i)]
  have hbnd (x : ℂ) (hx : x ∈ halfDisk) : dist (f i x) (f j x) < ε :=
    (ContinuousMap.dist_apply_le_dist (f := v i hi) (g := v j hj) ⟨x, hx⟩).trans_lt hd
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact ⟨i, hi, j, hj, hij, hbnd⟩
  · exact ⟨j, hj, i, hi, hji, fun x hx => by simpa [dist_comm] using hbnd x hx⟩

/-- A uniform derivative lower bound and Koebe's quarter theorem give
uniformly small inverse displacements whenever the images are close. -/
private theorem small_inverse_displacement {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f g : ℂ → ℂ),
      UnivalentOn unitDisk f → a ≤ ‖deriv f 0‖ →
      (∀ x ∈ halfDisk, dist (f x) (g x) < δ) →
      ∃ J : ℂ → ℂ, ∀ x ∈ halfDisk, J x ∈ unitDisk ∧ f (J x) = g x ∧ dist (J x) x < ε := by
  classical
  obtain ⟨c, C, hc, _, h⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  let R := min ε (1 / 4)
  have hR : 0 < R := lt_min hε (by norm_num)
  have hR' : R ≤ 1 / 4 := min_le_right _ _
  refine ⟨R * (c * a) / 4, by positivity, ?_⟩
  intro f g hf hfa hfg
  have hx (x : ℂ) (hx : x ∈ halfDisk) :
      ∃ y, y ∈ unitDisk ∧ f y = g x ∧ dist y x < ε := by
    have hsub : ball x R ⊆ unitDisk := by
      intro y hy
      have hy' := mem_ball.mp hy
      have hx' := mem_closedBall.mp hx
      exact mem_ball.mpr (by linarith [dist_triangle y x (0 : ℂ)])
    have hlocal : UnivalentOn (disk x R) f :=
      ⟨⟨isOpen_ball, fun y hy => hf.1.2 y (hsub hy)⟩, hf.2.mono hsub⟩
    have hx' : x ∈ closedBall (0 : ℂ) ((1 / 2) * 1) := by simpa using hx
    have hz' : (0 : ℂ) ∈ closedBall (0 : ℂ) ((1 / 2) * 1) :=
      mem_closedBall_self (by norm_num)
    have hd : c * a ≤ ‖deriv f x‖ :=
      (mul_le_mul_of_nonneg_left hfa hc.le).trans ((h f 0 1 zero_lt_one hf 0 hz' x hx').1.1)
    have hg : g x ∈ disk (f x) (R * ‖deriv f x‖ / 4) := by
      apply mem_ball.mpr
      rw [dist_comm]
      exact (hfg x hx).trans_le (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hR.le) (by norm_num))
    obtain ⟨y, hy, he⟩ := quarter f x R hR hlocal hg
    exact ⟨y, hsub hy, he, (mem_ball.mp hy).trans_le (min_le_left _ _)⟩
  choose y hy using hx
  exact ⟨fun x => if hx : x ∈ halfDisk then y x hx else 0, fun x hx => by simpa [hx] using hy x hx⟩

private def CloseBranchesAt (ε r : ℝ) (A : ℕ) (S : Finset ℕ) (h : ℕ → ℂ → ℂ)
    (I D : ℕ) (J : ℂ → ℂ) : Prop :=
  I ∈ S ∧ I + D ∈ S ∧ 0 < D ∧
    (D : ℝ) / ((I : ℝ) - A) < ε ∧
    ∀ x ∈ halfDisk, J x ∈ unitDisk ∧ h I ((r : ℂ) * J x) = h (I + D) ((r : ℂ) * x) ∧
      dist (J x) x < ε

private theorem eventually_close_branches {l : Filter ℕ}
    {F : ℂ → ℂ} {τ : ℕ → ℂ ≃ᵃ[ℂ] ℂ} {r : ℕ → ℝ}
    {A L : ℕ → ℕ} {h : ℕ → ℕ → ℂ → ℂ} {S : ℕ → Finset ℕ} {ρ : ℕ → ℕ → ℝ}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hh : ∀ᶠ n in l, IsAffineInverseHistory F (τ n) (r n) (L n) (h n))
    (hS : ∀ᶠ n in l, ∀ j ∈ S n, j ≤ L n)
    (hscale : ∀ᶠ n in l, ∀ j ∈ S n,
      c * ρ n j ≤ r n * ‖deriv (h n j) 0‖ ∧ r n * ‖deriv (h n j) 0‖ ≤ C * ρ n j)
    (hm : ∀ η : ℝ, 0 < η → Tendsto
      (fun n => shortIntervalMultiplicity η (A n) (S n) (historyMark (h n)) (ρ n)) l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ I D J, CloseBranchesAt ε (r n) (A n) (S n) (h n) I D J := by
  classical
  obtain ⟨δ, hδ, hinv⟩ := small_inverse_displacement hc hε
  obtain ⟨N, hpair⟩ := close_in_marked_family (b := 2 * C) hc hδ
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  filter_upwards [hh, hS, hscale, (hm η hη).eventually_ge_atTop (N + 1)] with n hhn hSn hsc hn
  obtain ⟨u, z, s, hu, hs, hcard⟩ :=
    (shortIntervalMultiplicity_isGreatest η (A n) (S n) (historyMark (h n)) (ρ n)).1
  let T := shortIntervalCluster η (A n) (S n) (historyMark (h n)) (ρ n) u z s
  let f (j : ℕ) (x : ℂ) := (h n j ((r n : ℂ) * x) - z) / (s : ℂ)
  have hmem {j : ℕ} (hj : j ∈ T) :
      j ∈ S n ∧ u ≤ (j : ℝ) - A n ∧ (j : ℝ) - A n ≤ (1 + η) * u ∧
        ‖h n j 0 - z‖ ≤ 10 * s ∧ s ≤ ρ n j ∧ ρ n j ≤ 2 * s := by
    unfold T shortIntervalCluster Specs.YeChenExp.CHistoryDef.shortIntervalCluster at hj
    exact Finset.mem_filter.mp hj
  have hf (j : ℕ) (hj : j ∈ T) :
      UnivalentOn unitDisk (f j) ∧ ‖f j 0‖ ≤ 10 ∧
        c ≤ ‖deriv (f j) 0‖ ∧ ‖deriv (f j) 0‖ ≤ 2 * C := by
    obtain ⟨hjS, _, _, hmark, hlow, hhigh⟩ := hmem hj
    have hruniv := hhn.2.2.2.1.1 j (hSn j hjS)
    obtain ⟨hfuniv, hd⟩ := normalize_cluster_map (z := z) hhn.2.2.1 hs hruniv
    have hd' : ‖deriv (f j) 0‖ = r n * ‖deriv (h n j) 0‖ / s := hd
    obtain ⟨hsc₁, hsc₂⟩ := hsc j hjS
    refine ⟨hfuniv, ?_, ?_, ?_⟩
    · simpa [f, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using
        (div_le_iff₀ hs).mpr hmark
    · rw [hd']
      exact (le_div_iff₀ hs).mpr ((mul_le_mul_of_nonneg_left hlow hc.le).trans hsc₁)
    · rw [hd']
      apply (div_le_iff₀ hs).mpr
      calc
        r n * ‖deriv (h n j) 0‖ ≤ C * ρ n j := hsc₂
        _ ≤ C * (2 * s) := mul_le_mul_of_nonneg_left hhigh hC.le
        _ = 2 * C * s := by ring
  have hN : N < T.card := by
    change N + 1 ≤ T.card
    rw [show T.card = _ from hcard]
    exact hn
  obtain ⟨i, hi, j, hj, hij, hclose⟩ := hpair T f hN hf
  obtain ⟨J, hJ⟩ := hinv (f i) (f j) (hf i hi).1 (hf i hi).2.2.1 hclose
  have hsum : i + (j - i) = j := Nat.add_sub_of_le hij.le
  have hcast : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := Nat.cast_sub hij.le
  obtain ⟨hiS, hwin, _⟩ := hmem hi
  obtain ⟨hjS, _, hwin', _⟩ := hmem hj
  have hpos : 0 < (i : ℝ) - A n := by linarith
  refine ⟨i, j - i, J, hiS, (by simpa only [hsum] using hjS), Nat.sub_pos_of_lt hij, ?_, ?_⟩
  · have hbound : (j : ℝ) - i ≤ η * ((i : ℝ) - A n) := by
      have := mul_le_mul_of_nonneg_left hwin hη.le
      linarith
    rw [hcast]
    exact ((div_le_iff₀ hpos).mpr hbound).trans_lt (by dsimp [η]; linarith)
  · intro x hx
    obtain ⟨hxJ, he, hd⟩ := hJ x hx
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have he' : h n i ((r n : ℂ) * J x) = h n j ((r n : ℂ) * x) := by
      have hz := (div_left_inj' hs').mp he
      simpa [f] using congrArg (· + z) hz
    exact ⟨hxJ, by simpa only [hsum] using he', hd⟩

theorem closeHistoryBranches : Specs.YeChenExp.CCluster.closeHistoryBranches_type := by
  classical
  intro l hl F τ r A L h S ρ hh hS ⟨c, C, hc, hC, hscale⟩ hm
  let tol (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let P (n k : ℕ) := ∃ I D J, CloseBranchesAt (tol k) (r n) (A n) (S n) (h n) I D J
  have htol (k : ℕ) : 0 < tol k := by dsimp [tol]; positivity
  have hP (k : ℕ) : ∀ᶠ n in l, P n k :=
    eventually_close_branches hc hC hh
      (hS.mono fun _ hn j hj => (hn j hj).2.1) hscale hm (htol k)
  let k (n : ℕ) := Nat.findGreatest (P n) n
  have hPk : ∀ᶠ n in l, P n (k n) :=
    (hP 0).mono fun _ hn => Nat.findGreatest_spec (Nat.zero_le _) hn
  have hk (m : ℕ) : ∀ᶠ n in l, m ≤ k n := by
    filter_upwards [hP m, hl (eventually_ge_atTop m)] with n hn hmn
    exact Nat.le_findGreatest hmn hn
  have hw (n : ℕ) : ∃ I D J, P n (k n) →
      CloseBranchesAt (tol (k n)) (r n) (A n) (S n) (h n) I D J := by
    by_cases hp : P n (k n)
    · obtain ⟨I, D, J, hgood⟩ := hp
      exact ⟨I, D, J, fun _ => hgood⟩
    · exact ⟨0, 0, id, fun h => (hp h).elim⟩
  choose I D J hW using hw
  have hgood : ∀ᶠ n in l, CloseBranchesAt (tol (k n)) (r n) (A n) (S n) (h n)
      (I n) (D n) (J n) := hPk.mono hW
  have hsmall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, tol (k n) < ε := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [hk m] with n hn
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr hn) le_rfl)) hm
  refine ⟨I, D, J, hgood.mono ?_, Metric.tendsto_nhds.mpr ?_, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · rintro n ⟨hi, hj, hd, _, hJ⟩
    exact ⟨hi, hj, hd, fun x hx => ⟨(hJ x hx).1, (hJ x hx).2.1⟩⟩
  · intro ε hε
    filter_upwards [hgood, hsmall hε, hS] with n hn hs hSn
    have hAi : (A n : ℝ) < I n := by exact_mod_cast (hSn (I n) hn.1).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hAi.le))]
    exact hn.2.2.2.1.trans hs
  · intro ε hε
    filter_upwards [hgood, hsmall hε] with n hn hs x hx
    rw [id, dist_comm]
    exact (hn.2.2.2.2 x hx).2.2.trans hs

end YeChenExp
