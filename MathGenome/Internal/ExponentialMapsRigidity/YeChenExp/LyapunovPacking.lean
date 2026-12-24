import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LyapunovPacking
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LyapunovDisks
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section

open Function Set Metric

namespace YeChenExp

local notation "orbit" => Specs.YeChenExp.Exp.a
local notation "exponential" => Specs.YeChenExp.Exp.f

abbrev lyapunovCountedIndices := Specs.YeChenExp.LyapunovPacking.lyapunovCountedIndices
abbrev lyapunovShellIndices := Specs.YeChenExp.LyapunovPacking.lyapunovShellIndices

theorem mem_lyapunovCountedIndices {r : ℕ → ℝ} {q : ℝ} {lo hi i : ℕ} :
    i ∈ lyapunovCountedIndices r q lo hi ↔ lo ≤ i ∧ i < hi ∧ r i / r (i + 1) ≤ q := by
  classical
  simp [Specs.YeChenExp.LyapunovPacking.lyapunovCountedIndices, and_assoc]

theorem mem_lyapunovShellIndices {c : ℂ} {n : ℕ} {r : ℕ → ℝ} {q s : ℝ} {i : ℕ} :
    i ∈ lyapunovShellIndices c n r q s ↔
      i < n ∧ r i / r (i + 1) ≤ q ∧ s ≤ ‖orbit c (i + 1)‖ ∧ ‖orbit c (i + 1)‖ < 2 * s := by
  classical
  simp [Specs.YeChenExp.LyapunovPacking.lyapunovShellIndices, mem_lyapunovCountedIndices, and_assoc]

private theorem radius_ratio_le_pow {c n r h} (H : IsLyapunovDiskChain c n r h)
    {q : ℝ} (hq : 0 ≤ q) {j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    r j / r k ≤ q ^ (lyapunovCountedIndices r q j k).card := by
  classical
  induction hjk with
  | refl => simp [Specs.YeChenExp.LyapunovPacking.lyapunovCountedIndices,
      (H.radius_pos j hkn).ne']
  | @step k hjk ih =>
    have hk : k ≤ n := by omega
    have hrk := H.radius_pos k hk
    have hrs := H.radius_pos (k + 1) hkn
    have hfactor : r j / r (k + 1) = (r j / r k) * (r k / r (k + 1)) := by
      field_simp
    have hmono : r k / r (k + 1) ≤ 1 :=
      (div_le_one hrs).mpr (lyapunovDiskChain_radius_mono H hk hkn (Nat.le_succ k))
    have hrec := ih hk
    rw [hfactor]
    have hinsert : Finset.Ico j (k + 1) = insert k (Finset.Ico j k) :=
      Nat.Ico_succ_right_eq_insert_Ico hjk
    by_cases hqk : r k / r (k + 1) ≤ q
    · have hknot : k ∉ lyapunovCountedIndices r q j k := by simp [mem_lyapunovCountedIndices]
      have hcount : lyapunovCountedIndices r q j (k + 1) =
          insert k (lyapunovCountedIndices r q j k) := by
        simp [Specs.YeChenExp.LyapunovPacking.lyapunovCountedIndices, hinsert, Finset.filter_insert, hqk]
      rw [hcount, Finset.card_insert_of_notMem hknot, pow_succ]
      exact mul_le_mul hrec hqk (div_nonneg hrk.le hrs.le) (pow_nonneg hq _)
    · have hcount : lyapunovCountedIndices r q j (k + 1) =
          lyapunovCountedIndices r q j k := by
        simp [Specs.YeChenExp.LyapunovPacking.lyapunovCountedIndices, hinsert, Finset.filter_insert, hqk]
      rw [hcount]
      calc
        _ ≤ q ^ (lyapunovCountedIndices r q j k).card * 1 :=
          mul_le_mul hrec hmono (div_nonneg hrk.le hrs.le) (pow_nonneg hq _)
        _ = _ := mul_one _

theorem lyapunovDiskChain_shell_image :
    Specs.YeChenExp.LyapunovPacking.lyapunovDiskChain_shell_image_type := by
  intro c n r h H q s hq hq1 hs j k hj hk hjk m y hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨_, hjq, _, _⟩ := mem_lyapunovShellIndices.mp hj
  obtain ⟨hkn, hkq, _, hks⟩ := mem_lyapunovShellIndices.mp hk
  have hk' : k + 1 ≤ n := by omega
  have hj' : j + 1 ≤ n := by omega
  have hrk := H.radius_pos k hkn.le
  have hmono : ∀ {i l : ℕ}, i ≤ l → l ≤ n → r i ≤ r l := fun hil hln =>
    lyapunovDiskChain_radius_mono H (hil.trans hln) hln hil
  have heq := lyapunovDiskChain_iterate H (j + 1) (k + 1) (by omega) hk'
    (ball_subset_ball (hmono (Nat.le_succ _) hj') hz)
  change (Specs.YeChenExp.Exp.f c)^[k + 1 - (j + 1)] (h (j + 1) z) = h (k + 1) z at heq
  rw [Nat.add_sub_add_right] at heq
  rw [mem_ball, heq]
  let x := orbit c n
  let t := dist z x / r k
  let p := q ^ m
  have hm : 0 < m := Finset.card_pos.mpr ⟨j, mem_lyapunovCountedIndices.mpr ⟨le_rfl, hjk, hjq⟩⟩
  have hp : p < 1 := pow_lt_one₀ hq.le hq1 hm.ne'
  have hp0 : 0 < p := pow_pos hq _
  have ht0 : 0 ≤ t := div_nonneg dist_nonneg hrk.le
  have ht : t < p :=
    ((div_lt_div_iff_of_pos_right hrk).mpr (mem_ball.mp hz)).trans_le
      (radius_ratio_le_pow H hq.le hjk.le hkn.le)
  have hu : UnivalentOn (ball x (r k)) (h (k + 1)) := by
    refine ⟨⟨isOpen_ball, fun w hw => (H.univalent (k + 1) hk').1.2 w
      (ball_subset_ball (hmono (Nat.le_succ _) hk') hw)⟩, ?_⟩
    exact (H.univalent (k + 1) hk').2.mono (ball_subset_ball (hmono (Nat.le_succ _) hk'))
  have hz' : z ∈ ball x (r k) := ball_subset_ball (hmono hjk.le hkn.le) hz
  have hR := (lyapunovDiskChain_counted_step c.property H k hkn q hq hq1 hkq).2.2.1
  have hR' : r k * ‖deriv (h (k + 1)) x‖ ≤ 4 * ‖orbit c (k + 1)‖ := by
    have hrs := H.radius_pos (k + 1) hk'
    change r (k + 1) * ‖deriv (h (k + 1)) x‖ * (r k / r (k + 1)) ≤ _ at hR
    have hcancel : r (k + 1) * ‖deriv (h (k + 1)) x‖ * (r k / r (k + 1)) =
        r k * ‖deriv (h (k + 1)) x‖ := by
      field_simp
    rwa [hcancel] at hR
  have hnum : r k * ‖deriv (h (k + 1)) x‖ * t < 8 * s * p := by
    calc
      _ ≤ (4 * ‖orbit c (k + 1)‖) * t := mul_le_mul_of_nonneg_right hR' ht0
      _ ≤ (4 * ‖orbit c (k + 1)‖) * p := mul_le_mul_of_nonneg_left ht.le (by positivity)
      _ < _ := mul_lt_mul_of_pos_right (by linarith) hp0
  have hden : (1 - p)^2 ≤ (1 - t)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hcen : h (k + 1) x = orbit c (k + 1) := H.center (k + 1) hk'
  rw [dist_eq_norm, ← hcen]
  have hpt : 0 < 1 - t := sub_pos.mpr (ht.trans hp)
  have hpp : 0 < 1 - p := sub_pos.mpr hp
  exact (koebe_growth_upper_on_ball hrk hu hz').trans_lt
    ((div_lt_div_of_pos_right hnum (sq_pos_of_pos hpt)).trans_le
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpp) hden))

theorem lyapunovDiskChain_shell_separation :
    Specs.YeChenExp.LyapunovPacking.lyapunovDiskChain_shell_separation_type := by
  intro q hq hq1
  let cq := (1 - q)^2 / 4
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  have hcq : 0 < cq := by dsimp [cq]; positivity
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (show 0 < cq / 128 by positivity)) hq1
  refine ⟨M + 1, Nat.succ_pos _, ?_⟩
  intro c n r h hc H s hs j k hj hk hjk hm
  change cq * s / 2 ≤ dist (orbit c (j + 1)) (orbit c (k + 1))
  by_contra! hnear
  let m := (lyapunovCountedIndices r q j k).card
  let p := q ^ m
  have hp : p < min (1 / 2) (cq / 128) :=
    (pow_le_pow_of_le_one hq.le hq1.le (show M ≤ m from (Nat.le_succ _).trans hm)).trans_lt hM
  have hhalf : p < 1 / 2 := hp.trans_le (min_le_left _ _)
  have hsmall : p < cq / 128 := hp.trans_le (min_le_right _ _)
  have hp0 : 0 ≤ p := pow_nonneg hq.le _
  have hden : (1 / 2 : ℝ)^2 ≤ (1 - p)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hrad : 8 * s * p / (1 - p)^2 < cq * s / 4 := by
    calc
      _ ≤ 8 * s * p / (1 / 2 : ℝ)^2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 32 * s * p := by ring
      _ < _ := by nlinarith [mul_pos hs (sub_pos.mpr hsmall)]
  let ρ := 3 * cq * s / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hj' := mem_lyapunovShellIndices.mp hj
  have hinner := (lyapunovDiskChain_counted_step c.property H j hj'.1 q hq hq1 hj'.2.1).2.2.2
  have hclosed : closedBall (orbit c (j + 1)) ρ ⊆ h (j + 1) '' ball (orbit c n) (r j) := by
    intro z hz
    apply hinner
    change dist z (orbit c (j + 1)) < cq * ‖orbit c (j + 1)‖
    calc
      _ ≤ ρ := mem_closedBall.mp hz
      _ < cq * s := by dsimp [ρ]; nlinarith [mul_pos hcq hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left hj'.2.2.1 hcq.le
  apply no_trapping_closedBall hc (show 0 < k - j by omega) hρ
  intro z hz
  have hmem := lyapunovDiskChain_shell_image H hq hq1 hs hj hk hjk (hclosed hz)
  have hdist : dist ((exponential c)^[k - j] z) (orbit c (k + 1)) < cq * s / 4 :=
    (mem_ball.mp hmem).trans hrad
  apply mem_ball.mpr
  calc
    _ ≤ dist ((exponential c)^[k - j] z) (orbit c (k + 1)) + dist (orbit c (k + 1)) (orbit c (j + 1)) :=
      dist_triangle _ _ _
    _ < ρ := by rw [dist_comm (orbit c (k + 1))]; dsimp [ρ]; linarith

theorem lyapunovDiskChain_shell_card :
    Specs.YeChenExp.LyapunovPacking.lyapunovDiskChain_shell_card_type := by
  classical
  intro q hq hq1
  obtain ⟨M, hM, hsep⟩ := lyapunovDiskChain_shell_separation hq hq1
  let cq := (1 - q)^2 / 4
  let ε := cq / 4
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  have hε : 0 < ε := by dsimp [ε, cq]; positivity
  have hcompact : IsCompact (closedBall (0 : ℂ) 2) := isCompact_closedBall _ _
  obtain ⟨T, hT, hcover⟩ := totallyBounded_iff.mp hcompact.totallyBounded ε hε
  refine ⟨M * hT.toFinset.card, ?_⟩
  intro c n r h hc H s hs
  -- Cover the normalized centers by finitely many balls of diameter at most cq / 2.
  let S := lyapunovShellIndices c n r q s
  let u : ℕ → ℂ := fun j => orbit c (j + 1) / (s : ℂ)
  have hcover' : ∀ j ∈ S, ∃ w ∈ T, u j ∈ ball w ε := by
    intro j hj
    have hj' := (mem_lyapunovShellIndices.mp hj).2.2.2
    have hu : u j ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff]
      simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      exact (div_le_iff₀ hs).mpr (by linarith)
    simpa only [mem_iUnion, exists_prop] using hcover hu
  let label (j : ℕ) : ℂ := if hj : j ∈ S then (hcover' j hj).choose else 0
  have hlabel : ∀ j ∈ S, label j ∈ T ∧ u j ∈ ball (label j) ε := by
    intro j hj
    simpa only [label, dite_eq_left hj] using (hcover' j hj).choose_spec
  apply Finset.card_le_mul_card_image_of_maps_to (f := label) (t := hT.toFinset)
    (fun j hj => hT.mem_toFinset.mpr (hlabel j hj).1) M
  intro w _
  let A := S.filter fun j => label j = w
  change A.card ≤ M
  rcases A.eq_empty_or_nonempty with hempty | hA
  · simp [hempty]
  -- Every index of this fiber except its maximum contributes to the count in [j,k).
  let j := A.min' hA
  let k := A.max' hA
  have hjA : j ∈ A := A.min'_mem hA
  have hkA : k ∈ A := A.max'_mem hA
  obtain ⟨hj, hjw⟩ := Finset.mem_filter.mp hjA
  obtain ⟨hk, hkw⟩ := Finset.mem_filter.mp hkA
  by_contra! hcard
  have hjk : j < k := by
    have hle : j ≤ k := A.min'_le k hkA
    by_contra! hkj
    have heq : j = k := le_antisymm hle hkj
    have hsingle : A ⊆ {k} := by
      intro i hi
      have hli : j ≤ i := A.min'_le i hi
      have hui : i ≤ k := A.le_max' i hi
      exact Finset.mem_singleton.mpr (by omega)
    have hbound := Finset.card_le_card hsingle
    rw [Finset.card_singleton] at hbound
    omega
  have hdel : A.erase k ⊆ lyapunovCountedIndices r q j k := by
    intro i hi
    obtain ⟨hik, hiA⟩ := Finset.mem_erase.mp hi
    have hil : j ≤ i := A.min'_le i hiA
    have hiu : i ≤ k := A.le_max' i hiA
    exact mem_lyapunovCountedIndices.mpr ⟨hil, lt_of_le_of_ne hiu hik,
      (mem_lyapunovShellIndices.mp (Finset.mem_filter.mp hiA).1).2.1⟩
  have hMcard : M ≤ (lyapunovCountedIndices r q j k).card := by
    have hdel' := Finset.card_le_card hdel
    rw [Finset.card_erase_of_mem hkA] at hdel'
    omega
  have hfar := hsep hc H hs hj hk hjk hMcard
  have hdj : dist (u j) w < ε := by simpa only [hjw] using mem_ball.mp (hlabel j hj).2
  have hdk : dist (u k) w < ε := by simpa only [hkw] using mem_ball.mp (hlabel k hk).2
  have hnear : dist (u j) (u k) < cq / 2 := by
    calc
      _ ≤ dist (u j) w + dist w (u k) := dist_triangle _ _ _
      _ < ε + ε := add_lt_add hdj (by rwa [dist_comm])
      _ = cq / 2 := by dsimp [ε]; ring
  have hscale : dist (u j) (u k) = dist (orbit c (j + 1)) (orbit c (k + 1)) / s := by
    simp only [u, dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
  rw [hscale, div_lt_iff₀ hs] at hnear
  change cq * s / 2 ≤ dist (orbit c (j + 1)) (orbit c (k + 1)) at hfar
  linarith

end YeChenExp
