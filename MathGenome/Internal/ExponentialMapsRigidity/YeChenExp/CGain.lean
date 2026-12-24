import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CGain
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRestrict
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function D12Complex
open scoped BigOperators Topology

namespace YeChenExp

open Specs.YeChenExp.CGain
open private H_zero X_hasDerivAt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLoss
open private planeGreen_swap_domain from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRestrict
open private f_lagPoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep

theorem height_restriction : height_restriction_type := cost_of_restriction_zero

private theorem loss_difference (M : ℝ) :
    ∃ c > 0, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ M →
      c * (X v - X u) ≤ H v - H u := by
  let N := max M 0
  obtain ⟨c, hc, hlower⟩ := H_deriv_X_pos_on N (le_max_right _ _)
  obtain ⟨d, C, hd, hC, hquad⟩ := H_quadratic_on N (le_max_right _ _)
  have hcont : ContinuousOn H (Icc 0 N) := by
    intro t ht
    by_cases hz : t = 0
    · subst t
      rw [ContinuousWithinAt, H_zero]
      have hlim : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝[ Icc 0 N ] 0) (𝓝 0) := by
        have h : ContinuousWithinAt (fun t : ℝ => C * t ^ 2) (Icc 0 N) 0 :=
          (continuous_const.mul (continuous_id.pow 2)).continuousWithinAt
        change Tendsto (fun t : ℝ => C * t ^ 2) (𝓝[ Icc 0 N ] 0) (𝓝 (C * (0 : ℝ) ^ 2)) at h
        simpa using h
      have hmem : ∀ᶠ t in 𝓝[ Icc (0 : ℝ) N ] 0, t ∈ Icc 0 N := self_mem_nhdsWithin
      apply squeeze_zero' _ _ hlim
      · exact hmem.mono fun t ht => (mul_nonneg hd.le (sq_nonneg t)).trans (hquad t ht).1
      · exact hmem.mono fun t ht => (hquad t ht).2
    · exact ((H_hasDerivAt_pos t (lt_of_le_of_ne ht.1 (Ne.symm hz))).1.continuousAt).continuousWithinAt
  let g := fun t => H t - c * X t
  have hg (t : ℝ) (ht : t ∈ interior (Icc 0 N)) :
      HasDerivAt g (deriv H t - c * deriv X t) t := by
    rw [interior_Icc] at ht
    exact (H_hasDerivAt_pos t ht.1).1.differentiableAt.hasDerivAt.sub
      ((X_hasDerivAt t).differentiableAt.hasDerivAt.const_mul c)
  have hm : MonotoneOn g (Icc 0 N) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact hcont.sub (continuousOn_const.mul
        ((Real.continuous_sinh.comp (continuous_id.div_const 2)).pow 2).continuousOn)
    · exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg t ht).deriv]
      rw [interior_Icc] at ht
      have h := hlower t ⟨ht.1.le, ht.2.le⟩
      rw [ite_eq_right ht.1.ne'] at h
      have hp : 0 < deriv X t := by
        rw [(X_hasDerivAt t).deriv]
        exact half_pos (Real.sinh_pos_iff.mpr ht.1)
      exact sub_nonneg.mpr ((le_div_iff₀ hp).mp h)
  refine ⟨c, hc, fun u v hu huv hv => ?_⟩
  have h := hm ⟨hu, huv.trans (hv.trans (le_max_left _ _))⟩
    ⟨hu.trans huv, hv.trans (le_max_left _ _)⟩ huv
  dsimp [g] at h
  linarith

private theorem quarter_sq_le_X {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 4 ≤ X t := by
  have ht' : 0 ≤ t / 2 := by positivity
  have hs := Real.self_le_sinh_iff.mpr ht'
  have hsq := pow_le_pow_left₀ ht' hs 2
  dsimp [X, Specs.YeChenExp.CLossDef.X]
  nlinarith only [hsq]

private theorem step_B_pos {t : ℝ} (ht : 0 ≤ t) : 0 < B t := by
  by_cases hz : t = 0
  · simp [B, Specs.YeChenExp.CLossDef.B, hz]
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    simpa [B, Specs.YeChenExp.CLossDef.B, hz] using div_pos hp (Real.sinh_pos_iff.mpr hp)

private theorem radius_ratio_bounds {V U : Set ℂ} {z : ℂ}
    (hVo : IsOpen V) (hVs : IsSimplyConnected V) (hVp : V ≠ univ)
    (hUo : IsOpen U) (hUs : IsSimplyConnected U) (hUp : U ≠ univ)
    (hVU : V ⊆ U) (hz : z ∈ V) :
    0 < conformalRadius V z / conformalRadius U z ∧
      conformalRadius V z / conformalRadius U z ≤ 1 := by
  have hV := isRiemannComponent_of_domain hVo hVs hVp hz
  have hU := isRiemannComponent_of_domain hUo hUs hUp (hVU hz)
  have hVeq := hVs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz
  have hUeq := hUs.isPathConnected.isConnected.isPreconnected.connectedComponentIn (hVU hz)
  have hle := conformalRadius_comp_le (f := id) hV hU
    (by rw [hVeq]; exact ⟨hVo, fun _ _ => differentiableAt_id⟩)
    (by simpa only [id_eq, hVeq, hUeq] using (show MapsTo id V U from hVU))
  have hUpos := conformalRadius_pos hU
  refine ⟨div_pos (conformalRadius_pos hV) hUpos, (div_le_one hUpos).mpr ?_⟩
  simpa using hle

private theorem compare_marked_heights {V U : Set ℂ} {z : ℂ}
    (hVo : IsOpen V) (hVs : IsSimplyConnected V) (hVp : V ≠ univ)
    (hUo : IsOpen U) (hUs : IsSimplyConnected U) (hUp : U ≠ univ)
    (hVU : V ⊆ U) (hz : z ∈ V) :
    planeGreen V 0 z ≤ planeGreen U 0 z := by
  rw [planeGreen_swap_domain hVo hVs hVp hz, planeGreen_swap_domain hUo hUs hUp (hVU hz)]
  exact planeGreen_mono (isRiemannComponent_of_domain hVo hVs hVp hz)
    (isRiemannComponent_of_domain hUo hUs hUp (hVU hz)) hVU

private theorem marked_step_factor {W V : Set ℂ} {F : ℂ → ℂ} {w : ℂ}
    (hWs : IsSimplyConnected W) (hWp : W ≠ univ)
    (hVo : IsOpen V) (hVs : IsSimplyConnected V) (hVp : V ≠ univ)
    (hw : w ∈ W) (hstep : IsStep W V F) :
    F w ≠ 0 ∧
      ‖deriv F w‖ * conformalRadius W w / conformalRadius V (F w) =
        B (planeGreen V 0 (F w)) := by
  by_cases h0 : 0 ∈ V
  · have hcov := hstep.2 h0
    obtain ⟨maps, _, _⟩ := hcov.2.2.1
    have hm := maps hw
    exact ⟨fun he => hm.2 (by simp [he]),
      (puncturedStep_factor hWs hWp hVs hVp hVo hw h0 hcov).2⟩
  · obtain ⟨g, hg⟩ := hstep.1 h0
    exact ⟨fun he => h0 (he ▸ hg.2.2.1 hw),
      (conformalStep_factor hWs hWp hVs hVp hw h0 hg).2⟩

theorem radius_gain_step : radius_gain_step_type := by
  intro M
  obtain ⟨c, hc, hloss⟩ := loss_difference M
  refine ⟨c / 4, by positivity, ?_⟩
  intro W W' V U F w hWo hWs hWp hW'o hW's hW'p hVo hVs hVp hUo hUs hUp
    hWW hVU hw hz hi ho
  let u := planeGreen V 0 (F w)
  let v := planeGreen U 0 (F w)
  let s := conformalRadius V (F w) / conformalRadius U (F w)
  let s' := conformalRadius W w / conformalRadius W' w
  change Real.log (s' / s) = H v - H u ∧
    (v ≤ M → s' - s ≥ (c / 4) * (1 - s) * u ^ 2)
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  have huv : u ≤ v := compare_marked_heights hVo hVs hVp hUo hUs hUp hVU hz
  have hBu := step_B_pos hu
  have hBv := step_B_pos (hu.trans huv)
  obtain ⟨hs, hs₁⟩ := radius_ratio_bounds hVo hVs hVp hUo hUs hUp hVU hz
  have hs' := (radius_ratio_bounds hWo hWs hWp hW'o hW's hW'p hWW hw).1
  obtain ⟨hne, hin⟩ := marked_step_factor hWs hWp hVo hVs hVp hw hi
  obtain ⟨_, hout⟩ := marked_step_factor hW's hW'p hUo hUs hUp (hWW hw) ho
  have rV := conformalRadius_pos (isRiemannComponent_of_domain hVo hVs hVp hz)
  have rU := conformalRadius_pos (isRiemannComponent_of_domain hUo hUs hUp (hVU hz))
  have rW' := conformalRadius_pos (isRiemannComponent_of_domain hW'o hW's hW'p (hWW hw))
  have hin' := (div_eq_iff rV.ne').mp hin
  have hout' := (div_eq_iff rU.ne').mp hout
  have hratio : s' / s = B u / B v := by
    dsimp only [s, s']
    field_simp [rV.ne', rU.ne', rW'.ne', hBv.ne']
    linear_combination
      conformalRadius W' w * hin' - conformalRadius W w * hout'
  have hlog : Real.log (s' / s) = H v - H u := by
    rw [hratio, Real.log_div hBu.ne' hBv.ne']
    change Real.log (B u) - Real.log (B v) = -Real.log (B v) - (-Real.log (B u))
    ring
  refine ⟨hlog, fun hv => ?_⟩
  have hx : X u ≤ s * X v := height_restriction hVo hVs hVp hUo hUs hUp hVU hz hne
  have hmul : (1 - s) * X u ≤ s * (X v - X u) := by linarith only [hx]
  have hX := quarter_sq_le_X hu
  have hdef : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
  have hexp := Real.add_one_le_exp (Real.log (s' / s))
  rw [Real.exp_log (div_pos hs' hs), hlog] at hexp
  have hmain := (le_div_iff₀ hs).mp hexp
  calc
    (c / 4) * (1 - s) * u ^ 2 = c * ((1 - s) * (u ^ 2 / 4)) := by ring
    _ ≤ c * ((1 - s) * X u) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hX hdef) hc.le
    _ ≤ c * (s * (X v - X u)) := mul_le_mul_of_nonneg_left hmul hc.le
    _ = s * (c * (X v - X u)) := by ring
    _ ≤ s * (H v - H u) := mul_le_mul_of_nonneg_left (hloss u v hu huv hv) hs.le
    _ ≤ s' - s := by linarith only [hmain]

private theorem lag_piece_data {c x : ℂ} {Γ : Set ℂ} {q m j : ℕ}
    (hΓ : PuzzleBoundary c Γ) (ha : PuzzleAdmissible c Γ x q m) (hj : j ≤ q) :
    let V := lagPiece c Γ x q m j
    IsOpen V ∧ IsSimplyConnected V ∧ V ≠ univ ∧ lagPoint c x q j ∈ V := by
  obtain ⟨hdom, hs, hp⟩ := puzzlePiece_domain hΓ (ha j hj)
  exact ⟨hdom.2.1, hs, hp, mem_connectedComponentIn (ha j hj)⟩

private theorem lag_piece_inclusion {c x : ℂ} {Γ : Set ℂ} {q m n j : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hm : PuzzleAdmissible c Γ x q m)
    (hn : PuzzleAdmissible c Γ x q n) (hmn : m ≤ n) (hj : j ≤ q) :
    lagPiece c Γ x q n j ⊆ lagPiece c Γ x q m j :=
  puzzlePiece_nested hΓ (Nat.add_le_add_right hmn j)
    ⟨lagPoint c x q j, mem_connectedComponentIn (hn j hj), mem_connectedComponentIn (hm j hj)⟩

private theorem lag_cover_step {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    (hΓ : PuzzleBoundary c Γ) (ha : PuzzleAdmissible c Γ x q m) (hi : i < q) :
    IsStep (lagPiece c Γ x q m (i + 1)) (lagPiece c Γ x q m i) (f c) := by
  have h := puzzlePiece_step (n := m + i) (z := lagPoint c x q (i + 1)) hΓ
    (by simpa only [Nat.add_assoc] using ha (i + 1) hi)
  dsimp only at h
  have hmark : Specs.YeChenExp.Exp.f c (lagPoint c x q (i + 1)) = lagPoint c x q i :=
    f_lagPoint hi
  rw [hmark, Nat.add_assoc] at h
  exact ⟨h.1, fun h0 => (h.2 h0).2.2⟩

theorem puzzle_radius_gain_step : puzzle_radius_gain_step_type := by
  intro M
  obtain ⟨k, hk, hgain⟩ := radius_gain_step M
  refine ⟨k, hk, ?_⟩
  intro c Γ x q m n i hΓ hm hn hmn hi
  change f c (lagPoint c x q (i + 1)) = lagPoint c x q i ∧
    Real.log ((lagRadius c Γ x q n (i + 1) / lagRadius c Γ x q m (i + 1)) /
      (lagRadius c Γ x q n i / lagRadius c Γ x q m i)) =
      H (lagHeight c Γ x q m i).toReal - H (lagHeight c Γ x q n i).toReal ∧ _
  have hmark := f_lagPoint (c := c) (x := x) hi
  obtain ⟨hWo, hWs, hWp, hw⟩ := lag_piece_data hΓ hn hi
  obtain ⟨hW'o, hW's, hW'p, _⟩ := lag_piece_data hΓ hm hi
  obtain ⟨hVo, hVs, hVp, hz⟩ := lag_piece_data hΓ hn hi.le
  obtain ⟨hUo, hUs, hUp, _⟩ := lag_piece_data hΓ hm hi.le
  have h := hgain hWo hWs hWp hW'o hW's hW'p hVo hVs hVp hUo hUs hUp
    (lag_piece_inclusion hΓ hm hn hmn hi) (lag_piece_inclusion hΓ hm hn hmn hi.le)
    hw (hmark.symm ▸ hz) (lag_cover_step hΓ hn hi) (lag_cover_step hΓ hm hi)
  dsimp only at h
  rw [hmark] at h
  exact ⟨hmark, h⟩

theorem radius_gain_accumulate : radius_gain_accumulate_type := by
  intro s u a b k hab hk hsa hs hgain
  dsimp only
  have hdef (j : ℕ) (hj : a ≤ j) (hjb : j ≤ b) : 0 ≤ 1 - s j :=
    sub_nonneg.mpr (hs j (Finset.mem_Icc.mpr ⟨hj, hjb⟩))
  have hbound : ∀ j, a ≤ j → j ≤ b →
      1 - s j ≤ (1 - s a) * Real.exp (-k * ∑ i ∈ Finset.Ico a j, u i ^ 2) := by
    intro j haj
    induction j, haj using Nat.le_induction with
    | base => simp
    | succ j haj ih =>
      intro hjb
      have hj := Nat.le_of_succ_le hjb
      have h := hgain j (Finset.mem_Ico.mpr ⟨haj, Nat.lt_of_succ_le hjb⟩)
      have hexp := Real.add_one_le_exp (-k * u j ^ 2)
      calc
        1 - s (j + 1) ≤ (1 - s j) * (1 - k * u j ^ 2) := by linarith only [h]
        _ ≤ (1 - s j) * Real.exp (-k * u j ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hexp]) (hdef j haj hj)
        _ ≤ ((1 - s a) * Real.exp (-k * ∑ i ∈ Finset.Ico a j, u i ^ 2)) *
            Real.exp (-k * u j ^ 2) :=
          mul_le_mul_of_nonneg_right (ih hj) (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add, Finset.sum_Ico_succ_top haj, mul_add]
  have hb := hbound b hab le_rfl
  refine ⟨hb, fun E hE henergy => ⟨?_, ?_⟩⟩
  · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith only [hk, hE]))
  · have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left henergy (neg_nonpos.mpr hk.le))
    have h' := mul_le_mul_of_nonneg_right (show 1 - s a ≤ 1 by linarith) (Real.exp_pos (-k * ∑ i ∈ Finset.Ico a b, u i ^ 2)).le
    rw [one_mul] at h'
    linarith only [hb, h, h']

theorem puzzle_radius_gain_accumulate : puzzle_radius_gain_accumulate_type := by
  intro M
  obtain ⟨k, hk, hstep⟩ := puzzle_radius_gain_step M
  refine ⟨k, hk, ?_⟩
  intro c Γ x q m n a b hΓ hm hn hmn hab hb hv
  have hs (j : ℕ) (hj : j ≤ q) :
      0 < lagRadius c Γ x q n j / lagRadius c Γ x q m j ∧
      lagRadius c Γ x q n j / lagRadius c Γ x q m j ≤ 1 := by
    obtain ⟨hVo, hVs, hVp, hz⟩ := lag_piece_data hΓ hn hj
    obtain ⟨hUo, hUs, hUp, _⟩ := lag_piece_data hΓ hm hj
    exact radius_ratio_bounds hVo hVs hVp hUo hUs hUp (lag_piece_inclusion hΓ hm hn hmn hj) hz
  exact radius_gain_accumulate
    (s := fun j => lagRadius c Γ x q n j / lagRadius c Γ x q m j)
    (u := fun j => (lagHeight c Γ x q n j).toReal)
    hab hk (hs a (hab.trans hb)).1.le
    (fun j hj => (hs j ((Finset.mem_Icc.mp hj).2.trans hb)).2)
    (fun j hj => (hstep hΓ hm hn hmn ((Finset.mem_Ico.mp hj).2.trans_le hb)).2.2 (hv j hj))

theorem radius_gain_tendsto_one : radius_gain_tendsto_one_type := by
  intro ι l initial terminal energy k hk henergy hbound
  have hexp : Tendsto (fun i => Real.exp (-k * energy i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (henergy.const_mul_atTop_of_neg (neg_neg_of_pos hk))
  have hlower : Tendsto (fun i => 1 - Real.exp (-k * energy i)) l (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  apply hlower.squeeze' tendsto_const_nhds
  · filter_upwards [hbound] with i hi
    have h := mul_le_mul_of_nonneg_right
      (show 1 - initial i ≤ 1 by linarith only [hi.1])
      (Real.exp_pos (-k * energy i)).le
    rw [one_mul] at h
    linarith only [hi.2.2, h]
  · exact hbound.mono fun _ hi => hi.2.1

end YeChenExp
