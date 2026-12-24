import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar

noncomputable section

open Function Set
open scoped unitInterval

namespace YeChenExp.MarkedLog

abbrev IsMarkedInverseBranch := Specs.YeChenExp.MarkedLog.IsMarkedInverseBranch

theorem iterate_lifts_eqOn : Specs.YeChenExp.MarkedLog.iterate_lifts_eqOn_type := by
  intro X _ c hc k
  have hf : Continuous (f c) := (continuous_const.mul Complex.continuous_exp)
  induction k with
  | zero =>
      intro U w g h hU hw hg hh he hmark
      simpa only [iterate_zero, id_comp] using he
  | succ k ih =>
      intro U w g h hU hw hg hh hproj hmark
      have he : EqOn (f c ∘ g) (f c ∘ h) U := ih hU hw
        (hf.comp_continuousOn hg) (hf.comp_continuousOn hh)
        (fun t ht => by
          have he := hproj ht
          change (f c)^[k + 1] (g t) = (f c)^[k + 1] (h t) at he
          change (f c)^[k] (f c (g t)) = (f c)^[k] (f c (h t))
          simpa only [iterate_succ_apply] using he)
        (congrArg (f c) hmark)
      exact Cover.lift_unique (f_universal_cover hc).1 hU
        hg (mapsTo_univ _ _) hh (mapsTo_univ _ _) he (fun _ _ => rfl) hw hmark

theorem inverseContinuation_unique :
    Specs.YeChenExp.MarkedLog.inverseContinuation_unique_type := by
  intro c hc k w z γ g h hg hh hγg hγh hmark
  have he : EqOn ((f c)^[k] ∘ g) ((f c)^[k] ∘ h) univ :=
    fun t _ => (hγg t).trans (hγh t).symm
  have heq := iterate_lifts_eqOn hc k isPreconnected_univ (mem_univ (0 : I))
    hg.continuousOn hh.continuousOn he hmark
  exact funext fun t => heq (mem_univ t)

/-- A one-step inverse of a zero-free holomorphic map, normalized at a specified
preimage. The constant shift makes the logarithm attain the prescribed value. -/
private theorem exists_markedLog {c : ℂ} (hc : c ≠ 0) {U : Set ℂ}
    (hU : D12Complex.IsDomain U) (hsc : SimplyConnectedSpace U)
    {g : ℂ → ℂ} (hg : D12Complex.HolomorphicOn U g) (hn : ∀ z ∈ U, g z ≠ 0)
    {w x : ℂ} (hw : w ∈ U) (hx : f c x = g w) :
    ∃ L : ℂ → ℂ, D12Complex.HolomorphicOn U L ∧ L w = x ∧ EqOn (f c ∘ L) g U := by
  obtain ⟨L, hL, he⟩ := exists_holomorphicLog U hU hsc (fun z => g z / c)
    ⟨hg.1, fun z hz => (hg.2 z hz).div_const c⟩
    (fun z hz => div_ne_zero (hn z hz) hc)
  have hright (z : ℂ) (hz : z ∈ U) : f c (L z) = g z := by
    change c * Complex.exp (L z) = g z
    rw [he z hz, mul_comm, div_mul_cancel₀ _ hc]
  have hexp : Complex.exp x = Complex.exp (L w) :=
    mul_left_cancel₀ hc (hx.trans (hright w hw).symm)
  have hshift : Complex.exp (x - L w) = 1 := by
    rw [Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
  refine ⟨fun z => L z + (x - L w), ⟨hL.1, fun z hz => (hL.2 z hz).add_const _⟩,
    by simp only [add_comm (L w), sub_add_cancel], ?_⟩
  intro z hz
  change c * Complex.exp (L z + (x - L w)) = g z
  rw [Complex.exp_add, hshift, mul_one]
  exact hright z hz

private theorem exists_inverse {c : ℂ} (hc : c ≠ 0) {U : Set ℂ}
    (hU : D12Complex.IsDomain U) (hsc : SimplyConnectedSpace U)
    {k : ℕ} (havoid : ∀ j < k, a c j ∉ U) {w x : ℂ} (hw : w ∈ U)
    (hx : (f c)^[k] x = w) :
    ∃ g : ℂ → ℂ, IsMarkedInverseBranch c U k w x g := by
  induction k generalizing x with
  | zero =>
      refine ⟨id, hw, ?_, ⟨⟨hU.2.1, fun z _ => differentiableAt_id⟩, injOn_id U⟩,
        fun z _ => rfl⟩
      exact hx.symm
  | succ k ih =>
      obtain ⟨g, _, hmark, hg, hright⟩ := ih
        (fun j hj => havoid j (Nat.lt_trans hj (Nat.lt_succ_self k)))
        (x := f c x) (by simpa only [iterate_succ_apply] using hx)
      have hn (z : ℂ) (hz : z ∈ U) : g z ≠ 0 := by
        intro hz0
        have ha : a c k = z := by
          have he := hright hz
          change (f c)^[k] (g z) = z at he
          simpa only [hz0, a] using he
        exact havoid k (Nat.lt_succ_self k) (ha.symm ▸ hz)
      obtain ⟨L, hL, hLw, hstep⟩ := exists_markedLog hc hU hsc hg.1 hn hw hmark.symm
      have hright' : EqOn ((f c)^[k + 1] ∘ L) id U := by
        intro z hz
        change (f c)^[k + 1] (L z) = z
        rw [iterate_succ_apply, show f c (L z) = g z from hstep hz]
        exact hright hz
      refine ⟨L, hw, hLw, ⟨hL, ?_⟩, hright'⟩
      intro s hs t ht hst
      exact (hright' hs).symm.trans ((congrArg (f c)^[k + 1] hst).trans (hright' ht))

theorem exists_markedInverseBranch : Specs.YeChenExp.MarkedLog.exists_markedInverseBranch_type := by
  intro c hc U hU hsc k havoid w x hw hx
  obtain ⟨g, hg⟩ := exists_inverse hc hU hsc havoid hw hx
  have ⟨_, hgw, ⟨⟨_, hgd⟩, _⟩, hgright⟩ := hg
  refine ⟨g, hg, ?_, ?_⟩
  · intro ha z hz hzero
    apply ha
    have he : a c k = z := by
      have he := hgright hz
      change (f c)^[k] (g z) = z at he
      simpa only [hzero, a] using he
    change a c k ∈ U
    exact he.symm ▸ hz
  · rintro h ⟨_, hhw, ⟨⟨_, hhd⟩, _⟩, hhright⟩
    exact iterate_lifts_eqOn hc k hU.2.2 hw
      (fun z hz => (hhd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hgd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hhright hz).trans (hgright hz).symm)
      (hhw.trans hgw.symm)

theorem exists_markedInverseHistory : Specs.YeChenExp.MarkedLog.exists_markedInverseHistory_type := by
  intro c hc U hU hsc k havoid x hx hhist
  change ∀ j < k, f c (x (j + 1)) = x j at hhist
  have hxj (j : ℕ) (hj : j ≤ k) : (f c)^[j] (x j) = x 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [iterate_succ_apply, hhist j (Nat.lt_of_succ_le hj)]
        exact ih (Nat.le_of_succ_le hj)
  have hex (j : ℕ) :
      ∃ g : ℂ → ℂ, j ≤ k → IsMarkedInverseBranch c U j (x 0) (x j) g ∧
        (a c j ∉ U → ∀ z ∈ U, g z ≠ 0) ∧
        ∀ h : ℂ → ℂ, IsMarkedInverseBranch c U j (x 0) (x j) h → EqOn h g U := by
    by_cases hj : j ≤ k
    · obtain ⟨g, hg⟩ := exists_markedInverseBranch hc hU hsc
        (fun l hl => havoid l (Nat.lt_of_lt_of_le hl hj)) hx (hxj j hj)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨id, fun hj' => (hj hj').elim⟩
  choose g hg using hex
  refine ⟨g, hg, ?_⟩
  intro j hj
  obtain ⟨_, hnextw, ⟨⟨_, hnextd⟩, _⟩, hnextright⟩ :=
    (hg (j + 1) (Nat.succ_le_of_lt hj)).1
  have hright : EqOn ((f c)^[j] ∘ (f c ∘ g (j + 1))) id U := by
    intro z hz
    have he := hnextright hz
    change (f c)^[j + 1] (g (j + 1) z) = z at he
    simpa only [comp_apply, iterate_succ_apply, id_eq] using he
  apply (hg j hj.le).2.2
  refine ⟨hx, ?_, ⟨⟨hU.2.1, ?_⟩, ?_⟩, hright⟩
  · change f c (g (j + 1) (x 0)) = x j
    rw [hnextw, hhist j hj]
  · intro z hz
    exact (hasDerivAt_f c _).differentiableAt.comp z (hnextd z hz)
  · intro s hs t ht hst
    exact (hright hs).symm.trans ((congrArg (f c)^[j] hst).trans (hright ht))

end YeChenExp.MarkedLog
