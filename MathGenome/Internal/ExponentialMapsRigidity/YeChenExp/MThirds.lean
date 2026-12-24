import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThirds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallRadius
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAvoid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAdjacent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarnackInequality
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegime
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.Ultrafilter.Basic

open Filter Finset Metric Function
open scoped Topology ENNReal

namespace YeChenExp

private def halfOpenEnergy (u : ℕ → ℝ) (l r : ℕ) : ℝ :=
  ∑ j ∈ Ico l r, u j

private theorem halfOpenEnergy_add (u : ℕ → ℝ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    halfOpenEnergy u a b + halfOpenEnergy u b c = halfOpenEnergy u a c := by
  exact sum_Ico_consecutive u hab hbc

private theorem halfOpenEnergy_nonneg {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (l r : ℕ) : 0 ≤ halfOpenEnergy u l r :=
  sum_nonneg fun i _ => hu i

private theorem halfOpenEnergy_succ (u : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    halfOpenEnergy u a (b + 1) = halfOpenEnergy u a b + u b := by
  unfold halfOpenEnergy
  exact sum_Ico_succ_top (f := u) hab

/-- Select a cut whose energy overshoots a positive threshold by at most one term. -/
private theorem energy_cut {u : ℕ → ℝ} {a b : ℕ} {L M : ℝ}
    (hM : ∀ i ∈ Ico a b, u i ≤ M) (hL : 0 < L)
    (hE : L ≤ halfOpenEnergy u a b) :
    ∃ k, a < k ∧ k ≤ b ∧ L ≤ halfOpenEnergy u a k ∧ halfOpenEnergy u a k < L + M := by
  classical
  let P := fun k => a ≤ k ∧ L ≤ halfOpenEnergy u a k
  have hab : a ≤ b := by
    by_contra! h
    have hempty : Ico a b = ∅ := Ico_eq_empty (by omega)
    simp [halfOpenEnergy, hempty, not_le_of_gt hL] at hE
  have hex : ∃ k, P k := ⟨b, hab, hE⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hkb : k ≤ b := Nat.find_min' hex ⟨hab, hE⟩
  have hak : a < k := by
    have hle : a ≤ k := hk.1
    by_contra! hn
    have heq : k = a := by omega
    have h : L ≤ halfOpenEnergy u a k := hk.2
    simp [heq, halfOpenEnergy, not_le_of_gt hL] at h
  have hprev := Nat.find_min hex (show k - 1 < k by omega)
  have hprev' : halfOpenEnergy u a (k - 1) < L :=
    lt_of_not_ge fun hh => hprev ⟨by omega, hh⟩
  refine ⟨k, hak, hkb, hk.2, ?_⟩
  have hs := halfOpenEnergy_succ u (show a ≤ k - 1 by omega)
  have hm := hM (k - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [show k - 1 + 1 = k by omega] at hs
  linarith

/-- A long enough interval has three consecutive parts of comparable energy. -/
private theorem split_energy_thirds {u : ℕ → ℝ} {a b : ℕ} {M : ℝ}
    (hM : ∀ i ∈ Ico a b, u i ≤ M)
    (hE : 0 < halfOpenEnergy u a b ∧ 12 * M ≤ halfOpenEnergy u a b) :
    ∃ l h, a < l ∧ l < h ∧ h < b ∧
      halfOpenEnergy u a b / 6 ≤ halfOpenEnergy u a l ∧
      halfOpenEnergy u a b / 6 ≤ halfOpenEnergy u l h ∧
      halfOpenEnergy u a b / 6 ≤ halfOpenEnergy u h b := by
  let S := halfOpenEnergy u a b
  have hS : 0 < S := hE.1
  have hMS : 12 * M ≤ S := hE.2
  obtain ⟨l, hal, hlb, hleft, hleft'⟩ :=
    energy_cut hM (L := S / 3) (a := a) (b := b)
      (by linarith) (by change S / 3 ≤ S; linarith)
  have hsplit := halfOpenEnergy_add u hal.le hlb
  obtain ⟨h, hlh, hhb, hmid, hmid'⟩ :=
    energy_cut (fun i hi => hM i (mem_Ico.mpr ⟨hal.le.trans (mem_Ico.mp hi).1, (mem_Ico.mp hi).2⟩))
      (L := S / 3) (a := l) (b := b) (by linarith)
      (by change _ = S at hsplit; linarith [hMS])
  have hsplit' := halfOpenEnergy_add u hlh.le hhb
  change _ = S at hsplit
  have hright : S / 6 ≤ halfOpenEnergy u h b := by linarith [hMS]
  have hh : h < b := by
    by_contra! H
    have heq : h = b := by omega
    simp [heq, halfOpenEnergy] at hright
    linarith
  exact ⟨l, h, hal, hlh, hh, by linarith, by linarith, hright⟩

/-- Removing at most one short block from each end costs at most twice
the bound for a short block, even when the two removed blocks overlap. -/
private theorem energy_trim {u : ℕ → ℝ} {a b l h T : ℕ} {C : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hal : a ≤ l) (hlh : l ≤ h) (hhb : h ≤ b)
    (hshort : ∀ i j, a ≤ i → i ≤ j → j ≤ b → j - i ≤ T →
      halfOpenEnergy u i j ≤ C) :
    halfOpenEnergy u l h - 2 * C ≤ halfOpenEnergy u (l + T) (h - T) := by
  have hC := hshort l l hal (le_refl l) (hlh.trans hhb) (by omega)
  simp [halfOpenEnergy] at hC
  by_cases hgap : l + T ≤ h - T
  · have hl' : l + T ≤ h := by omega
    have hh' : h - T ≤ h := by omega
    have hleft := hshort l (l + T) hal (by omega) (hl'.trans hhb) (by omega)
    have hright := hshort (h - T) h (by omega) hh' hhb (by omega)
    have hsplit := halfOpenEnergy_add u (show l ≤ l + T by omega) hl'
    have hsplit'' := halfOpenEnergy_add u (show l + T ≤ h - T by omega)
      (show h - T ≤ h by omega)
    linarith
  · let k := min (l + T) h
    have hlk : l ≤ k := by dsimp [k]; omega
    have hkh : k ≤ h := min_le_right _ _
    have hleft := hshort l k hal hlk (hkh.trans hhb) (by dsimp [k]; omega)
    have hright := hshort k h (hal.trans hlk) hkh hhb (by dsimp [k]; omega)
    have hsplit := halfOpenEnergy_add u hlk hkh
    linarith [halfOpenEnergy_nonneg hu (l + T) (h - T)]

private theorem bounded_or_tendsto_atTop (U : Ultrafilter ℕ) (f : ℕ → ℝ) :
    (∃ B, ∀ᶠ n in U.toFilter, f n ≤ B) ∨ Tendsto f U.toFilter atTop := by
  classical
  by_cases h : ∃ B, ∀ᶠ n in U.toFilter, f n ≤ B
  · exact Or.inl h
  · right
    apply Filter.tendsto_atTop.2
    intro B
    have hb : ¬ ∀ᶠ n in U.toFilter, f n ≤ B := fun hb => h ⟨B, hb⟩
    exact ((Ultrafilter.eventually_not.mpr hb)).mono fun n hn => (lt_of_not_ge hn).le

/-- Choose the first divergent group in the greedy partition of an interval
into groups of oscillation at most `δ`. Energy preceding the selected group
is eventually bounded. The parameter `v` is nondecreasing in lag. -/
private theorem select_small_drop_interval (U : Ultrafilter ℕ)
    (u v : ℕ → ℕ → ℝ) (a b : ℕ → ℕ) {δ : ℝ} (hδ : 0 < δ)
    (N : ℕ)
    (hI : ∀ᶠ n in U.toFilter, a n < b n ∧
      MonotoneOn (v n) (Set.Ico (a n) (b n)) ∧
      v n (b n - 1) - v n (a n) ≤ (N : ℝ) * δ)
    (hE : Tendsto (fun n => halfOpenEnergy (u n) (a n) (b n)) U.toFilter atTop) :
    ∃ l h : ℕ → ℕ, ∃ B : ℝ,
      (∀ᶠ n in U.toFilter, a n ≤ l n ∧ l n < h n ∧ h n ≤ b n ∧
        v n (h n - 1) - v n (l n) ≤ δ ∧ halfOpenEnergy (u n) (a n) (l n) ≤ B) ∧
      Tendsto (fun n => halfOpenEnergy (u n) (l n) (h n)) U.toFilter atTop := by
  induction N generalizing a with
  | zero =>
    refine ⟨a, b, 0, hI.mono (fun n hn => ?_), hE⟩
    exact ⟨le_rfl, hn.1, le_rfl, by simpa using hn.2.2.trans (by simpa using hδ.le),
      by simp [halfOpenEnergy]⟩
  | succ N ih =>
    classical
    let P (n k : ℕ) := a n < k ∧ v n (k - 1) - v n (a n) ≤ δ
    let p (n : ℕ) := Nat.findGreatest (P n) (b n)
    have hp : ∀ᶠ n in U.toFilter, (a n < p n ∧ p n ≤ b n ∧
        v n (p n - 1) - v n (a n) ≤ δ) ∧
        (p n < b n → δ < v n (p n) - v n (a n)) := by
      filter_upwards [hI] with n hn
      have hex : P n (a n + 1) := ⟨by omega, by simpa using hδ.le⟩
      have hle : p n ≤ b n := Nat.findGreatest_le _
      have hprop : P n (p n) := Nat.findGreatest_spec (show a n + 1 ≤ b n from hn.1) hex
      refine ⟨⟨hprop.1, hle, hprop.2⟩, fun hp' => lt_of_not_ge fun hc => ?_⟩
      have hnext : P n (p n + 1) := ⟨by omega, by simpa using hc⟩
      have hbad : p n + 1 ≤ p n := Nat.le_findGreatest (show p n + 1 ≤ b n from hp') hnext
      omega
    rcases bounded_or_tendsto_atTop U (fun n => halfOpenEnergy (u n) (a n) (p n)) with
      ⟨D, hD⟩ | hfirst
    · have hrest : Tendsto (fun n => halfOpenEnergy (u n) (p n) (b n)) U.toFilter atTop := by
        apply Filter.tendsto_atTop.2
        intro R
        filter_upwards [hp, hD, Filter.tendsto_atTop.1 hE (R + D)] with n hn hd he
        have hsum := halfOpenEnergy_add (u n) hn.1.1.le hn.1.2.1
        linarith
      have hI' : ∀ᶠ n in U.toFilter, p n < b n ∧
          MonotoneOn (v n) (Set.Ico (p n) (b n)) ∧
          v n (b n - 1) - v n (p n) ≤ (N : ℝ) * δ := by
        filter_upwards [hI, hp, Filter.tendsto_atTop.1 hrest 1] with n hn hp' he
        have hlt : p n < b n := by
          by_contra! h
          have heq : p n = b n := hp'.1.2.1.antisymm h
          simp [heq, halfOpenEnergy] at he
          norm_num at he
        refine ⟨hlt, hn.2.1.mono (fun i hi => ⟨hp'.1.1.le.trans hi.1, hi.2⟩), ?_⟩
        have hdrop := hp'.2 hlt
        have hbound := hn.2.2
        push_cast at hbound
        linarith
      obtain ⟨l, h, B, hlh, hlim⟩ := ih p hI' hrest
      refine ⟨l, h, D + B, ?_, hlim⟩
      filter_upwards [hp, hD, hlh] with n hp' hd hlh'
      obtain ⟨hpl, hlh'', hhb, hv, he⟩ := hlh'
      refine ⟨hp'.1.1.le.trans hpl, hlh'', hhb, hv, ?_⟩
      have hsum := halfOpenEnergy_add (u n) hp'.1.1.le hpl
      linarith
    · refine ⟨a, p, 0, hp.mono (fun n hn => ?_), hfirst⟩
      exact ⟨le_rfl, hn.1.1, hn.1.2.1, hn.1.2.2, by simp [halfOpenEnergy]⟩

/-- One selection gives three energy limits even with both endpoints trimmed. -/
private theorem tendsto_trimmed_thirds {F : Filter ℕ} (u : ℕ → ℕ → ℝ)
    (a b T : ℕ → ℕ) {M C : ℝ}
    (hu : ∀ n i, 0 ≤ u n i)
    (hI : ∀ᶠ n in F, (∀ i ∈ Ico (a n) (b n), u n i ≤ M) ∧
      ∀ i j, a n ≤ i → i ≤ j → j ≤ b n → j - i ≤ T n →
        halfOpenEnergy (u n) i j ≤ C)
    (hE : Tendsto (fun n => halfOpenEnergy (u n) (a n) (b n)) F atTop) :
    ∃ l h : ℕ → ℕ,
      (∀ᶠ n in F, a n < l n ∧ l n < h n ∧ h n < b n) ∧
      Tendsto (fun n => halfOpenEnergy (u n) (a n + T n) (l n - T n)) F atTop ∧
      Tendsto (fun n => halfOpenEnergy (u n) (l n + T n) (h n - T n)) F atTop ∧
      Tendsto (fun n => halfOpenEnergy (u n) (h n + T n) (b n - T n)) F atTop := by
  classical
  have hcuts : ∀ᶠ n in F, ∃ l h, a n < l ∧ l < h ∧ h < b n ∧
      halfOpenEnergy (u n) (a n) (b n) / 6 ≤ halfOpenEnergy (u n) (a n) l ∧
      halfOpenEnergy (u n) (a n) (b n) / 6 ≤ halfOpenEnergy (u n) l h ∧
      halfOpenEnergy (u n) (a n) (b n) / 6 ≤ halfOpenEnergy (u n) h (b n) := by
    filter_upwards [hI, Filter.tendsto_atTop.1 hE (max 1 (12 * M))] with n hn he
    exact split_energy_thirds hn.1 ⟨
      zero_lt_one.trans_le ((le_max_left _ _).trans he), (le_max_right _ _).trans he⟩
  let Q (n l h : ℕ) := a n < l ∧ l < h ∧ h < b n ∧
    halfOpenEnergy (u n) (a n) (b n) / 6 ≤ halfOpenEnergy (u n) (a n) l ∧
    halfOpenEnergy (u n) (a n) (b n) / 6 ≤ halfOpenEnergy (u n) l h ∧
    halfOpenEnergy (u n) (a n) (b n) / 6 ≤ halfOpenEnergy (u n) h (b n)
  have hex (n : ℕ) : ∃ l h, (∃ l' h', Q n l' h') → Q n l h := by
    by_cases h : ∃ l' h', Q n l' h'
    · obtain ⟨l, h, hQ⟩ := h
      exact ⟨l, h, fun _ => hQ⟩
    · exact ⟨0, 0, fun hn => (h hn).elim⟩
  choose l h hp using hex
  have hparts : ∀ᶠ n in F, Q n (l n) (h n) := hcuts.mono fun n hn => hp n hn
  have hdiv (i j : ℕ → ℕ)
      (hij : ∀ᶠ n in F, a n ≤ i n ∧ i n ≤ j n ∧ j n ≤ b n ∧
        halfOpenEnergy (u n) (a n) (b n) / 6 ≤ halfOpenEnergy (u n) (i n) (j n)) :
      Tendsto (fun n => halfOpenEnergy (u n) (i n + T n) (j n - T n)) F atTop := by
    apply Filter.tendsto_atTop.2
    intro R
    filter_upwards [hI, hij, Filter.tendsto_atTop.1 hE (6 * (R + 2 * C))] with n hn hij' he
    obtain ⟨hai, hij'', hjb, hpart⟩ := hij'
    have htrim := energy_trim (hu n) hai hij'' hjb hn.2
    linarith
  refine ⟨l, h, hparts.mono (fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩),
    hdiv a l ?_, hdiv l h ?_, hdiv h b ?_⟩
  · exact hparts.mono fun _ hn => ⟨le_rfl, hn.1.le, hn.2.1.le.trans hn.2.2.1.le, hn.2.2.2.1⟩
  · exact hparts.mono fun _ hn => ⟨hn.1.le, hn.2.1.le, hn.2.2.1.le, hn.2.2.2.2.1⟩
  · exact hparts.mono fun _ hn => ⟨hn.1.le.trans hn.2.1.le, hn.2.2.1.le, le_rfl, hn.2.2.2.2.2⟩

open Specs.YeChenExp.CSpacing
open Specs.YeChenExp.CEnergyDef Specs.YeChenExp.CPuzzleDef
open scoped ENNReal

/-- If the full interval exceeds the uniform bound for a short block, the
first return is finite and strictly shorter than the number of lags. -/
private theorem finite_shift_of_large_energy
    {c x : ℂ} {Γ : Set ℂ} {q m a b : ℕ} {ε C : ℝ}
    (hE : C < intervalEnergy c Γ x q m a b)
    (hblocks : ∀ i j, a ≤ i → i ≤ j → j ≤ b →
      ((j + 1 - i : ℕ) : ℕ∞) ≤ Specs.YeChenExp.CSpacing.greenReturnTime c Γ (m + a) ε →
      intervalEnergy c Γ x q m i j ≤ C)
    (hab : a ≤ b) :
    ∃ T : ℕ, 1 ≤ T ∧ a + T ≤ b ∧
      Specs.YeChenExp.CSpacing.greenReturnTime c Γ (m + a) ε = (T : ℕ∞) ∧
      ∀ i j, a ≤ i → i ≤ j → j ≤ b → j + 1 - i ≤ T → intervalEnergy c Γ x q m i j ≤ C := by
  let t := Specs.YeChenExp.CSpacing.greenReturnTime c Γ (m + a) ε
  have ht : t < ((b + 1 - a : ℕ) : ℕ∞) :=
    lt_of_not_ge fun h => (not_le_of_gt hE) (hblocks a b le_rfl hab le_rfl h)
  obtain ⟨T, hT'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt ht)
  have hT : t = (T : ℕ∞) := hT'.symm
  have hlen : T < b + 1 - a := by exact_mod_cast (hT ▸ ht)
  have hp : 1 ≤ T := by
    have hf : (⨅ s : {s : ℕ // 1 ≤ s ∧
      ε ≤ (Specs.YeChenExp.Geometry.green (centralPiece c Γ (m + a)) 0
        (Specs.YeChenExp.Exp.a c s)).toReal}, (s.val : ℕ∞)) = (T : ℕ∞) := hT
    obtain ⟨⟨s, hs⟩, heq⟩ := (ENat.iInf_eq_natCast_iff.mp hf).1
    simpa only [← ENat.natCast_inj.mp heq] using hs.1
  refine ⟨T, hp, by omega, hT, ?_⟩
  intro i j hi hij hj h
  apply hblocks i j hi hij hj
  change _ ≤ t
  rw [hT]
  exact ENat.natCast_le_natCast.mpr h

open private puzzlePiece_eq_of_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
open private piece_riemann central_nested from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing

private theorem central_log_antitone {c : ℂ} {Γ : Set ℂ}
    (hΓ : PuzzleBoundary c Γ) (hd : ∀ k, PuzzlePieceDefined c Γ k 0)
    (m : ℕ) : Monotone (fun i => -Real.log (centralRadius c Γ (m + i))) := by
  have hr (k : ℕ) : IsRiemannComponent (centralPiece c Γ k) 0 :=
    piece_riemann hΓ (hd k) (mem_connectedComponentIn (hd k))
  intro i j hij
  apply neg_le_neg
  apply Real.log_le_log (conformalRadius_pos (hr (m + j)))
  have hsub := connectedComponentIn_mono (0 : ℂ)
    (central_nested hΓ (Nat.add_le_add_left hij m) (hd (m + j)))
  have hle := conformalRadius_comp_le (f := id) (hr (m + j)) (hr (m + i))
    ⟨(hr (m + j)).1.connectedComponentIn, fun _ _ => differentiableAt_id⟩ hsub
  change _ ≤ Specs.YeChenExp.Geometry.conformalRadius (centralPiece c Γ (m + i)) 0
  simpa only [deriv_id, norm_one, one_mul, id_eq] using hle

private theorem energy_eq_halfOpen (c x : ℂ) (Γ : Set ℂ) (q m i j : ℕ) :
    intervalEnergy c Γ x q m i j =
      halfOpenEnergy (fun s => (lagHeight c Γ x q m s).toReal ^ 2) i (j + 1) := by
  rw [halfOpenEnergy, Finset.Ico_add_one_right_eq_Icc]
  rfl

private theorem width_lower_of_log_bound {x y D : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h : Real.log (x / y) ≤ D) :
    x * Real.exp (-D) ≤ y := by
  have hh := (Real.log_le_iff_le_exp (div_pos hx hy)).mp h
  have ht := (div_le_iff₀ hy).mp hh
  calc
    x * Real.exp (-D) ≤ (Real.exp D * y) * Real.exp (-D) :=
      mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    _ = y := by rw [mul_comm (Real.exp D) y, mul_assoc, ← Real.exp_add]; simp

/-- The first crossing retains a positive uniform width, and the remaining
energy diverges by the logarithmic width comparison. -/
private theorem first_crossing {F : Filter ℕ} (W u : ℕ → ℕ → ℝ) (q : ℕ → ℕ)
    {K D : ℝ} (hK : 0 < K) (hD : 0 < D) (hz : Tendsto (fun n => W n (q n)) F (𝓝 0))
    (hvalid : ∀ᶠ n in F, 1 ≤ q n ∧ 1 ≤ W n 1 ∧
      (∀ i, 1 ≤ i → i ≤ q n → 0 < W n i) ∧
      (∀ i, 1 ≤ i → i < q n → Real.log (W n i / W n (i + 1)) ≤ D) ∧
      (∀ i j, 1 ≤ i → i < j → j ≤ q n →
        Real.log (W n i / W n j) ≤ K * halfOpenEnergy (u n) i j)) :
    ∃ p : ℕ → ℕ, (∀ᶠ n in F, 1 ≤ p n ∧ p n < q n ∧
      Real.exp (-D) ≤ W n (p n) ∧ W n (p n) ≤ 1) ∧
      Tendsto (fun n => halfOpenEnergy (u n) (p n) (q n)) F atTop := by
  classical
  let w := Real.exp (-D)
  have hw : 0 < w := Real.exp_pos _
  have hw' : w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let P (n i : ℕ) := 1 ≤ i ∧ W n i ≤ 1
  let p (n : ℕ) := if h : ∃ i, P n i then Nat.find h else 1
  have hp : ∀ᶠ n in F, 1 ≤ p n ∧ p n < q n ∧ w ≤ W n (p n) ∧ W n (p n) ≤ 1 := by
    filter_upwards [hvalid, hz.eventually_lt_const hw] with n hn hsmall
    have hex : ∃ i, P n i := ⟨q n, hn.1, hsmall.le.trans hw'⟩
    have hfind : P n (p n) := by simp only [p, dite_eq_left hex]; exact Nat.find_spec hex
    have hle : p n ≤ q n := by
      simp only [p, dite_eq_left hex]
      exact Nat.find_min' hex ⟨hn.1, hsmall.le.trans hw'⟩
    have hlow : w ≤ W n (p n) := by
      by_cases hp₁ : p n = 1
      · exact hw'.trans (hp₁ ▸ hn.2.1)
      · have hprev : 1 ≤ p n - 1 := by have := hfind.1; omega
        have hprev' : 1 < W n (p n - 1) := by
          apply lt_of_not_ge
          intro hc
          apply Nat.find_min hex (m := p n - 1)
          · have he : p n = Nat.find hex := dite_eq_left hex
            have := hfind.1
            omega
          · exact ⟨hprev, hc⟩
        have hstep := hn.2.2.2.1 (p n - 1) hprev (by omega)
        rw [show p n - 1 + 1 = p n by omega] at hstep
        exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hprev'.le hw.le :
          w ≤ W n (p n - 1) * w).trans
          (width_lower_of_log_bound (zero_lt_one.trans hprev') (hn.2.2.1 _ hfind.1 hle) hstep)
    refine ⟨hfind.1, lt_of_le_of_ne hle ?_, hlow, hfind.2⟩
    intro he
    exact (not_lt_of_ge (he ▸ hlow)) hsmall
  refine ⟨p, hp, Filter.tendsto_atTop.2 fun R => ?_⟩
  have hsmall := hz.eventually_lt_const (show 0 < w / Real.exp (K * R) by positivity)
  filter_upwards [hp, hvalid, hsmall] with n hn hvalid' hsmall'
  have hq := hvalid'.2.2.1 (q n) hvalid'.1 le_rfl
  have hlog : K * R ≤ Real.log (W n (p n) / W n (q n)) := by
    apply (Real.le_log_iff_exp_le (div_pos (hw.trans_le hn.2.2.1) hq)).mpr
    apply (le_div_iff₀ hq).mpr
    have ht := (lt_div_iff₀ (Real.exp_pos (K * R))).mp hsmall'
    rw [mul_comm]
    exact ht.le.trans hn.2.2.1
  exact (mul_le_mul_iff_right₀ hK).mp
    (hlog.trans (hvalid'.2.2.2.2 _ _ hn.1 hn.2.1 le_rfl))


private theorem halfOpen_trim_eq_energy (c x : ℂ) (Γ : Set ℂ) (q m i j T : ℕ)
    (hi : 1 ≤ i) :
    halfOpenEnergy (fun s => (lagHeight c Γ x q m s).toReal ^ 2) (i + T) (j - T) =
      intervalEnergy c Γ x q m (i + T) (j - 1 - T) := by
  rw [energy_eq_halfOpen]
  by_cases h : T < j
  · congr 1
    omega
  · have h₁ : Ico (i + T) (j - T) = ∅ := Ico_eq_empty (by omega)
    have h₂ : Ico (i + T) (j - 1 - T + 1) = ∅ := Ico_eq_empty (by omega)
    simp [halfOpenEnergy, h₁, h₂]

open private green_growth puzzlePiece_riemannComponent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
open private iterate_lagPoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef

private theorem central_ball {V : Set ℂ} (hV : IsRiemannComponent V 0) :
    ball (0 : ℂ) (conformalRadius V 0 / 4) ⊆ connectedComponentIn V 0 := by
  let ψ := (normalizedRiemannPair V 0).1
  obtain ⟨_, hp, hzero, _, _, _⟩ := normalized_riemann_pair hV
  change ψ 0 = 0 at hzero
  have hq := quarter ψ 0 1 zero_lt_one ⟨hp.1, hp.2.2.2.2.1.injOn⟩
  rw [hzero, one_mul] at hq
  exact hq.trans hp.2.2.1.image_subset

/-- A large Green height at the mark and a nearby nonzero image of zero
would make the iterate trap a closed disk. -/
private theorem trapping_of_large_height {c : ℂ} (hc : c ≠ 0) {j : ℕ} (hj : 1 ≤ j)
    {V : Set ℂ} (hV : IsRiemannComponent V 0)
    {R t : ℝ} (hR : 0 < R) (_ht : 0 ≤ t) {y : ℂ}
    (hy : ‖y‖ ≤ R / 8)
    (hmap : Set.MapsTo ((f c)^[j]) (ball 0 (R / 4))
      (connectedComponentIn V 0))
    (hcentral : R ≤ conformalRadius V 0)
    (hheight : (green V 0 ((f c)^[j] y)).toReal ≤ t)
    (hsR : ‖a c j‖ ≤ R / 64)
    (hsmall : 48 * (‖a c j‖ / R) * t ≤ Real.log (9 / 8)) :
    Set.MapsTo ((f c)^[j]) (closedBall 0 (2 * ‖a c j‖)) (ball 0 (2 * ‖a c j‖)) := by
  let s := ‖a c j‖
  let g (z : ℂ) := (green V 0 ((f c)^[j] z)).toReal
  have hnz (z : ℂ) : (f c)^[j] z ≠ 0 := iterate_ne_zero hc hj z
  have hsource : 0 < R / 4 := by positivity
  have hg : D12Complex.HarmonicOn (ball 0 (R / 4)) g :=
    harmonic_pullback _ _ _ _ (planeGreen_harmonic hV)
      ⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c j z).differentiableAt⟩
      (fun z hz => ⟨hmap hz, by simpa using hnz z⟩)
  have hh := D12Complex.HarnackInequality.harnack_disk g 0 (R / 4) hsource hg
    (fun _ _ => ENNReal.toReal_nonneg)
  have hyball : y ∈ ball (0 : ℂ) (R / 4) := mem_ball_zero_iff.mpr (by linarith)
  have hg₀ : g 0 ≤ 3 * t := by
    have hlow := (hh y hyball).1
    rw [sub_zero] at hlow
    have hratio : (1 / 3 : ℝ) ≤ (R / 4 - ‖y‖) / (R / 4 + ‖y‖) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith [(mul_le_mul_of_nonneg_right hratio (ENNReal.toReal_nonneg : 0 ≤ g 0)).trans
      (hlow.trans hheight)]
  have hs₀ : 0 < s := norm_pos_iff.mpr (hnz 0)
  have hRv := conformalRadius_pos hV
  let e₀ := Real.exp (-g 0)
  have he₀ : 0 < e₀ := Real.exp_pos _
  have he₀₁ : e₀ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hsmall₀ : e₀ / (1 + e₀) ^ 2 ≤ s / conformalRadius V 0 := by
    have h := (green_growth hV (hmap (mem_ball_self hsource)) (hnz 0)).1
    rw [sub_zero] at h
    exact h
  have he₀small : e₀ ≤ 1 / 16 := by
    have hm := (div_le_iff₀ (by positivity)).mp hsmall₀
    have hh' : s / conformalRadius V 0 ≤ 1 / 64 := by
      rw [div_le_iff₀ hRv]
      linarith
    have he : (1 + e₀) ^ 2 ≤ 4 := by nlinarith
    have hprod := mul_le_mul hh' he (sq_nonneg (1 + e₀)) (by norm_num : 0 ≤ (1 / 64 : ℝ))
    exact hm.trans (by norm_num at hprod ⊢; exact hprod)
  intro z hz
  have hzsmall : ‖z‖ ≤ 2 * s := mem_closedBall_zero_iff.mp hz
  have hzball : z ∈ ball (0 : ℂ) (R / 4) := mem_ball_zero_iff.mpr (by linarith)
  have hlow := (hh z hzball).1
  rw [sub_zero] at hlow
  have hdiff : g 0 - g z ≤ (8 * ‖z‖ / R) * g 0 := by
    have hratio : 1 - 8 * ‖z‖ / R ≤ (R / 4 - ‖z‖) / (R / 4 + ‖z‖) := by
      rw [le_div_iff₀ (by positivity)]
      rw [show 1 - 8 * ‖z‖ / R = (R - 8 * ‖z‖) / R by field_simp,
        div_mul_eq_mul_div, div_le_iff₀ hR]
      nlinarith [sq_nonneg ‖z‖]
    linarith [((mul_le_mul_of_nonneg_right hratio
      (ENNReal.toReal_nonneg : 0 ≤ g 0))).trans hlow]
  have hdiff' : g 0 - g z ≤ Real.log (9 / 8) := by
    refine hdiff.trans (?_ : (8 * ‖z‖ / R) * g 0 ≤ _) 
    apply le_trans _ hsmall
    calc
      _ ≤ (8 * (2 * s) / R) * (3 * t) := by gcongr
      _ = _ := by ring
  let e := Real.exp (-g z)
  have he : e ≤ (9 / 8) * e₀ := by
    have hh' := Real.exp_le_exp.mpr hdiff'
    rw [Real.exp_sub, Real.exp_log (by norm_num : 0 < (9 / 8 : ℝ))] at hh'
    change Real.exp (-g z) ≤ _
    rw [Real.exp_neg, show e₀ = (Real.exp (g 0))⁻¹ by exact Real.exp_neg _]
    calc
      _ = (Real.exp (g 0) / Real.exp (g z)) * (Real.exp (g 0))⁻¹ := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hh' (by positivity)
  have he' : e ≤ 1 / 8 := by linarith
  have hnorm := (green_growth hV (hmap hzball) (hnz z)).2
  rw [sub_zero] at hnorm
  change ‖(f c)^[j] z‖ / conformalRadius V 0 ≤ e / (1 - e) ^ 2 at hnorm
  have hratio₁ : (1 - e) ^ 2 ≥ (7 / 8 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - e by linarith) (show 0 ≤ 1 - e + 7 / 8 by linarith)]
  have hratio₂ : (1 + e₀) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - e₀ by linarith) (show 0 ≤ 1 + e₀ + 9 / 8 by linarith)]
  have ha : e₀ ≤ (9 / 8 : ℝ) ^ 2 * (s / conformalRadius V 0) := by
    have hh' := (div_le_iff₀ (by positivity)).mp hsmall₀
    simpa only [mul_comm (s / conformalRadius V 0)] using hh'.trans
      (mul_le_mul_of_nonneg_left hratio₂ (div_nonneg hs₀.le hRv.le))
  have hzbound : ‖(f c)^[j] z‖ / conformalRadius V 0 <
      2 * s / conformalRadius V 0 := by
    refine hnorm.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left ha (by norm_num : 0 ≤ (9 / 8 : ℝ))
    have h₂ := mul_le_mul_of_nonneg_left hratio₁
      (by positivity : 0 ≤ 2 * s / conformalRadius V 0)
    refine (he.trans h₁).trans_lt (?_ : _ < _)
    apply lt_of_lt_of_le _ h₂
    rw [mul_div_assoc]
    linarith [div_pos hs₀ hRv]
  exact mem_ball_zero_iff.mpr ((div_lt_div_iff_of_pos_right hRv).mp hzbound)

/-- The maximal positive-lag height argument of §14.2 also applies when
the terminal modulus is bounded by a fixed multiple of the marked moduli. -/
private theorem marked_height_bound {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ)
    (m : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (x : ℂ) (q : ℕ), PuzzleAdmissible c Γ x q m →
      (∀ i, 1 ≤ i → i < q → lagPoint c x q i ≠ 0 ∧
        ‖lagPoint c x q 0‖ ≤ K * ‖lagPoint c x q i‖) →
      ∀ i, 1 ≤ i → i < q → (lagHeight c Γ x q m i).toReal ≤ M := by
  have hc := hreg.1.1
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨δ, hδ, hav⟩ := disk_avoidance c μ hreg
  obtain ⟨C, hC, hadj⟩ := adjacent_return_bound c μ hreg
  let D := C * K / δ
  have hD : 0 < D := by positivity
  have hdef : ∀ k, PuzzlePieceDefined c Γ k 0 :=
    centralOrbitAvoids_of_recurs c Γ hΓ hreg.2
  have hcr (i : ℕ) : IsRiemannComponent (centralPiece c Γ (m + i)) 0 :=
    piece_riemann hΓ (hdef _) (mem_connectedComponentIn (hdef _))
  have hr (i : ℕ) : 0 < centralRadius c Γ (m + i) := conformalRadius_pos (hcr i)
  have hnh : ¬ Specs.YeChenExp.Exp.Hyperbolic ⟨c, hc⟩ :=
    not_hyperbolic_of_all_repelling hreg.1.2.2.1
  have hlog : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hte : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (show ∀ᶠ t : ℝ in atTop,
      Real.exp (-t) < min (1 / 32) (1 / (256 * D)) ∧
      t * Real.exp (-t) < Real.log (9 / 8) / (192 * D) from
    (he.eventually_lt_const (lt_min (by norm_num) (by positivity))).and
      (hte.eventually_lt_const (by positivity)))
  let M₁ := Real.sqrt (centralRadius c Γ (m + 1) / (δ * ‖c‖ / K))
  refine ⟨max (max M M₁) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x q ha hmarks i hi hiq
  let u s := (lagHeight c Γ x q m s).toReal
  let y s := lagPoint c x q s
  obtain ⟨k, hk, hku⟩ := Finset.exists_max_image (Finset.Icc 1 (q - 1)) u
    ⟨i, mem_Icc.mpr ⟨hi, by omega⟩⟩
  have hki := mem_Icc.mp hk
  have hkq : k < q := by omega
  have hui : u i ≤ u k := hku i (mem_Icc.mpr ⟨hi, by omega⟩)
  refine hui.trans ?_
  have hyk := hmarks k hki.1 hkq
  have hb : δ * (Specs.YeChenExp.Exp.b c k).toReal ≤ K * ‖y k‖ := by
    have h := hav k k hki.1 le_rfl (y k)
    have hiter : (f c)^[k] (y k) = y 0 := by
      simpa only [Nat.sub_zero] using iterate_lagPoint c x (Nat.zero_le k) hkq.le
    change δ * (Specs.YeChenExp.Exp.b c k).toReal ≤ max ‖y k‖ ‖(f c)^[k] (y k)‖ at h
    rw [hiter] at h
    exact h.trans (max_le (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg (y k))) hyk.2)
  by_cases hk₁ : k = 1
  · subst k
    refine le_trans ?_ ((le_max_right M M₁).trans (le_max_left _ _))
    have hb₁ : (Specs.YeChenExp.Exp.b c 1).toReal = ‖c‖ := by
      simp [Specs.YeChenExp.Exp.b, Specs.YeChenExp.Exp.a, Specs.YeChenExp.Exp.f]
    rw [hb₁] at hb
    exact (lagHeight_le_sqrt hΓ ha hkq.le hyk.1 (hdef _)).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (hr 1).le
        (by positivity) ((div_le_iff₀ hKpos).mpr (by simpa only [mul_comm K] using hb))))
  by_contra! hbig
  let t := u k
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have htM : M ≤ t := (le_max_left M M₁).trans ((le_max_left _ _).trans hbig.le)
  obtain ⟨he₁, he₂⟩ := hM t htM
  have hke : Real.exp (-t) < 1 / 32 := he₁.trans_le (min_le_left _ _)
  have hkactive : PuzzleActive c Γ x q m k := by
    by_contra hh
    have hz := (lagHeight_inactive hΓ ha hkq.le hh).1
    change lagHeight c Γ x q m k = 0 at hz
    have htzero : t = 0 := by simp [t, u, hz]
    norm_num [htzero] at hke
  let R := centralRadius c Γ (m + k)
  have hR : 0 < R := hr k
  have hkp : lagPiece c Γ x q m k = centralPiece c Γ (m + k) :=
    (puzzleActive_iff hkq.le (ha k hkq.le)).mp hkactive
  obtain ⟨_, hcompU⟩ : IsRiemannComponent (centralPiece c Γ (m + k)) 0 ∧
        connectedComponentIn (centralPiece c Γ (m + k)) 0 = centralPiece c Γ (m + k) :=
      puzzlePiece_riemannComponent hΓ (hdef _) (mem_connectedComponentIn (hdef _))
  have hyU : y k ∈ connectedComponentIn (centralPiece c Γ (m + k)) 0 := by
    rw [hcompU, ← hkp]
    exact mem_connectedComponentIn (ha k hkq.le)
  have hg := (green_growth (hcr k) hyU hyk.1).2
  have hteq : t = (green (centralPiece c Γ (m + k)) 0 (y k)).toReal := by
    change (green (lagPiece c Γ x q m k) 0 (y k)).toReal = _
    rw [hkp]
  rw [sub_zero, ← hteq] at hg
  change ‖y k‖ / R ≤ _ at hg
  have hyR : ‖y k‖ / R ≤ 4 * Real.exp (-t) := by
    refine hg.trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - Real.exp (-t)))]
    have hhalf : Real.exp (-t) ≤ 1 / 2 := by linarith
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 - Real.exp (-t)) ^ 2 := by
      gcongr
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-t)).le]
  have hyR' : ‖y k‖ ≤ R / 8 := by
    have h := (div_le_iff₀ hR).mp hyR
    nlinarith [mul_lt_mul_of_pos_right hke hR]
  obtain ⟨j, hjmem, hmin⟩ := Finset.exists_mem_eq_inf _
    (Finset.nonempty_Icc.mpr (show 1 ≤ k - 1 by omega))
    (fun j => ENNReal.ofReal ‖a c j‖)
  obtain ⟨hj, hjk⟩ := mem_Icc.mp hjmem
  let s := ‖a c j‖
  have hs : 0 < s := norm_pos_iff.mpr (iterate_ne_zero hc hj 0)
  have hseq : (Specs.YeChenExp.Exp.b c (k - 1)).toReal = s := by
    change ((Finset.Icc 1 (k - 1)).inf fun j => ENNReal.ofReal ‖a c j‖).toReal = s
    rw [hmin, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hsle : s ≤ D * ‖y k‖ := by
    rw [← hseq]
    refine (hadj k (by omega)).trans ?_
    have hbb := (le_div_iff₀ hδ).mpr (by simpa only [mul_comm δ] using hb)
    calc
      _ ≤ C * ((K * ‖y k‖) / δ) := mul_le_mul_of_nonneg_left hbb hC.le
      _ = _ := by dsimp [D]; ring
  have hsr : s / R ≤ 4 * D * Real.exp (-t) := by
    calc
      _ ≤ (D * ‖y k‖) / R := div_le_div_of_nonneg_right hsle hR.le
      _ = D * (‖y k‖ / R) := mul_div_assoc _ _ _
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hyR hD.le]
  have hsR : s ≤ R / 64 := by
    have hh := (lt_div_iff₀ (show 0 < 256 * D by positivity)).mp
      (he₁.trans_le (min_le_right _ _))
    have hsR' : s / R ≤ 1 / 64 := hsr.trans (by linarith)
    linarith [(div_le_iff₀ hR).mp hsR']
  have hsheight : 48 * (s / R) * t ≤ Real.log (9 / 8) := by
    have hh := (lt_div_iff₀ (show 0 < 192 * D by positivity)).mp he₂
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr
      (by norm_num : 0 ≤ (48 : ℝ))) ht
    calc
      _ ≤ _ := h
      _ = t * Real.exp (-t) * (192 * D) := by ring
      _ ≤ _ := hh.le
  let V := centralPiece c Γ (m + (k - j))
  have hV := hcr (k - j)
  obtain ⟨_, hcompV⟩ : IsRiemannComponent V 0 ∧ connectedComponentIn V 0 = V :=
    puzzlePiece_riemannComponent hΓ (hdef _) (mem_connectedComponentIn (hdef _))
  have hnest : centralPiece c Γ (m + k) ⊆ V :=
    central_nested hΓ (Nat.add_le_add_left (Nat.sub_le k j) m) (hdef _)
  have hball := central_ball (hcr k)
  rw [hcompU] at hball
  have hajV : a c j ∈ V :=
    hnest (hball (mem_ball_zero_iff.mpr (show s < R / 4 by linarith)))
  have htarget : puzzlePiece c Γ (m + (k - j)) (a c j) = V :=
    (puzzlePiece_eq_of_mem hajV).symm
  have htime : m + (k - j) + j = m + k := by omega
  have hmap : Set.MapsTo ((f c)^[j]) (centralPiece c Γ (m + k)) V := by
    have h := puzzlePiece_mapsTo (c := c) (Γ := Γ) (n := m + (k - j)) (k := j)
      (z := 0) (hdef (m + (k - j) + j))
    change Set.MapsTo _ (puzzlePiece c Γ (m + (k - j) + j) 0)
      (puzzlePiece c Γ (m + (k - j)) (a c j)) at h
    rwa [htime, htarget] at h
  have hmark : (f c)^[j] (y k) = y (k - j) := by
    have h := iterate_lagPoint c x (Nat.sub_le k j) hkq.le
    rwa [show k - (k - j) = j by omega] at h
  have hmarkmem : y (k - j) ∈ V := hmark ▸ hmap (hcompU ▸ hyU)
  have hmarkpiece : lagPiece c Γ x q m (k - j) = V :=
    (puzzlePiece_eq_of_mem hmarkmem).symm
  have hmheight := hku (k - j) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hheight : (green V 0 ((f c)^[j] (y k))).toReal ≤ t := by
    rw [hmark]
    rwa [← hmarkpiece]
  have hRmono : R ≤ conformalRadius V 0 := by
    have h := (central_log_antitone hΓ hdef m) (Nat.sub_le k j)
    change -Real.log (conformalRadius V 0) ≤ -Real.log R at h
    exact Real.strictMonoOn_log.le_iff_le hR (conformalRadius_pos hV) |>.mp (by linarith)
  have htrap := trapping_of_large_height hc hj hV hR ht hyR'
    (hcompV.symm ▸ hmap.mono_left hball) hRmono hheight hsR hsheight
  exact no_trapping_closedBall hnh hj (by positivity : 0 < 2 * s) htrap

/-- The common shift and the three divergent energy intervals in §15.2,
conditional on the small-width radius comparison. -/
theorem vanishing_width_thirds_conditional
    (smallRadius : Specs.YeChenExp.MSmallRadius.small_width_radius_type) :
    Specs.YeChenExp.MThirds.vanishing_width_thirds_type := by
  intro c μ Γ U r m x q ζ hh
  classical
  let F := Specs.YeChenExp.Limits.freeFilter U
  let y n := lagPoint c (x n) (q n) 0
  let W n := relativeWidth c Γ (x n) (q n) m
  let height n i := (lagHeight c Γ (x n) (q n) m i).toReal
  let u n i := height n i ^ 2
  let E n := intervalEnergy c Γ (x n) (q n) m
  let v (i : ℕ) := -Real.log (centralRadius c Γ (m + i))
  obtain ⟨_, A, B, hA, hB, hrad⟩ := smallRadius c μ Γ U r m x q ζ hh
  obtain ⟨hreg, hΓ, hr, hζ, hq, hy, ⟨c₁, hc₁, hmarks⟩, _⟩ := hh.1
  have hdef : ∀ k, PuzzlePieceDefined c Γ k 0 :=
    centralOrbitAvoids_of_recurs c Γ hΓ hreg.2
  have hv := central_log_antitone hΓ hdef m
  have hadm := eventually_central_admissible c μ Γ U r m x q ζ hh.1
  have hy0 : ∀ᶠ n in F, y n ≠ 0 := by
    have he := hy.eventually_mem (isOpen_compl_singleton.mem_nhds
      (show ζ ∈ ({0} : Set ℂ)ᶜ from hζ))
    exact he.mono fun n hn h => hn (by change y n / (r n : ℂ) = 0; rw [h, zero_div])
  let K₀ := max 1 ((‖ζ‖ + 1) / c₁)
  obtain ⟨M, hM, hMbound⟩ := marked_height_bound hreg hΓ m (le_max_left _ _ : 1 ≤ K₀)
  have hterminalUpper : ∀ᶠ n in F, ‖y n‖ ≤ (‖ζ‖ + 1) * r n := by
    filter_upwards [hy.norm.eventually_lt_const (show ‖ζ‖ < ‖ζ‖ + 1 by linarith)] with n hn
    change ‖y n / (r n : ℂ)‖ < _ at hn
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le] at hn
    exact (div_lt_iff₀ (hr.1 n)).mp hn |>.le
  have hbase : ∀ᶠ n in F, PuzzleAdmissible c Γ (x n) (q n) m ∧
      (0 ∈ lagPiece c Γ (x n) (q n) m 0 ∧ y n ≠ 0) ∧
      (∀ i, 1 ≤ i → i < q n → height n i ≤ M) := by
    filter_upwards [hadm, hy0, hmarks, hterminalUpper] with n hs hn hlow hupp
    refine ⟨hs.2, ⟨?_, hn⟩, hMbound (x n) (q n) hs.2 (fun i hi hiq => ?_)⟩
    · have ha : PuzzleActive c Γ (x n) (q n) m 0 :=
        (puzzleActive_iff (Nat.zero_le _) (hs.2 0 (Nat.zero_le _))).mpr (by
          change lagPiece c Γ (x n) (q n) m 0 = centralPiece c Γ (m + 0)
          exact (puzzlePiece_eq_of_mem hs.1).symm)
      exact ha.2
    · have hlo := hlow i hi hiq
      have hk : ‖ζ‖ + 1 ≤ K₀ * c₁ := (div_le_iff₀ hc₁).mp (le_max_right _ _)
      refine ⟨norm_pos_iff.mp ((mul_pos hc₁ (hr.1 n)).trans_le hlo), hupp.trans ?_⟩
      calc
        _ ≤ (K₀ * c₁) * r n := mul_le_mul_of_nonneg_right hk (hr.1 n).le
        _ ≤ _ := by rw [mul_assoc]; gcongr

  obtain ⟨k, K, hk, hK, hquad⟩ := width_log_ratio_quadratic M hM.le
  have hwidth : ∀ᶠ n in F,
      (∀ i, 1 ≤ i → i ≤ q n → 0 < W n i) ∧
      (∀ i j, 1 ≤ i → i ≤ j → j ≤ q n → W n j ≤ W n i) ∧
      ∀ i j, 1 ≤ i → i < j → j ≤ q n →
        Real.log (W n i / W n j) ≤ K * halfOpenEnergy (u n) i j := by
    filter_upwards [hbase] with n hn
    obtain ⟨hpos, hmono, _⟩ := width_steps true c Γ (x n) (q n) m hΓ hn.1 (fun _ => hn.2.1)
    refine ⟨hpos, hmono, fun i j hi hij hj => ?_⟩
    have hc := (hquad true c Γ (x n) (q n) m i (j - 1) hΓ hn.1 (fun _ => hn.2.1)
      hi (by omega) (by omega) (fun s hs =>
        hn.2.2 s (hi.trans (mem_Icc.mp hs).1) (by have := (mem_Icc.mp hs).2; omega))).2
    change Real.log (W n i / W n (j - 1 + 1)) ≤ K * E n i (j - 1) at hc
    rw [show j - 1 + 1 = j by omega] at hc
    rw [show E n i (j - 1) = halfOpenEnergy (u n) i j by
      rw [show E n i (j - 1) = _ from energy_eq_halfOpen c (x n) Γ (q n) m i (j - 1)]
      rw [show j - 1 + 1 = j by omega]] at hc
    exact hc
  have hfirst : ∀ᶠ n in F, 1 ≤ W n 1 := by
    have hpos : 0 < centralRadius c Γ (m + 1) :=
      conformalRadius_pos (piece_riemann hΓ (hdef _) (mem_connectedComponentIn (hdef _)))
    filter_upwards [hrad, hq, hr.2.eventually_lt_const (div_pos hpos hB)] with n hn hqn hs
    by_contra! h
    have hsmall : B * r n < centralRadius c Γ (m + 1) := by
      calc
        _ < B * (centralRadius c Γ (m + 1) / B) := mul_lt_mul_of_pos_left hs hB
        _ = _ := by field_simp
    exact hsmall.not_ge (hn 1 le_rfl hqn h.le).2
  have hD : 0 < K * M ^ 2 := mul_pos hK (sq_pos_of_pos hM)
  obtain ⟨p, hp, hdiv⟩ := first_crossing W u q hK hD hh.2 (by
    filter_upwards [hbase, hwidth, hq, hfirst] with n hn hw hnq hf
    refine ⟨hnq, hf, hw.1, ?_, hw.2.2⟩
    intro i hi hiq
    have hlog := hw.2.2 i (i + 1) hi (by omega) (by omega)
    rw [halfOpenEnergy_succ (u n) (le_refl i)] at hlog
    simp [halfOpenEnergy] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ENNReal.toReal_nonneg (hn.2.2 i hi hiq) 2) hK.le))
  obtain ⟨ε, δ, hε, hδ, hblock, hshift⟩ := central_visit_spacing
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.log (B / A) / δ)
  have hN' := (div_le_iff₀ hδ).mp hN
  obtain ⟨a, d, D, had, hdiv'⟩ := select_small_drop_interval U.val u (fun _ => v)
    p q hδ N (by
      filter_upwards [hp, hrad, hwidth] with n hn hrad' hw
      refine ⟨hn.2.1, hv.monotoneOn _, ?_⟩
      have hpR := hrad' (p n) hn.1 hn.2.1.le hn.2.2.2
      have hle : p n ≤ q n - 1 := by have := hn.2.1; omega
      have hqR := hrad' (q n - 1) (hn.1.trans hle) (Nat.sub_le _ _)
        ((hw.2.1 _ _ hn.1 hle (Nat.sub_le _ _)).trans hn.2.2.2)
      have hRp : 0 < centralRadius c Γ (m + p n) := (mul_pos hA (hr.1 n)).trans_le hpR.1
      have hRq : 0 < centralRadius c Γ (m + (q n - 1)) :=
        (mul_pos hA (hr.1 n)).trans_le hqR.1
      change -Real.log (centralRadius c Γ (m + (q n - 1))) -
        -Real.log (centralRadius c Γ (m + p n)) ≤ _
      rw [neg_sub_neg, ← Real.log_div hRp.ne' hRq.ne']
      refine (Real.log_le_log (div_pos hRp hRq) ?_).trans hN'
      calc
        _ ≤ (B * r n) / (A * r n) :=
          div_le_div₀ (mul_nonneg hB.le (hr.1 n).le) hpR.2 (mul_pos hA (hr.1 n)) hqR.1
        _ = _ := mul_div_mul_right _ _ (hr.1 n).ne') hdiv
  let b (n : ℕ) := d n - 1
  have hab : ∀ᶠ n in F, 1 ≤ a n ∧ a n ≤ b n ∧ b n < q n ∧
      W n (a n) ≤ 1 ∧ Real.exp (-(K * M ^ 2)) * Real.exp (-(K * max D 0)) ≤ W n (a n) ∧
      centralLogRadiusDrop c Γ m (a n) (b n) ≤ δ := by
    filter_upwards [had, hp, hwidth] with n hs hn hw
    have hb : b n < q n := by dsimp [b]; omega
    have ha : 1 ≤ a n := hn.1.trans hs.1
    have hle : a n ≤ b n := by dsimp [b]; omega
    have hWlow : W n (p n) * Real.exp (-(K * max D 0)) ≤ W n (a n) := by
      apply width_lower_of_log_bound (hw.1 _ hn.1 hn.2.1.le) (hw.1 _ ha (by omega))
      by_cases he : p n = a n
      · rw [he, div_self (hw.1 _ ha (by omega)).ne', Real.log_one]
        positivity
      · exact (hw.2.2 _ _ hn.1 (lt_of_le_of_ne hs.1 he) (by omega)).trans
          (mul_le_mul_of_nonneg_left (hs.2.2.2.2.trans (le_max_left _ _)) hK.le)
    refine ⟨ha, hle, hb, (hw.2.1 _ _ hn.1 hs.1 (by omega)).trans hn.2.2.2,
      (mul_le_mul_of_nonneg_right hn.2.2.1 (Real.exp_pos _).le).trans hWlow, ?_⟩
    have hpos (i : ℕ) : 0 < centralRadius c Γ (m + i) :=
      conformalRadius_pos (piece_riemann hΓ (hdef _) (mem_connectedComponentIn (hdef _)))
    change Real.log (centralRadius c Γ (m + a n) / centralRadius c Γ (m + b n)) ≤ δ
    rw [Real.log_div (hpos _).ne' (hpos _).ne']
    have hd := hs.2.2.2.1
    change -Real.log (centralRadius c Γ (m + b n)) - -Real.log (centralRadius c Γ (m + a n)) ≤ δ at hd
    linarith
  have hdivE : Tendsto (fun n => E n (a n) (b n)) F atTop := by
    refine hdiv'.congr' ?_
    filter_upwards [hab] with n hn
    rw [show E n (a n) (b n) = _ from energy_eq_halfOpen c (x n) Γ (q n) m (a n) (b n),
      show b n + 1 = d n by have := hn.1; have := hn.2.1; dsimp [b] at *; omega]
  obtain ⟨C₀, hC₀, hblocks⟩ := hblock M
  let C := C₀ * M ^ (1 / 2 : ℝ)
  have hC : 0 < C := mul_pos hC₀ (Real.rpow_pos_of_pos hM _)
  have hdata : ∀ᶠ n in F, ∃ T : ℕ,
      1 ≤ T ∧ a n + T ≤ b n ∧
      Specs.YeChenExp.CSpacing.greenReturnTime c Γ (m + a n) ε = (T : ℕ∞) ∧
      ε / 2 ≤ (Specs.YeChenExp.Geometry.green (centralPiece c Γ (m + b n)) 0
        (Specs.YeChenExp.Exp.a c T)).toReal ∧
      (∀ i j, a n ≤ i → i ≤ j → j ≤ b n → j + 1 - i ≤ T → E n i j ≤ C) ∧
      (∀ s, a n + T ≤ s → s ≤ b n → PuzzleActive c Γ (x n) (q n) m s →
        PuzzleActive c Γ (x n) (q n) m (s - T) ∧
          lagPiece c Γ (x n) (q n) m s ⊆ lagPiece c Γ (x n) (q n) m (s - T)) := by
    filter_upwards [hab, hbase, hmarks, Filter.tendsto_atTop.1 hdivE (C + 1)] with n ha hbn hy he
    have hI : EnergyInterval c Γ (x n) (q n) m (a n) (b n) (c₁ * r n) :=
      ⟨hΓ, hbn.1, ha.1, ha.2.1, ha.2.2.1.le, mul_pos hc₁ (hr.1 n),
        fun i hi => hy i (ha.1.trans (mem_Icc.mp hi).1) ((mem_Icc.mp hi).2.trans_lt ha.2.2.1)⟩
    have hmax (i j : ℕ) (hi : a n ≤ i) (hij : i ≤ j) (hj : j ≤ b n) :
        intervalMaxHeight c Γ (x n) (q n) m i j ≤ M := by
      obtain ⟨s, hs, heq⟩ := (intervalMaxHeight_spec c Γ (x n) (q n) m i j hij).1
      rw [heq]
      exact hbn.2.2 s (ha.1.trans (hi.trans (mem_Icc.mp hs).1))
        (((mem_Icc.mp hs).2.trans hj).trans_lt ha.2.2.1)
    have hmax₀ (i j : ℕ) (hij : i ≤ j) :
        0 ≤ intervalMaxHeight c Γ (x n) (q n) m i j := by
      obtain ⟨_, _, heq⟩ := (intervalMaxHeight_spec c Γ (x n) (q n) m i j hij).1
      rw [heq]
      exact ENNReal.toReal_nonneg
    obtain ⟨T, hT₁, hTab, hT, hshort⟩ := finite_shift_of_large_energy
      (show C < E n (a n) (b n) by linarith)
      (fun i j hi hij hj hlen => (hblocks c Γ (x n) (q n) m _ _ _ hI (hdef _)
        ha.2.2.2.2.2 (hmax _ _ le_rfl ha.2.1 le_rfl) i j hi hij hj hlen).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hmax₀ i j hij) (hmax i j hi hij hj) (by norm_num)) hC₀.le))
      ha.2.1
    obtain ⟨hg, hn⟩ := hshift c Γ (x n) (q n) m _ _ _ hI (hdef _) ha.2.2.2.2.2 T hT
    exact ⟨T, hT₁, hTab, hT, hg, hshort, hn⟩
  let Q (n T : ℕ) :=
    1 ≤ T ∧ a n + T ≤ b n ∧
    Specs.YeChenExp.CSpacing.greenReturnTime c Γ (m + a n) ε = (T : ℕ∞) ∧
    ε / 2 ≤ (Specs.YeChenExp.Geometry.green (centralPiece c Γ (m + b n)) 0
      (Specs.YeChenExp.Exp.a c T)).toReal ∧
    (∀ i j, a n ≤ i → i ≤ j → j ≤ b n → j + 1 - i ≤ T → E n i j ≤ C) ∧
    (∀ s, a n + T ≤ s → s ≤ b n → PuzzleActive c Γ (x n) (q n) m s →
      PuzzleActive c Γ (x n) (q n) m (s - T) ∧
        lagPiece c Γ (x n) (q n) m s ⊆ lagPiece c Γ (x n) (q n) m (s - T))
  let T n := if h : ∃ t, Q n t then Classical.choose h else 0
  have hT : ∀ᶠ n in F, Q n (T n) :=
    hdata.mono fun n hn => by rw [show T n = Classical.choose hn from dite_eq_left hn]; exact Classical.choose_spec hn
  have htrim : ∀ᶠ n in F, (∀ i ∈ Ico (a n) (d n), u n i ≤ M ^ 2) ∧
      ∀ i j, a n ≤ i → i ≤ j → j ≤ d n → j - i ≤ T n →
        halfOpenEnergy (u n) i j ≤ C := by
    filter_upwards [hT, hbase, hab, had] with n ht hn ha hd
    have hdb : b n + 1 = d n := by have := ha.1; have := ha.2.1; dsimp [b] at *; omega
    refine ⟨fun i hi => ?_, fun i j hi hij hj hlen => ?_⟩
    · obtain ⟨hil, hir⟩ := mem_Ico.mp hi
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg
        (hn.2.2 i (ha.1.trans hil) (hir.trans_le hd.2.2.1)) 2
    · by_cases he : i = j
      · simpa [he, halfOpenEnergy] using hC.le
      · have hj₁ : j - 1 + 1 = j := by omega
        have hbnd := ht.2.2.2.2.1 i (j - 1) hi (by omega) (by omega) (by omega)
        rw [show E n i (j - 1) = _ from energy_eq_halfOpen c (x n) Γ (q n) m i (j - 1),
          hj₁] at hbnd
        exact hbnd
  obtain ⟨l, H, hlH, hleft, hmid, hright⟩ :=
    tendsto_trimmed_thirds u a d T (fun _ _ => sq_nonneg _) htrim hdiv'
  let h n := H n - 1
  let w := (Real.exp (-(K * M ^ 2)) * Real.exp (-(K * max D 0))) * Real.exp (-(K * C))
  refine ⟨ε, w, C, hε, by dsimp [w]; positivity, hC, a, b, T, l, h, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hab, hlH, hT, hwidth] with n ha hl ht hw
    have haT : a n + T n ≤ b n := ht.2.1
    have hT₁ : 1 ≤ T n := ht.1
    have hna : 1 ≤ a n := ha.1
    have hbq : b n < q n := ha.2.2.1
    have hlog := hw.2.2 (a n) (a n + T n) hna (by omega) (by omega)
    have hs := ht.2.2.2.2.1 (a n) (a n + T n - 1) le_rfl (by omega) (by omega) (by omega)
    rw [show E n (a n) (a n + T n - 1) = _ from
      energy_eq_halfOpen c (x n) Γ (q n) m (a n) (a n + T n - 1),
      show a n + T n - 1 + 1 = a n + T n by omega] at hs
    have hlow := width_lower_of_log_bound (hw.1 _ hna (by omega))
      (hw.1 _ (by omega) (by omega)) (hlog.trans (mul_le_mul_of_nonneg_left hs hK.le))
    have hl₁ := hl.1
    have hl₂ := hl.2.1
    have hl₃ := hl.2.2
    refine ⟨hna, hl₁, by dsimp [h]; omega, by dsimp [h, b] at *; omega, hbq, hT₁,
      haT, ha.2.2.2.1,
      (mul_le_mul_of_nonneg_right ha.2.2.2.2.1 (Real.exp_pos _).le).trans hlow,
      hw.2.1 _ _ hT₁ (by omega) (by omega), ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩
  · refine hleft.congr' ?_
    filter_upwards [hab] with n ha
    exact halfOpen_trim_eq_energy c (x n) Γ (q n) m (a n) (l n) (T n) ha.1
  · refine hmid.congr' ?_
    filter_upwards [hab, hlH] with n ha hl
    exact halfOpen_trim_eq_energy c (x n) Γ (q n) m (l n) (H n) (T n) (ha.1.trans hl.1.le)
  · refine hright.congr' ?_
    filter_upwards [hab, hlH] with n ha hl
    have hp : 1 ≤ H n := ha.1.trans (hl.1.le.trans hl.2.1.le)
    have he : h n + 1 = H n := by dsimp [h]; omega
    rw [he]
    exact halfOpen_trim_eq_energy c (x n) Γ (q n) m (H n) (d n) (T n) hp

end YeChenExp

theorem _root_.«YeChenExp».«vanishing_width_thirds» : _root_.«Specs».«YeChenExp».«MThirds».«vanishing_width_thirds_type» :=
  @_root_.«YeChenExp».«vanishing_width_thirds_conditional» (@_root_.«YeChenExp».«small_width_radius»)
