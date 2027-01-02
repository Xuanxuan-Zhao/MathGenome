import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DigitObstructions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.MetricNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

namespace PC2D1.FND05.DigitObstructions
open MetricNames RationalCodes Enumeration Filter Topology
noncomputable section

private theorem pos (n) : 0 < error n := by unfold error; positivity

private theorem constantValid (r : ℚ) : Valid center (fun _ => code r) (r : ℝ) := by
  intro n
  simpa [center, rat_code] using pos n

private theorem nearby (r : ℚ) (n : ℕ) (x : ℝ) (hx : |↑r - x| < error n) :
    ∃ q, Valid center q x ∧ Agrees (fun _ => code r) q n := by
  choose a ha using fun j => Metric.denseRange_iff.mp centersTheorem.1 x _ (pos j)
  refine ⟨fun i => if i < n then code r else a i, fun i => ?_, fun i hi => (ite_eq_left hi).symm⟩
  dsimp
  split
  · rename_i h
    rw [center, rat_code, Real.dist_eq]
    exact hx.trans_le ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) h.le))
  · rw [dist_comm]; exact ha i

private theorem fails (P : ℝ → Prop) (h : P 0)
    (bad : ∀ ε : ℝ, 0 < ε → ¬ P ε ∨ ¬ P (-ε)) : ¬ OpenTest P := by
  rintro ⟨T,ht,ho⟩
  have v := constantValid 0
  rw [Rat.cast_zero] at v
  obtain ⟨n,hn⟩ := ho _ ((ht _ _ v).mpr h)
  have hp := pos n
  have good (x : ℝ) (hx : |x| < error n) : P x := by
    obtain ⟨q,hq,he⟩ := nearby 0 n x (by simpa using hx)
    exact (ht _ _ hq).mp (hn _ he)
  rcases bad (error n / 2) (by positivity) with a|a
  · exact a (good _ (by rw [abs_of_pos (by positivity)]; linarith))
  · exact a (good _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith))

theorem tests : testsSpec := by
  exact ⟨fails _ rfl (fun _ h => .inl h.ne'), fails _ le_rfl
    (fun _ h => .inr (not_le.mpr (neg_neg_of_pos h))), fails _ le_rfl
    (fun _ h => .inl (not_le.mpr h))⟩

private theorem bounds {d x} (h : Decimal d x) (n : ℕ) :
    0 ≤ x - (partialDecimal d n : ℝ) ∧
    x - (partialDecimal d n : ℝ) ≤ (10 ^ n : ℝ)⁻¹ := by
  let s := fun k => (partialDecimal d k : ℝ)
  have inc : Monotone s := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [s, partialDecimal, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat]
    exact le_add_of_nonneg_right (by positivity)
  have dec : Antitone (fun k => s k + (10 ^ k : ℝ)⁻¹) := by
    apply antitone_nat_of_succ_le
    intro k
    have hd : (d k : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ (h.1 k)
    simp only [s, partialDecimal, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat]
    simp only [pow_succ, mul_inv_rev, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ (10 ^ k : ℝ)⁻¹ by positivity)]
  refine ⟨sub_nonneg.mpr (le_of_tendsto_of_tendsto tendsto_const_nhds h.2
    (eventually_atTop.2 ⟨n,fun k hk => inc hk⟩)), sub_le_iff_le_add'.mpr ?_⟩
  apply le_of_tendsto h.2
  exact eventually_atTop.2 ⟨n,fun k hk =>
    (le_add_of_nonneg_right (show 0 ≤ (10 ^ k : ℝ)⁻¹ by positivity)).trans (dec hk)⟩

theorem reverse : reverseSpec := by
  let step := fun a : ℕ × ℕ × ℕ => code (rat a.2.2 + (a.2.1 : ℚ) / 10^(a.1+1))
  have pw : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have den : Q (fun a : ℕ × ℕ × ℕ => 10^(a.1+1)) := by
    simpa using Q.nat (pw.comp (Primrec.const 10)
      (Primrec.succ.comp (Primrec.fst : Primrec (@Prod.fst ℕ (ℕ × ℕ)))))
  refine ⟨step, ?_, ?_⟩
  · simp only [step, div_eq_mul_inv]
    exact ((Q.read (.comp .snd .snd)).add ((Q.nat (.comp .fst .snd)).mul den.inv)).encode
  intro d x h r
  have eq (n) : r n = code (partialDecimal d n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (n,d n,r n) = _
      simp [ih,step,rat_code,partialDecimal]
  have b (n) : 0 ≤ x - center (r n) ∧ x - center (r n) ≤ (10 ^ n : ℝ)⁻¹ := by
    simpa [center,eq,rat_code] using bounds h n
  refine ⟨eq,b, (shiftTheorem center r x).2 (fun n => ?_)⟩
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (b n).1]
  exact (b n).2.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n))

theorem obstruction : obstructionSpec := by
  rintro ⟨F,hF,hc⟩
  let p : Name := fun _ => code (1/2)
  have v : Valid center p (1/2) := by simpa [p] using constantValid (1/2)
  obtain ⟨n,hn⟩ := hc _ (by constructor <;> norm_num) p v
  let t := min (error n) 1 / 4
  have hp := pos n
  have ht : 0 < t := by unfold t; positivity
  have he : t < error n := by unfold t; linarith [min_le_left (error n) 1]
  have hs : t < 1/2 := by unfold t; linarith [min_le_right (error n) 1]
  have interval (y : ℝ) (hy : |1/2 - y| < error n) (hi : y ∈ Set.Ioo (0 : ℝ) 1) :
      0 ≤ y - (F p 0 : ℝ)/10 ∧ y - (F p 0 : ℝ)/10 ≤ 10⁻¹ := by
    obtain ⟨q,hq,ha⟩ := nearby (1/2) n y (by simpa using hy)
    rw [hn y hi q hq ha]
    simpa [partialDecimal] using bounds (hF _ hi q hq) 1
  have a := interval (1/2 - t) (by rw [abs_lt]; constructor <;> linarith)
    (by constructor <;> linarith)
  have b := interval (1/2 + t) (by rw [abs_lt]; constructor <;> linarith)
    (by constructor <;> linarith)
  rcases Nat.lt_or_ge (F p 0) 5 with h|h
  · have : (F p 0 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ h
    linarith
  · have : (5 : ℝ) ≤ F p 0 := by exact_mod_cast h
    linarith

open BoundedRun (H_pr stable)
private def stage (e i : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n a => if BoundedRun.H e i n = 1 then a else n+1)

private abbrev Input := ℕ × ℕ × ℕ

private theorem stagePR : Primrec (fun a : Input => stage a.1 a.2.1 a.2.2) := by
  unfold stage
  exact Primrec.nat_rec' (h := fun a : Input => fun b : ℕ × ℕ =>
    if BoundedRun.H a.1 a.2.1 b.1 = 1 then b.2 else b.1+1)
    (.comp .snd .snd) (.const 0)
    (Primrec.ite (Primrec.eq.comp (H_pr.comp
      ((Primrec.fst.comp .fst).pair (((Primrec.fst.comp .snd).comp .fst).pair
        (Primrec.fst.comp .snd)))) (.const 1))
      (.comp .snd .snd) (.comp .succ (.comp .fst .snd))).to₂

private def estimate (e i n : ℕ) : ℚ :=
  if BoundedRun.H e i n = 1 then (2 ^ stage e i n : ℚ)⁻¹ else 0

private theorem estimateQ : Q (fun a : Input => estimate a.1 a.2.1 a.2.2) := by
  have p : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have u : Q (fun a : Input => 2 ^ stage a.1 a.2.1 a.2.2) := by
    simpa using Q.nat (p.comp (.const 2) stagePR)
  exact Q.branch (Primrec.eq.comp H_pr (.const 1)) u.inv (Q.const 0)

private theorem estimate_ok (e i : ℕ) :
    ∃ y : ℝ, 0 ≤ y ∧ (y = 0 ↔ i ∉ W e) ∧ ∀ n, |(estimate e i n : ℝ) - y| < error n := by
  by_cases h : ∃ s, BoundedRun.H e i s = 1
  · let s := Nat.find h
    have hs : BoundedRun.H e i s = 1 := Nat.find_spec h
    have halted (n) (hn : s ≤ n) := (stable e i s n hn hs).1
    have early (n) (hn : n < s) : BoundedRun.H e i n ≠ 1 := Nat.find_min h hn
    have left (n) (hn : n ≤ s) : stage e i n = n := by
      cases n with
      | zero => rfl
      | succ n => exact ite_eq_right (early n hn)
    have right (n) (hn : s ≤ n) : stage e i n = s := by
      induction n,hn using Nat.le_induction with
      | base => exact left s le_rfl
      | succ n hn ih =>
        change (if BoundedRun.H e i n = 1 then stage e i n else n+1) = s
        rw [ite_eq_left (halted n hn),ih]
    refine ⟨error s,(pos s).le,iff_of_false (pos s).ne'
      (not_not.mpr ((EnumConversions.memW e i).mpr h)),fun n => ?_⟩
    rcases lt_or_ge n s with hn|hn
    · simp only [estimate, ite_eq_right (early n hn), Rat.cast_zero, zero_sub, abs_neg,
        abs_of_pos (pos s)]
      unfold error
      exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (pow_lt_pow_right₀ (by norm_num) hn)
    · simp [estimate,halted n hn,right n hn,error]
  · refine ⟨0,le_rfl,iff_of_true rfl (mt (EnumConversions.memW e i).mp h),fun n => ?_⟩
    have hn : BoundedRun.H e i n ≠ 1 := fun a => h ⟨n,a⟩
    simpa [estimate,hn] using pos n

theorem coding : codingSpec := by
  choose y hy using estimate_ok
  have eq (e i) : -y e i = 0 ↔ i ∉ W e := neg_eq_zero.trans (hy e i).2.1
  have ge (e i) : 0 ≤ -y e i ↔ i ∉ W e := by
    rw [← eq]
    have := (hy e i).1
    constructor <;> intro <;> linarith
  have le (e i) : - -y e i ≤ 0 ↔ i ∉ W e := by rw [← ge]; simp
  refine ⟨fun e i n => code (-estimate e i n),fun e i n => code (estimate e i n),
    fun e i => -y e i,estimateQ.neg.encode,estimateQ.encode,?_,?_,?_,?_⟩
  · intro e i
    refine ⟨fun n => ?_, fun n => ?_, eq e i, ge e i, le e i⟩
    · simp only [center,rat_code,Rat.cast_neg,Real.dist_eq,neg_sub_neg,abs_sub_comm (y e i)]
      exact (hy e i).2.2 n
    · simpa [center,rat_code,Real.dist_eq] using (hy e i).2.2 n
  · have he : {e | -y e e = 0} = Kᶜ := Set.ext fun e => eq e e
    rw [he]
    exact C02_02.notCEComplK
  · have he : {e | 0 ≤ -y e e} = Kᶜ := Set.ext fun e => ge e e
    rw [he]
    exact C02_02.notCEComplK
  · have he : {e | - -y e e ≤ 0} = Kᶜ := Set.ext fun e => le e e
    rw [he]
    exact C02_02.notCEComplK

end
end PC2D1.FND05.DigitObstructions
