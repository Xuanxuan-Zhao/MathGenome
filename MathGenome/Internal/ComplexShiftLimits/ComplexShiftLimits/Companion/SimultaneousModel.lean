import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SimultaneousModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PhaseModelBridge
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WindowIntegral
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.ModelError

open Filter LocalUniformity
open scoped BigOperators Topology

namespace ComplexShiftLimits.Companion.SimultaneousModel

open SimultaneousModelSpec

noncomputable section

def error : errorType := SimultaneousModelSpec.error

theorem tieRule_exists : tieRuleExistsStatement := ShiftLimits.ModelError.tieRule_exists

private theorem phase_oneBounded (f : ShiftSpec.Phase) : OneBounded f.toArithmeticSequence :=
  (ShiftLimits.Phase.arithmeticSequence_properties f).2.1

private theorem phase_coprimeMultiplicative (f : ShiftSpec.Phase) :
    CoprimeMultiplicative f.toArithmeticSequence :=
  fun m n hm hn _ => (ShiftLimits.Phase.arithmeticSequence_properties f).1.2 m n hm hn

private theorem choice_admissible (f : ShiftSpec.Phase) (X : ℝ) (a : ModelPair)
    (ha : ModelSpec.IsChoice f.toArithmeticSequence X a) : AnalyticDataSpec.AdmissiblePair X a :=
  (ha.2 (fun hz => Circle.coe_ne_zero (f 1) (hz 1 Nat.one_pos))).1

theorem selected_model : selectedModelStatement := by
  intro select hselect f X hX
  let a := select f X
  have ha := choice_admissible f X a (hselect f X hX)
  obtain ⟨g, hg⟩ := PhaseModelBridge.model_phase f X a hX ha
  refine ⟨ha, g, hg, fun p hp => ?_⟩
  rw [hg p hp.pos]
  simpa only [pow_one] using PhaseModelBridge.model_prime_pow f X a hX ha p 1 hp Nat.one_pos

theorem coefficient_bound : coefficientBoundStatement := by
  intro select hselect ε hε
  obtain ⟨X₀, hbound⟩ :=
    eventually_atTop.mp (OrdinaryV89.Simultaneous.simultaneousApproximation.1 ε hε)
  refine ⟨max X₀ (Real.exp 1), fun X f hX => ?_⟩
  exact hbound X ((le_max_left _ _).trans hX) f.toArithmeticSequence (select f X)
    (phase_oneBounded f) (phase_coprimeMultiplicative f)
    (hselect f X ((le_max_right _ _).trans hX))

theorem mean_bound : meanBoundStatement := by
  intro select hselect s hs ε hε
  obtain ⟨X₀, H₀, hmean⟩ :=
    OrdinaryV89.Simultaneous.simultaneousApproximation.2.1 s hs ε hε
  refine ⟨max X₀ (Real.exp 1), H₀, fun X H f hX hH hHpos hHX => ?_⟩
  exact hmean X H f.toArithmeticSequence (select f X) ((le_max_left _ _).trans hX)
    hH ⟨hHpos, hHX⟩ (phase_oneBounded f) (phase_coprimeMultiplicative f)
    (hselect f X ((le_max_right _ _).trans hX))

theorem mean_along_sequences : meanAlongSequencesStatement := by
  intro select hselect s hs X H hX hH hadm ε hε
  obtain ⟨X₀, H₀, hbound⟩ := mean_bound select hselect s hs ε hε
  filter_upwards [hX.eventually (eventually_ge_atTop X₀),
    hH.eventually (eventually_ge_atTop H₀), hH.eventually (eventually_gt_atTop (0 : ℝ)),
    hadm] with j hjX hjH hjpos hjadm f
  exact hbound (X j) (H j) f hjX hjH hjpos hjadm

theorem rough_bound : roughBoundStatement := by
  intro select hselect δ hδ
  obtain ⟨K, hK, hev⟩ := OrdinaryV89.Simultaneous.simultaneousApproximation.2.2.2 δ hδ
  obtain ⟨X₀, hbound⟩ := eventually_atTop.mp hev
  refine ⟨2 * K, max X₀ (Real.exp 1), by positivity, fun X f hX hc => ?_⟩
  have hlarge : ModelSpec.LargeScale X := (le_max_right _ _).trans hX
  have ha := hselect f X hlarge
  rw [PhaseModelBridge.roughDistance_eq_two_mul f X (select f X) hlarge
    (choice_admissible f X (select f X) ha)]
  exact mul_le_mul_of_nonneg_left (hbound X ((le_max_left _ _).trans hX) f.toArithmeticSequence
    (select f X) (phase_oneBounded f) (phase_coprimeMultiplicative f) ha hc) (by norm_num)

theorem staircase : staircaseStatement := by
  classical
  intro P hcutoff
  by_contra h
  push Not at h
  let next (x y : ℝ) : ℝ × ℝ :=
    ((h x y).choose, (h x y).choose_spec.choose)
  have hnext (x y : ℝ) :
      x ≤ (next x y).1 ∧ y ≤ (next x y).2 ∧
        0 < (next x y).2 ∧ (next x y).2 ≤ (next x y).1 ∧ ¬ P (next x y).1 (next x y).2 :=
    (h x y).choose_spec.choose_spec
  let samples : ℕ → ℝ × ℝ := Nat.rec (next 0 0)
    (fun _ p => next (p.1 + 1) (p.2 + 1))
  let X (n : ℕ) := (samples n).1
  let H (n : ℕ) := (samples n).2
  have hstepX (n : ℕ) : X n + 1 ≤ X (n + 1) :=
    (hnext (X n + 1) (H n + 1)).1
  have hstepH (n : ℕ) : H n + 1 ≤ H (n + 1) :=
    (hnext (X n + 1) (H n + 1)).2.1
  have hmonoX : StrictMono X := strictMono_nat_of_lt_succ fun n => by linarith [hstepX n]
  have hmonoH : StrictMono H := strictMono_nat_of_lt_succ fun n => by linarith [hstepH n]
  have hbad (n : ℕ) : 0 < H n ∧ H n ≤ X n ∧ ¬ P (X n) (H n) := by
    cases n with
    | zero => exact (hnext 0 0).2.2
    | succ n => exact (hnext (X n + 1) (H n + 1)).2.2
  have hHge (n : ℕ) : (n : ℝ) ≤ H n := by
    induction n with
    | zero => exact_mod_cast (hbad 0).1.le
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [hstepH n]
  have hcofinal (x : ℝ) : ∃ n, x ≤ X n := by
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact ⟨n, hn.trans ((hHge n).trans (hbad n).2.1)⟩
  let index (x : ℝ) : ℕ := Nat.find (hcofinal x)
  let L (x : ℝ) : ℝ := H (index x)
  have hindex (x : ℝ) : x ≤ X (index x) := Nat.find_spec (hcofinal x)
  have hindex_min (x : ℝ) (n : ℕ) (hn : x ≤ X n) : index x ≤ n :=
    Nat.find_min' (hcofinal x) hn
  have hmonoL : Monotone L := fun x y hxy =>
    hmonoH.monotone (hindex_min x (index y) (hxy.trans (hindex y)))
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop (X n)] with x hx
    have hi : n ≤ index x := hmonoX.le_iff_le.mp (hx.trans (hindex x))
    exact hn.trans ((hHge n).trans (hmonoH.monotone hi))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hcutoff L hmonoL hL)
  obtain ⟨n, hn⟩ := hcofinal Y
  exact (hbad n).2.2 (hY (X n) hn (H n) (hmonoH.monotone (hindex_min (X n) n le_rfl))
    (hbad n).1 (hbad n).2.1)

theorem integer_mean_eq : integerMeanEqStatement := by
  intro select s m X f
  let b := AnalyticDataSpec.remainder f.toArithmeticSequence X (select f X)
  change (∑ u ∈ Finset.Ioc X (2 * X), CubeWindows.A s m b u) / (X : ℝ) =
    AnalyticData.meanLocalGowers s b X m
  rw [WindowIntegral.meanLocalGowers, Finset.expect_eq_sum_div_card, Nat.card_Ioc]
  rw [show 2 * X - X = X by omega]

theorem error_finite_nonnegative : errorFiniteNonnegativeStatement :=
  ShiftLimits.ModelError.delta_finite_nonnegative

theorem error_tendsto_zero : errorTendstoZeroStatement :=
  ShiftLimits.ModelError.delta_tendsto_zero

end

end ComplexShiftLimits.Companion.SimultaneousModel
