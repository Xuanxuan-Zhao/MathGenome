import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CoverGame
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_05
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Positivity

namespace PC2D1.FND06.CoverGame
open FND05.SequenceTrees GameRules MeasureTheory TopologicalSpace Set
open scoped ENNReal List
noncomputable section
abbrev Strat := FND05.SequenceTrees.Tree Move
variable {μ : Measure Cantor} {F : Set (Cantor × Cantor)} {ε : ℝ} {S : Strat}

private instance : Countable (Clopens Cantor) :=
  Clopens.countable_iff_secondCountable.mpr inferInstance

private lemma step (z : Stream Move) (n : ℕ) :
    initial z (n+1) = initial z n ++ [z n] := by
  unfold initial
  rw [List.ofFn_succ_last]
  rfl

private lemma legalMove {z : Stream Move} (hz : z ∈ body (positions μ ε)) (n : ℕ) :
    allowed μ ε n (z n) := by
  have h := hz (n+1)
  rw [step] at h
  simpa only [length_initial] using h (initial z n) (z n) (List.prefix_refl _)

private lemma play {P : Player} (hs : Strategy (game μ F ε) P S)
    (m : ℕ → Move) (hm : ∀ n, turn (initial m n) ≠ P → allowed μ ε n (m n)) :
    ∃ z ∈ body S, ∀ n, turn (initial m n) ≠ P → z n = m n := by
  classical
  obtain ⟨hr, hsub, hp, hall, _⟩ := (strategy_iff _ _ _).mp hs
  have next (s : {s // s ∈ S.val}) :
      ∃ a, s.val ++ [a] ∈ S.val ∧ (turn s.val ≠ P → a = m s.val.length) := by
    by_cases h : turn s.val = P
    · obtain ⟨a,ha⟩ := hp _ s.property
      exact ⟨a,ha,fun hn => (hn h).elim⟩
    · exact ⟨_, hall _ s.property h _ (extend (hsub s.property)
        (hm _ (by simpa [turn, length_initial] using h))), fun _ => rfl⟩
  choose a ha he using next
  let t : ℕ → {s // s ∈ S.val} := Nat.rec ⟨[],hr⟩ (fun _ s => ⟨_, ha s⟩)
  let z := fun n => a (t n)
  have ht (n : ℕ) : initial z n = (t n).val := by
    induction n with
    | zero => simp [initial,t]
    | succ n ih => rw [step, ih]
  refine ⟨z, fun n => (ht n).symm ▸ (t n).property, ?_⟩
  intro n hn
  have hl : (t n).val.length = n := by rw [← ht, length_initial]
  simpa only [hl] using he (t n) (by simpa [turn, hl, length_initial] using hn)

private instance : PolishSpace Cantor := by
  let := TopologicalSpace.metrizableSpaceMetric Cantor
  infer_instance

theorem analytic_outputs (S : Strat) :
    Analytic.analytic ((fun z => (pair z).1) '' body S) := by
  obtain ⟨e,he⟩ := exists_surjective_nat Move
  let D : Baire → Stream Move := fun w n => e (w n)
  let R : Set (Cantor × Baire) := {p | D p.2 ∈ body S ∧ p.1 = (pair (D p.2)).1}
  apply (Analytic.analytic_iff_project _).mpr
  refine ⟨R, ?_, ?_⟩
  · apply IsClosed.inter
    · change IsClosed {p : Cantor × Baire | ∀ n, initial (D p.2) n ∈ S.val}
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro n
      let T : Set (Fin n → ℕ) := {v | List.ofFn (fun i => e (v i)) ∈ S.val}
      exact (isClosed_discrete T).preimage
        (show Continuous (fun p : Cantor × Baire => fun i : Fin n => p.2 i.val) from
          continuous_pi fun i => (continuous_apply _).comp continuous_snd)
    · apply isClosed_eq continuous_fst
      apply continuous_pi
      intro i
      exact (continuous_of_discreteTopology
        (f := fun j => ((e j).elim id (fun _ => (false,false))).1)).comp
          ((continuous_apply (2*i)).comp continuous_snd)
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      choose w hw using fun n => he (z n)
      have hd : D w = z := funext hw
      exact ⟨(_,w), ⟨hd.symm ▸ hz, by simp [hd]⟩, rfl⟩
    · rintro ⟨p,⟨hp,hx⟩,rfl⟩
      exact ⟨_,hp,hx.symm⟩

variable [IsProbabilityMeasure μ]

/-- Approximate the open cover in measure, also including one enumerated
clopen at each stage to force pointwise exhaustion even on null sets. -/
private lemma small_cover {A : Set Cantor} (ha : μ A = 0) (he : 0 < ε) :
    ∃ V : ℕ → Clopens Cantor, (∀ i, μ (V i : Set Cantor) ≤ budget ε i) ∧
      ∀ x ∈ A, ∃ i, x ∈ V i := by
  classical
  have pos (n : ℕ) : 0 < budget ε n := by
    unfold budget
    exact pos_of_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr he).ne' (pow_ne_zero _ (by norm_num)))
  obtain ⟨L,hL,hLc,hsmall⟩ := compactInnerRegular μ
    (NullMeasurableSet.of_null ha).compl _ (pos 0)
  let U := Lᶜ
  have hu : IsOpen U := hLc.isClosed.isOpen_compl
  have hu0 : μ U < budget ε 0 := by
    rw [← measure_sdiff_null ha, show U \ A = Aᶜ \ L by ext; simp [U,and_comm]]
    exact hsmall
  let E := {v : Clopens Cantor // (v : Set Cantor) ⊆ U}
  have : Nonempty E := ⟨⟨⊥, by simp⟩⟩
  obtain ⟨e,hsur⟩ := exists_surjective_nat E
  have approx (i : ℕ) : ∃ C : Clopens Cantor, (C : Set Cantor) ⊆ U ∧
      (e i).val ≤ C ∧ μ (U \ C) < budget ε (i+1) := by
    obtain ⟨K,hk,hkc,hm⟩ := compactInnerRegular μ hu.measurableSet.nullMeasurableSet _ (pos (i+1))
    obtain ⟨B,hb,hkb,hbu⟩ := exists_clopen_of_closed_subset_open hkc.isClosed hu hk
    refine ⟨⟨B ∪ (e i).val, hb.union (e i).val.isClopen⟩,
      union_subset hbu (e i).property, subset_union_right, ?_⟩
    exact lt_of_le_of_lt (measure_mono (sdiff_subset_sdiff_right
      (hkb.trans subset_union_left))) hm
  choose C hc hinc hm using approx
  let D : ℕ → Clopens Cantor := fun n => Nat.casesOn n ⊥ C
  refine ⟨fun i => C i \ D i, ?_, ?_⟩
  · intro i
    rw [Clopens.coe_sdiff]
    apply le_trans (measure_mono (sdiff_subset_sdiff_left (hc i)))
    cases i with
    | zero => simpa [D] using hu0.le
    | succ i => exact (hm i).le
  · intro x hx
    obtain ⟨B,hb,hxb,hbu⟩ := exists_isClopen_mem_of_isOpen hu (show x ∈ U from fun h => hL h hx)
    obtain ⟨i,hi⟩ := hsur ⟨⟨B,hb⟩,hbu⟩
    have hxi : x ∈ C i := hinc i (by rw [hi]; exact hxb)
    clear hi
    induction i with
    | zero => exact ⟨0, hxi, by simp [D]⟩
    | succ i ih =>
      by_cases h : x ∈ C i
      · exact ih h
      · exact ⟨i+1,hxi,h⟩

theorem no_first_win
    (hinner : ∀ B : Set Cantor, MeasurableSet B → B ⊆ Prod.fst '' F → μ B = 0)
    (he : 0 < ε) (hw : Winning (game μ F ε) .I S) : False := by
  let A := (fun z => (pair z).1) '' body S
  have hsub : A ⊆ Prod.fst '' F := by
    rintro _ ⟨z,hz,rfl⟩
    have h : z ∈ (game μ F ε).payoff := hw.2 z hz
    exact ⟨_,h.2.1,rfl⟩
  have han : Analytic.standardAnalytic A :=
    ⟨_,inferInstance, BorelSpace.measurable_eq, analytic_outputs S⟩
  have hm : NullMeasurableSet A μ := Regularity.generated_universal
    (MeasurableSpace.measurableSet_generateFrom han) μ inferInstance
  obtain ⟨B,hb,hbm,heq⟩ := hm.exists_measurable_subset_ae_eq
  have ha : μ A = 0 := (measure_congr heq).symm.trans (hinner B hbm (hb.trans hsub))
  obtain ⟨V,hV,hcover⟩ := small_cover ha he
  let m : ℕ → Move := fun n => .inr (V (n/2))
  obtain ⟨z,hz,hzv⟩ := play hw.1 m (by
    intro n hn
    simp [turn, length_initial] at hn
    exact ⟨by omega,hV _⟩)
  obtain ⟨i,hi⟩ := hcover _ (show (pair z).1 ∈ A from ⟨z,hz,rfl⟩)
  have h : z ∈ (game μ F ε).payoff := hw.2 z hz
  apply h.2.2 i
  have eq := hzv (2*i+1) (by simp [turn,length_initial])
  simpa [reply,eq,m,show (2*i+1)/2 = i by omega] using hi

omit [IsProbabilityMeasure μ] in
private lemma responses (hs : Strategy (game μ F ε) .II S) :
    ∃ z : Stream Bits → Stream Move, ∀ b, z b ∈ body S ∧ ∀ i, z b (2*i) = .inl (b i) := by
  have h (b : Stream Bits) : ∃ z ∈ body S, ∀ i, z (2*i) = .inl (b i) := by
    let m : ℕ → Move := fun n => .inl (b (n/2))
    obtain ⟨z,hz,he⟩ := play hs m (by
      intro n hn
      simpa [turn,length_initial,allowed,m] using hn)
    exact ⟨z,hz,fun i => by simpa [m] using he (2*i) (by simp [turn,length_initial])⟩
  exact Classical.axiomOfChoice h

omit [IsProbabilityMeasure μ] in
private lemma same_reply (hs : Strategy (game μ F ε) .II S)
    {z w : Stream Move} (hz : z ∈ body S) (hw : w ∈ body S) (i : ℕ)
    (he : ∀ j ≤ i, z (2*j) = w (2*j)) : reply z i = reply w i := by
  have eq (n : ℕ) (hn : n ≤ 2*i+2) : initial z n = initial w n := by
    induction n with
    | zero => simp [initial]
    | succ n ih =>
      have h := ih (by omega)
      rw [step,step,h]
      suffices e : z n = w n by rw [e]
      by_cases hn2 : n % 2 = 0
      · simpa only [show 2*(n/2) = n by omega] using he (n/2) (by omega)
      · have u := ((strategy_iff _ _ _).mp hs).2.2.2.2 _ (hw n)
          (by simp [turn,length_initial,hn2])
        exact u.unique (by rw [← h, ← step]; exact hz _) (by rw [← step]; exact hw _)
  have e := eq (2*i+1+1) le_rfl
  rw [step z,step w,eq (2*i+1) (by omega)] at e
  have h : z (2*i+1) = w (2*i+1) := by simpa using e
  simp [reply,h]

omit [IsProbabilityMeasure μ] in
private lemma reply_bound (hs : Strategy (game μ F ε) .II S)
    {z : Stream Move} (hz : z ∈ body S) (i : ℕ) :
    μ (reply z i : Set Cantor) ≤ budget ε i := by
  have h := legalMove (μ := μ) (ε := ε) (z := z)
    (fun n => ((strategy_iff _ _ _).mp hs).2.1 (hz n)) (2*i+1)
  unfold reply
  cases e : z (2*i+1) <;> simp [e,allowed,show (2*i+1)/2 = i by omega] at h ⊢
  exact h

private lemma total_budget (ε : ℝ) :
    (∑' i : ℕ, (4 : ℝ≥0∞)^(i+1) * budget ε i) = 8 * ENNReal.ofReal ε := by
  have half : (4 : ℝ≥0∞) * (1/8) = 2⁻¹ := by
    have e := congrArg ENNReal.ofReal (show (4 : ℝ) * (1/8) = 1/2 by norm_num)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num)] at e
    simpa using e
  have factor (i : ℕ) : (4 : ℝ≥0∞)^(i+1) * budget ε i =
      (4 * ENNReal.ofReal ε) * (2⁻¹)^i := by
    rw [← half, mul_pow, pow_succ, budget]
    ac_rfl
  simp_rw [factor]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    mul_right_comm]
  norm_num

omit [IsProbabilityMeasure μ] in
theorem second_bound (hw : Winning (game μ F ε) .II S) :
    μ (Prod.fst '' F) ≤ 8 * ENNReal.ofReal ε := by
  classical
  obtain ⟨z,hz⟩ := responses hw.1
  let pad (i : ℕ) (u : Fin (i+1) → Bits) : Stream Bits :=
    fun j => if h : j < i+1 then u ⟨j,h⟩ else (false,false)
  let V (i : ℕ) (u : Fin (i+1) → Bits) : Set Cantor := reply (z (pad i u)) i
  have cover : Prod.fst '' F ⊆ ⋃ i, ⋃ u, V i u := by
    rintro _ ⟨p,hp,rfl⟩
    let b : Stream Bits := fun j => (p.1 j,p.2 j)
    have ep : pair (z b) = p := by
      apply Prod.ext <;> funext j <;> simp [pair,bits,(hz b).2,b]
    by_contra hn
    apply hw.2 (z b) (hz b).1
    refine ⟨fun n => ((strategy_iff _ _ _).mp hw.1).2.1 ((hz b).1 n), ep.symm ▸ hp, ?_⟩
    intro i hi
    let u : Fin (i+1) → Bits := fun j => b j.val
    apply hn
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨u,?_⟩⟩
    have er := same_reply hw.1 (hz b).1 (hz (pad i u)).1 i (by
      intro j hj
      rw [(hz b).2, (hz (pad i u)).2]
      simp [pad,u,hj])
    rw [ep,er] at hi
    exact hi
  apply (measure_mono cover).trans
  apply (measure_iUnion_le _).trans
  rw [← total_budget]
  apply ENNReal.tsum_le_tsum
  intro i
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum (g := fun _ : Fin (i+1) → Bits => budget ε i)
    (fun u => reply_bound hw.1 (hz (pad i u)).1 i)).trans
  simp [tsum_fintype, Bits,nsmul_eq_mul]
  <;> norm_num

theorem outer_null (μ : Measure Cantor) [IsProbabilityMeasure μ] (F : Set (Cantor × Cantor))
    (hinner : ∀ B : Set Cantor, MeasurableSet B → B ⊆ Prod.fst '' F → μ B = 0)
    (hdet : ∀ ε : ℝ, 0 < ε → Determined (game μ F ε)) : μ (Prod.fst '' F) = 0 := by
  have bound (ε : ℝ) (he : 0 < ε) : μ (Prod.fst '' F) ≤ 8 * ENNReal.ofReal ε := by
    obtain ⟨P,S,hw⟩ := hdet ε he
    cases P with
    | I => exact (no_first_win hinner he hw).elim
    | II => exact second_bound hw
  by_contra hn
  have hp := ENNReal.toReal_pos hn (measure_ne_top μ _)
  have h := ENNReal.toReal_mono (by finiteness)
    (bound ((μ (Prod.fst '' F)).toReal / 16) (by positivity))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  norm_num at h
  linarith
end
end PC2D1.FND06.CoverGame
