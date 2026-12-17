import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SimultaneousStage
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.OldPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPartitions
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits

open ShiftSpec ResidueSpec NoiseSpec JointModelSpec SimultaneousStageSpec

noncomputable section

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

private theorem exponent_bounds (d : Positive) (β α : ℝ) (hα : 0 < α ∧ α < 1) :
    let e := if β = 0 then (((d : ℕ) - 1 : ℕ) : ℝ) + α else ((d : ℕ) : ℝ)
    (((d : ℕ) - 1 : ℕ) : ℝ) < e ∧ e ≤ ((d : ℕ) : ℝ) := by
  have hd : ((d : ℕ) : ℝ) = (((d : ℕ) - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show (d : ℕ) = (d : ℕ) - 1 + 1 by have := d.pos; omega)
  dsimp
  split <;> constructor <;> linarith [hα.1, hα.2]

private theorem sameExponent {l : ℕ} (d : Fin l → Positive) (β α : Fin l → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (i k : Fin l)
    (he : (if β i = 0 then (((d i : ℕ) - 1 : ℕ) : ℝ) + α i else ((d i : ℕ) : ℝ)) =
      (if β k = 0 then (((d k : ℕ) - 1 : ℕ) : ℝ) + α k else ((d k : ℕ) : ℝ))) :
    d i = d k ∧ (β i = 0 ↔ β k = 0) := by
  have hi := exponent_bounds (d i) (β i) (α i) (hα i)
  have hk := exponent_bounds (d k) (β k) (α k) (hα k)
  dsimp at hi hk
  have hd : d i = d k := by
    apply le_antisymm
    · by_contra! h
      have hh : ((d k : ℕ) : ℝ) ≤ (((d i : ℕ) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show (d k : ℕ) ≤ (d i : ℕ) - 1 from Nat.le_sub_one_of_lt h)
      linarith [hi.1, hk.2]
    · by_contra! h
      have hh : ((d i : ℕ) : ℝ) ≤ (((d k : ℕ) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show (d i : ℕ) ≤ (d k : ℕ) - 1 from Nat.le_sub_one_of_lt h)
      linarith [hk.1, hi.2]
  have hd' : ((d k : ℕ) : ℝ) = (((d k : ℕ) - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show (d k : ℕ) = (d k : ℕ) - 1 + 1 by have := (d k).pos; omega)
  refine ⟨hd, ?_⟩
  rw [hd] at he
  by_cases hbi : β i = 0 <;> by_cases hbk : β k = 0 <;>
    simp [hbi, hbk] at he ⊢ <;> linarith [(hα i).2, (hα k).2]

theorem simultaneousSeparation : simultaneousSeparationStatement := by
  classical
  intro l D d β α N t hli hαinj hα hN hbound a ha q hq hqzero
  obtain ⟨L, hL⟩ := hbound
  let x (j : ℕ) : ℝ := ((N j : ℕ) : ℝ)
  have hx : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hxpos (j) : 0 < x j := by dsimp [x]; exact_mod_cast (N j).pos
  let e (i : Fin l) : ℝ :=
    if β i = 0 then (((d i : ℕ) - 1 : ℕ) : ℝ) + α i else ((d i : ℕ) : ℝ)
  let c (i : Fin l) : ℝ := if β i = 0 then 1 else β i
  let S := Finset.univ.filter (fun i => q i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image S e hS
  let M := e k
  have hkq : q k ≠ 0 := (Finset.mem_filter.mp hk).2
  have hMd : (a : ℝ) < M := by
    have hh : a < (d k : ℕ) := lt_of_not_ge fun h => hkq (hqzero k h)
    have hkar : (a : ℝ) ≤ (((d k : ℕ) - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt hh
    exact hkar.trans_lt (exponent_bounds (d k) (β k) (α k) (hα k)).1
  have hM : 0 < M := (Nat.cast_nonneg a).trans_lt hMd
  let C := ∑ i, if e i = M then (q i : ℝ) * c i else 0
  have hC : C ≠ 0 := by
    by_cases hkβ : β k = 0
    · have hEq (i : Fin l) (hi : e i = M) : i = k := by
        obtain ⟨hd, hb⟩ := sameExponent d β α hα i k hi
        have hib := hb.mpr hkβ
        apply hαinj
        dsimp [e, M] at hi
        simpa [hib, hkβ, hd] using hi
      have hsum : C = (q k : ℝ) := by
        dsimp [C]
        rw [Finset.sum_eq_single k]
        · simp [M, c, hkβ]
        · intro i hi hik
          simp [show e i ≠ M from fun h => hik (hEq i h)]
        · simp
      exact hsum ▸ (by exact_mod_cast hkq : (q k : ℝ) ≠ 0)
    · let I := {i : Fin l // d i = d k ∧ β i ≠ 0}
      have hEq (i : Fin l) : e i = M ↔ d i = d k ∧ β i ≠ 0 := by
        constructor
        · intro hi
          obtain ⟨hd, hb⟩ := sameExponent d β α hα i k hi
          exact ⟨hd, fun hz => hkβ (hb.mp hz)⟩
        · rintro ⟨hd, hb⟩
          simp [M, e, hb, hkβ, hd]
      have hsum : (∑ i : I, (q i.val : ℚ) • β i.val) = C := by
        simp only [Rat.smul_def, Rat.cast_intCast]
        change (∑ i : I, (q i.val : ℝ) * β i.val) = _
        have hu : (Finset.univ : Finset I) = (Finset.univ : Finset (Fin l)).subtype
            (fun i => d i = d k ∧ β i ≠ 0) := by ext i; simp
        rw [hu, Finset.sum_subtype_eq_sum_filter (fun i : Fin l => (q i : ℝ) * β i)]
        simp only [C, Finset.sum_filter, hEq]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with h
        · simp [c, h.2]
        · rfl
      intro hzero
      have hvan := (Fintype.linearIndependent_iff.mp (hli (d k)))
        (fun i : I => (q i.val : ℚ)) (hsum.trans hzero) ⟨k, rfl, hkβ⟩
      exact hkq (by exact_mod_cast hvan)
  have htarget (j i) : OldPrimesSpec.targetTime (d i) (β i) (α i) (N j) =
      c i * x j ^ e i := by
    by_cases h : β i = 0 <;> simp [OldPrimesSpec.targetTime, c, e, x, h, Real.rpow_natCast]
  have hterms (i : Fin l) : Tendsto (fun j => (q i : ℝ) * t j i / (x j ^ M)) atTop
      (𝓝 (if e i = M then (q i : ℝ) * c i else 0)) := by
    by_cases hqi : q i = 0
    · simp [hqi]
    have hle : e i ≤ M := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi⟩)
    have htarg : Tendsto (fun j => (q i : ℝ) * c i * x j ^ (e i - M)) atTop
        (𝓝 (if e i = M then (q i : ℝ) * c i else 0)) := by
      rcases hle.lt_or_eq with hlt | he
      · have hdec := (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp hx
        rw [neg_sub] at hdec
        simpa [hlt.ne, Function.comp_def] using hdec.const_mul ((q i : ℝ) * c i)
      · simp [he]
    have herr : Tendsto (fun j => (t j i -
        OldPrimesSpec.targetTime (d i) (β i) (α i) (N j)) / (x j ^ M)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun j => L / (x j ^ M))
      · intro j
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (hxpos j).le _)]
        exact div_le_div_of_nonneg_right (hL j i) (Real.rpow_nonneg (hxpos j).le _)
      · exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hM).comp hx)
    have ht := htarg.add (herr.const_mul (q i : ℝ))
    rw [mul_zero, add_zero] at ht
    refine ht.congr fun j => ?_
    rw [htarget, Real.rpow_sub (hxpos j)]
    ring
  have hconv : Tendsto (fun j => (∑ i, (q i : ℝ) * t j i) / (x j ^ M)) atTop (𝓝 C) := by
    simpa only [C, Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => hterms i)
  have hlarge : ∀ᶠ j in atTop, |C| / 2 ≤ |(∑ i, (q i : ℝ) * t j i) / (x j ^ M)| :=
    (continuous_abs.tendsto C |>.comp hconv).eventually
      (le_mem_nhds (by have := abs_pos.mpr hC; linarith))
  have hrate := ((tendsto_rpow_atTop (sub_pos.mpr hMd)).comp hx)
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [hlarge, (tendsto_atTop.mp hrate (R / (|C| / 2)))] with j hj hr
  change R ≤ |∑ i, (q i : ℝ) * t j i| / x j ^ a
  have hxM := Real.rpow_pos_of_pos (hxpos j) M
  have hxa := pow_pos (hxpos j) a
  have hrpos := Real.rpow_nonneg (hxpos j).le (M - a)
  have hCpos : 0 < |C| / 2 := by positivity
  calc
    R ≤ (|C| / 2) * x j ^ (M - (a : ℝ)) := (div_le_iff₀ hCpos).mp hr |>.trans_eq (mul_comm _ _)
    _ ≤ |(∑ i, (q i : ℝ) * t j i) / (x j ^ M)| * x j ^ (M - (a : ℝ)) :=
      mul_le_mul_of_nonneg_right hj hrpos
    _ = _ := by
      rw [abs_div, abs_of_pos hxM, Real.rpow_sub (hxpos j), Real.rpow_natCast]
      field_simp

private theorem cutoff_atTop {N : ℕ → Positive}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) : Tendsto N atTop atTop := by
  exact tendsto_atTop.mpr fun k => (tendsto_atTop.mp hN (k : ℕ)).mono fun j hj => hj

open private eventually_stepPhase_prime_eq_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPartitions

private theorem old_marks_one {l : ℕ} {K : PartSize → Torus l} (hK : IsIntervalStepMark K)
    {N : ℕ → Positive} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (B : ℕ) :
    ∀ᶠ j in atTop, ∀ i : Fin l, ∀ p ∈ (Finset.Icc 1 B).filter Nat.Prime,
      LargeFactorsSpec.stepPhase (fun x => K x i) (N j) p = 1 := by
  classical
  rw [Filter.eventually_all]
  intro i
  apply (Finset.eventually_all _).mpr
  intro p hp
  have hi : IsIntervalStepMark (fun x => K x i) := by
    obtain ⟨⟨cuts, hcuts⟩, ⟨δ, hδ, hmark⟩⟩ := hK
    exact ⟨⟨cuts, fun x y h => congrFun (hcuts x y h) i⟩,
      ⟨δ, hδ, fun x hx => congrFun (hmark x hx) i⟩⟩
  exact (cutoff_atTop hN).eventually
    (eventually_stepPhase_prime_eq_one hi p (Finset.mem_filter.mp hp).2)

private theorem fitAndRestore {s b l : ℕ} (a : JointModelData s b l)
    (N : ℕ → Positive) (K : PartSize → Torus l) (B : ℕ) (ε : ℝ)
    (old future : Fin l → ℕ → Circle) (α : Fin l → ℝ) (hK : IsIntervalStepMark K)
    (hε : 0 < ε) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ (t : ℕ → Fin l → ℝ) (actual : ℕ → Fin l → Phase) (L : ℝ),
      (∀ j i, |t j i - OldPrimesSpec.targetTime (a.degree i) (a.β i) (α i) (N j)| ≤ L) ∧
      ∀ᶠ j in atTop, ∀ i, let ideal := idealPhase a K (N j) (t j i) i
        (∀ p : ℕ, p.Prime → p ≤ B → actual j i p = old i p) ∧
        (∀ p : ℕ, p.Prime → B < p → p ≤ (N j : ℕ) → actual j i p = ideal p) ∧
        (∀ p : ℕ, p.Prime → (N j : ℕ) < p → actual j i p = future i p) ∧
        (∀ h : ℤ, (∑ n ∈ Finset.Icc 1 (N j : ℕ),
          ‖((actual j i).circleExtend ((n : ℤ) + h) : ℂ) -
            (ideal.circleExtend ((n : ℤ) + h) : ℂ)‖) / ((N j : ℕ) : ℝ) ≤
            ε + 2 * (h.natAbs : ℝ) / ((N j : ℕ) : ℝ)) := by
  classical
  obtain ⟨L, hL, hfit⟩ := OldPrimes.fitOldValues B ε hε
  let T j i := OldPrimesSpec.targetTime (a.degree i) (a.β i) (α i) (N j)
  have htimes (j : ℕ) (i : Fin l) := hfit (old i) (a.χ (Fin.natAdd b i))
    (a.w (Fin.natAdd b i)) (T j i)
  choose t htlo hthi hcost using htimes
  let ideal j i := idealPhase a K (N j) (t j i) i
  have hrestore (j : ℕ) (i : Fin l) :
      ∃ f : Phase, B ≤ (N j : ℕ) →
        (∀ p : ℕ, p.Prime → p ≤ B → f p = old i p) ∧
        (∀ p : ℕ, p.Prime → B < p → p ≤ (N j : ℕ) → f p = ideal j i p) ∧
        (∀ p : ℕ, p.Prime → (N j : ℕ) < p → f p = future i p) := by
    by_cases hj : B ≤ (N j : ℕ)
    · obtain ⟨f, hf⟩ := OldPrimes.restorePrimeValues B (N j) hj (old i) (future i) (ideal j i)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => (hj h).elim⟩
  choose actual hactual using hrestore
  refine ⟨t, actual, L, ?_, ?_⟩
  · intro j i
    change |t j i - T j i| ≤ L
    exact abs_le.mpr ⟨by linarith [htlo j i], by linarith [hthi j i]⟩
  · filter_upwards [tendsto_atTop.mp hN B, old_marks_one hK hN B] with j hj hmark i
    obtain ⟨hold, hnew, hfuture⟩ := hactual j i hj
    refine ⟨hold, hnew, hfuture, fun h => ?_⟩
    have hdis : OldPrimesSpec.discrepancy B (actual j i) (ideal j i) =
        OldPrimesSpec.discrepancy B (old i)
          (fun p => characterStar (a.χ (Fin.natAdd b i)) p *
            a.w (Fin.natAdd b i) p * twist (t j i) p) := by
      unfold OldPrimesSpec.discrepancy
      apply Finset.sum_congr rfl
      intro p hp
      rw [hold p (Finset.mem_filter.mp hp).2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2]
      have he : ideal j i p = characterStar (a.χ (Fin.natAdd b i)) p *
          a.w (Fin.natAdd b i) p * twist (t j i) p := by
        change (_ : Circle) * LargeFactorsSpec.stepPhase (fun x => K x i) (N j) p = _
        rw [hmark i p hp, mul_one]
        rfl
      rw [he]
    exact (OldPrimes.restorationCost B (N j) (actual j i) (ideal j i) hnew h).trans
      (add_le_add_left (hdis.symm ▸ (hcost j i).le) _)

open ShiftLimits.ProcessSpec (shiftedRow iid pairPaths
  firstProcessMarginal secondProcessMarginal Stationary)
open BackgroundJoiningSpec (Marks)
open private fstPath sndPath measurable_fstPath measurable_sndPath from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open CentredLocalSpec (integerLocalFactor)
open EntropySpec (processEntropy)

private theorem probability_map_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem adjoinLocalVector {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] {ι : Type} [Fintype ι]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (χ : ι → ModelCharacter) (w : ι → Phase) (hw : ∀ i, AdmissiblePhase (w i))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (h : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 μ)) :
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)), fun i h => integerLocalFactor (χ i) (w i) (N j)
        ((n : ℤ) + h)))) atTop
      (𝓝 (μ.map fun y => (y, fun i => localFactorPath (χ i) (w i) y.2))) := by
  classical
  let E := ι → Path Circle
  let : PolishSpace E := inferInstanceAs (PolishSpace (ι → ℤ → Circle))
  let : BorelSpace E := inferInstanceAs (BorelSpace (ι → ℤ → Circle))
  let X (s : Finset ι) (j n : ℕ) : A × E :=
    (x j n, fun i h => if i ∈ s then integerLocalFactor (χ i) (w i) (N j) ((n : ℤ) + h) else 1)
  let F (s : Finset ι) (y : A × ProfiniteInt) : (A × E) × ProfiniteInt :=
    ((y.1, fun i => if i ∈ s then localFactorPath (χ i) (w i) y.2 else 1), y.2)
  have hF (s) : Measurable (F s) := by
    refine (measurable_fst.prodMk (measurable_pi_iff.mpr ?_)).prodMk measurable_snd
    intro i
    by_cases hi : i ∈ s
    · simpa [Function.comp_def, hi] using (measurableLocalFactorPath (χ i) (w i)).comp
        (measurable_snd : Measurable (Prod.snd : A × ProfiniteInt → ProfiniteInt))
    · simp [hi]
  have hstep (s : Finset ι) : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => (X s j n, (n : ProfiniteInt)))) atTop (𝓝 (μ.map (F s))) := by
    induction s using Finset.induction_on with
    | empty =>
      have hc : Continuous (F ∅) := by
        refine (continuous_fst.prodMk ?_).prodMk continuous_snd
        exact (continuous_const : Continuous (fun _ : A × ProfiniteInt => (fun _ _ => 1 : E)))
      have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hc
      refine ht.congr fun j => ?_
      rw [probability_map_comp _ (measurable_of_countable _) hc.measurable]
      rfl
    | @insert i s hi ih =>
      have ht := CentredLocal.adjoinLocalFactor N (X s) (μ.map (F s)) (χ i) (w i) (hw i) hN ih
      let pack (y : ((A × E) × ProfiniteInt) × Path Circle) : (A × E) × ProfiniteInt :=
        ((y.1.1.1, Function.update y.1.1.2 i y.2), y.1.2)
      have hc : Continuous pack := by
        refine (continuous_fst.fst.fst.prodMk (continuous_pi ?_)).prodMk continuous_fst.snd
        intro k
        by_cases hk : k = i
        · subst k
          simpa [Function.update_self] using
            (continuous_snd : Continuous (Prod.snd : ((A × E) × ProfiniteInt) × Path Circle → _))
        · simpa [Function.comp_def, Function.update_of_ne hk] using
            (continuous_apply k).comp (continuous_fst.fst.snd :
              Continuous (fun y : ((A × E) × ProfiniteInt) × Path Circle => y.1.1.2))
      let f (y : (A × E) × ProfiniteInt) := (y, localFactorPath (χ i) (w i) y.2)
      have hf : Measurable f := measurable_id.prodMk
        ((measurableLocalFactorPath _ _).comp measurable_snd)
      have hlim : pack ∘ f ∘ F s = F (insert i s) := by
        funext y
        dsimp [pack, f, F]
        congr 2
        funext k
        by_cases hk : k = i
        · subst k
          simp
        · simp [Finset.mem_insert, hk]
      have hemp (j n : ℕ) : pack ((X s j n, (n : ProfiniteInt)), fun h =>
        integerLocalFactor (χ i) (w i) (N j) ((n : ℤ) + h)) = (X (insert i s) j n, (n : ProfiniteInt)) := by
        dsimp [pack, X]
        congr 2
        funext k h
        by_cases hk : k = i
        · subst k
          simp
        · simp [Finset.mem_insert, hk]
      have hu := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hc
      change Tendsto _ _ (𝓝 ((((μ.map (F s)).map f)).map pack)) at hu
      rw [probability_map_comp _ hf hc.measurable, probability_map_comp _ (hF s)
        (hc.measurable.comp hf), Function.comp_assoc, hlim] at hu
      refine hu.congr fun j => ?_
      rw [probability_map_comp _ (measurable_of_countable _) hc.measurable]
      congr 1
      funext n
      exact hemp j n
  let rearrange (y : (A × E) × ProfiniteInt) := ((y.1.1, y.2), y.1.2)
  have hr : Continuous rearrange := (continuous_fst.fst.prodMk continuous_snd).prodMk
    continuous_fst.snd
  have hfin := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hstep Finset.univ) hr
  rw [probability_map_comp _ (hF Finset.univ) hr.measurable] at hfin
  have he : rearrange ∘ F Finset.univ = (fun y : A × ProfiniteInt =>
      (y, fun i => localFactorPath (χ i) (w i) y.2)) := by
    funext y
    simp [rearrange, F]
  rw [he] at hfin
  refine hfin.congr fun j => ?_
  rw [probability_map_comp _ (measurable_of_countable _) hr.measurable]
  simp [Function.comp_def, rearrange, X]

open BackgroundJoining (expandedLaw expandedEmpiricalLaw collect expand)
open private continuous_expand continuous_collect continuous_pairPaths continuous_translate
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private stationary_map from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining

private theorem pushMarked {E F : Type} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [PolishSpace F]
    [MeasurableSpace F] [BorelSpace F] {N : ℕ → Positive} {r : ℕ → Path E} {μ : MarkedLaw E}
    (h : IsMarkedShiftLimitAlong r N μ) (f : E → F) (hf : Continuous f) :
    IsMarkedShiftLimitAlong (fun j k => f (r j k)) N
      (μ.map fun x => (x.1, x.2.1, f ∘ x.2.2)) := by
  let g (x : ProfiniteInt × ℝ × Path E) := (x.1, x.2.1, f ∘ x.2.2)
  have hg : Continuous g := continuous_fst.prodMk
    (continuous_snd.fst.prodMk (continuous_pi fun i =>
      hf.comp ((continuous_apply i).comp continuous_snd.snd)))
  refine ⟨h.1, ?_⟩
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 hg
  refine ht.congr fun j => ?_
  unfold ShiftSpec.markedEmpiricalLaw
  rw [probability_map_comp _ (measurable_of_countable _) hg.measurable]
  rfl

private def attachNoise {E F : Type} (x : Path E × (ProfiniteInt × ℝ × Path F)) :
    ProfiniteInt × ℝ × Path (E × F) :=
  (x.2.1, x.2.2.1, pairPaths x.1 x.2.2.2)

private theorem markedIndependentNoise {E F : Type}
    [TopologicalSpace E] [PolishSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [CompactSpace F] [MeasurableSpace F] [BorelSpace F]
    (r : ℕ → Path E) (s : ℕ → Path F) (N : ℕ → Positive) (μ : MarkedLaw F)
    (ν : ProbabilityMeasure E)
    (hr : Tendsto (fun j => empiricalLaw (r j) (N j)) atTop (𝓝 (iid ν)))
    (hs : IsMarkedShiftLimitAlong s N μ)
    (hzero : processEntropy (μ.map (fun x => x.2.2)) = 0) :
    let product : ProbabilityMeasure (Path E × (ProfiniteInt × ℝ × Path F)) :=
      ⟨(iid ν : Measure (Path E)).prod (μ : Measure _), inferInstance⟩
    IsMarkedShiftLimitAlong (fun j h => (r j h, s j h)) N (product.map attachNoise) := by
  intro product
  let : BorelSpace Marks := Prod.borelSpace
  let : BorelSpace (F × Marks) := Prod.borelSpace
  let : BorelSpace (Unit × (F × Marks)) := Prod.borelSpace
  let : BorelSpace (Path (Unit × (F × Marks))) := Pi.borelSpace
  let d (x : ProfiniteInt × ℝ × Path F) : ProfiniteInt × ℝ × Path (Unit × F) :=
    (x.1, x.2.1, fun h => ((), x.2.2 h))
  have hd : Continuous d := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_pi fun h => continuous_const.prodMk ((continuous_apply h).comp continuous_snd.snd)))
  let q (x : ProfiniteInt × ℝ × Path F) : Path (F × Marks) :=
    fun h => (expand (d x) h).2
  have hq : Continuous q := continuous_pi fun h =>
    ((continuous_apply h : Continuous (fun x : Path (Unit × (F × Marks)) => x h)).snd).comp
      (continuous_expand.comp hd)
  have hbg := pushMarked hs (fun y : F => ((), y)) (continuous_const.prodMk continuous_id)
  have hbg' : IsMarkedShiftLimitAlong (fun j h => ((), s j h)) N (μ.map d) := hbg
  let ρ := μ.map q
  have hρ : ρ = secondProcessMarginal (expandedLaw (μ.map d)) := by
    change μ.map q = (((μ.map d).map expand).map sndPath)
    rw [probability_map_comp _ continuous_expand.measurable measurable_sndPath,
      probability_map_comp _ hd.measurable
        (measurable_sndPath.comp continuous_expand.measurable)]
    rfl
  have hbzero : processEntropy ρ = 0 := by
    rw [hρ]
    apply BackgroundJoining.backgroundEntropyZero _ N _ hbg'
    have hpr : (ρ.map fstPath) = μ.map (fun x => x.2.2) := by
      exact probability_map_comp μ hq.measurable
        (continuous_pi fun h => (continuous_apply h).fst).measurable
    rwa [← hρ, show firstProcessMarginal ρ = ρ.map fstPath from rfl, hpr]
  have hsecond : Tendsto (fun j => secondProcessMarginal
      (expandedEmpiricalLaw (fun h => (r j h, s j h)) (N j))) atTop (𝓝 ρ) := by
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hs.2 hq
    refine hh.congr fun j => ?_
    change ((ShiftSpec.markedEmpiricalLaw (s j) (N j)).map q) =
      (((ShiftSpec.markedEmpiricalLaw (fun h => (r j h, s j h)) (N j)).map expand).map sndPath)
    rw [probability_map_comp _ continuous_expand.measurable measurable_sndPath]
    unfold ShiftSpec.markedEmpiricalLaw
    rw [probability_map_comp _ (measurable_of_countable _) hq.measurable,
      probability_map_comp _ (measurable_of_countable _)
        (measurable_sndPath.comp continuous_expand.measurable)]
    rfl
  have hfirst : Tendsto (fun j => firstProcessMarginal
      (expandedEmpiricalLaw (fun h => (r j h, s j h)) (N j))) atTop (𝓝 (iid ν)) := by
    simpa only [BackgroundJoining.firstExpandedEmpiricalLaw] using hr
  have hjoin := BackgroundJoining.iidConvergence (fun j h => (r j h, s j h))
    N ν ρ hs.1 hfirst hsecond hbzero
  let back (v : Path (F × Marks)) : ProfiniteInt × ℝ × Path F :=
    ((v 0).2.1, ((v 0).2.2 : ℝ), fstPath v)
  have hb : Continuous back := (continuous_apply (0 : ℤ)).snd.fst.prodMk
    ((continuous_subtype_val.comp (continuous_apply (0 : ℤ)).snd.snd).prodMk
      (continuous_pi fun h => (continuous_apply h).fst))
  have hback : ρ.map back = μ := by
    have hdum := (BackgroundJoining.expandedStationary _ N _ hbg').2
    let forget (x : ProfiniteInt × ℝ × Path (Unit × F)) := (x.1, x.2.1, sndPath x.2.2)
    have hf : Continuous forget := continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_pi fun h =>
        (Continuous.snd (continuous_apply h :
          Continuous (fun x : Path (Unit × F) => x h))).comp continuous_snd.snd))
    have he := congrArg (fun (m : MarkedLaw (Unit × F)) => m.map forget) hdum
    rw [probability_map_comp _ continuous_collect.measurable hf.measurable,
        probability_map_comp _ hd.measurable hf.measurable] at he
    have hid : μ.map (forget ∘ d) = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id
    rw [hid] at he
    rw [hρ]
    change ((expandedLaw (μ.map d)).map sndPath).map back = μ
    rw [probability_map_comp _ measurable_sndPath hb.measurable]
    exact he
  have hpush : Measurable (attachNoise (E := E) (F := F)) :=
    (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
      (continuous_pairPaths.comp (continuous_fst.prodMk continuous_snd.snd.snd)))).measurable
  let joined : ProbabilityMeasure (Path E × Path (F × Marks)) :=
    ⟨(iid ν : Measure (Path E)).prod (ρ : Measure _), inferInstance⟩
  have heq : joined.map (fun p => collect (pairPaths p.1 p.2)) = product.map attachNoise := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun p : Path E × Path (F × Marks) => collect (pairPaths p.1 p.2))
      ((iid ν : Measure (Path E)).prod (ρ : Measure (Path (F × Marks)))) =
        Measure.map (attachNoise (E := E) (F := F))
          ((iid ν : Measure (Path E)).prod (μ : Measure (ProfiniteInt × ℝ × Path F)))
    have hp : Measure.map (Prod.map id back) ((iid ν : Measure (Path E)).prod (ρ : Measure _)) =
        (iid ν : Measure (Path E)).prod (μ : Measure (ProfiniteInt × ℝ × Path F)) := by
      rw [← Measure.map_prod_map _ _ measurable_id hb.measurable, Measure.map_id,
        ← ProbabilityMeasure.toMeasure_map, hback]
    rw [← hp, Measure.map_map hpush (measurable_id.prodMap hb.measurable)]
    rfl
  change IsMarkedShiftLimitAlong _ N (joined.map _) at hjoin
  exact heq ▸ hjoin

open PolynomialSpec (fixedPhasePath polynomialPhasePath leadingPhaseCoefficient)
open private polynomialFromCircle polynomialFromCircle_exp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

private abbrev Angles {l : ℕ} (d : Fin l → Positive) := JointTaylorSpec.LowerIndex d → ℝ

private def taylorSample {b l : ℕ} (d : Fin l → Positive) (β : Fin l → ℝ)
    (t : Fin b → ℝ) (η : Torus b) (x : (ProfiniteInt × ℝ) × Angles d) :
    ProfiniteInt × ℝ × Path (Fin b ⊕ Fin l → Circle) :=
  (x.1.1, x.1.2, fun h => Sum.elim
    (fun i => fixedPhasePath (t i) (η i) x.1.2 h)
    (fun i => polynomialPhasePath (d i) (β i) x.1.2 (fun r => x.2 ⟨i, r⟩) h))

private theorem measurable_taylorSample {b l : ℕ} (d : Fin l → Positive) (β : Fin l → ℝ)
    (t : Fin b → ℝ) (η : Torus b) : Measurable (taylorSample d β t η) := by
  refine measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_pi_iff.mpr fun h =>
    measurable_pi_iff.mpr fun i => ?_))
  cases i with
  | inl i =>
      exact (measurable_pi_apply h).comp ((measurable_fixedPhasePath (t i) (η i)).comp
        measurable_fst.snd)
  | inr i =>
      have hargs : Measurable (fun x : (ProfiniteInt × ℝ) × Angles d =>
          (x.1.2, fun r : Fin (d i : ℕ) => x.2 ⟨i, r⟩)) :=
        measurable_fst.snd.prodMk (measurable_pi_iff.mpr fun r =>
          (measurable_pi_apply (⟨i, r⟩ : JointTaylorSpec.LowerIndex d)).comp measurable_snd)
      change Measurable (fun x : (ProfiniteInt × ℝ) × Angles d =>
        polynomialPhasePath (d i) (β i) x.1.2 (fun r => x.2 ⟨i, r⟩) h)
      exact (measurable_pi_apply h).comp ((measurable_polynomialPhasePath (d i) (β i)).comp hargs)

private theorem entropy_of_polynomial_support {n : ℕ} (μ : ProcessLaw Circle)
    (hs : Stationary μ) (hpoly : ∀ᵐ x ∂(μ : Measure (Path Circle)),
      x ∈ Set.range (polynomialFromCircle n)) : processEntropy μ = 0 := by
  apply polynomialRadiansEntropyZero n μ hs
  filter_upwards [hpoly] with x hx
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun j => Complex.arg (c j : ℂ), fun h => by
    rw [← polynomialFromCircle_exp]
    simp only [Circle.exp_arg]⟩

private theorem polynomial_support {n : ℕ} : MeasurableSet (Set.range (polynomialFromCircle n)) := by
  apply IsCompact.measurableSet
  apply isCompact_range
  apply continuous_pi
  intro h
  change Continuous (fun c : Fin (n + 1) → Circle => ∏ j, c j ^ (h ^ (j : ℕ)))
  exact continuous_finsetProd _ fun j _ => (continuous_apply j).zpow (h ^ (j : ℕ))

private theorem taylorEntropy {b l : ℕ} (d : Fin l → Positive) (β : Fin l → ℝ)
    (t : Fin b → ℝ) (η : Torus b) (r : ℕ → Path (Fin b ⊕ Fin l → Circle))
    (N : ℕ → Positive) (h : IsMarkedShiftLimitAlong r N (JointTaylorSpec.limitLaw d β t η)) :
    processEntropy ((JointTaylorSpec.limitLaw d β t η).map (fun x => x.2.2)) = 0 := by
  let μ := JointTaylorSpec.limitLaw d β t η
  let unmark (x : ProfiniteInt × ℝ × Path (Fin b ⊕ Fin l → Circle)) := x.2.2
  have hm : μ.map BackgroundJoining.markedShift = μ := BackgroundJoining.markedStationary r N μ h
  have hs : Stationary (μ.map unmark) := by
    change (μ.map unmark).map ShiftSpec.shift = μ.map unmark
    have hshift : Measurable (BackgroundJoining.markedShift (A := Fin b ⊕ Fin l → Circle)) := by
      exact (continuous_translate 1).measurable.comp measurable_fst |>.prodMk
        (measurable_snd.fst.prodMk ((measurable_pi_iff.mpr fun h =>
          measurable_pi_apply (h + 1)).comp measurable_snd.snd))
    have hword : Measurable (ShiftSpec.shift (E := Fin b ⊕ Fin l → Circle)) :=
      measurable_pi_iff.mpr fun h => measurable_pi_apply (h + 1)
    calc
      (μ.map unmark).map ShiftSpec.shift = μ.map (ShiftSpec.shift ∘ unmark) :=
        probability_map_comp _ measurable_snd.snd hword
      _ = (μ.map BackgroundJoining.markedShift).map unmark :=
        (probability_map_comp _ hshift measurable_snd.snd).symm
      _ = μ.map unmark := congrArg (fun m => m.map unmark) hm
  change processEntropy (μ.map unmark) = 0
  apply processEntropyJoiningZero (μ.map unmark) hs
  intro i
  let πi (x : Path (Fin b ⊕ Fin l → Circle)) : Path Circle := fun h => x h i
  have hπ : Measurable πi := measurable_pi_iff.mpr fun h =>
    (measurable_pi_apply i).comp (measurable_pi_apply h)
  let μi := (μ.map unmark).map πi
  change processEntropy μi = 0
  have hsi : Stationary μi := stationary_map _ hs πi hπ (fun _ => rfl)
  have heq : μi = (JointTaylorSpec.inputLaw d).map (πi ∘ unmark ∘ taylorSample d β t η) := by
    change (((JointTaylorSpec.inputLaw d).map (taylorSample d β t η)).map unmark).map πi = _
    rw [probability_map_comp _ measurable_snd.snd hπ,
      probability_map_comp _ (measurable_taylorSample _ _ _ _) (hπ.comp measurable_snd.snd)]
    rfl
  let n := Sum.elim (fun _ => 0) (fun i => (d i : ℕ)) i
  apply entropy_of_polynomial_support μi hsi (n := n)
  rw [heq, ProbabilityMeasure.toMeasure_map]
  have hmapi : Measurable (πi ∘ unmark ∘ taylorSample d β t η) :=
    hπ.comp (measurable_snd.snd.comp (measurable_taylorSample d β t η))
  exact (ae_map_iff hmapi.aemeasurable
    (p := fun x => x ∈ Set.range (polynomialFromCircle n)) polynomial_support).mpr (by
  apply Eventually.of_forall
  intro x
  cases i with
  | inl k =>
      let c : Fin (0 + 1) → ℝ := fun _ => Complex.arg (fixedPhasePath (t k) (η k) x.1.2 0 : ℂ)
      refine ⟨fun j => Circle.exp (c j), funext fun h => ?_⟩
      change polynomialFromCircle 0 (fun j => Circle.exp (c j)) h =
        fixedPhasePath (t k) (η k) x.1.2 h
      rw [polynomialFromCircle_exp]
      change Circle.exp (∑ j : Fin 1, c j * (h : ℝ) ^ (j : ℕ)) = _
      rw [Fin.sum_univ_succ]
      simp only [Finset.sum_of_isEmpty, add_zero, Fin.val_zero, pow_zero, mul_one, c]
      exact Circle.exp_arg _
  | inr k =>
      let c : Fin ((d k : ℕ) + 1) → ℝ := Fin.snoc (α := fun _ => ℝ)
        (fun r : Fin (d k : ℕ) => x.2 ⟨k, r⟩)
        (leadingPhaseCoefficient (d k) (β k) x.1.2)
      refine ⟨fun j => Circle.exp (c j), funext fun h => ?_⟩
      change polynomialFromCircle (d k : ℕ) (fun j => Circle.exp (c j)) h =
        polynomialPhasePath (d k) (β k) x.1.2 (fun r => x.2 ⟨k, r⟩) h
      rw [polynomialFromCircle_exp, Fin.sum_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last,
        PolynomialSpec.polynomialPhasePath])

private abbrev TaylorInput {l : ℕ} (d : Fin l → Positive) := (ProfiniteInt × ℝ) × Angles d

private abbrev StageWord (b l : ℕ) := Torus l × (Fin b ⊕ Fin l → Circle)

private def readStage {b l : ℕ}
    (x : ((ℝ × Path (StageWord b l)) × ProfiniteInt) × (Fin (b + l) → Path Circle)) :
    ProfiniteInt × ℝ × Path (Torus (b + l)) :=
  (x.1.2, x.1.1.1, fun h i =>
    x.2 i h * (Fin.append (fun j => (x.1.1.2 h).2 (.inl j))
      (fun j => (x.1.1.2 h).2 (.inr j))) i * jointNoiseEmbedding b (x.1.1.2 h).1 i)

private abbrev ReadInput (b l : ℕ) :=
  ((ℝ × Path (StageWord b l)) × ProfiniteInt) × (Fin (b + l) → Path Circle)

private theorem continuous_readStage {b l : ℕ} : Continuous (readStage (b := b) (l := l)) := by
  refine continuous_fst.snd.prodMk (continuous_fst.fst.fst.prodMk (continuous_pi fun h =>
    continuous_pi fun i => ?_))
  have he : Continuous (fun x : ReadInput b l => x.1.1.2 h) :=
    (continuous_apply h).comp continuous_fst.fst.snd
  have hv (j : Fin (b + l)) : Continuous (fun x : ReadInput b l => x.2 j h) :=
    (continuous_apply h).comp ((continuous_apply j).comp continuous_snd)
  have hphase (j : Fin b ⊕ Fin l) : Continuous (fun x : ReadInput b l => (x.1.1.2 h).2 j) :=
    (continuous_apply j).comp he.snd
  have hnoise (j : Fin l) : Continuous (fun x : ReadInput b l => (x.1.1.2 h).1 j) :=
    (continuous_apply j).comp he.fst
  induction i using Fin.addCases with
  | left i =>
      simp only [jointNoiseEmbedding, JointModelSpec.jointNoiseEmbedding,
        Fin.append_left, Pi.one_apply, mul_one]
      exact (hv (Fin.castAdd l i)).mul (hphase (.inl i))
  | right i =>
      simp only [jointNoiseEmbedding, JointModelSpec.jointNoiseEmbedding, Fin.append_right]
      exact ((hv (Fin.natAdd b i)).mul (hphase (.inr i))).mul (hnoise i)

private def orderMarks {E : Type} (x : ProfiniteInt × ℝ × Path E) :
    (ℝ × Path E) × ProfiniteInt := (x.2, x.1)

private def withLocal {s b l : ℕ} (a : JointModelData s b l)
    (x : (ℝ × Path (StageWord b l)) × ProfiniteInt) :=
  (x, fun i => localFactorPath (a.χ i) (a.w i) x.2)

private theorem measurable_withLocal {s b l : ℕ} (a : JointModelData s b l) :
    Measurable (withLocal a) :=
  measurable_id.prodMk (measurable_pi_iff.mpr fun i =>
    (measurableLocalFactorPath (a.χ i) (a.w i)).comp measurable_snd)

private def curryAngles {l : ℕ} (d : Fin l → Positive) (θ : Angles d) :
    (i : Fin l) → Fin (d i : ℕ) → ℝ := fun i j => θ ⟨i, j⟩

private theorem measurable_curryAngles {l : ℕ} (d : Fin l → Positive) :
    Measurable (curryAngles d) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨i, j⟩ : JointTaylorSpec.LowerIndex d)

private theorem map_curryAngles {s b l : ℕ} (a : JointModelData s b l) :
    Measure.map (curryAngles a.degree)
      (Measure.pi (fun _ : JointTaylorSpec.LowerIndex a.degree => (PolynomialSpec.uniformAngle : Measure ℝ))) =
      (jointLowerAngleLaw a : Measure _) := by
  have h := Measure.infinitePi_map_piCurry
    (X := fun (i : Fin l) (_ : Fin (a.degree i : ℕ)) => ℝ)
    (fun i (j : Fin (a.degree i : ℕ)) => (PolynomialSpec.uniformAngle : Measure ℝ))
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

private def packModel {s b l : ℕ} (a : JointModelData s b l)
    (x : Path (Torus l) × TaylorInput a.degree) : JointModelSample a :=
  (x.2.1.1, (x.2.1.2, curryAngles a.degree x.2.2), fun h => jointNoiseEmbedding b (x.1 h))

private theorem map_packModel {s b l : ℕ} (a : JointModelData s b l)
    (ν : ProbabilityMeasure (Torus l)) :
    Measure.map (packModel a)
      ((iid ν : Measure (Path (Torus l))).prod (JointTaylorSpec.inputLaw a.degree : Measure _)) =
      (jointModelInputLaw { a with ρ := ν } : Measure _) := by
  let z := residueHaar
  let p := (PolynomialSpec.unitIntervalUniform : Measure ℝ)
  let σ := Measure.pi (fun _ : JointTaylorSpec.LowerIndex a.degree =>
    (PolynomialSpec.uniformAngle : Measure ℝ))
  let γ := (iid ν : Measure (Path (Torus l)))
  let emb (x : Path (Torus l)) (h : ℤ) := jointNoiseEmbedding b (x h)
  have hemb : Measurable emb := measurable_pi_iff.mpr fun h =>
    (measurableJointNoiseEmbedding b l).comp (measurable_pi_apply h)
  have hpos : ResidueSamplingSpec.positionMeasure = p := by
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hr : (JointTaylorSpec.inputLaw a.degree : Measure _) = (z.prod p).prod σ := by
    change (residueHaar.prod ResidueSamplingSpec.positionMeasure).prod σ = _
    rw [hpos]
  have hnoise : γ.map emb = (iid (jointNoiseLaw { a with ρ := ν }) : Measure _) := by
    change Measure.map emb (Measure.infinitePi (fun _ : ℤ => (ν : Measure _))) =
      Measure.infinitePi (fun _ : ℤ => ((ν.map (jointNoiseEmbedding b)) : Measure _))
    rw [Measure.infinitePi_map_pi _ (fun _ => measurableJointNoiseEmbedding b l)]
    rfl
  let reorder : TaylorInput a.degree → ProfiniteInt × (ℝ × JointLowerAngles a) :=
    (Prod.map id (Prod.map id (curryAngles a.degree))) ∘ MeasurableEquiv.prodAssoc
  have horder : Measurable reorder :=
    (measurable_id.prodMap (measurable_id.prodMap (measurable_curryAngles _))).comp
      MeasurableEquiv.prodAssoc.measurable
  have hro : Measure.map reorder ((z.prod p).prod σ) =
      z.prod (p.prod (jointLowerAngleLaw a : Measure _)) := by
    change Measure.map (_ ∘ MeasurableEquiv.prodAssoc) _ = _
    rw [← Measure.map_map (measurable_id.prodMap (measurable_id.prodMap (measurable_curryAngles _)))
      MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod,
      ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (measurable_curryAngles _)),
      ← Measure.map_prod_map _ _ measurable_id (measurable_curryAngles _), Measure.map_id,
      Measure.map_id, map_curryAngles]
  have hdecomp : packModel a =
      (MeasurableEquiv.prodAssoc :
        ((ProfiniteInt × (ℝ × JointLowerAngles a)) × _) ≃ᵐ _) ∘
        Prod.map reorder emb ∘ Prod.swap := rfl
  rw [hr, hdecomp, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
    ((horder.prodMap hemb).comp measurable_swap), ← Measure.map_map (horder.prodMap hemb)
    measurable_swap, Measure.prod_swap, ← Measure.map_prod_map _ _ horder hemb, hro, hnoise,
    Measure.prodAssoc_prod]
  rfl

private theorem stageSampleLaw {s b l : ℕ} (a : JointModelData s b l)
    (ν : ProbabilityMeasure (Torus l)) :
    let μ := JointTaylorSpec.limitLaw a.degree a.β a.t a.η
    let source : ProbabilityMeasure (Path (Torus l) × (ProfiniteInt × ℝ ×
        Path (Fin b ⊕ Fin l → Circle))) :=
      ⟨(iid ν : Measure _).prod (μ : Measure _), inferInstance⟩
    (((source.map attachNoise).map orderMarks).map (withLocal a)).map readStage =
      jointProjectedMarkedLaw { a with ρ := ν } := by
  intro μ source
  have hattach : Measurable (attachNoise (E := Torus l) (F := Fin b ⊕ Fin l → Circle)) :=
    (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
      (continuous_pairPaths.comp (continuous_fst.prodMk continuous_snd.snd.snd)))).measurable
  have horder : Continuous (orderMarks (E := StageWord b l)) := continuous_snd.prodMk continuous_fst
  rw [probability_map_comp _ (measurable_withLocal a) continuous_readStage.measurable,
    probability_map_comp _ horder.measurable (continuous_readStage.measurable.comp (measurable_withLocal a)),
    probability_map_comp _ hattach ((continuous_readStage.measurable.comp (measurable_withLocal a)).comp
      horder.measurable)]
  apply ProbabilityMeasure.toMeasure_injective
  let m := (JointTaylorSpec.inputLaw a.degree : Measure (TaylorInput a.degree))
  let t := taylorSample a.degree a.β a.t a.η
  have ht : Measurable t := measurable_taylorSample _ _ _ _
  let f := ((readStage ∘ withLocal a) ∘ orderMarks) ∘ attachNoise
  have hf : Measurable f :=
    ((continuous_readStage.measurable.comp (measurable_withLocal a)).comp horder.measurable).comp
      hattach
  have hsrc : (source : Measure _) = ((iid ν : Measure (Path (Torus l))).prod m).map
      (Prod.map id t) := by
    change (iid ν : Measure (Path (Torus l))).prod (m.map t) = _
    rw [← Measure.map_prod_map _ _ measurable_id ht, Measure.map_id]
  change Measure.map f (source : Measure _) =
    Measure.map (jointProjectedSample { a with ρ := ν }) (jointModelInputLaw { a with ρ := ν } : Measure _)
  have hpack := map_packModel a ν
  have hp : Measurable (packModel a) :=
    measurable_snd.fst.fst.prodMk
      ((measurable_snd.fst.snd.prodMk ((measurable_curryAngles _).comp measurable_snd.snd)).prodMk
        (measurable_pi_iff.mpr fun h =>
          (measurableJointNoiseEmbedding b l).comp ((measurable_pi_apply h).comp measurable_fst)))
  let a' : JointModelData s b l := { a with ρ := ν }
  have hsamp : Measurable (JointModelSpec.jointProjectedSample a') :=
    measurableJointProjectedSample a'
  change Measure.map f (source : Measure _) =
    Measure.map (JointModelSpec.jointProjectedSample a') (jointModelInputLaw a' : Measure _)
  rw [hsrc, ← hpack, Measure.map_map hf (measurable_id.prodMap ht)]
  have hcomp := Measure.map_map hsamp hp (μ := (iid ν : Measure (Path (Torus l))).prod m)
  rw [hcomp]
  congr 1

private theorem stageRow_read {s b l : ℕ} (a : JointModelData s b l)
    (K : PartSize → Torus l) (N : Positive) (t : Fin l → ℝ) (n : ℕ) :
    let c i := centreRotation (a.w (Fin.castAdd l i)) N
    let r i := centreRotation (a.w (Fin.natAdd b i)) N
    let background := JointTaylorSpec.row a.t t c r
    let noise (h : ℤ) (i : Fin l) := (LargeFactorsSpec.stepPhase (fun x => K x i) N).circleExtend h
    readStage ((((n : ℝ) / (N : ℕ), shiftedRow (fun h => (noise h, background h)) n),
      (n : ProfiniteInt)), fun i h => integerLocalFactor (a.χ i) (a.w i) N ((n : ℤ) + h)) =
      ((n : ProfiniteInt), (n : ℝ) / (N : ℕ),
        shiftedRow (phaseRow (fixedPhase a) (fun i => idealPhase a K N (t i) i)) n) := by
  dsimp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · rfl
  funext h i
  let m := (n : ℤ) + h
  induction i using Fin.addCases with
  | left i =>
      simp only [readStage, phaseRow, Fin.append_left, jointNoiseEmbedding,
        JointModelSpec.jointNoiseEmbedding, Pi.one_apply, mul_one, shiftedRow]
      change integerLocalFactor _ _ N m * JointTaylorSpec.row _ _ _ _ m (.inl i) =
        (fixedPhase a i).circleExtend m
      by_cases hm : 0 < m
      · simp only [integerLocalFactor, JointTaylorSpec.row, ShiftSpec.extend, dite_eq_left hm,
          Sum.elim_inl, fixedPhase, ShiftLimits.Phase.circleExtend]
        change ((characterStar (a.χ (Fin.castAdd l i)) m.toNat *
          a.w (Fin.castAdd l i) m.toNat) / centreRotation (a.w (Fin.castAdd l i)) N) *
          (centreRotation (a.w (Fin.castAdd l i)) N * twist (a.t i) m.toNat) =
          (characterStar (a.χ (Fin.castAdd l i)) m.toNat * a.w (Fin.castAdd l i) m.toNat) *
            twist (a.t i) m.toNat
        rw [← mul_assoc, div_mul_cancel]
      · simp only [integerLocalFactor, JointTaylorSpec.row, ShiftSpec.extend, dite_eq_right hm,
          Pi.one_apply, one_mul, ShiftLimits.Phase.circleExtend, Int.toNat_eq_zero.mpr (le_of_not_gt hm),
          ShiftLimits.Phase.zero_apply]
  | right i =>
      simp only [readStage, phaseRow, Fin.append_right, jointNoiseEmbedding,
        JointModelSpec.jointNoiseEmbedding, shiftedRow]
      change integerLocalFactor _ _ N m * JointTaylorSpec.row _ _ _ _ m (.inr i) *
        (LargeFactorsSpec.stepPhase (fun x => K x i) N).circleExtend m =
          (idealPhase a K N (t i) i).circleExtend m
      by_cases hm : 0 < m
      · simp only [integerLocalFactor, JointTaylorSpec.row, ShiftSpec.extend, dite_eq_left hm,
          Sum.elim_inr, idealPhase, ShiftLimits.Phase.circleExtend]
        change ((characterStar (a.χ (Fin.natAdd b i)) m.toNat *
          a.w (Fin.natAdd b i) m.toNat) / centreRotation (a.w (Fin.natAdd b i)) N) *
          (centreRotation (a.w (Fin.natAdd b i)) N * twist (t i) m.toNat) * _ =
          (characterStar (a.χ (Fin.natAdd b i)) m.toNat * a.w (Fin.natAdd b i) m.toNat) *
            twist (t i) m.toNat * _
        rw [← mul_assoc, div_mul_cancel]
      · simp only [integerLocalFactor, JointTaylorSpec.row, ShiftSpec.extend, dite_eq_right hm,
          Pi.one_apply, one_mul, ShiftLimits.Phase.circleExtend, Int.toNat_eq_zero.mpr (le_of_not_gt hm),
          ShiftLimits.Phase.zero_apply]

theorem simultaneousIdealLimit : simultaneousIdealLimitStatement := by
  intro s b l a N K t D hw hK hN hη hD hscale hsep
  let : BorelSpace (StageWord b l) := Prod.borelSpace
  let : BorelSpace (Path (StageWord b l)) := Pi.borelSpace
  let : BorelSpace (ℝ × Path (StageWord b l)) := Prod.borelSpace
  let : BorelSpace ((ℝ × Path (StageWord b l)) × ProfiniteInt) := Prod.borelSpace
  let : OpensMeasurableSpace ((ℝ × Path (StageWord b l)) × ProfiniteInt) :=
    BorelSpace.opensMeasurable
  let : BorelSpace (Fin (b + l) → Path Circle) := Pi.borelSpace
  let c (j : ℕ) (i : Fin b) := centreRotation (a.w (Fin.castAdd l i)) (N j)
  let r (j : ℕ) (i : Fin l) := centreRotation (a.w (Fin.natAdd b i)) (N j)
  let bg j := JointTaylorSpec.row a.t (t j) (c j) (r j)
  let noise (j : ℕ) (h : ℤ) (i : Fin l) :=
    (LargeFactorsSpec.stepPhase (fun x => K x i) (N j)).circleExtend h
  have hcent (i : Fin b) : Tendsto (fun j => c j i * twist (a.t i) (N j : ℕ)) atTop
      (𝓝 (a.η i)) := (continuous_apply i).tendsto _ |>.comp hη
  have hbg : IsMarkedShiftLimitAlong bg N (JointTaylorSpec.limitLaw a.degree a.β a.t a.η) :=
    jointTaylor D N a.degree a.β t a.t c a.η r hN hD hscale hsep hcent
  have hnoise := (JointPartitions.vectorStepIid l K hK).comp (cutoff_atTop hN)
  have hzero := taylorEntropy a.degree a.β a.t a.η bg N hbg
  have hjoint := markedIndependentNoise noise bg N _ (stepNoiseLaw K) hnoise hbg hzero
  let μ := JointTaylorSpec.limitLaw a.degree a.β a.t a.η
  let source : ProbabilityMeasure (Path (Torus l) × (ProfiniteInt × ℝ ×
      Path (Fin b ⊕ Fin l → Circle))) :=
    ⟨(iid (stepNoiseLaw K) : Measure _).prod (μ : Measure _), inferInstance⟩
  let m := (source.map attachNoise).map orderMarks
  let x (j n : ℕ) := ((n : ℝ) / ((N j : ℕ) : ℝ), shiftedRow (fun h => (noise j h, bg j h)) n)
  have ho : Continuous (orderMarks (E := StageWord b l)) := continuous_snd.prodMk continuous_fst
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint.2 ho
  have ht' : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 m) := by
    refine ht.congr fun j => ?_
    unfold ShiftSpec.markedEmpiricalLaw
    rw [probability_map_comp _ (measurable_of_countable _) ho.measurable]
    rfl
  have hloc := adjoinLocalVector N x m a.χ a.w hw hN ht'
  have hfinal := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hloc (continuous_readStage (b := b) (l := l))
  change Tendsto _ _ (𝓝 ((m.map (withLocal a)).map readStage)) at hfinal
  have he := stageSampleLaw a (stepNoiseLaw K)
  change (m.map (withLocal a)).map readStage = _ at he
  rw [he] at hfinal
  refine ⟨hN, hfinal.congr fun j => ?_⟩
  rw [probability_map_comp _ (measurable_of_countable _) continuous_readStage.measurable]
  unfold ShiftSpec.markedEmpiricalLaw
  congr 1
  funext n
  exact stageRow_read a K (N j) (t j) n


theorem simultaneousStage : simultaneousStageStatement := by
  intro s b l a N K B ε old future hw hind hK hε hN hη
  let α (i : Fin l) : ℝ := ((i.val : ℝ) + 1) / ((l : ℝ) + 1)
  have hden : 0 < (l : ℝ) + 1 := by positivity
  have hαinj : Function.Injective α := by
    intro i k h
    have h' := (div_left_inj' hden.ne').mp h
    apply Fin.ext
    exact_mod_cast (add_right_cancel h' : (i.val : ℝ) = k.val)
  have hα (i) : 0 < α i ∧ α i < 1 := by
    refine ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr ?_⟩
    linarith [show (i.val : ℝ) < l by exact_mod_cast i.isLt]
  obtain ⟨t, actual, L, hbound, hrestore⟩ := fitAndRestore a N K B ε old future α hK hε hN
  have hsep D := simultaneousSeparation D a.degree a.β α N t hind hαinj hα hN ⟨L, hbound⟩
  let D := Finset.univ.sup (fun i : Fin l => (a.degree i : ℕ))
  have hD (i) : (a.degree i : ℕ) ≤ D := Finset.le_sup (f := fun i : Fin l => (a.degree i : ℕ)) (Finset.mem_univ i)
  have hscale i := OldPrimes.boundedAdjustmentScale (a.degree i) (a.β i) (α i)
    (hα i).1 (hα i).2 N (fun j => t j i) hN ⟨L, fun j => hbound j i⟩
  exact ⟨α, t, actual, L, hαinj, hα, hbound, hsep,
    simultaneousIdealLimit a N K t D hw hK hN hη hD hscale (hsep D), hrestore⟩

theorem stageTestError : stageTestErrorStatement := by
  intro A E _ b l N H f actual ideal mark test ε δ C hC htest hcost
  let S := Finset.Icc 1 (N : ℕ)
  let x : ℝ := ((N : ℕ) : ℝ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast N.pos
  let err (n : ℕ) (h : H) (i : Fin l) :=
    ‖((actual i).circleExtend ((n : ℤ) + h.val) : ℂ) -
      ((ideal i).circleExtend ((n : ℤ) + h.val) : ℂ)‖
  have hcard : (S.card : ℝ) = x := by simp [S, x, Nat.card_Icc]
  let difference (n : ℕ) :=
    ‖test (mark n) (fun h => phaseRow f actual ((n : ℤ) + h.val)) -
      test (mark n) (fun h => phaseRow f ideal ((n : ℤ) + h.val))‖
  change (∑ n ∈ S, difference n) / x ≤ _
  calc
    (∑ n ∈ S, difference n) / x ≤
        (∑ n ∈ S, (δ + C * ∑ h : H, ∑ i, err n h i)) / x := by
      apply div_le_div_of_nonneg_right _ hx.le
      exact Finset.sum_le_sum fun n _ => htest n
        (fun h i => (f i).circleExtend ((n : ℤ) + h.val))
        (fun h i => (actual i).circleExtend ((n : ℤ) + h.val))
        (fun h i => (ideal i).circleExtend ((n : ℤ) + h.val))
    _ = δ + C * ∑ h : H, ∑ i, ((∑ n ∈ S, err n h i) / x) := by
      have hswap : (∑ n ∈ S, ∑ h : H, ∑ i, err n h i) =
          ∑ h : H, ∑ i, ∑ n ∈ S, err n h i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        exact Finset.sum_comm
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum, hswap,
        add_div, mul_div_cancel_left₀ _ hx.ne']
      simp only [mul_div_assoc, Finset.sum_div]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun (h : H) _ => Finset.sum_le_sum fun i _ => hcost i h.val) hC) δ


end
end ComplexShiftLimits
