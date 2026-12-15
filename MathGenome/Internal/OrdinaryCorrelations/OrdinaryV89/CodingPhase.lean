import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPhase
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhaseSingle
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace OrdinaryV89.CodingPhase

open CodingModelSpec CodingObservableSpec CodingBackgroundSpec CodingTableSpec
open CodingTestsSpec CodingRowsSpec CodingPhaseSpec CodingPhaseSingleSpec

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem smallPower (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) ^ (3 / 8 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

theorem first : firstStatement := by
  intro Ω mΩ M V κ hk hk' B hB E hE ε hε
  filter_upwards [CodingPhaseSingle.singlePhase V κ hk hk' B hB E hE 2 (by norm_num) ε hε]
    with N h Npos a T A d hd hdE
  intro f hm hf
  apply h Npos a T A ∅ (Finset.empty_subset _) (Finset.disjoint_empty_left _) d hd hdE f
  · intro v i
    exact (hm v i).mono (sup_le_sup le_sup_left le_rfl) le_rfl
  · intro v y i
    exact (hf v y i).trans (mul_le_mul_of_nonneg_left (smallPower N Npos) (by norm_num))

private def avg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ j, f j) / Fintype.card ι

private theorem avg_congr {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i = g i) :
    avg f = avg g := congrArg avg (funext h)

private theorem avg_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem avg_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    |avg f| ≤ avg (fun i => |f i|) := by
  simp only [avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem avg_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    avg (fun _ : ι => c) = c := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [avg, nsmul_eq_mul, hn]

private theorem avg_sub {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by simp [avg, Finset.sum_sub_distrib, sub_div]

private theorem avg_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by simp [avg, Finset.sum_add_distrib, add_div]

private theorem avg_mul {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    avg (fun i => c * f i) = c * avg f := by
  unfold avg
  rw [← mul_div_assoc, Finset.mul_sum]

private theorem avg_comm {ι η : Type*} [Fintype ι] [Fintype η] (f : ι → η → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

private theorem integral_avg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (f : ι → Ω → ℝ) (h : ∀ i, Integrable (f i) μ) :
    (∫ y, avg (fun i => f i y) ∂μ) = avg (fun i => ∫ y, f i y ∂μ) := by
  simp only [avg, integral_div, integral_finsetSum _ (fun i _ => h i)]

private theorem integrable_avg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (f : ι → Ω → ℝ) (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun y => avg (fun i => f i y)) μ :=
  (integrable_finsetSum _ fun i _ => h i).div_const _

private def Ud (s : ℕ) [NeZero s] (z : ProfiniteInt) : ℝ := by
  classical
  exact if ProfiniteInt.Divides s z then (s : ℝ) else 0

private theorem Ud_shift (s : ℕ) [NeZero s] (z : ProfiniteInt) (i : ℕ) :
    Ud s (z + (i : ProfiniteInt)) = divisibilityWeight ℝ s z i := by
  rfl

private theorem Ud_pos (s : ℕ) [NeZero s] (z : ProfiniteInt) : 0 ≤ Ud s z := by
  unfold Ud
  split <;> positivity

private theorem Ud_le (s : ℕ) [NeZero s] (z : ProfiniteInt) : Ud s z ≤ s := by
  unfold Ud
  split
  · exact le_rfl
  · positivity

private theorem measurable_Ud (s : ℕ) [NeZero s] : Measurable (Ud s) := by
  classical
  have hs : MeasurableSet {z : ProfiniteInt | ProfiniteInt.residue s z = 0} :=
    (ProfiniteInt.isClopen_residue_fiber s 0).2.measurableSet
  exact measurable_const.piecewise hs measurable_const

private theorem row_eq_avg (L s : ℕ) [NeZero L] [NeZero s] (z : ProfiniteInt) (f : Fin L → ℝ) :
    rowAverage ℝ L s z f = avg (fun i => Ud s (z + (i.val : ProfiniteInt)) * f i) := by
  classical
  simp only [Ud_shift, rowAverage, rowIndices, avg, Fintype.card_fin, divisibilityWeight,
    Finset.sum_filter, div_mul_eq_mul_div, Finset.mul_sum]
  rw [← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

private theorem interval_eq_avg (L : ℕ) [NeZero L] (f : Fin L → ℝ) :
    intervalAverage ℝ L f = avg f := by simp [intervalAverage, avg, div_eq_inv_mul]

private theorem weight_eq_avg (F : Finset Nat.Primes) (hF : F.Nonempty) (z : ProfiniteInt) :
    primeWeight ℝ F hF z = avg (fun p : ↥F => Ud p.val.val z) := by
  classical
  simp only [primeWeight, avg, Fintype.card_coe, div_eq_inv_mul, Ud, mul_one]
  congr 1
  exact (Finset.sum_attach F (fun p => if ProfiniteInt.Divides p.val z then (p.val : ℝ) else 0)).symm


open private blockWeight blockWeight_eq measurable_blockWeight integral_row_indicator
  divides_mul_iff from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws
open private phaseOfCoordinates measurable_phaseOfCoordinates phaseOfCoordinates_eval
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
open private haar_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private basePhase_measurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhaseSingle

private theorem Ud_integral (s : ℕ) [NeZero s] : ∫ x, Ud s x ∂ProfiniteInt.haar = 1 := by
  classical
  have hz : ((0 : ℕ) : ProfiniteInt) = 0 := Nat.cast_zero
  have h : Ud s = fun x => (s : ℝ) *
      ({z : ProfiniteInt | ProfiniteInt.Divides s (z + (0 : ℕ))}).indicator
      (fun _ => (1 : ℝ)) x := by
    funext x
    by_cases hx : ProfiniteInt.Divides s x <;> simp [Ud, Set.indicator, hz, hx]
  rw [h, integral_const_mul, integral_row_indicator]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s))


private theorem measurable_weight (F : Finset Nat.Primes) (hF : F.Nonempty) :
    Measurable (primeWeight ℝ F hF) := by
  rw [← funext (blockWeight_eq F hF)]
  exact (measurable_blockWeight F).comp (measurable_pi_iff.mpr fun p => measurable_pi_apply p.val)

private theorem weight_nonneg (F : Finset Nat.Primes) (hF : F.Nonempty) (z : ProfiniteInt) :
    0 ≤ primeWeight ℝ F hF z := by
  rw [weight_eq_avg, avg]
  exact div_nonneg (Finset.sum_nonneg fun p _ => Ud_pos _ _) (Nat.cast_nonneg _)

private theorem weight_le (F : Finset Nat.Primes) (hF : F.Nonempty) (z : ProfiniteInt) :
    primeWeight ℝ F hF z ≤ F.sup (fun p : Nat.Primes => (p.val : ℕ)) := by
  let : Nonempty ↥F := hF.to_subtype
  rw [weight_eq_avg, ← avg_const (ι := ↥F) ((F.sup (fun p : Nat.Primes => (p.val : ℕ)) : ℕ) : ℝ)]
  exact avg_mono fun p => (Ud_le _ _).trans (Nat.cast_le.mpr (Finset.le_sup p.property))

private theorem independent_Ud_weight {s : ℕ} [NeZero s] {F : Finset Nat.Primes}
    (hF : F.Nonempty) (hs : ∀ p ∈ F, p.val.Coprime s) :
    IndepFun (Ud s) (primeWeight ℝ F hF) ProfiniteInt.haar := by
  classical
  let S : Set Nat.Primes := {p | p.val ∈ s.primeFactors}
  let xS (x : ProfiniteInt) (p : S) := x p.val
  let xF (x : ProfiniteInt) (p : (F : Set Nat.Primes)) := x p.val
  have hSF : Disjoint S (F : Set Nat.Primes) := by
    refine Set.disjoint_left.mpr fun p hp hpf => ?_
    exact (p.property.coprime_iff_not_dvd.mp (hs p hpf)) (Nat.dvd_of_mem_primeFactors hp)
  have hi : IndepFun xS xF ProfiniteInt.haar :=
    OrdinaryV89.ApResidueLaws.coordinateLaws.1.indepFun_set S (F : Set Nat.Primes)
      hSF measurable_pi_apply
  let hS (p : s.primeFactors) : ProfiniteInt.primeIndex p ∈ S := p.property
  let v (n : ZMod s) : ℝ := if n = 0 then s else 0
  have hm : Measurable (v ∘ phaseOfCoordinates S s hS) :=
    (measurable_of_countable v).comp (measurable_phaseOfCoordinates S s hS)
  have h := hi.comp hm (measurable_blockWeight F)
  have he : (v ∘ phaseOfCoordinates S s hS) ∘ xS = Ud s := by
    funext x
    change v (phaseOfCoordinates S s hS (xS x)) = _
    rw [phaseOfCoordinates_eval]
    simp [v, Ud, ProfiniteInt.Divides]
  have he₂ : blockWeight F ∘ xF = primeWeight ℝ F hF := funext (blockWeight_eq F hF)
  change IndepFun ((v ∘ phaseOfCoordinates S s hS) ∘ xS) (blockWeight F ∘ xF) _ at h
  rwa [he, he₂] at h

private theorem shiftedHaar {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (T : Cutoff) (i : ℕ) : MeasurePreserving (fun y => P.z y + (i : ProfiniteInt)) (P.M T)
      ProfiniteInt.haar := by
  let hz : MeasurePreserving P.z (P.M T) ProfiniteInt.haar := ⟨P.measurable_z, haar_map P T⟩
  simpa only [Function.comp_def, add_comm] using
    ((OrdinaryV89.ApResidueLaws.profiniteInvariance (i : ProfiniteInt) 1).1).comp hz

-- A translated Haar sample preserves the same mixed moment at each position.
private theorem squareMoment {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω) (T : Cutoff)
    (i s : ℕ) [NeZero s] (F : Finset Nat.Primes) (hF : F.Nonempty)
    (hs : ∀ p ∈ F, p.val.Coprime s) :
    (∫ y, Ud s (P.z y + (i : ProfiniteInt)) *
      primeWeight ℝ F hF (P.z y + (i : ProfiniteInt)) ^ 2 ∂P.M T) ≤
      1 + ((F.sup (fun p : Nat.Primes => (p.val : ℕ)) : ℕ) : ℝ) / F.card := by
  let W := primeWeight ℝ F hF
  have hW := measurable_weight F hF
  have hi : IndepFun (Ud s) (fun z => W z ^ 2) ProfiniteInt.haar :=
    (independent_Ud_weight hF hs).comp measurable_id (measurable_id.pow_const 2)
  have hm : Measurable (fun z => Ud s z * W z ^ 2) :=
    (measurable_Ud s).mul (hW.pow_const 2)
  change (∫ y, (fun z => Ud s z * W z ^ 2) (P.z y + (i : ProfiniteInt)) ∂P.M T) ≤ _
  have hz := shiftedHaar P T i
  have he := integral_map (μ := P.M T) (f := fun z => Ud s z * W z ^ 2) hz.measurable.aemeasurable
    hm.aestronglyMeasurable
  rw [← he, hz.map_eq,
    hi.integral_fun_mul_eq_mul_integral (measurable_Ud s).aestronglyMeasurable
      (hW.pow_const 2).aestronglyMeasurable, Ud_integral, one_mul]
  exact CodingRowLaws.primeWeightSecondMoment F hF

private theorem aemeasurable_information {Ω : Type*} [MeasurableSpace Ω]
    {M : PrefixModel Ω} (V : Observable M) {κ : ℝ} {N : ℕ} (a : Table κ N)
    (hk : 0 < κ) (T : Cutoff) {f : Ω → ℝ}
    (hf : Measurable[information V a hk] f) : AEMeasurable f (M.M T) := by
  apply NullMeasurable.aemeasurable
  intro s hs
  obtain ⟨t, ht, he⟩ := CodingBackground.informationLeCompleted V a hk _ (hf hs)
  exact ⟨t, ht, (CodingModel.prefix_absolutelyContinuous M.toPrefixData T).ae_le he⟩

private theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : AEMeasurable f μ) {C : ℝ}
    (h : ∀ y, |f y| ≤ C) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall (by simpa [Real.norm_eq_abs] using h))

private theorem integrable_mul_Ud {Ω : Type*} [MeasurableSpace Ω]
    (P : PrefixData Ω) (T : Cutoff) (s i : ℕ) [NeZero s]
    {f : Ω → ℝ} (hm : AEMeasurable f (P.M T)) {C : ℝ} (h : ∀ y, |f y| ≤ C) :
    Integrable (fun y => Ud s (P.z y + (i : ProfiniteInt)) * f y) (P.M T) := by
  let := P.probability T
  refine integrable_bounded
    (((measurable_Ud s).comp (shiftedHaar P T i).measurable).aemeasurable.mul hm)
    (C := (s : ℝ) * C) fun y => ?_
  rw [abs_mul, abs_of_nonneg (Ud_pos _ _)]
  exact mul_le_mul (Ud_le _ _) (h y) (abs_nonneg _) (Nat.cast_nonneg _)


private abbrev hit {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (s : ℕ) [NeZero s] (y : Ω) (i : ℕ) :=
  Ud s (P.z y + (i : ProfiniteInt))

private theorem Ud_mul {s t : ℕ} [NeZero s] [NeZero t] [NeZero (s * t)]
    (h : s.Coprime t) (z : ProfiniteInt) : Ud (s * t) z = Ud s z * Ud t z := by
  classical
  simp only [Ud, divides_mul_iff s t h]
  split_ifs <;> simp_all [Nat.cast_mul]

private theorem discrepancy_eq {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (F : Finset Nat.Primes) (L d : ℕ) [NeZero L] [NeZero d]
    (f : ↥F → Ω → Fin L → ℝ) (y : Ω) :
    discrepancy P F L d f y = avg (fun v : ↥F =>
      haveI : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
      avg (fun i => (hit P (d * v.val.val) y i.val - hit P d y i.val) * f v y i)) := by
  unfold discrepancy
  rw [avg, Fintype.card_coe]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [row_eq_avg, interval_eq_avg, ← avg_sub]
  exact avg_congr fun i => by simp only [hit, Ud_shift, sub_mul]

private theorem integrable_disc {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (T : Cutoff) (F : Finset Nat.Primes) (L d : ℕ) [NeZero L] [NeZero d]
    (f : ↥F → Ω → Fin L → ℝ)
    (hm : ∀ v i, AEMeasurable (fun y => f v y i) (P.M T))
    {C : ℝ} (h : ∀ v y i, |f v y i| ≤ C) :
    Integrable (fun y => discrepancy P F L d f y) (P.M T) := by
  simp_rw [discrepancy_eq, sub_mul]
  apply integrable_avg
  intro v
  apply integrable_avg
  intro i
  exact (integrable_mul_Ud P T (d * v.val.val) i.val (hm v i) (fun y => h v y i)).sub
    (integrable_mul_Ud P T d i.val (hm v i) (fun y => h v y i))

private def truncateWord (w b x : ℝ) : ℝ := if w ≤ b then x else 0

private theorem truncate_bound {w b x c : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : |x| ≤ c * w) : |truncateWord w b x| ≤ c * b := by
  unfold truncateWord
  split
  · exact h.trans (mul_le_mul_of_nonneg_left ‹w ≤ b› hc)
  · simp [mul_nonneg hc hb]

private theorem truncate_tail {w b x c : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (h : |x| ≤ c * w) : |x - truncateWord w b x| ≤ (c / b) * w ^ 2 := by
  unfold truncateWord
  split
  · rw [sub_self, abs_zero]
    positivity
  · rw [sub_zero]
    have hw : b < w := lt_of_not_ge ‹¬w ≤ b›
    refine h.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith [mul_nonneg (mul_nonneg hc (hb.le.trans hw.le)) (sub_nonneg.mpr hw.le)]

-- The same second-moment argument bounds the deletion cost in the row and interval.
private theorem truncate_disc {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (T : Cutoff) (F G : Finset Nat.Primes) (hF : F.Nonempty) (hG : G.Nonempty)
    (L d : ℕ) [NeZero L] [NeZero d]
    (hcops : ∀ (v : ↥F) p, p ∈ G → p.val.Coprime (d * v.val.val))
    (hcd : ∀ p ∈ G, p.val.Coprime d)
    {f : ↥F → Ω → Fin L → ℝ}
    (hm : ∀ v i, AEMeasurable (fun y => f v y i) (P.M T))
    {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (h : ∀ v y i, |f v y i| ≤ c * primeWeight ℝ G hG (P.z y + (i.val : ProfiniteInt))) :
    let g := fun v y (i : Fin L) =>
      truncateWord (primeWeight ℝ G hG (P.z y + (i.val : ProfiniteInt))) b (f v y i)
    (∫ y, |discrepancy P F L d f y - discrepancy P F L d g y| ∂P.M T) ≤
      2 * (c / b) * (1 + ((G.sup (fun p : Nat.Primes => (p.val : ℕ)) : ℕ) : ℝ) / G.card) := by
  classical
  intro g
  let : Nonempty ↥F := hF.to_subtype
  let W (y : Ω) (i : Fin L) := primeWeight ℝ G hG (P.z y + (i.val : ProfiniteInt))
  let K : ℝ := (G.sup (fun p : Nat.Primes => (p.val : ℕ)) : ℕ)
  have hw (i : Fin L) : Measurable (fun y => W y i) :=
    (measurable_weight G hG).comp (shiftedHaar P T i.val).measurable
  have hfg (v : ↥F) (i : Fin L) : AEMeasurable (fun y => g v y i) (P.M T) :=
    by
      obtain ⟨q, hq, he⟩ := hm v i
      refine ⟨fun y => truncateWord (W y i) b (q y), ?_, ?_⟩
      · exact hq.piecewise (measurableSet_le (hw i) measurable_const) measurable_const
      · filter_upwards [he] with y hy
        exact congrArg (truncateWord (W y i) b) hy
  have hi := integrable_disc P T F L d f hm (C := c * K)
    (fun v y i => (h v y i).trans (mul_le_mul_of_nonneg_left (weight_le G hG _) hc))
  have hig := integrable_disc P T F L d g hfg (C := c * b)
    (fun v y i => truncate_bound hc hb.le (h v y i))
  let bound (v : ↥F) (i : Fin L) (y : Ω) :=
    haveI : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
    (hit P (d * v.val.val) y i.val + hit P d y i.val) * W y i ^ 2
  have hib (v : ↥F) (i : Fin L) : Integrable (bound v i) (P.M T) := by
    let : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
    have hme : AEMeasurable (fun y => W y i ^ 2) (P.M T) := ((hw i).pow_const 2).aemeasurable
    have hle (y : Ω) : |W y i ^ 2| ≤ K ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      gcongr
      · exact weight_nonneg G hG _
      · exact weight_le G hG _
    simpa only [bound, add_mul, Pi.add_def, hit] using
      (integrable_mul_Ud P T (d * v.val.val) i.val hme hle).add
        (integrable_mul_Ud P T d i.val hme hle)
  have hbint (v : ↥F) (i : Fin L) : (∫ y, bound v i y ∂P.M T) ≤
      2 * (1 + K / G.card) := by
    let : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
    have hme : AEMeasurable (fun y => W y i ^ 2) (P.M T) := ((hw i).pow_const 2).aemeasurable
    have hle (y : Ω) : |W y i ^ 2| ≤ K ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      gcongr
      · exact weight_nonneg G hG _
      · exact weight_le G hG _
    simp only [bound, add_mul]
    rw [integral_add (integrable_mul_Ud P T (d * v.val.val) i.val hme hle)
      (integrable_mul_Ud P T d i.val hme hle), two_mul]
    exact add_le_add (squareMoment P T i.val (d * v.val.val) G hG (hcops v))
      (squareMoment P T i.val d G hG hcd)
  have hpoint (y : Ω) :
      |discrepancy P F L d f y - discrepancy P F L d g y| ≤
        (c / b) * avg (fun v => avg fun i => bound v i y) := by
    simp_rw [discrepancy_eq, ← avg_sub, ← mul_sub]
    rw [← avg_mul]
    refine (avg_abs _).trans (avg_mono fun v => (avg_abs _).trans ?_)
    rw [← avg_mul]
    apply avg_mono
    intro i
    dsimp only [bound]
    rw [abs_mul, mul_left_comm]
    apply mul_le_mul
    · exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Ud_pos _ _), abs_of_nonneg (Ud_pos _ _)])
    · exact truncate_tail hc hb (h v y i)
    · exact abs_nonneg _
    · exact add_nonneg (Ud_pos _ _) (Ud_pos _ _)
  have hbavg := integrable_avg (fun v y => avg fun i => bound v i y)
    (fun v => integrable_avg (bound v) (hib v))
  calc
    _ ≤ ∫ y, (c / b) * avg (fun v => avg fun i => bound v i y) ∂P.M T :=
      integral_mono (hi.sub hig).abs (hbavg.const_mul _) hpoint
    _ = (c / b) * avg (fun v => avg fun i => ∫ y, bound v i y ∂P.M T) := by
      rw [integral_const_mul, integral_avg _ (fun v => integrable_avg _ (hib v))]
      exact congrArg ((c / b) * ·) (avg_congr (fun v => integral_avg _ (hib v)))
    _ ≤ _ := by
      rw [show 2 * (c / b) * (1 + K / G.card) = (c / b) * (2 * (1 + K / G.card)) by ring]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hc hb.le)
      let : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne L))
      rw [← avg_const (ι := ↥F) (2 * (1 + K / G.card))]
      apply avg_mono
      intro v
      rw [← avg_const (ι := Fin L) (2 * (1 + K / G.card))]
      exact avg_mono (hbint v)


private theorem hit_one {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω) (y : Ω) (i : ℕ) :
    hit P 1 y i = 1 := by
  rw [hit, Ud_shift]
  exact CodingRows.divisibilityWeightOne ℝ _ _

private theorem integral_abs_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ y, |f y + g y| ∂μ) ≤ (∫ y, |f y| ∂μ) + ∫ y, |g y| ∂μ := by
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono (hf.add hg).abs (hf.abs.add hg.abs) (fun _ => abs_add_le _ _)

private def aggregate {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    {F G : Finset Nat.Primes} {L : ℕ} (f : ↥F → ↥G → Ω → Fin L → ℝ) :
    ↥F → Ω → Fin L → ℝ :=
  fun v y i => avg fun t : ↥G => hit P t.val.val y i.val * f v t y i

private def averageWeighted {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    {F G : Finset Nat.Primes} {L d : ℕ} [NeZero d] (f : ↥F → ↥G → Ω → Fin L → ℝ) :
    ↥G → Ω → Fin L → ℝ :=
  fun t y i => hit P d y i.val * avg (fun v : ↥F => f v t y i)

private theorem pair_eq {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (F G : Finset Nat.Primes) (L d : ℕ) [NeZero L] [NeZero d]
    (hc : ∀ (v : ↥F) (t : ↥G), (d * v.val.val).Coprime t.val.val)
    (f : ↥F → ↥G → Ω → Fin L → ℝ) (y : Ω) :
    pairDiscrepancy P F G L d f y =
      discrepancy P F L d (aggregate P f) y +
        discrepancy P G L 1 (averageWeighted P (d := d) f) y := by
  have swap (q : ↥F → ↥G → Fin L → ℝ) :
      avg (fun t => avg fun i => avg fun v => q v t i) =
        avg (fun v => avg fun t => avg fun i => q v t i) := by
    rw [avg_comm]
    conv_lhs => enter [1, i]; rw [avg_comm]
    rw [avg_comm]
    exact avg_congr fun v => avg_comm (q v |> Function.swap)
  have h₁ : discrepancy P F L d (aggregate P f) y =
      avg (fun v : ↥F => avg fun t : ↥G => avg fun i =>
        haveI : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
        (hit P (d * v.val.val) y i.val - hit P d y i.val) *
          (hit P t.val.val y i.val * f v t y i)) := by
    rw [discrepancy_eq]
    apply avg_congr
    intro v
    rw [avg_comm]
    exact avg_congr fun i => (avg_mul _ _).symm
  have h₂ : discrepancy P G L 1 (averageWeighted P (d := d) f) y =
      avg (fun v : ↥F => avg fun t : ↥G => avg fun i =>
        (hit P t.val.val y i.val - 1) * (hit P d y i.val * f v t y i)) := by
    rw [discrepancy_eq, ← swap]
    apply avg_congr
    intro t
    apply avg_congr
    intro i
    simp only [one_mul, hit_one, averageWeighted, ← mul_assoc, avg_mul]
  rw [h₁, h₂, ← avg_add]
  unfold pairDiscrepancy
  simp only [avg, Fintype.card_coe] at *
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [row_eq_avg, interval_eq_avg]
  simp only [avg, ← sub_div, ← add_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [hit, ← Ud_shift, Ud_mul (hc v t)]
  ring

private theorem coefficient_bound (F : Finset Nat.Primes) (q : ℝ)
    (h : ∀ p ∈ F, (p.val : ℝ) / F.card ≤ q) (hF : F.Nonempty) :
    ((F.sup (fun p : Nat.Primes => (p.val : ℕ)) : ℕ) : ℝ) / F.card ≤ q := by
  obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup F hF (fun p : Nat.Primes => (p.val : ℕ))
  rw [hsup]
  exact h p hp

private theorem truncationRate (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      2 * (2 * (N : ℝ) ^ (1 / 8 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) *
        (1 + C * Real.log (N : ℝ) ^ 5) ≤ ε := by
  have hr : Tendsto (fun x : ℝ => x ^ (-(1 / 8) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)
  have hlog := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (by norm_num : (0 : ℝ) < 1/8)).tendsto_div_nhds_zero
  have hlog' : Tendsto (fun x : ℝ => Real.log x ^ 5 / x ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    simpa only [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast] using hlog
  have ht := (hr.const_mul (4 : ℝ)).add (hlog'.const_mul (4 * C))
  simp only [mul_zero, add_zero] at ht
  filter_upwards [(ht.comp tendsto_natCast_atTop_atTop).eventually_le_const hε,
    eventually_ge_atTop (1 : ℕ)] with N ht hn
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have he := Real.rpow_sub hn' (1/8 : ℝ) (1/4 : ℝ)
  rw [show (1/8 : ℝ) - 1/4 = -(1/8) by norm_num] at he
  change 4 * (N : ℝ) ^ (-(1 / 8) : ℝ) +
    4 * C * (Real.log (N : ℝ)^5 / (N : ℝ)^(1/8 : ℝ)) ≤ ε at ht
  rw [show 2 * (2 * (N : ℝ) ^ (1 / 8 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) *
        (1 + C * Real.log (N : ℝ) ^ 5) =
    4 * (N : ℝ) ^ (-(1 / 8) : ℝ) +
      4 * C * (Real.log (N : ℝ)^5 / (N : ℝ)^(1/8 : ℝ)) by
    rw [mul_div_assoc, ← he, Real.rpow_neg hn'.le]
    ring]
  exact ht

private theorem test_subset {κ : ℝ} {N B : ℕ} (a : Table κ N) (A : TestFamily) :
    FamilyAt B a A ⊆ CodingMessageSpec.testPrimesAt B a := by
  cases A <;> intro p hp <;> simp_all [CodingMessageSpec.testPrimesAt]

private theorem large_coprime {p : Nat.Primes} {d : ℕ} (hd : 0 < d) (h : d < p.val) :
    p.val.Coprime d :=
  p.property.coprime_iff_not_dvd.mpr (fun hdiv => (not_le_of_gt h) (Nat.le_of_dvd hd hdiv))

private theorem disjoint_coprime {F G : Finset Nat.Primes} (h : Disjoint F G)
    (v : ↥F) (t : ↥G) : v.val.val.Coprime t.val.val := by
  apply (Nat.coprime_primes v.val.property t.val.property).mpr
  intro he
  have hvt : v.val = t.val := Nat.Primes.coe_nat_injective he
  exact Finset.disjoint_left.mp h v.property (hvt ▸ t.property)

private theorem measurable_revealed_hit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : PrefixData Ω) {κ : ℝ} {N : ℕ} (a : Table κ N)
    (G : Finset Nat.Primes) (t : ↥G) (i : ℕ) :
    Measurable[background P a G] (fun y => hit P t.val.val y i) := by
  classical
  let v := t.val.val
  let w : Fin v → ℝ := fun α => if i % v = α.val then v else 0
  let m := background P a G
  have hph : Measurable[m] (@phases Ω mΩ P G) := Measurable.of_comap_le le_sup_right
  have h := (measurable_of_countable w).comp ((measurable_pi_apply t).comp hph)
  convert h using 1
  funext y
  have hindex := CodingRows.rowIndicesAtPhase (i+1) v ((@PrefixData.z Ω mΩ P) y)
  have he := Finset.ext_iff.mp hindex (⟨i, Nat.lt_succ_self i⟩ : Fin (i+1))
  have he' : ProfiniteInt.Divides v ((@PrefixData.z Ω mΩ P) y + (i : ProfiniteInt)) ↔ i % v = (phase v ((@PrefixData.z Ω mΩ P) y)).val := by
    simpa [rowIndices, phaseIndices] using he
  change (if ProfiniteInt.Divides v ((@PrefixData.z Ω mΩ P) y + (i : ProfiniteInt)) then (v : ℝ) else 0) =
    (if i % v = (phase v ((@PrefixData.z Ω mΩ P) y)).val then (v : ℝ) else 0)
  simp only [he']

private theorem measurable_base_hit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : PrefixData Ω) {κ : ℝ} {N : ℕ} (a : Table κ N) {d : ℕ} [NeZero d]
    (h : d ≤ N) (i : ℕ) : Measurable[initialInformation P a] (fun y => hit P d y i) := by
  let w : Fin d → ℝ := fun α => if i % d = α.val then d else 0
  have hm : Measurable[initialInformation P a] (fun y => phase d (P.z y)) := by
    have hp := basePhase_measurable P a ∅ h
    have hs : background P a ∅ = initialInformation P a := by
      have : (phases P ∅) = fun _ => (fun t => False.elim (Finset.notMem_empty _ t.property)) := by
        funext y t
        exact False.elim (Finset.notMem_empty _ t.property)
      rw [background, this, MeasurableSpace.comap_const, sup_bot_eq]
    rwa [hs] at hp
  convert (measurable_of_countable w).comp hm using 1
  funext y
  have he := Finset.ext_iff.mp (CodingRows.rowIndicesAtPhase (i+1) d (P.z y))
    (⟨i, Nat.lt_succ_self i⟩ : Fin (i+1))
  have he' : ProfiniteInt.Divides d (P.z y + (i : ProfiniteInt)) ↔ i % d = (phase d (P.z y)).val := by
    simpa [rowIndices, phaseIndices] using he
  simp only [hit, Ud, he', w]
  split <;> simp_all


private theorem measurable_avg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (g : ι → Ω → ℝ) (hg : ∀ i, Measurable (g i)) :
    Measurable fun y => avg (fun i => g i y) :=
  (Finset.measurable_sum _ (fun i _ => hg i)).div_const _

private theorem aemeasurable_avg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (g : ι → Ω → ℝ) (hg : ∀ i, AEMeasurable (g i) μ) :
    AEMeasurable (fun y => avg (fun i => g i y)) μ :=
  (Finset.aemeasurable_fun_sum _ (fun i _ => hg i)).div_const _

private theorem aggregate_bound {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    {F G : Finset Nat.Primes} {L : ℕ} (hG : G.Nonempty)
    {f : ↥F → ↥G → Ω → Fin L → ℝ} {c : ℝ}
    (h : ∀ v t y i, |f v t y i| ≤ c) (v : ↥F) (y : Ω) (i : Fin L) :
    |aggregate P f v y i| ≤ c * primeWeight ℝ G hG (P.z y + (i.val : ProfiniteInt)) := by
  rw [weight_eq_avg, ← avg_mul]
  refine (avg_abs _).trans (avg_mono fun t => ?_)
  rw [abs_mul, abs_of_nonneg (Ud_pos _ _), mul_comm c]
  exact mul_le_mul_of_nonneg_left (h v t y i) (Ud_pos _ _)

private theorem momentRate {N : ℕ} {F : Finset Nat.Primes} (hF : F.Nonempty)
    {C ε : ℝ} (hc : ∀ p ∈ F, (p.val : ℝ) / F.card ≤ C * Real.log (N : ℝ) ^ 5)
    (hr : 2 * (2 * (N : ℝ) ^ (1/8 : ℝ) / (N : ℝ) ^ (1/4 : ℝ)) *
        (1 + C * Real.log (N : ℝ) ^ 5) ≤ ε) :
    2 * (2 * (N : ℝ) ^ (1/8 : ℝ) / (N : ℝ) ^ (1/4 : ℝ)) *
      (1 + ((F.sup (fun p : Nat.Primes => (p.val : ℕ)) : ℕ) : ℝ) / F.card) ≤ ε := by
  have h : 0 ≤ 2 * (2 * (N : ℝ) ^ (1/8 : ℝ) / (N : ℝ) ^ (1/4 : ℝ)) := by positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add_right (coefficient_bound F _ hc hF) 1) h).trans hr

private theorem rpow_bound (N : ℕ) :
    2 * (N : ℝ)^(1/8 : ℝ) * (N : ℝ)^(1/4 : ℝ) = 2 * (N : ℝ)^(3/8 : ℝ) := by
  rw [mul_assoc, ← Real.rpow_add_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1/8)
    (by norm_num : (0 : ℝ) ≤ 1/4)]
  norm_num

set_option maxHeartbeats 1000000 in
theorem pair : pairStatement := by
  classical
  intro Ω mΩ M V κ hk hk' B hB E hE ε hε
  let K : ℕ := (insert 1 E).sup id
  let H : ℝ := 2 * (K : ℝ)
  have hK : 0 < K := Finset.le_sup (f := id) (Finset.mem_insert_self 1 E)
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨C, hC, hcoef⟩ := CodingFamilies.coefficients κ hk hk' B hB
  filter_upwards [CodingPhaseSingle.singlePhase V κ hk hk' B hB E hE 2 (by norm_num)
      (ε / 3) (by positivity),
    CodingPhaseSingle.singlePhase V κ hk hk' B hB E hE H hH (ε / 3) (by positivity),
    CodingFamilies.separation κ hk hk' B hB, CodingFamilies.nonempty κ hk hk' B hB, eventually_ge_atTop K,
    hcoef, truncationRate C (ε / 3) (by positivity)] with
    N hs hs' hsep hnemp hNK hcoef hrate hN a T A A' hAA' d hd hdE
  intro f hf hb
  let F := FamilyAt B a A
  let G := FamilyAt B a A'
  let L := N * scale a
  let P := M.toPrefixData
  let T' := longCutoff a T
  let μ := M.M T'
  let : NeZero L := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
  let : NeZero d := ⟨hd.ne'⟩
  have hF : F.Nonempty := hnemp.2 a (.inr (.inr A))
  have hG : G.Nonempty := hnemp.2 a (.inr (.inr A'))
  have hFG : Disjoint F G := (hsep a).1 (.inr (.inr A)) (.inr (.inr A')) (by simpa using hAA')
  have hdK : d ≤ K := Finset.le_sup (f := id) hdE
  have hdn : d ≤ N := hdK.trans hNK
  have hlarge : N ≤ (2 * N)^3 := by
    calc
      N ≤ 2 * N := by omega
      _ ≤ (2 * N)^3 := Nat.le_self_pow (by decide) _
  have hcop (t : Nat.Primes) (ht : t ∈ G) : t.val.Coprime d :=
    large_coprime hd (hdn.trans_lt (hlarge.trans_lt ((hsep a).2 (.inr (.inr A')) t ht)))
  have hcop' (v : ↥F) (t : Nat.Primes) (ht : t ∈ G) : t.val.Coprime (d * v.val.val) :=
    (hcop t ht).mul_right (disjoint_coprime hFG v ⟨t, ht⟩).symm
  -- Only the first pass sees the phases of the other test family.
  let R := aggregate P f
  let Q := averageWeighted P (d := d) f
  let c : ℝ := 2 * (N : ℝ)^(1/8 : ℝ)
  let b : ℝ := (N : ℝ)^(1/4 : ℝ)
  let W (y : Ω) (i : Fin L) := primeWeight ℝ G hG (P.z y + (i.val : ProfiniteInt))
  let R' (v : ↥F) (y : Ω) (i : Fin L) := truncateWord (W y i) b (R v y i)
  let m := background P a G ⊔ MeasurableSpace.comap (message V a hk) inferInstance
  let : MeasurableSpace Ω := mΩ
  have hinfo : @CodingBackgroundSpec.information Ω mΩ κ N M V a hk ≤ m := sup_le_sup le_sup_left le_rfl
  have hW (i : Fin L) : Measurable[m] (fun y => W y i) := by
    let : MeasurableSpace Ω := m
    simp_rw [W, weight_eq_avg]
    exact measurable_avg _ fun t => (@measurable_revealed_hit Ω mΩ P κ N a G t i.val).mono le_sup_left le_rfl
  have hRm (v : ↥F) (i : Fin L) : Measurable[m] (fun y => R v y i) := by
    let : MeasurableSpace Ω := m
    exact measurable_avg _ fun t =>
      ((@measurable_revealed_hit Ω mΩ P κ N a G t i.val).mono le_sup_left le_rfl).mul
        ((hf v t i).mono hinfo le_rfl)
  have hR'm (v : ↥F) (i : Fin L) : Measurable[m] (fun y => R' v y i) := by
    let : MeasurableSpace Ω := m
    exact (hRm v i).piecewise (measurableSet_le (hW i) measurable_const) measurable_const
  have hQm (t : ↥G) : ReadableWord V a hk (Q t) := by
    intro i
    let : MeasurableSpace Ω := information V a hk
    exact ((@measurable_base_hit Ω mΩ P κ N a d _ hdn i.val).mono le_sup_left le_rfl).mul
      (measurable_avg _ (fun v => hf v t i))
  have hRb := aggregate_bound P hG hb
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hb₀ : 0 < b := by dsimp [b]; positivity
  have hR'b (v y i) : |R' v y i| ≤ 2 * (N : ℝ)^(3/8 : ℝ) :=
    (truncate_bound hc₀ hb₀.le (hRb v y i)).trans_eq
      (rpow_bound N)
  have hQb (t y i) : |Q t y i| ≤ H * (N : ℝ)^(3/8 : ℝ) := by
    let : Nonempty ↥F := hF.to_subtype
    change |hit P d y i.val * avg (fun v => f v t y i)| ≤ _
    rw [abs_mul, abs_of_nonneg (Ud_pos _ _)]
    have ha := (avg_abs (fun v => f v t y i)).trans (avg_mono fun v => hb v t y i)
    rw [avg_const] at ha
    calc
      _ ≤ (K : ℝ) * c :=
        mul_le_mul ((Ud_le d _).trans (Nat.cast_le.mpr hdK)) ha (abs_nonneg _) (Nat.cast_nonneg _)
      _ = H * (N : ℝ)^(1/8 : ℝ) := by dsimp [c, H]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (smallPower N hN) hH.le
  have hRae (v : ↥F) (i : Fin L) : AEMeasurable (fun y => R v y i) μ :=
    aemeasurable_avg _ fun t =>
      (((measurable_Ud t.val.val).comp (shiftedHaar P T' i.val).measurable).aemeasurable).mul
        (aemeasurable_information V a hk T' (hf v t i))
  have hR'ae (v : ↥F) (i : Fin L) : AEMeasurable (fun y => R' v y i) μ := by
    obtain ⟨g, hg, he⟩ := hRae v i
    refine ⟨fun y => truncateWord (W y i) b (g y), ?_, ?_⟩
    · exact hg.piecewise (measurableSet_le
        ((measurable_weight G hG).comp (shiftedHaar P T' i.val).measurable)
        measurable_const) measurable_const
    · filter_upwards [he] with y hy
      exact congrArg (truncateWord (W y i) b) hy
  have htrial := hs hN a T A G (test_subset a A') hFG.symm d hd hdE R' hR'm hR'b
  have hQest := hs' hN a T A' ∅ (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    1 Nat.one_pos (Finset.mem_insert_self 1 E) Q
    (fun t i => (hQm t i).mono (sup_le_sup le_sup_left le_rfl) le_rfl) hQb
  have htail := (truncate_disc P T' F G hF hG L d hcop' hcop
    (f := R) hRae (b := b) (c := c) (by dsimp [b]; positivity)
    (by dsimp [c]; positivity) hRb).trans (momentRate hG ((hcoef a).2.2.2 A') hrate)
  have hi := integrable_disc P T' F L d R hRae (C := c * (G.sup fun p => (p.val : ℕ)))
    (fun v y i => (hRb v y i).trans (mul_le_mul_of_nonneg_left (weight_le G hG _) (by positivity)))
  have hi' := integrable_disc P T' F L d R' hR'ae hR'b
  have hiQ := integrable_disc P T' G L 1 Q
    (fun t i => aemeasurable_information V a hk T' (hQm t i)) hQb
  have hrest := integral_abs_add_le (hi.sub hi') hi'
  have hrest' : (∫ y, |discrepancy P F L d R y| ∂μ) ≤ 2 * (ε / 3) := by
    simpa only [Pi.sub_apply, sub_add_cancel, two_mul] using hrest.trans (add_le_add htail htrial)
  change (∫ y, |pairDiscrepancy P F G L d f y| ∂μ) ≤ ε
  rw [show (fun y => |pairDiscrepancy P F G L d f y|) =
      (fun y => |discrepancy P F L d R y + discrepancy P G L 1 Q y|) from
    funext (fun y => congrArg abs (pair_eq P F G L d
      (fun v t => (hcop' v t.val t.property).symm) f y))]
  exact (integral_abs_add_le hi hiQ).trans (by linarith [add_le_add hrest' hQest])


private theorem cross_eq {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (F G : Finset Nat.Primes) (hG : G.Nonempty) (L d : ℕ) [NeZero L] [NeZero d]
    (hc : ∀ (v : ↥F) (t : ↥G), (d * v.val.val).Coprime t.val.val)
    (f : ↥F → Ω → Fin L → ℝ) (y : Ω) :
    crossAverage P F G hG L d f y =
      pairDiscrepancy P F G L d (fun v _ => f v) y - discrepancy P F L d f y := by
  let : Nonempty ↥G := hG.to_subtype
  unfold crossAverage pairDiscrepancy discrepancy
  simp only [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [row_eq_avg, interval_eq_avg, ← avg_sub, weight_eq_avg]
  rw [← Fintype.card_coe G]
  let k (i : Fin L) :=
    Ud (d * v.val.val) (P.z y + (i.val : ProfiniteInt)) * f v y i -
      divisibilityWeight ℝ d (P.z y) i.val * f v y i
  change _ = avg (fun t : ↥G => _) - avg k
  rw [← avg_const (ι := ↥G) (avg k), ← avg_sub]
  simp_rw [← avg_sub]
  rw [avg_comm]
  apply avg_congr
  intro i
  let x := P.z y + (i.val : ProfiniteInt)
  let a := Ud (d * v.val.val) x
  let u := f v y i
  let w (t : ↥G) := Ud t.val.val x
  have he (t : ↥G) : Ud (d * v.val.val * t.val.val) x = a * w t := Ud_mul (hc v t) x
  change a * ((avg w - 1) * u) =
    avg (fun t : ↥G =>
      haveI : NeZero (d * v.val.val * t.val.val) :=
        ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero)
          t.val.property.ne_zero⟩
      Ud (d * v.val.val * t.val.val) x * u - divisibilityWeight ℝ d (P.z y) i.val * u - k i)
  simp only [he]
  calc
    _ = (a * u) * (avg w - 1) := by ring
    _ = avg (fun t => (a * u) * (w t - 1)) := by
      rw [avg_mul, avg_sub, avg_const]
    _ = _ := avg_congr fun t => by dsimp [k, a, u, x]; ring

private theorem pair_integrable {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (T : Cutoff) (F G : Finset Nat.Primes) (L d : ℕ) [NeZero L] [NeZero d]
    (f : ↥F → ↥G → Ω → Fin L → ℝ)
    (hm : ∀ v t i, AEMeasurable (fun y => f v t y i) (P.M T))
    {C : ℝ} (h : ∀ v t y i, |f v t y i| ≤ C) :
    Integrable (fun y => pairDiscrepancy P F G L d f y) (P.M T) := by
  unfold pairDiscrepancy
  simp_rw [row_eq_avg, interval_eq_avg, ← avg_sub, ← Ud_shift]
  simp only [← Fintype.card_coe F, ← Fintype.card_coe G]
  change Integrable (fun y => avg (fun v : ↥F => avg fun t : ↥G => _)) (P.M T)
  apply integrable_avg
  intro v
  apply integrable_avg
  intro t
  apply integrable_avg
  intro i
  exact (integrable_mul_Ud P T (d * v.val.val * t.val.val) i.val (hm v t i)
    (fun y => h v t y i)).sub (integrable_mul_Ud P T d i.val (hm v t i) (fun y => h v t y i))

set_option maxHeartbeats 700000 in
theorem cross : crossStatement := by
  classical
  intro Ω mΩ M V κ hk hk' B hB E hE ε hε
  let K : ℕ := (insert 1 E).sup id
  filter_upwards [pair V κ hk hk' B hB E hE (ε / 2) (by positivity),
    first V κ hk hk' B hB E hE (ε / 2) (by positivity),
    CodingFamilies.separation κ hk hk' B hB, eventually_ge_atTop K] with
    N hp hs hsep hNK hN a T A A' hAA' d hd hdE
  intro hG f hf hb
  let F := FamilyAt B a A
  let G := FamilyAt B a A'
  let L := N * scale a
  let P := M.toPrefixData
  let T' := longCutoff a T
  let : NeZero L := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
  let : NeZero d := ⟨hd.ne'⟩
  have hFG : Disjoint F G := (hsep a).1 (.inr (.inr A)) (.inr (.inr A')) (by simpa using hAA')
  have hdn : d ≤ N := (Finset.le_sup (f := id) hdE).trans hNK
  have hlarge : N ≤ (2 * N)^3 :=
    (show N ≤ 2 * N by omega).trans (Nat.le_self_pow (by decide) _)
  have hcop (v : ↥F) (t : ↥G) : (d * v.val.val).Coprime t.val.val := by
    have ht := large_coprime (p := t.val) hd
      (hdn.trans_lt (hlarge.trans_lt ((hsep a).2 (.inr (.inr A')) t.val t.property)))
    exact (ht.mul_right (disjoint_coprime hFG v t).symm).symm
  have hfa (v : ↥F) (i : Fin L) := aemeasurable_information V a hk T' (hf v i)
  have hi := integrable_disc P T' F L d f hfa hb
  have hi' := pair_integrable P T' F G L d (fun v _ => f v)
    (fun v _ i => hfa v i) (fun v _ y i => hb v y i)
  have hh := integral_abs_add_le hi' hi.neg
  simp only [Pi.neg_apply, abs_neg, ← sub_eq_add_neg] at hh
  change (∫ y, |crossAverage P F G hG L d f y| ∂P.M T') ≤ ε
  rw [show (fun y => |crossAverage P F G hG L d f y|) =
    (fun y => |pairDiscrepancy P F G L d (fun v _ => f v) y - discrepancy P F L d f y|) from
      funext (fun y => congrArg abs (cross_eq P F G hG L d hcop f y))]
  exact hh.trans (by
    have h := add_le_add (hp hN a T A A' hAA' d hd hdE (fun v _ => f v) (fun v _ => hf v)
      (fun v _ => hb v)) (hs hN a T A d hd hdE f hf hb)
    linarith)

private def lastLevel (κ : ℝ) (hk : 0 < κ) : Fin (height κ) :=
  ⟨height κ - 1, Nat.sub_lt (Nat.ceil_pos.mpr (div_pos (by norm_num) hk)) (by decide)⟩

private theorem lastLevel_ne (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1) :
    (lastLevel κ hk).val ≠ 0 := by
  have hh : 1 < height κ := Nat.lt_ceil.mpr (by
    have : (1 : ℝ) < 400 / κ := (lt_div_iff₀ hk).mpr (by linarith)
    simpa using this)
  simp only [lastLevel]
  omega

private theorem final_eq {N : ℕ} {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1) (a : Table κ N) :
    CodingTableSpec.D a (lastLevel κ hk) = finalFamily a := by
  have hn := lastLevel_ne κ hk hk'
  have h : (lastLevel κ hk).val + 1 = height κ := by
    have := (lastLevel κ hk).isLt
    dsimp [lastLevel] at *
    omega
  simp [CodingTableSpec.D, hn, h, finalFamily]

private theorem measurable_internal_hit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : PrefixData Ω) {κ : ℝ} {N : ℕ} (a : Table κ N)
    (t : ↥(internalPrimes a)) (i : ℕ) :
    Measurable[initialInformation P a] (fun y => hit P t.val.val y i) := by
  classical
  let v := t.val.val
  let w : Fin v → ℝ := fun α => if i % v = α.val then v else 0
  have hph : Measurable[initialInformation P a] (@samplePhase Ω mΩ P
      ⟨t.val.val, t.val.property.pos⟩) := Measurable.of_comap_le
        ((le_iSup (fun t' : ↥(internalPrimes a) => MeasurableSpace.comap
          (@samplePhase Ω mΩ P ⟨t'.val.val, t'.val.property.pos⟩) inferInstance) t).trans le_sup_right)
  convert (measurable_of_countable w).comp hph using 1
  funext y
  have he := Finset.ext_iff.mp (CodingRows.rowIndicesAtPhase (i+1) v ((@PrefixData.z Ω mΩ P) y))
    (⟨i, Nat.lt_succ_self i⟩ : Fin (i+1))
  have he' : ProfiniteInt.Divides v ((@PrefixData.z Ω mΩ P) y + (i : ProfiniteInt)) ↔ i % v = (phase v ((@PrefixData.z Ω mΩ P) y)).val := by
    simpa [rowIndices, phaseIndices] using he
  change (if ProfiniteInt.Divides v ((@PrefixData.z Ω mΩ P) y + (i : ProfiniteInt)) then (v : ℝ) else 0) =
    (if i % v = (phase v ((@PrefixData.z Ω mΩ P) y)).val then (v : ℝ) else 0)
  simp only [he']

private theorem weighted_eq {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (F : Finset Nat.Primes) (hF : F.Nonempty) (L : ℕ) [NeZero L]
    (f : Ω → Fin L → ℝ) (y : Ω) :
    intervalAverage ℝ L (fun i =>
      (primeWeight ℝ F hF (P.z y + (i.val : ProfiniteInt)) - 1) * f y i) =
      discrepancy P F L 1 (fun _ => f) y := by
  let : Nonempty ↥F := hF.to_subtype
  rw [interval_eq_avg, discrepancy_eq, avg_comm]
  apply avg_congr
  intro i
  simp only [one_mul, hit_one, weight_eq_avg]
  conv_lhs => arg 1; arg 2; rw [← avg_const (ι := ↥F) (1 : ℝ)]
  rw [← avg_sub, mul_comm, ← avg_mul]
  exact avg_congr fun t => mul_comm _ _

set_option maxHeartbeats 800000 in
theorem weighted : weightedStatement := by
  classical
  intro Ω mΩ M V κ hk hk' B hB ε hε
  obtain ⟨C, hC, hcoef⟩ := CodingFamilies.coefficients κ hk hk' B hB
  let E : Finset ℕ := {1}
  have hE : validDilates E := by simp [validDilates, E]
  filter_upwards [CodingPhaseSingle.singlePhase V κ hk hk' B hB E hE 2 (by norm_num)
      (ε / 2) (by positivity), hcoef, truncationRate C (ε / 2) (by positivity),
    CodingFamilies.separation κ hk hk' B hB] with N hs hcoef hrate hsep hN a D A
  intro hF hG f hf hb
  let F := FamilyAt B a A
  let G := finalFamily a
  let L := N * scale a
  let P := M.toPrefixData
  let T := longCutoff a D.T
  let μ := M.M T
  let : NeZero L := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
  let c : ℝ := 2 * (N : ℝ)^(1/8 : ℝ)
  let b : ℝ := (N : ℝ)^(1/4 : ℝ)
  let W (y : Ω) (i : Fin L) := primeWeight ℝ G hG (P.z y + (i.val : ProfiniteInt))
  let g (y : Ω) (i : Fin L) := truncateWord (W y i) b (f y i)
  have he : CodingTableSpec.D a (lastLevel κ hk) = G := final_eq hk hk' a
  have hGsub : G ⊆ internalPrimes a := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨lastLevel κ hk, Finset.mem_univ _, Finset.mem_union_right _
      (he ▸ hp)⟩
  have hdis : Disjoint F G := by
    rw [← he]
    exact (hsep a).1 (.inr (.inr A)) (.inr (.inl ⟨lastLevel κ hk, lastLevel_ne κ hk hk'⟩)) (by simp)
  have hW (i : Fin L) : Measurable[information V a hk] (fun y => W y i) := by
    let : MeasurableSpace Ω := information V a hk
    simp only [W, weight_eq_avg]
    exact measurable_avg _ fun t =>
      (@measurable_internal_hit Ω mΩ P κ N a ⟨t.val, hGsub t.property⟩ i.val).mono le_sup_left le_rfl
  have hg : ReadableWord V a hk g := by
    intro i
    let : MeasurableSpace Ω := information V a hk
    exact (hf i).piecewise (measurableSet_le (hW i) measurable_const) measurable_const
  have hfb (y i) : |f y i| ≤ c * W y i :=
    (hb y i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((D.weight_le _).trans D.M_le) (by norm_num)) (weight_nonneg G hG _))
  have hgb (y i) : |g y i| ≤ 2 * (N : ℝ)^(3/8 : ℝ) :=
    (truncate_bound (by dsimp [c]; positivity) (by dsimp [b]; positivity) (hfb y i)).trans_eq
      (rpow_bound N)
  have hest := hs hN a D.T A ∅ (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    1 Nat.one_pos (Finset.mem_insert_self 1 E) (fun _ => g)
    (fun _ i => (hg i).mono (sup_le_sup le_sup_left le_rfl) le_rfl) (fun _ => hgb)
  have hfa := fun i => aemeasurable_information V a hk T (hf i)
  have hga := fun i => aemeasurable_information V a hk T (hg i)
  have hcoef' (p : Nat.Primes) (hp : p ∈ G) :
      (p.val : ℝ) / G.card ≤ C * Real.log (N : ℝ) ^ 5 := by
    rw [← he]
    exact (hcoef a).2.2.1 (lastLevel κ hk) p (lastLevel_ne κ hk hk') (he ▸ hp)
  have htail := (truncate_disc P T F G hF hG L 1
    (fun v p hp => by simpa using (disjoint_coprime hdis v ⟨p, hp⟩).symm)
    (fun p _ => Nat.coprime_one_right _) (f := fun _ => f) (fun _ => hfa)
    (b := b) (c := c) (by dsimp [b]; positivity) (by dsimp [c]; positivity)
    (fun _ => hfb)).trans (momentRate hG hcoef' hrate)
  have hi := integrable_disc P T F L 1 (fun _ => f) (fun _ => hfa)
    (C := c * ((G.sup (fun p => (p.val : ℕ)) : ℕ) : ℝ))
    (fun _ y i => (hfb y i).trans (mul_le_mul_of_nonneg_left (weight_le G hG _) (by positivity)))
  have hi' := integrable_disc P T F L 1 (fun _ => g) (fun _ => hga) (fun _ => hgb)
  have hrest := integral_abs_add_le (hi.sub hi') hi'
  simp only [Pi.sub_apply, sub_add_cancel] at hrest
  change (∫ y, |intervalAverage ℝ L (fun i =>
    (primeWeight ℝ F hF (P.z y + (i.val : ProfiniteInt)) - 1) * f y i)| ∂μ) ≤ ε
  rw [show (fun y => |intervalAverage ℝ L (fun i =>
    (primeWeight ℝ F hF (P.z y + (i.val : ProfiniteInt)) - 1) * f y i)|) =
      (fun y => |discrepancy P F L 1 (fun _ => f) y|) from
        funext (fun y => congrArg abs (weighted_eq P F hF L f y))]
  exact hrest.trans (by linarith [add_le_add htail hest])

end
end OrdinaryV89.CodingPhase
