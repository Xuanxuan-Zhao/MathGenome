import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CommonPartition
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UniformSpace.HeineCantor

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal NNReal BoundedContinuousFunction

namespace ComplexShiftLimits

open CommonPartitionSpec NoiseSpec NoiseDataSpec MarkExtractionSpec
open ShiftLimits.BinIntensitySpec (WeakLimit)
open ShiftLimits.ListsSpec (LengthSequence)

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CommonPartition

private def cellBottom (N p : ℕ) : ℝ :=
  cellTop N p * Real.exp (-(p : ℝ)⁻¹)

private theorem cellTop_pos (N p : ℕ) : 0 < cellTop N p := Real.exp_pos _

private theorem cellBottom_pos (N p : ℕ) : 0 < cellBottom N p :=
  mul_pos (cellTop_pos _ _) (Real.exp_pos _)

private theorem cellTop_le_one (N p : ℕ) : cellTop N p ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun q _ => by positivity))

private theorem cellTop_le_bottom {N p q : ℕ} (hpq : p < q) (hq : q ∈ primesThrough N) :
    cellTop N p ≤ cellBottom N q := by
  rw [cellBottom, cellTop, cellTop, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hin : q ∈ (primesThrough N).filter (p < ·) := Finset.mem_filter.mpr ⟨hq, hpq⟩
  have he : ((primesThrough N).filter (p < ·)).erase q ⊇ (primesThrough N).filter (q < ·) := by
    intro r hr
    obtain ⟨hr, hqr⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_erase.mpr ⟨hqr.ne', Finset.mem_filter.mpr ⟨hr, hpq.trans hqr⟩⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) he (fun r _ _ => inv_nonneg.mpr (Nat.cast_nonneg r))
  have hsum := Finset.sum_erase_add (((primesThrough N).filter (p < ·)))
    (fun r : ℕ => (r : ℝ)⁻¹) hin
  linarith

private theorem cell_unique {N p q : ℕ} {x : ℝ} (hp : p ∈ primesThrough N)
    (hq : q ∈ primesThrough N) (hxp : x ∈ primeCell N p) (hxq : x ∈ primeCell N q) :
    p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact False.elim (not_lt_of_ge (hxp.2.trans (cellTop_le_bottom h hq)) hxq.1)
  · exact h
  · exact False.elim (not_lt_of_ge (hxq.2.trans (cellTop_le_bottom h hp)) hxp.1)

private theorem commonMark_on_cell {l : ℕ} {N : ShiftSpec.Positive}
    (g : Fin l → ShiftSpec.Phase) {p : ℕ} (hp : p ∈ primesThrough N) {x : PartSize}
    (hx : (x : ℝ) ∈ primeCell N p) : commonMark N g x = fun i => g i p := by
  classical
  unfold commonMark
  rw [Finset.prod_eq_single p, if_pos hx]
  · intro q hq hqp
    exact if_neg (fun h => hqp (cell_unique hq hp h hx))
  · exact fun hn => (hn hp).elim

private theorem commonMark_else {l : ℕ} {N : ShiftSpec.Positive}
    (g : Fin l → ShiftSpec.Phase) {x : PartSize}
    (hx : ∀ p ∈ primesThrough N, (x : ℝ) ∉ primeCell N p) : commonMark N g x = 1 := by
  classical
  exact Finset.prod_eq_one fun p hp => if_neg (hx p hp)

private theorem commonMark_isStep {l : ℕ} (N : ShiftSpec.Positive) (g : Fin l → ShiftSpec.Phase) :
    IsIntervalStepMark (commonMark N g) := by
  classical
  let P := primesThrough N
  refine ⟨⟨P.image (cellTop N) ∪ P.image (cellBottom N), ?_⟩, ?_⟩
  · intro x y h
    unfold commonMark
    apply Finset.prod_congr rfl
    intro p hp
    have ht := h (cellTop N p) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
    have hb := h (cellBottom N p) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    have he : (x : ℝ) ∈ primeCell N p ↔ (y : ℝ) ∈ primeCell N p :=
      and_congr hb.2 (by simpa only [not_lt] using not_congr ht.2)
    exact if_congr he rfl rfl
  · let δ := Real.exp (-∑ p ∈ P, (p : ℝ)⁻¹)
    refine ⟨δ, Real.exp_pos _, fun x hx => commonMark_else g ?_⟩
    intro p hp hxp
    have hδ : δ ≤ cellBottom N p := by
      rw [cellBottom, cellTop, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have he : P.erase p ⊇ P.filter (p < ·) := by
        intro q hq
        obtain ⟨hq, hpq⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_erase.mpr ⟨hpq.ne', hq⟩
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) he
        (fun q _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
      have ht := Finset.sum_erase_add P (fun q : ℕ => (q : ℝ)⁻¹) hp
      linarith
    exact (not_lt_of_ge (hx.trans hδ)) hxp.1

private def characterHom {l : ℕ} (v : Fin l → ℤ) : Torus l →* Circle where
  toFun := torusCharacter v
  map_one' := by simp [NoiseSpec.torusCharacter]
  map_mul' x y := by
    simp only [NoiseSpec.torusCharacter, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private theorem continuous_characterHom {l : ℕ} (v : Fin l → ℤ) :
    Continuous (characterHom v) := by
  change Continuous (fun x : Torus l => ∏ i : Fin l, x i ^ v i)
  exact continuous_finsetProd _ (fun i _ => (continuous_apply i).zpow (v i))

private def characterPhase {l : ℕ} (v : Fin l → ℤ) (g : Fin l → ShiftSpec.Phase) :
    ShiftSpec.Phase :=
  ShiftLimits.Phase.ofFun (fun n => characterHom v (fun i => g i n))
    (by simp only [ShiftLimits.Phase.zero_apply]; exact (characterHom v).map_one)
    (by simp only [ShiftLimits.Phase.one_apply]; exact (characterHom v).map_one)
    (fun m n hm hn => by
      simp_rw [ShiftLimits.Phase.map_mul _ hm hn]
      exact (characterHom v).map_mul (fun i => g i m) (fun i => g i n))

private theorem characterPhase_primeConvergence {l : ℕ} (N : ℕ → ShiftSpec.Positive)
    (g : ℕ → Fin l → ShiftSpec.Phase) (h : ResidualRows N g) (v : Fin l → ℤ) :
    ShiftLimits.Phase.PrimeConvergence (fun j => characterPhase v (g j)) := by
  intro p hp
  have ht : Tendsto (fun j i => g j i p) atTop (𝓝 (1 : Torus l)) :=
    tendsto_pi_nhds.mpr (fun i => (h i).1 p hp)
  change Tendsto (fun j => characterHom v (fun i => g j i p)) atTop (𝓝 1)
  simpa only [Function.comp_def, map_one] using
    ((continuous_characterHom v).tendsto (1 : Torus l)).comp ht

open private norm_mul_sub_mul norm_pow_sub_pow
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost

private theorem signed_power_bound (z : Circle) (b : ℤ) :
    ‖((z ^ b : Circle) : ℂ) - 1‖ ≤ (b.natAbs : ℝ) * ‖(z : ℂ) - 1‖ := by
  cases b with
  | ofNat k =>
    simpa using norm_pow_sub_pow (z : ℂ) 1 (Circle.norm_coe z) (by simp) k
  | negSucc k =>
    have h : ‖((z⁻¹ : Circle) : ℂ) - 1‖ = ‖(z : ℂ) - 1‖ := by
      calc
        _ = ‖(starRingEnd ℂ) ((z : ℂ) - 1)‖ := by rw [map_sub, map_one, Circle.coe_inv_eq_conj]
        _ = _ := Complex.norm_conj _
    simpa [zpow_negSucc, ← inv_pow, ← Circle.coe_inv, h] using
      norm_pow_sub_pow (z⁻¹ : Circle) 1 (Circle.norm_coe _) (by simp) (k + 1)

private theorem product_bound {ι : Type*} (S : Finset ι) (f : ι → Circle) :
    ‖((∏ i ∈ S, f i : Circle) : ℂ) - 1‖ ≤ ∑ i ∈ S, ‖(f i : ℂ) - 1‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, Circle.coe_mul]
    have hb : ‖(f p : ℂ) * (↑(∏ i ∈ S, f i) : ℂ) - 1‖ ≤
        ‖(f p : ℂ) - 1‖ + ‖(↑(∏ i ∈ S, f i) : ℂ) - 1‖ := by
      simpa only [mul_one, one_mul] using
        norm_mul_sub_mul (f p : ℂ) 1 (↑(∏ i ∈ S, f i)) 1 (Circle.norm_coe _) (by simp)
    exact hb.trans (add_le_add_right ih _)

private theorem character_norm_sq {l : ℕ} (v : Fin l → ℤ) (z : Torus l) :
    ‖(characterHom v z : ℂ) - 1‖ ^ 2 ≤
      (∑ i : Fin l, (v i).natAbs ^ 2 : ℝ) * ∑ i : Fin l, ‖(z i : ℂ) - 1‖ ^ 2 := by
  have h := (product_bound Finset.univ (fun i => z i ^ v i)).trans
    (Finset.sum_le_sum (fun i _ => signed_power_bound (z i) (v i)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ((v i).natAbs : ℝ)) (fun i => ‖(z i : ℂ) - 1‖))

private theorem characterPhase_bounded {l : ℕ} (N : ℕ → ShiftSpec.Positive)
    (g : ℕ → Fin l → ShiftSpec.Phase) (h : ResidualRows N g) (v : Fin l → ℤ) :
    ShiftLimits.Phase.BoundedPrimeDistance (fun j => N j) (fun j => characterPhase v (g j)) := by
  choose C hC using fun i => (h i).2
  let A : ℝ := ∑ i : Fin l, ((v i).natAbs : ℝ) ^ 2
  refine ⟨A * ∑ i, C i, fun j => ?_⟩
  unfold ShiftSpec.delta ShiftLimits.Phase.delta at *
  let P := (Finset.Icc 1 (N j : ℕ)).filter Nat.Prime
  change (∑ p ∈ P, ‖(characterHom v (fun i => g j i p) : ℂ) - 1‖ ^ 2 / (p : ℝ)) ≤ _
  calc
    _ ≤ ∑ p ∈ P, (A * ∑ i : Fin l, ‖(g j i p : ℂ) - 1‖ ^ 2) / (p : ℝ) :=
      Finset.sum_le_sum (fun p _ => div_le_div_of_nonneg_right
        (character_norm_sq v (fun i => g j i p)) (Nat.cast_nonneg _))
    _ = A * ∑ i : Fin l, ∑ p ∈ P, ‖(g j i p : ℂ) - 1‖ ^ 2 / (p : ℝ) := by
      simp_rw [mul_div_assoc, Finset.sum_div, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hC i j))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)

private def scalarMark (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (x : PartSize) : Circle :=
  commonMark (l := 1) N (fun _ => g) x 0

private theorem scalarMark_isStep (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    IsIntervalStepMark (scalarMark N g) := by
  obtain ⟨⟨S, hS⟩, δ, hδ, hOne⟩ := commonMark_isStep (l := 1) N (fun _ => g)
  exact ⟨⟨S, fun x y h => congrFun (hS x y h) 0⟩, δ, hδ,
    fun x hx => congrFun (hOne x hx) 0⟩

private theorem mem_primesThrough {N p : ℕ} :
    p ∈ primesThrough N ↔ p.Prime ∧ p ≤ N := by
  simp [primesThrough, Nat.lt_succ_iff, and_comm]

private theorem primesThrough_eq (N : ℕ) :
    primesThrough N = LocalUniformity.primesUpTo (N : ℝ) := by
  ext p
  simp only [mem_primesThrough, LocalUniformity.primesUpTo, Finset.mem_filter,
    Finset.mem_Icc, Nat.floor_natCast]
  exact ⟨fun ⟨hp, h⟩ => ⟨⟨hp.one_lt.le, h⟩, hp⟩, fun ⟨h, hp⟩ => ⟨hp, h.2⟩⟩

private theorem tail_eq_sub {N p : ℕ} (h : p ≤ N) :
    (∑ q ∈ (primesThrough N).filter (p < ·), (q : ℝ)⁻¹) =
      (∑ q ∈ primesThrough N, (q : ℝ)⁻¹) - (∑ q ∈ primesThrough p, (q : ℝ)⁻¹) := by
  classical
  have hsubset : primesThrough p ⊆ primesThrough N := fun q hq =>
    mem_primesThrough.mpr ⟨(mem_primesThrough.mp hq).1, (mem_primesThrough.mp hq).2.trans h⟩
  have hf : (primesThrough N).filter (p < ·) = primesThrough N \ primesThrough p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_primesThrough]
    exact ⟨fun ⟨h, hb⟩ => ⟨h, fun k => (not_le.mpr hb) k.2⟩,
      fun ⟨h, hn⟩ => ⟨h, lt_of_not_ge (fun hh => hn ⟨h.1, hh⟩)⟩⟩
  rw [hf, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hsubset

private theorem cell_log_error {B C : ℝ}
    (hm : ∀ x : ℝ, 2 ≤ x →
      |(∑ q ∈ LocalUniformity.primesUpTo x, (q : ℝ)⁻¹) - Real.log (Real.log x) - B| ≤
        C / Real.log x)
    {N p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ N) {x : ℝ} (hx : x ∈ primeCell N p) :
    |Real.log x - Real.log (primePartSize N p)| ≤
      C / Real.log p + C / Real.log N + (p : ℝ)⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hp.trans hpn
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  have hln : 0 < Real.log N := Real.log_pos (by linarith)
  have hb := Real.log_lt_log (cellBottom_pos N p) hx.1
  have ht := Real.log_le_log ((cellBottom_pos N p).trans hx.1) hx.2
  change Real.log (cellTop N p * Real.exp (-(p : ℝ)⁻¹)) < Real.log x at hb
  change Real.log x ≤ Real.log (cellTop N p) at ht
  rw [Real.log_mul (cellTop_pos N p).ne' (Real.exp_pos _).ne', Real.log_exp] at hb
  rw [cellTop, Real.log_exp, tail_eq_sub hpn, primesThrough_eq N, primesThrough_eq p] at hb ht
  change |Real.log x - Real.log (Real.log (p : ℝ) / Real.log (N : ℝ))| ≤ _
  rw [Real.log_div hlp.ne' hln.ne']
  have hpM := abs_le.mp (hm p hp')
  have hnM := abs_le.mp (hm N hn')
  have hinv : 0 ≤ (p : ℝ)⁻¹ := by positivity
  exact abs_le.mpr ⟨by linarith [hpM.1, hnM.2], by linarith [hpM.2, hnM.1]⟩

private theorem cell_displacement :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {N p : ℕ}, p ∈ primesThrough N →
      ∀ {x : ℝ}, x ∈ primeCell N p → |x - primePartSize N p| ≤ D / Real.log N := by
  obtain ⟨B, C, hC, hm⟩ := OrdinaryV89.PrimeCounts.reciprocalMertens
  let T := 2 * (C / Real.log 2) + 1
  refine ⟨Real.exp T * (2 * C + 1), by positivity, ?_⟩
  intro N p hp x hx
  obtain ⟨hp, hpn⟩ := mem_primesThrough.mp hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpN : (p : ℝ) ≤ N := by exact_mod_cast hpn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2
  have hLp : 0 < Real.log p := hl2.trans_le hlp
  have hpn' := Real.log_le_log (by linarith : (0 : ℝ) < p) hpN
  have hLn := hLp.trans_le hpn'
  have hCp := div_le_div_of_nonneg_left hC hl2 hlp
  have hCN := div_le_div_of_nonneg_left hC hLp hpn'
  have h1p : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith)
  let y := primePartSize N p
  have hy : y = Real.log (p : ℝ) / Real.log (N : ℝ) := rfl
  have hypos : 0 < y := by rw [hy]; positivity
  have hxpos : 0 < x := (cellBottom_pos N p).trans hx.1
  let t := Real.log x - Real.log y
  have ht := cell_log_error hm hp.two_le hpn hx
  change |t| ≤ _ at ht
  have hT : |t| ≤ T := by linarith
  have hT0 : (0 : ℝ) ≤ T := (abs_nonneg _).trans hT
  have hexp : |Real.exp t - 1| ≤ Real.exp T * |t| := by
    have h := (convex_Iic T).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => Real.differentiable_exp.differentiableAt)
      (fun z hz => by rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                      exact Real.exp_le_exp.mpr hz)
      (show 0 ∈ Iic T from hT0) (show t ∈ Iic T from (le_abs_self t).trans hT)
    simpa only [Real.exp_zero, Real.norm_eq_abs, sub_zero] using h
  have hscale : y * (C / Real.log p + C / Real.log N + (p : ℝ)⁻¹) ≤
      (2 * C + 1) / Real.log N := by
    have htmp : Real.log p * (C / Real.log p + C / Real.log N + (p : ℝ)⁻¹) ≤ 2 * C + 1 := by
      rw [mul_add, mul_add, mul_div_cancel₀ _ hLp.ne', mul_div_left_comm,
        ← div_eq_mul_inv]
      have hprod : C * Real.log p / Real.log N ≤ C := (div_le_iff₀ hLn).mpr
        (mul_le_mul_of_nonneg_left hpn' hC)
      have hlog : Real.log p / (p : ℝ) ≤ 1 :=
        (div_le_one (by linarith : (0 : ℝ) < p)).mpr (Real.log_le_self (by positivity))
      rw [mul_div_assoc] at hprod
      linarith
    rw [hy, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right htmp hLn.le
  have hxy : x = y * Real.exp t := by
    rw [Real.exp_sub, Real.exp_log hxpos, Real.exp_log hypos]
    field_simp
  change |x - y| ≤ _
  calc
    _ = y * |Real.exp t - 1| := by
      rw [hxy, ← mul_sub_one, abs_mul, abs_of_pos hypos]
    _ ≤ Real.exp T * (y * |t|) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hexp hypos.le
    _ ≤ Real.exp T * ((2 * C + 1) / Real.log N) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht hypos.le).trans hscale)
        (Real.exp_pos _).le
    _ = _ := by rw [mul_div_assoc]

private def partCell (N p : ℕ) : Set PartSize :=
  Subtype.val ⁻¹' primeCell N p

private theorem partCell_measurable (N p : ℕ) : MeasurableSet (partCell N p) :=
  measurable_subtype_coe measurableSet_Ioc

private theorem cellContained (N p : ℕ) : primeCell N p ⊆ Ioc (0 : ℝ) 1 :=
  fun _ hx => ⟨(cellBottom_pos N p).trans hx.1, hx.2.trans (cellTop_le_one N p)⟩

private theorem sizeIntensity_cell {N p : ℕ} (hp : p ∈ primesThrough N) :
    NoiseDataSpec.sizeIntensity (partCell N p) = ENNReal.ofReal (p : ℝ)⁻¹ := by
  let ν : Measure ℝ := volume
  let v : PartSize → ℝ := Subtype.val
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe measurableSet_Ioc
  have he : v '' partCell N p = primeCell N p := by
    apply image_preimage_eq_of_subset
    rw [show range v = Ioc (0 : ℝ) 1 from Subtype.range_coe]
    exact cellContained N p
  have hn : (0 : ℝ) < p := by exact_mod_cast (mem_primesThrough.mp hp).1.pos
  have ht : cellBottom N p ≤ cellTop N p :=
    mul_le_of_le_one_right (cellTop_pos N p).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hn.le)))
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) ν (cellBottom N p) (cellTop N p) :=
    ContinuousOn.intervalIntegrable <| continuousOn_id.inv₀ fun x hx =>
      ((cellBottom_pos N p).trans_le ((uIcc_of_le ht ▸ hx : x ∈ Icc _ _).1)).ne'
  have hpos : 0 ≤ᵐ[ν.restrict (primeCell N p)] fun x : ℝ => x⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := ν) (s := primeCell N p) measurableSet_Ioc] with x hx
    exact inv_nonneg.mpr (cellContained N p hx).1.le
  rw [NoiseDataSpec.sizeIntensity, withDensity_apply _ (partCell_measurable N p)]
  change (∫⁻ x, ENNReal.ofReal ((v x)⁻¹) ∂(ν.comap v).restrict (partCell N p)) = _
  have hw : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) := measurable_id.inv.ennreal_ofReal
  rw [hv.restrict_comap ν (partCell N p), ← lintegral_map hw hv.measurable,
    hv.map_comap, he, show range v = Ioc (0 : ℝ) 1 from Subtype.range_coe,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_right.mpr (cellContained N p)]
  change (∫⁻ x in Ioc (cellBottom N p) (cellTop N p), ENNReal.ofReal x⁻¹ ∂ν) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hpos]
  congr 1
  change (∫ x in Ioc (cellBottom N p) (cellTop N p), x⁻¹ ∂ν) = _
  rw [← intervalIntegral.integral_of_le ht,
    integral_inv_of_pos (cellBottom_pos N p) (cellTop_pos N p), cellBottom, Real.log_div
      (cellTop_pos N p).ne' (mul_pos (cellTop_pos N p) (Real.exp_pos _)).ne',
    Real.log_mul (cellTop_pos N p).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private def tailTop (S : Finset ℕ) (p : ℕ) :=
  Real.exp (-∑ q ∈ S.filter (p < ·), (q : ℝ)⁻¹)

private def firstCellStart (S : Finset ℕ) : ℝ :=
  Real.exp (-∑ p ∈ S, (p : ℝ)⁻¹)

private theorem tailCells_cover (S : Finset ℕ) :
    (⋃ p ∈ S, Ioc (tailTop S p * Real.exp (-(p : ℝ)⁻¹)) (tailTop S p)) =
      Ioc (firstCellStart S) 1 := by
  classical
  induction S using Finset.induction_on_min with
  | empty => simp [firstCellStart]
  | insert a S hmin ih =>
    have ha : a ∉ S := fun h => (lt_irrefl a) (hmin a h)
    have hb : tailTop (insert a S) a = firstCellStart S := by
      unfold tailTop firstCellStart
      rw [Finset.filter_insert, if_neg (lt_irrefl _), Finset.filter_true_of_mem hmin]
    have hq (p : ℕ) (hp : p ∈ S) : tailTop (insert a S) p = tailTop S p := by
      unfold tailTop
      rw [Finset.filter_insert, if_neg (not_lt_of_ge (hmin p hp).le)]
    have he : firstCellStart (insert a S) =
        firstCellStart S * Real.exp (-(a : ℝ)⁻¹) := by
      unfold firstCellStart
      rw [Finset.sum_insert ha, ← Real.exp_add]
      congr 1
      ring
    have hunion :
        (⋃ p ∈ insert a S, Ioc (tailTop (insert a S) p * Real.exp (-(p : ℝ)⁻¹))
          (tailTop (insert a S) p)) =
          Ioc (firstCellStart (insert a S)) (firstCellStart S) ∪
            (⋃ p ∈ S, Ioc (tailTop S p * Real.exp (-(p : ℝ)⁻¹)) (tailTop S p)) := by
      ext x
      simp only [mem_iUnion, Finset.mem_insert, mem_union, exists_prop]
      constructor
      · rintro ⟨p, rfl | hp, hx⟩
        · exact Or.inl (by simpa only [hb, ← he] using hx)
        · exact Or.inr ⟨p, hp, by simpa only [hq p hp] using hx⟩
      · rintro (hx | ⟨p, hp, hx⟩)
        · exact ⟨a, Or.inl rfl, by simpa only [hb, ← he] using hx⟩
        · exact ⟨p, Or.inr hp, by simpa only [hq p hp] using hx⟩
    have h₁ : firstCellStart (insert a S) ≤ firstCellStart S :=
      by
        rw [he]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have h₂ : firstCellStart S ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun p _ => by positivity))
    rw [hunion, ih, Ioc_union_Ioc_eq_Ioc h₁ h₂]

private theorem unusedPartCell_le (N : ℕ) (x : PartSize)
    (hx : x ∉ ⋃ p ∈ primesThrough N, partCell N p) :
    (x : ℝ) ≤ firstCellStart (primesThrough N) := by
  by_contra! h
  have hh : (x : ℝ) ∈ ⋃ p ∈ primesThrough N, primeCell N p := by
    rw [show (⋃ p ∈ primesThrough N, primeCell N p) = _ from
      tailCells_cover (primesThrough N)]
    exact ⟨h, x.property.2⟩
  obtain ⟨p, hp, hxp⟩ := by simpa only [mem_iUnion, exists_prop] using hh
  exact hx (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hxp⟩⟩)

private theorem reciprocal_sum_div_log :
    Tendsto (fun N : ℕ => (∑ p ∈ primesThrough N, (p : ℝ)⁻¹) / Real.log N) atTop (𝓝 0) := by
  obtain ⟨B, C, hC, hm⟩ := OrdinaryV89.PrimeCounts.reciprocalMertens
  have hL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (Real.log N) / Real.log N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL
  have hrest : Tendsto (fun N : ℕ => B / Real.log N + C / Real.log N / Real.log N)
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      (tendsto_const_nhds (x := B)).mul hL.inv_tendsto_atTop |>.add
        (((tendsto_const_nhds (x := C)).mul hL.inv_tendsto_atTop).mul hL.inv_tendsto_atTop)
  refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using hlog.add hrest)
  · exact Eventually.of_forall fun N => div_nonneg
      (Finset.sum_nonneg fun p _ => by positivity) (Real.log_natCast_nonneg N)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hln : 0 < Real.log N := Real.log_pos (by linarith)
    have ht := (abs_le.mp (hm N hn)).2
    rw [← primesThrough_eq N] at ht
    calc
      _ ≤ (Real.log (Real.log N) + B + C / Real.log N) / Real.log N :=
        div_le_div_of_nonneg_right (by linarith) hln.le
      _ = _ := by simp only [add_div, add_assoc]

private theorem firstCellStart_tendsto_zero :
    Tendsto (fun N : ℕ => firstCellStart (primesThrough N)) atTop (𝓝 0) := by
  obtain ⟨B, C, hC, hm⟩ := OrdinaryV89.PrimeCounts.reciprocalMertens
  have hL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogs := Real.tendsto_log_atTop.comp hL
  have hb : Tendsto (fun N : ℕ => B - C / Real.log N) atTop (𝓝 B) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := B)).sub ((tendsto_const_nhds (x := C)).mul hL.inv_tendsto_atTop)
  have hs : Tendsto (fun N : ℕ => ∑ p ∈ primesThrough N, (p : ℝ)⁻¹) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hlogs.atTop_add hb)
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have ht := (abs_le.mp (hm N hn)).1
      rw [← primesThrough_eq N] at ht
      simp only [Function.comp_apply]
      linarith
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)

open private stepGraph_measurable primeMarkMeasure_lintegral primeAngleEnergy_le
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction
open private stepAngle_integrable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLimit

private theorem stepAngle_on_cell (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    {p : ℕ} (hp : p ∈ primesThrough N) {x : PartSize} (hx : x ∈ partCell N p) :
    principalAngle (scalarMark N g x) = principalAngle (g p) := by
  rw [scalarMark, commonMark_on_cell _ hp hx]

private theorem principalAngle_one : (principalAngle 1 : ℝ) = 0 := by
  change Complex.arg (1 : ℂ) = 0
  exact Complex.arg_one

private theorem partCell_pairwise (N : ℕ) :
    (↑(primesThrough N) : Set ℕ).PairwiseDisjoint (partCell N) := by
  intro p hp q hq hne
  exact disjoint_left.mpr fun x hx hy => hne (cell_unique hp hq hx hy)

private theorem stepMark_lintegral (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (F : MarkedPart → ℝ≥0∞) (hF : Measurable F)
    (h0 : ∀ x : PartSize, F (x, principalAngle 1) = 0) :
    (∫⁻ z, F z ∂NoiseDataSpec.stepMarkMeasure (scalarMark N g)) =
      ∑ p ∈ primesThrough N, ∫⁻ x in partCell N p, F (x, principalAngle (g p)) ∂sizeIntensity := by
  let U := ⋃ p ∈ primesThrough N, partCell N p
  have hU : MeasurableSet U := MeasurableSet.biUnion (primesThrough N).countable_toSet
    fun p _ => partCell_measurable N p
  let f : PartSize → ℝ≥0∞ := fun x => F (x, principalAngle (scalarMark N g x))
  have hf : ∀ x ∉ U, f x = 0 := by
    intro x hx
    have hv : ∀ p ∈ primesThrough N, (x : ℝ) ∉ primeCell N p := by
      intro p hp hxp
      exact hx (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hxp⟩⟩)
    rw [show f x = F (x, principalAngle (scalarMark N g x)) from rfl,
      scalarMark, commonMark_else _ hv]
    exact h0 x
  rw [NoiseDataSpec.stepMarkMeasure, lintegral_map hF (stepGraph_measurable (scalarMark_isStep N g))]
  change ∫⁻ x, f x ∂sizeIntensity = _
  calc
    _ = ∫⁻ x in U, f x ∂sizeIntensity := by
      rw [← lintegral_indicator hU]
      exact congrArg (fun h => ∫⁻ x, h x ∂sizeIntensity)
        (indicator_eq_self.mpr (fun x hx => not_not.mp (fun hn => hx (hf x hn)))).symm
    _ = ∑ p ∈ primesThrough N, ∫⁻ x in partCell N p, f x ∂sizeIntensity :=
      lintegral_biUnion_finset (partCell_pairwise N) (fun p _ => partCell_measurable N p) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      apply setLIntegral_congr_fun (partCell_measurable N p)
      intro x hx
      change F (x, principalAngle (scalarMark N g x)) = _
      rw [stepAngle_on_cell N g hp hx]

private theorem stepAngles_eq_prime (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (F : Angle → ℝ≥0∞) (hF : Measurable F) (h0 : F (principalAngle 1) = 0) :
    (∫⁻ z : MarkedPart, F z.2 ∂NoiseDataSpec.stepMarkMeasure (scalarMark N g)) =
      ∫⁻ z : MarkedPart, F z.2 ∂NoiseDataSpec.primeMarkMeasure N g := by
  rw [stepMark_lintegral N g (fun z : MarkedPart => F z.2) (hF.comp measurable_snd) (fun _ => h0)]
  rw [show (∫⁻ z : MarkedPart, F z.2 ∂NoiseDataSpec.primeMarkMeasure N g) =
      ∑ p ∈ primesThrough N, (p : ℝ≥0∞)⁻¹ * F (principalAngle (g p)) from
    primeMarkMeasure_lintegral N g (fun _ => F)]
  apply Finset.sum_congr rfl
  intro p hp
  change (∫⁻ _ in partCell N p, F (principalAngle (g p)) ∂sizeIntensity) = _
  rw [lintegral_const, Measure.restrict_apply_univ, sizeIntensity_cell hp,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast (mem_primesThrough.mp hp).1.pos),
    ENNReal.ofReal_natCast, mul_comm]

private theorem stepEnergy_eq_prime (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    NoiseDataSpec.stepEnergy (scalarMark N g) = angleEnergy (NoiseDataSpec.primeMarkMeasure N g) :=
  stepAngles_eq_prime N g (fun θ => ENNReal.ofReal ((θ : ℝ) ^ 2))
    ((measurable_subtype_coe.pow_const _).ennreal_ofReal) (by simp [principalAngle_one])

private theorem prime_mark_finite (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    IsFiniteMeasure (NoiseDataSpec.primeMarkMeasure N g) := by
  constructor
  rw [← show (∫⁻ _ : MarkedPart, 1 ∂NoiseDataSpec.primeMarkMeasure N g) =
    NoiseDataSpec.primeMarkMeasure N g univ by simp]
  rw [show (∫⁻ _ : MarkedPart, 1 ∂NoiseDataSpec.primeMarkMeasure N g) =
      ∑ p ∈ primesThrough N, (p : ℝ≥0∞)⁻¹ * 1 from
    primeMarkMeasure_lintegral N g (fun _ _ => 1)]
  apply ENNReal.sum_lt_top.mpr
  intro p hp
  rw [mul_one]
  exact ENNReal.inv_lt_top.mpr (by exact_mod_cast (mem_primesThrough.mp hp).1.pos)

private theorem stepCentre_eq_prime (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    NoiseDataSpec.angleCentre (NoiseDataSpec.stepMarkMeasure (scalarMark N g)) =
      NoiseDataSpec.angleCentre (NoiseDataSpec.primeMarkMeasure N g) := by
  haveI := prime_mark_finite N g
  have hp : Integrable (fun u : MarkedPart => (u.2 : ℝ)) (NoiseDataSpec.primeMarkMeasure N g) :=
    Integrable.of_bound (measurable_subtype_coe.comp measurable_snd).aestronglyMeasurable Real.pi
      (Eventually.of_forall fun z => abs_le.mpr z.2.property)
  have hs := stepAngle_integrable (scalarMark_isStep N g)
  unfold NoiseDataSpec.angleCentre
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hs,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hp]
  rw [stepAngles_eq_prime N g (fun θ => ENNReal.ofReal (θ : ℝ))
      measurable_subtype_coe.ennreal_ofReal (by simp [principalAngle_one]),
    stepAngles_eq_prime N g (fun θ => ENNReal.ofReal (-(θ : ℝ)))
      measurable_subtype_coe.neg.ennreal_ofReal (by simp [principalAngle_one])]

open private primeSize from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData
open private primeMark_integral from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLimit
open private measurable_includePositive squaredAngleMeasure_eq sizeWeighted sizeWeight angleWeight
  map_withDensity_comp primeSizeFinite primeSize_tendsto stepSizeWeighted_marginal referenceSize
  realSize continuous_realSize unweight unweight_sizeWeighted ambientStrip_tendsto ξ_fiber_null
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction

private def stepPoint (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (x : PartSize) : Rectangle :=
  includePositive (x, principalAngle (scalarMark N g x))

private def primePoint (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (p : ℕ) : Rectangle :=
  (⟨if hp : p ∈ primesThrough N then (primeSize N p (mem_primesThrough.mp hp).1
    (mem_primesThrough.mp hp).2 : ℝ) else 0, by
      split
      · rename_i hp
        exact (primeSize N p (mem_primesThrough.mp hp).1 (mem_primesThrough.mp hp).2).property.1.le
      · exact le_rfl, by
      split
      · rename_i hp
        exact (primeSize N p (mem_primesThrough.mp hp).1 (mem_primesThrough.mp hp).2).property.2
      · exact zero_le_one⟩, principalAngle (g p))

private theorem primePoint_size {N : ShiftSpec.Positive} {p : ℕ} (hp : p ∈ primesThrough N)
    (g : ShiftSpec.Phase) : ((primePoint N g p).1 : ℝ) = primePartSize N p := by
  change (if h : p ∈ primesThrough N then _ else 0) = _
  rw [dif_pos hp]
  rfl

private theorem stepPoint_distance (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    {p : ℕ} (hp : p ∈ primesThrough N) {x : PartSize} (hx : x ∈ partCell N p) :
    dist (stepPoint N g x) (primePoint N g p) = |(x : ℝ) - primePartSize N p| := by
  rw [Prod.dist_eq, Subtype.dist_eq, primePoint_size hp, Real.dist_eq]
  change max |(x : ℝ) - primePartSize N p|
    (dist (principalAngle (scalarMark N g x)) (principalAngle (g p))) = _
  rw [stepAngle_on_cell N g hp hx, dist_self, max_eq_left (abs_nonneg _)]

private def weightedMarks (w : Rectangle → ℝ) (μ : Measure MarkedPart) : Measure Rectangle :=
  (μ.map includePositive).withDensity (fun z => ENNReal.ofReal (w z))

private theorem weightedMarks_integral (w : Rectangle → ℝ) (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) (μ : Measure MarkedPart) (F : Rectangle →ᵇ ℝ) :
    (∫ z, F z ∂weightedMarks w μ) = ∫ u, w (includePositive u) * F (includePositive u) ∂μ := by
  unfold weightedMarks
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_map measurable_includePositive.aemeasurable (by
      have h : Measurable (fun z => (ENNReal.ofReal (w z)).toReal • F z) :=
        hw.measurable.ennreal_ofReal.ennreal_toReal.smul F.continuous.measurable
      exact h.aestronglyMeasurable)]
  simp_rw [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]

private theorem weightedPrime_integral (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (w : Rectangle → ℝ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (F : Rectangle →ᵇ ℝ) :
    (∫ z, F z ∂weightedMarks w (NoiseDataSpec.primeMarkMeasure N g)) =
      ∑ p ∈ primesThrough N, (p : ℝ)⁻¹ * (w (primePoint N g p) * F (primePoint N g p)) := by
  have hm : StronglyMeasurable (fun u : MarkedPart => w (includePositive u) * F (includePositive u)) :=
    ((hw.mul F.continuous).measurable.comp measurable_includePositive).stronglyMeasurable
  rw [weightedMarks_integral w hw hw0, primeMark_integral N g _ hm]
  rw [← Finset.sum_attach (primesThrough N)]
  apply Finset.sum_congr rfl
  intro p _
  have h : includePositive (primeSize (N : ℕ) (p : ℕ)
      (Finset.mem_filter.mp p.property).2
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp p.property).1)),
      principalAngle (g p)) = primePoint N g p := by
    apply Prod.ext
    · apply Subtype.ext
      exact (primePoint_size p.property g).symm
    · rfl
  rw [h]

private theorem weightedStep_integral (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (w : Rectangle → ℝ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (F : Rectangle →ᵇ ℝ) :
    (∫ z, F z ∂weightedMarks w (NoiseDataSpec.stepMarkMeasure (scalarMark N g))) =
      ∫ x, w (stepPoint N g x) * F (stepPoint N g x) ∂sizeIntensity := by
  have hm : StronglyMeasurable (fun u : MarkedPart => w (includePositive u) * F (includePositive u)) :=
    ((hw.mul F.continuous).measurable.comp measurable_includePositive).stronglyMeasurable
  rw [weightedMarks_integral w hw hw0, NoiseDataSpec.stepMarkMeasure,
    integral_map (stepGraph_measurable (scalarMark_isStep N g)).aemeasurable hm.aestronglyMeasurable]
  rfl

private theorem weightedStep_integrable (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (w : Rectangle → ℝ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (F : Rectangle →ᵇ ℝ)
    [IsFiniteMeasure (weightedMarks w (NoiseDataSpec.stepMarkMeasure (scalarMark N g)))] :
    Integrable (fun x => w (stepPoint N g x) * F (stepPoint N g x)) sizeIntensity := by
  have hf := F.integrable (μ := weightedMarks w (NoiseDataSpec.stepMarkMeasure (scalarMark N g)))
  unfold weightedMarks at hf
  rw [integrable_withDensity_iff hw.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  have hto (z : Rectangle) : (ENNReal.ofReal (w z)).toReal = w z := ENNReal.toReal_ofReal (hw0 z)
  simp_rw [hto, mul_comm (F _) (w _)] at hf
  change Integrable (fun z => w z * F z) (((sizeIntensity.map _).map includePositive)) at hf
  have hm : Measurable (fun z => w z * F z) := (hw.mul F.continuous).measurable
  rw [Measure.map_map measurable_includePositive
    (stepGraph_measurable (scalarMark_isStep N g)),
    integrable_map_measure hm.aestronglyMeasurable
      (measurable_includePositive.comp (stepGraph_measurable (scalarMark_isStep N g))).aemeasurable] at hf
  exact hf

private theorem integrateCells_bound (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (w : Rectangle → ℝ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z) (F : Rectangle →ᵇ ℝ)
    [IsFiniteMeasure (weightedMarks w (NoiseDataSpec.stepMarkMeasure (scalarMark N g)))]
    (r η : ℝ)
    (hr : ∀ p ∈ primesThrough N, ∀ x ∈ partCell N p,
      |w (stepPoint N g x) - w (primePoint N g p)| ≤ r)
    (hη : ∀ p ∈ primesThrough N, ∀ x ∈ partCell N p,
      |F (stepPoint N g x) - F (primePoint N g p)| ≤ η) :
    let U := ⋃ p ∈ primesThrough N, partCell N p
    |(∫ z, F z ∂weightedMarks w (NoiseDataSpec.stepMarkMeasure (scalarMark N g))) -
      (∫ z, F z ∂weightedMarks w (NoiseDataSpec.primeMarkMeasure N g))| ≤
      r * ‖F‖ * (∑ p ∈ primesThrough N, (p : ℝ)⁻¹) +
        η * (∫ z, (1 : ℝ) ∂weightedMarks w (NoiseDataSpec.primeMarkMeasure N g)) +
        |∫ x in Uᶜ, w (stepPoint N g x) * F (stepPoint N g x) ∂sizeIntensity| := by
  let U := ⋃ p ∈ primesThrough N, partCell N p
  let f : PartSize → ℝ := fun x => w (stepPoint N g x) * F (stepPoint N g x)
  have hf : Integrable f sizeIntensity := weightedStep_integrable N g w hw hw0 F
  have hU : MeasurableSet U := MeasurableSet.biUnion (primesThrough N).countable_toSet
    fun p _ => partCell_measurable N p
  have hg (p : ℕ) (hp : p ∈ primesThrough N) :
      |(∫ x in partCell N p, f x ∂sizeIntensity) -
        (p : ℝ)⁻¹ * (w (primePoint N g p) * F (primePoint N g p))| ≤
      (p : ℝ)⁻¹ * (r * ‖F‖ + η * w (primePoint N g p)) := by
    haveI : IsFiniteMeasure (sizeIntensity.restrict (partCell N p)) :=
      ⟨by rw [Measure.restrict_apply_univ, sizeIntensity_cell hp]; exact ENNReal.ofReal_lt_top⟩
    have hnon : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hm : (sizeIntensity.restrict (partCell N p)).real univ = (p : ℝ)⁻¹ := by
      rw [measureReal_def, Measure.restrict_apply_univ, sizeIntensity_cell hp, ENNReal.toReal_ofReal hnon]
    have hconst : (∫ _ in partCell N p, w (primePoint N g p) * F (primePoint N g p)
        ∂sizeIntensity) = (p : ℝ)⁻¹ * (w (primePoint N g p) * F (primePoint N g p)) := by
      rw [integral_const, hm, smul_eq_mul]
    rw [← hconst, ← integral_sub hf.integrableOn (integrable_const _), ← Real.norm_eq_abs, ← hm]
    have hnorm : ∀ᵐ x ∂sizeIntensity.restrict (partCell N p),
        ‖f x - w (primePoint N g p) * F (primePoint N g p)‖ ≤
          r * ‖F‖ + η * w (primePoint N g p) := by
      filter_upwards [ae_restrict_mem (partCell_measurable N p)] with x hx
      let z := stepPoint N g x
      let a := primePoint N g p
      change ‖w z * F z - w a * F a‖ ≤ _
      rw [show w z * F z - w a * F a = (w z - w a) * F z + w a * (F z - F a) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs (w z - w a), Real.norm_eq_abs (w a),
        abs_of_nonneg (hw0 a), Real.norm_eq_abs (F z - F a), mul_comm (w a)]
      exact add_le_add
        (mul_le_mul (hr p hp x hx) (F.norm_coe_le_norm z) (norm_nonneg _)
          ((abs_nonneg _).trans (hr p hp x hx)))
        (mul_le_mul_of_nonneg_right (hη p hp x hx) (hw0 a))
    exact (norm_integral_le_of_norm_le_const hnorm).trans_eq (mul_comm _ _)
  dsimp
  rw [weightedStep_integral N g w hw hw0 F, ← integral_add_compl hU hf,
    integral_biUnion_finset _ (fun p _ => partCell_measurable N p)
      (partCell_pairwise N) (fun _ _ => hf.integrableOn),
    weightedPrime_integral N g w hw hw0 F,
    show (∫ z, (1 : ℝ) ∂weightedMarks w (NoiseDataSpec.primeMarkMeasure N g)) =
      ∑ p ∈ primesThrough N, (p : ℝ)⁻¹ * w (primePoint N g p) by
        simpa using weightedPrime_integral N g w hw hw0 (1 : Rectangle →ᵇ ℝ)]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hg).trans_eq ?_)
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro p hp <;> ring

private theorem weightedStep_close (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (w : Rectangle → ℝ) (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    [∀ j, IsFiniteMeasure (weightedMarks w (NoiseDataSpec.stepMarkMeasure (scalarMark (N j) (g j))))]
    (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ j, (∫ z, (1 : ℝ) ∂weightedMarks w (NoiseDataSpec.primeMarkMeasure (N j) (g j))) ≤ C)
    (D : ℝ) (hD : 0 ≤ D)
    (hr : ∀ j p, p ∈ primesThrough (N j) → ∀ x ∈ partCell (N j) p,
      |w (stepPoint (N j) (g j) x) - w (primePoint (N j) (g j) p)| ≤ D / Real.log (N j : ℕ))
    (F : Rectangle →ᵇ ℝ)
    (htail : Tendsto (fun j => |∫ x in (⋃ p ∈ primesThrough (N j), partCell (N j) p)ᶜ,
      w (stepPoint (N j) (g j) x) * F (stepPoint (N j) (g j) x) ∂sizeIntensity|) atTop (𝓝 0)) :
    Tendsto (fun j =>
      (∫ z, F z ∂weightedMarks w (NoiseDataSpec.stepMarkMeasure (scalarMark (N j) (g j)))) -
      (∫ z, F z ∂weightedMarks w (NoiseDataSpec.primeMarkMeasure (N j) (g j)))) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := cell_displacement
  have hL : Tendsto (fun j => Real.log (N j : ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have htK : Tendsto (fun j => K / Real.log (N j : ℕ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := K)).mul hL.inv_tendsto_atTop
  have htD : Tendsto (fun j => (D / Real.log (N j : ℕ)) * ‖F‖ *
      (∑ p ∈ primesThrough (N j), (p : ℝ)⁻¹)) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := D * ‖F‖)).mul (reciprocal_sum_div_log.comp hN)
    simpa [div_eq_mul_inv, Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (3 * (C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηC : η * C ≤ ε / 3 := by
    apply le_trans (mul_le_mul_of_nonneg_left (show C ≤ C + 1 by linarith) hη.le)
    dsimp [η]
    field_simp <;> norm_num
  obtain ⟨δ, hδ, hF⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) η hη
  filter_upwards [htK.eventually_lt_const hδ, htD.eventually_lt_const (show 0 < ε / 3 by positivity),
    htail.eventually_lt_const (show 0 < ε / 3 by positivity)] with j hjK hjD hjtail
  rw [Real.dist_eq, sub_zero]
  have hb := integrateCells_bound (N j) (g j) w hw hw0 F (D / Real.log (N j : ℕ)) η
    (hr j) (fun p hp x hx => by
      have hdist := (stepPoint_distance (N j) (g j) hp hx).trans_le (hK hp hx)
      simpa only [Real.dist_eq] using (hF (hdist.trans_lt hjK)).le)
  exact hb.trans_lt (by nlinarith [mul_le_mul_of_nonneg_left (hM j) hη.le])

private def xWeight (z : Rectangle) : ℝ := z.1
private def energyWeight (z : Rectangle) : ℝ := (z.2 : ℝ) ^ 2

private theorem xWeight_continuous : Continuous xWeight :=
  continuous_subtype_val.comp continuous_fst

private theorem energyWeight_continuous : Continuous energyWeight :=
  (continuous_subtype_val.comp continuous_snd).pow 2

private theorem weightedMarks_size (m : Measure MarkedPart) : weightedMarks xWeight m = sizeWeighted m :=
  rfl

private theorem weightedMarks_energy (m : Measure MarkedPart) :
    weightedMarks energyWeight m = squaredAngleMeasure m := (squaredAngleMeasure_eq m).symm

private theorem measure_weightedSize :
    NoiseDataSpec.sizeIntensity.withDensity (fun x : PartSize => ENNReal.ofReal (x : ℝ)) =
      (volume : Measure ℝ).comap ((↑) : PartSize → ℝ) := by
  unfold NoiseDataSpec.sizeIntensity
  have hw : Measurable (fun x : PartSize => ENNReal.ofReal ((x : ℝ)⁻¹)) :=
    measurable_subtype_coe.inv.ennreal_ofReal
  rw [← withDensity_mul _ hw measurable_subtype_coe.ennreal_ofReal]
  have he : (fun x : PartSize => ENNReal.ofReal ((x : ℝ)⁻¹)) *
      (fun x : PartSize => ENNReal.ofReal (x : ℝ)) = 1 := by
    funext x
    change ENNReal.ofReal ((x : ℝ)⁻¹) * ENNReal.ofReal (x : ℝ) = 1
    rw [ENNReal.ofReal_inv_of_pos x.property.1, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr x.property.1).ne' ENNReal.ofReal_ne_top]
  rw [he, withDensity_one]

private theorem sizeTail_bound (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (F : Rectangle →ᵇ ℝ) :
    |∫ x in (⋃ p ∈ primesThrough N, partCell N p)ᶜ,
        xWeight (stepPoint N g x) * F (stepPoint N g x) ∂sizeIntensity| ≤
      ‖F‖ * firstCellStart (primesThrough N) := by
  let U : Set PartSize := ⋃ p ∈ primesThrough N, partCell N p
  let v : PartSize → ℝ := Subtype.val
  let ν : Measure PartSize := (volume : Measure ℝ).comap v
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe measurableSet_Ioc
  have hU : MeasurableSet U :=
    MeasurableSet.biUnion (primesThrough N).countable_toSet (fun p _ => partCell_measurable N p)
  have hm : ν Uᶜ ≤ ENNReal.ofReal (firstCellStart (primesThrough N)) := by
    rw [hv.comap_apply, ← sub_zero (firstCellStart _), ← Real.volume_Ioc]
    exact measure_mono (by
      rintro y ⟨x, hx, rfl⟩
      exact ⟨x.property.1, unusedPartCell_le N x hx⟩)
  haveI : IsFiniteMeasure (ν.restrict Uᶜ) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hm.trans_lt ENNReal.ofReal_lt_top⟩
  have hint := setIntegral_withDensity_eq_setIntegral_toReal_smul
    (f := fun x : PartSize => ENNReal.ofReal (x : ℝ)) measurable_subtype_coe.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun x => F (stepPoint N g x)) hU.compl (μ := sizeIntensity)
  change (∫ x in Uᶜ, F (stepPoint N g x) ∂NoiseDataSpec.sizeIntensity.withDensity
    (fun x : PartSize => ENNReal.ofReal (x : ℝ))) = _ at hint
  rw [measure_weightedSize] at hint
  have hc (x : PartSize) : (ENNReal.ofReal (x : ℝ)).toReal = x :=
    ENNReal.toReal_ofReal x.property.1.le
  simp_rw [hc, smul_eq_mul] at hint
  change |∫ x in Uᶜ, (x : ℝ) * F (stepPoint N g x) ∂sizeIntensity| ≤ _
  rw [← hint, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall (fun x => F.norm_coe_le_norm
    (stepPoint N g x)))).trans ?_
  rw [measureReal_def, Measure.restrict_apply_univ]
  exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)) (norm_nonneg _)

private theorem energyTail_zero (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (F : Rectangle →ᵇ ℝ) :
    (∫ x in (⋃ p ∈ primesThrough N, partCell N p)ᶜ,
        energyWeight (stepPoint N g x) * F (stepPoint N g x) ∂sizeIntensity) = 0 := by
  have hU : MeasurableSet (⋃ p ∈ primesThrough N, partCell N p) :=
    MeasurableSet.biUnion (primesThrough N).countable_toSet (fun p _ => partCell_measurable N p)
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hU.compl] with x hx
  have hnone : ∀ p ∈ primesThrough N, (x : ℝ) ∉ primeCell N p := fun p hp h =>
    hx (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, h⟩⟩)
  have h1 : scalarMark N g x = 1 := congrFun (commonMark_else (fun _ => g) hnone) 0
  simp [energyWeight, stepPoint, includePositive, h1, principalAngle_one]

open private compatible_of_tendsto squaredAngleMeasure_univ unweight_marginal lowerSize
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction
open private restrictFinite from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex

private def stepSizeFinite (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    FiniteMeasure Rectangle :=
  ⟨sizeWeighted (NoiseDataSpec.stepMarkMeasure (scalarMark N g)), ⟨by
    rw [← show (sizeWeighted (NoiseDataSpec.stepMarkMeasure (scalarMark N g))).map realSize univ =
      sizeWeighted (NoiseDataSpec.stepMarkMeasure (scalarMark N g)) univ by
        rw [Measure.map_apply continuous_realSize.measurable MeasurableSet.univ, preimage_univ],
      stepSizeWeighted_marginal (scalarMark_isStep N g)]
    exact measure_lt_top (referenceSize : Measure ℝ) univ⟩⟩

private theorem sizeStep_close (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (C : ℝ≥0)
    (hC : ∀ j, (primeSizeFinite (N j) (g j)).mass ≤ C) (F : Rectangle →ᵇ ℝ) :
    Tendsto (fun j =>
      (∫ z, F z ∂(stepSizeFinite (N j) (g j) : Measure Rectangle)) -
      (∫ z, F z ∂(primeSizeFinite (N j) (g j) : Measure Rectangle))) atTop (𝓝 0) := by
  haveI (j : ℕ) : IsFiniteMeasure (weightedMarks xWeight
      (NoiseDataSpec.stepMarkMeasure (scalarMark (N j) (g j)))) :=
    (stepSizeFinite (N j) (g j)).property
  obtain ⟨D, hD, hdisp⟩ := cell_displacement
  refine weightedStep_close N g hN xWeight xWeight_continuous (fun z => z.1.property.1)
    C C.property (fun j => ?_) D hD (fun j p hp x hx => ?_) F ?_
  · change (∫ z, (1 : ℝ) ∂(primeSizeFinite (N j) (g j) : Measure Rectangle)) ≤ _
    rw [integral_const, measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, smul_eq_mul, mul_one]
    exact_mod_cast hC j
  · rw [show xWeight (primePoint (N j) (g j) p) = primePartSize (N j) p from
      primePoint_size hp _]
    exact hdisp hp hx
  · apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall (fun j => sizeTail_bound (N j) (g j) F))
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := ‖F‖)).mul (firstCellStart_tendsto_zero.comp hN)

private theorem energyStep_close (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (D : ℝ≥0)
    (hD : ∀ j, angleEnergy (NoiseDataSpec.primeMarkMeasure (N j) (g j)) ≤ (D : ℝ≥0∞))
    (F : Rectangle →ᵇ ℝ) :
    Tendsto (fun j =>
      (∫ z, F z ∂squaredAngleMeasure (NoiseDataSpec.stepMarkMeasure (scalarMark (N j) (g j)))) -
      (∫ z, F z ∂squaredAngleMeasure (NoiseDataSpec.primeMarkMeasure (N j) (g j)))) atTop (𝓝 0) := by
  haveI (j : ℕ) : IsFiniteMeasure (weightedMarks energyWeight
      (NoiseDataSpec.stepMarkMeasure (scalarMark (N j) (g j)))) := ⟨by
    rw [weightedMarks_energy, squaredAngleMeasure_univ]
    change NoiseDataSpec.stepEnergy (scalarMark (N j) (g j)) < ∞
    rw [stepEnergy_eq_prime]
    exact (hD j).trans_lt ENNReal.coe_lt_top⟩
  simp_rw [← weightedMarks_energy]
  refine weightedStep_close N g hN energyWeight energyWeight_continuous
    (fun _ => sq_nonneg _) D D.property (fun j => ?_) 0 le_rfl (fun j p hp x hx => ?_) F ?_
  · rw [weightedMarks_energy, integral_const, smul_eq_mul, mul_one,
      measureReal_def, squaredAngleMeasure_univ, ← ENNReal.coe_toReal]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (hD j)
  · have he : energyWeight (stepPoint (N j) (g j) x) =
        energyWeight (primePoint (N j) (g j) p) := by
      unfold energyWeight stepPoint primePoint includePositive
      simp only [stepAngle_on_cell (N j) (g j) hp hx]
    simp [he]
  · simp_rw [energyTail_zero, abs_zero]
    exact tendsto_const_nhds

private theorem matchingMarks (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hE : ShiftLimits.Phase.BoundedPrimeDistance (fun j => N j) g) :
    ∃ (φ : ℕ → ℕ) (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle) (D : ℝ≥0),
      StrictMono φ ∧
      PrescribedMarkLimits (fun j => primeMarkMeasure (N (φ j)) (g (φ j))) μ B γ ∧
      PrescribedMarkLimits
        (fun j => stepMarkMeasure (scalarMark (N (φ j)) (g (φ j)))) μ B γ ∧
      ∀ j, stepEnergy (scalarMark (N (φ j)) (g (φ j))) ≤ (D : ℝ≥0∞) := by
  obtain ⟨A, hA⟩ := hE
  let D := ((Real.pi / 2) ^ 2 * A).toNNReal
  have hD (j : ℕ) : angleEnergy (NoiseDataSpec.primeMarkMeasure (N j) (g j)) ≤ (D : ℝ≥0∞) :=
    (primeAngleEnergy_le (N j) (g j)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hA j) (sq_nonneg _)))
  obtain ⟨ν, γ, ψ, _, hψ, hν, hγ⟩ := weightedMarksRotationSubsequence _ D hD
  let P (j : ℕ) := primeSizeFinite (N j) (g j)
  let S (j : ℕ) := stepSizeFinite (N j) (g j)
  have hPm := primeSize_tendsto N g hN
  have hmass (j : ℕ) : ((P j).map realSize).mass = (P j).mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_map,
      Measure.map_apply continuous_realSize.measurable MeasurableSet.univ, preimage_univ]
  obtain ⟨C, hC⟩ := hPm.mass.bddAbove_range
  have hb j : (P j).mass ≤ C := (hmass j).symm.trans_le (hC (mem_range_self j))
  obtain ⟨ξ, η, _, hη, hξ⟩ :=
    finiteMeasureSubsequence C (fun j => P (ψ j)) (fun j => hb (ψ j))
  let φ := ψ ∘ η
  have hφ : StrictMono φ := hψ.comp hη
  have hP : Tendsto (fun j => P (φ j)) atTop (𝓝 ξ) := hξ
  have hS : Tendsto (fun j => S (φ j)) atTop (𝓝 ξ) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    have ht := ((sizeStep_close N g hN C hb F).comp hφ.tendsto_atTop).add
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hP F)
    simpa only [P, S, Function.comp_def, sub_add_cancel, zero_add] using ht
  have hνP : WeakLimit (fun j => squaredAngleMeasure (NoiseDataSpec.primeMarkMeasure
      (N (φ j)) (g (φ j)))) (ν : Measure Rectangle) :=
    fun F => (hν F).comp hη.tendsto_atTop
  have hνS : WeakLimit (fun j => squaredAngleMeasure
      (NoiseDataSpec.stepMarkMeasure (scalarMark (N (φ j)) (g (φ j))))) (ν : Measure Rectangle) := by
    intro F
    have ht := ((energyStep_close N g hN D hD F).comp hφ.tendsto_atTop).add (hνP F)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using ht
  let νP (j : ℕ) : FiniteMeasure Rectangle :=
    ⟨squaredAngleMeasure (NoiseDataSpec.primeMarkMeasure (N (φ j)) (g (φ j))),
      ⟨by rw [squaredAngleMeasure_univ]; exact (hD _).trans_lt ENNReal.coe_lt_top⟩⟩
  have hνlim : Tendsto νP atTop (𝓝 ν) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hνP
  have hc := compatible_of_tendsto hP hνlim (fun _ => rfl) (fun _ => rfl)
  have hm : (ξ : Measure Rectangle).map realSize = (volume : Measure ℝ).restrict (Icc 0 1) :=
    congrArg FiniteMeasure.toMeasure (tendsto_nhds_unique
      (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_realSize)
      (hPm.comp hφ.tendsto_atTop))
  let μ := unweight (ξ : Measure Rectangle)
  let B : JumpMeasure := (restrictFinite ν (lowerSize 0)).map Prod.snd
  have hνeq : (ν : Measure Rectangle) = squaredAngleMeasure μ + (B : Measure Angle).map atZero :=
    identifyWeightedMarkLimit _ _ hc
  have hμ : IsNoiseIntensity μ := by
    refine ⟨unweight_marginal _ hm, ?_⟩
    rw [← squaredAngleMeasure_univ]
    have hle : squaredAngleMeasure μ ≤ (ν : Measure Rectangle) := by
      intro E
      rw [hνeq, Measure.add_apply]
      exact le_self_add
    exact (hle univ).trans_lt (measure_lt_top _ _)
  have hγP : Tendsto (fun j => NoiseDataSpec.noiseRotation
      (NoiseDataSpec.primeMarkMeasure (N (φ j)) (g (φ j)))) atTop (𝓝 γ) :=
    hγ.comp hη.tendsto_atTop
  have hγS : Tendsto (fun j => NoiseDataSpec.noiseRotation
      (NoiseDataSpec.stepMarkMeasure (scalarMark (N (φ j)) (g (φ j))))) atTop (𝓝 γ) := by
    unfold NoiseDataSpec.noiseRotation at *
    simpa only [stepCentre_eq_prime] using hγP
  refine ⟨φ, μ, B, γ, D, hφ, ⟨hμ, ?_, hνeq ▸ hνP, hγP⟩,
    ⟨hμ, ?_, hνeq ▸ hνS, hγS⟩, ?_⟩
  · intro ε hε
    have hs := ambientStrip_tendsto hP ε hε (ξ_fiber_null _ hm ε)
    change WeakLimit (fun j => ambientStrip (unweight (sizeWeighted
      (NoiseDataSpec.primeMarkMeasure (N (φ j)) (g (φ j))))) ε) (ambientStrip μ ε) at hs
    simpa only [unweight_sizeWeighted] using hs
  · intro ε hε
    have hs := ambientStrip_tendsto hS ε hε (ξ_fiber_null _ hm ε)
    change WeakLimit (fun j => ambientStrip (unweight (sizeWeighted
      (NoiseDataSpec.stepMarkMeasure (scalarMark (N (φ j)) (g (φ j)))))) ε) (ambientStrip μ ε) at hs
    simpa only [unweight_sizeWeighted] using hs
  · intro j
    rw [show stepEnergy (scalarMark (N (φ j)) (g (φ j))) =
      NoiseDataSpec.stepEnergy (scalarMark (N (φ j)) (g (φ j))) from rfl, stepEnergy_eq_prime]
    exact hD (φ j)

private theorem character_commonMark {l : ℕ} (N : ShiftSpec.Positive)
    (g : Fin l → ShiftSpec.Phase) (v : Fin l → ℤ) (x : PartSize) :
    characterHom v (commonMark N g x) = scalarMark N (characterPhase v g) x := by
  by_cases h : ∃ p ∈ primesThrough N, (x : ℝ) ∈ primeCell N p
  · obtain ⟨p, hp, hx⟩ := h
    rw [commonMark_on_cell g hp hx, scalarMark, commonMark_on_cell _ hp hx]
    rfl
  · push_neg at h
    rw [commonMark_else g h, map_one, scalarMark, commonMark_else _ h]
    rfl

private theorem character_stepProduct {l : ℕ} (N : ShiftSpec.Positive)
    (g : Fin l → ShiftSpec.Phase) (v : Fin l → ℤ) (a : LengthSequence) :
    characterHom v (NoiseSpec.stepProduct (commonMark N g) a) =
      NoiseSpec.stepProduct (scalarMark N (characterPhase v g)) a := by
  unfold NoiseSpec.stepProduct
  rw [(characterHom v).map_finprod (finiteStepSupport (commonMark_isStep N g) a)]
  apply congrArg (fun f : ℕ → Circle => ∏ᶠ i, f i)
  funext i
  unfold NoiseSpec.extendMark
  split
  · exact character_commonMark N g v _
  · exact map_one _

open private fourierMoment_map from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw

private theorem arithmetic_fourier {l : ℕ} (N : ShiftSpec.Positive)
    (g : Fin l → ShiftSpec.Phase) (v : Fin l → ℤ) :
    NoiseSpec.torusFourierMoment (singleSiteLaw N g) v =
      NoiseSpec.fourierMoment ((ShiftSpec.uniformPrefix N).map (fun n => characterPhase v g n)) 1 := by
  rw [fourierMoment_map _ (measurable_of_countable _) 1]
  unfold NoiseSpec.torusFourierMoment singleSiteLaw
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable
      ((show Continuous (fun z : Torus l => (NoiseSpec.torusCharacter v z : ℂ)) from
        continuous_subtype_val.comp (continuous_characterHom v))).aestronglyMeasurable]
  simp only [pow_one, zpow_one]
  rfl

private theorem partition_fourier {l : ℕ} (N : ShiftSpec.Positive)
    (g : Fin l → ShiftSpec.Phase) (v : Fin l → ℤ) :
    NoiseSpec.torusFourierMoment (NoiseSpec.stepNoiseLaw (commonMark N g)) v =
      NoiseSpec.fourierMoment (NoiseSpec.stepNoiseLaw (scalarMark N (characterPhase v g))) 1 := by
  unfold NoiseSpec.torusFourierMoment NoiseSpec.stepNoiseLaw
  rw [fourierMoment_map _
    (measurableStepProduct (scalarMark_isStep N (characterPhase v g))) 1,
    ProbabilityMeasure.toMeasure_map,
    integral_map (measurableStepProduct (commonMark_isStep N g)).aemeasurable
      ((show Continuous (fun z : Torus l => (NoiseSpec.torusCharacter v z : ℂ)) from
        continuous_subtype_val.comp (continuous_characterHom v))).aestronglyMeasurable]
  simp only [zpow_one]
  exact integral_congr_ae (Eventually.of_forall fun a => congrArg
    (fun z : Circle => (z : ℂ)) (character_stepProduct N g v a))

private theorem scalarMoment_tendsto {P : ℕ → ProbabilityMeasure Circle}
    {Q : ProbabilityMeasure Circle} (hP : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun j => fourierMoment (P j) 1) atTop (𝓝 (fourierMoment Q 1)) := by
  let f : Circle →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (x : ℂ) ^ (1 : ℤ), by simpa only [zpow_one] using
      (continuous_subtype_val : Continuous ((↑) : Circle → ℂ))⟩
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hP f

private theorem scalar_difference (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hp : ShiftLimits.Phase.PrimeConvergence g)
    (hE : ShiftLimits.Phase.BoundedPrimeDistance (fun j => N j) g) :
    Tendsto (fun j => fourierMoment ((ShiftSpec.uniformPrefix (N j)).map (fun n => g j n)) 1 -
      fourierMoment (stepNoiseLaw (scalarMark (N j) (g j))) 1) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨C, hC⟩ := hE
  obtain ⟨φ, μ, B, γ, D, hφ, hprime, hstep, hD⟩ :=
    matchingMarks (N ∘ s) (g ∘ s) (hN.comp hs) ⟨C, fun j => hC (s j)⟩
  have hf := hs.comp hφ.tendsto_atTop
  obtain ⟨κ, hκ, _, hdis⟩ := noiseDisintegration μ hprime.1.1
  letI := hκ
  obtain ⟨Q, hQ⟩ := Compensation.compensatedSum μ κ hprime.1 hdis 1 zero_lt_one le_rfl
  obtain ⟨J, hJ, _⟩ := jumpLawExistsUnique B
  have hP := primeMarkedLimit (N ∘ s ∘ φ) (g ∘ s ∘ φ)
    (hN.comp hf) (fun p h => (hp p h).comp hf) ⟨C, fun j => hC _⟩
    μ B γ hprime κ Q J hdis hQ hJ
  have hS := stepMarkedLimit (fun j => scalarMark (N (s (φ j))) (g (s (φ j))))
    (fun _ => scalarMark_isStep _ _) ⟨D, hD⟩ μ B γ hstep κ Q J hdis hQ hJ
  exact ⟨φ, by simpa only [Function.comp_def, sub_self] using
    (scalarMoment_tendsto hP).sub (scalarMoment_tendsto hS)⟩

end CommonPartition

open CommonPartition

theorem commonPartitionApproximation : commonPartitionApproximationStatement := by
  intro l N g hN h
  refine ⟨fun j => commonMark_isStep (N j) (g j), fun v => ?_⟩
  simp_rw [arithmetic_fourier, partition_fourier]
  exact scalar_difference N (fun j => characterPhase v (g j)) hN
    (characterPhase_primeConvergence N g h v) (characterPhase_bounded N g h v)

private theorem torusMoment_tendsto {l : ℕ} (μs : ℕ → ProbabilityMeasure (Torus l))
    (μ : ProbabilityMeasure (Torus l)) :
    Tendsto μs atTop (𝓝 μ) ↔ ∀ v, Tendsto (fun j => torusFourierMoment (μs j) v)
      atTop (𝓝 (torusFourierMoment μ v)) := by
  have he (ρ : ProbabilityMeasure (Torus l)) (H : Finset (Fin l)) (a : Fin l → ℤ) :
      ShiftLimits.TorusTestsSpec.moment ρ H a =
        torusFourierMoment ρ (fun i => if i ∈ H then a i else 0) := by
    change _ = NoiseSpec.torusFourierMoment ρ (fun i => if i ∈ H then a i else 0)
    unfold ShiftLimits.TorusTestsSpec.moment ShiftLimits.MomentsSpec.circleMonomial
      NoiseSpec.torusFourierMoment NoiseSpec.torusCharacter
    have he (z : Torus l) :
        ((∏ i : Fin l, z i ^ (if i ∈ H then a i else 0) : Circle) : ℂ) =
          ∏ i : Fin l, (z i : ℂ) ^ (if i ∈ H then a i else 0) := by
      simpa only [Circle.coeHom_apply, Circle.coe_zpow] using
        (map_prod Circle.coeHom (fun i => z i ^ (if i ∈ H then a i else 0)) Finset.univ)
    simp_rw [he]
    congr 1
    funext z
    have hc (i : Fin l) :
        (z i : ℂ) ^ (if i ∈ H then a i else 0) =
          if i ∈ H then (z i : ℂ) ^ a i else 1 := by split_ifs <;> simp
    simp_rw [hc, ← Finset.prod_filter]
    simp
  rw [show Tendsto μs atTop (𝓝 μ) ↔ _ from
    FourierTests.torusLaw_weakConverges_iff_moments μs μ]
  simp only [he]
  exact ⟨fun h v => by simpa using h Finset.univ v, fun h H a => h _⟩

theorem commonPartition : commonPartitionStatement := by
  intro l N g hN h ρ hρ
  obtain ⟨hstep, hdiff⟩ := commonPartitionApproximation l N g hN h
  change ρ ∈ closure {ρ' | ∃ K : PartSize → Torus l,
    IsIntervalStepMark K ∧ stepNoiseLaw K = ρ'}
  refine mem_closure_of_tendsto (b := atTop) (f := fun j => stepNoiseLaw (commonMark (N j) (g j))) ?_
    (Eventually.of_forall fun j => ⟨_, hstep j, rfl⟩)
  apply (torusMoment_tendsto _ _).mpr
  intro v
  have hc := (torusMoment_tendsto _ _).mp hρ v
  simpa only [sub_sub_cancel, sub_zero] using hc.sub (hdiff v)

end
end ComplexShiftLimits
