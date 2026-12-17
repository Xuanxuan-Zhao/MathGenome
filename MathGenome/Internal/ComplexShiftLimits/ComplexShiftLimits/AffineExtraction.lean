import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineFactors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimitiveParts
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal
open ComplexShiftLimits.AffineExtractionSpec

namespace ComplexShiftLimits

noncomputable section

private theorem untwisted_norm {k : ℕ} {q : Positive} (r : AffineRow k q)
    (χ : Fin k → ModelCharacter) (t : Fin k → ℝ) (j : Fin k) (n : Positive) :
    ‖affineUntwisted r χ t j n‖ = ‖r.functions j n‖ := by
  simp [AffineFactorsSpec.affineUntwisted]

private theorem untwisted_mul {k : ℕ} {q : Positive} (r : AffineRow k q)
    (χ : Fin k → ModelCharacter) (t : Fin k → ℝ) (j : Fin k) :
    IsMultiplicative (affineUntwisted r χ t j) := by
  intro m n hc
  simp only [affineUntwisted, AffineFactorsSpec.affineUntwisted]
  change r.functions j (m * n) * star (characterStar (χ j) (m.val * n.val) : ℂ) *
      (twist (-t j) (m.val * n.val) : ℂ) = _
  rw [r.multiplicative j m n hc, (characterStar (χ j)).map_mul m.pos n.pos,
    (twist (-t j)).map_mul m.pos n.pos]
  simp only [Circle.coe_mul, star_mul]
  ring

private theorem untwisted_one {k : ℕ} {q : Positive} (r : AffineRow k q)
    (χ : Fin k → ModelCharacter) (t : Fin k → ℝ) (j : Fin k) :
    affineUntwisted r χ t j 1 = 1 := by
  simp [AffineFactorsSpec.affineUntwisted, r.atOne]

private theorem finite_bounded_characters (C : ℝ) :
    Finite {χ : ModelCharacter // (χ.character.conductor : ℝ) ≤ C} := by
  let B := ⌊max 0 C⌋₊
  let encode : {χ : ModelCharacter // (χ.character.conductor : ℝ) ≤ C} →
      (d : Fin (B + 1)) × DirichletCharacter ℂ d.val := fun χ =>
    ⟨⟨χ.val.level.val, Nat.lt_succ_of_le <| (Nat.le_floor_iff (le_max_left 0 C)).2 <|
      χ.val.primitive ▸ χ.property.trans (le_max_right 0 C)⟩, χ.val.character⟩
  apply Finite.of_injective encode
  rintro ⟨⟨d, χ, hp⟩, hc⟩ ⟨⟨e, ξ, hξ⟩, he⟩ eq
  have hd : d = e := by
    apply Subtype.ext
    exact congrArg (fun a => a.1.val) eq
  subst e
  have hh := (Sigma.mk.inj_iff.mp eq).2
  have hχ : χ = ξ := eq_of_heq hh
  subst ξ
  rfl

private theorem constant_character_subsequence {k : ℕ} (C : ℝ)
    (χ : ℕ → Fin k → ModelCharacter)
    (hχ : ∀ i j, ((χ i j).character.conductor : ℝ) ≤ C) :
    ∃ (φ : ℕ → ℕ) (ξ : Fin k → ModelCharacter),
      StrictMono φ ∧ ∀ n, χ (φ n) = ξ := by
  let := finite_bounded_characters C
  let f (n : ℕ) : Fin k → {χ : ModelCharacter // (χ.character.conductor : ℝ) ≤ C} :=
    fun j => ⟨χ n j, hχ n j⟩
  have h : ∃ᶠ n in atTop, ∃ ξ, f n = ξ :=
    Frequently.of_forall (fun n => ⟨f n, rfl⟩)
  obtain ⟨ξ, hξ⟩ := frequently_exists.mp h
  obtain ⟨φ, hφ, hφξ⟩ := Nat.exists_strictMono_subsequence (P := fun n => f n = ξ)
    (fun N => (frequently_atTop.mp hξ) (N + 1) |>.imp fun n hn => ⟨by omega, hn.2⟩)
  exact ⟨φ, fun j => (ξ j).val, hφ, fun n => funext fun j =>
    congrArg (fun g => (g j).val) (hφξ n)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem unitDirection_exp (z : ℂ) : unitDirection z = Circle.exp z.arg := by
  by_cases hz : z = 0
  · simp [hz, unitDirection]
  · unfold unitDirection
    rw [dite_eq_right hz]
    apply Subtype.ext
    rw [Circle.coe_exp]
    change z / (‖z‖ : ℂ) = _
    exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).2
      (by rw [mul_comm, Complex.norm_mul_exp_arg_mul_I])

private theorem radial_direction (z : ℂ) : z * star (unitDirection z : ℂ) = (‖z‖ : ℂ) := by
  conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [unitDirection_exp, ← Circle.coe_exp, mul_assoc]
  change _ * ((Circle.exp z.arg : ℂ) * (starRingEnd ℂ) (Circle.exp z.arg : ℂ)) = _
  rw [Complex.mul_conj', Circle.norm_coe]
  norm_num

private theorem direction_arg_bound (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Complex.arg (unitDirection z : ℂ) ^ 2 ≤ Real.pi ^ 2 * (1 - z.re) := by
  let a := Complex.arg (unitDirection z : ℂ)
  have hcos : Real.cos a = (unitDirection z : ℂ).re := by
    have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I (unitDirection z : ℂ))
    simpa [a, Complex.exp_mul_I, ← Complex.ofReal_cos] using h
  have hre : z.re = ‖z‖ * Real.cos a := by
    have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    rw [← Circle.coe_exp, ← unitDirection_exp] at h
    simpa [hcos, Complex.mul_re] using h.symm
  have hle : 1 - Real.cos a ≤ 2 * (1 - z.re) := by
    by_cases hc : 0 ≤ Real.cos a
    · have h1 := mul_le_of_le_one_left hc hz
      have h2 := Real.cos_le_one a
      linarith
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) (le_of_not_ge hc)
      have h2 := Real.neg_one_le_cos a
      linarith
  have hp := sq_pos_of_pos Real.pi_pos
  have hb := Real.cos_le_one_sub_mul_cos_sq (Complex.abs_arg_le_pi (unitDirection z : ℂ))
  change Real.cos a ≤ _ at hb
  have hl : 2 / Real.pi ^ 2 * a ^ 2 ≤ 2 * (1 - z.re) := by linarith
  have hh := (div_le_iff₀ hp).mp (show (2 * a ^ 2) / Real.pi ^ 2 ≤ _ by
    simpa only [div_mul_eq_mul_div] using hl)
  nlinarith

private theorem extract_limits {k : ℕ} {q : Positive}
    (rows : ℕ → AffineRow k q) (χ : ℕ → Fin k → ModelCharacter)
    (t : ℕ → Fin k → ℝ) :
    ∃ (φ : ℕ → ℕ) (ψ : ℤ → ℂ) (h : Fin k → Positive → ℂ),
      StrictMono φ ∧ Function.Periodic ψ (q.val : ℤ) ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      Tendsto (fun i => ⨆ r : ZMod q.val, ‖(rows (φ i)).weight (r.val : ℤ) - ψ (r.val : ℤ)‖)
        atTop (𝓝 0) ∧
      (∀ j n, Tendsto (fun i => affineUntwisted (rows (φ i)) (χ (φ i)) (t (φ i)) j n)
          atTop (𝓝 (h j n))) := by
  let : NeZero q.val := ⟨q.ne_zero⟩
  let D := Metric.closedBall (0 : ℂ) 1
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let weight (i : ℕ) (r : ZMod q.val) : D :=
    ⟨(rows i).weight (r.val : ℤ), by simpa [D, Metric.mem_closedBall, dist_eq_norm]
      using ((rows i).weightBounded (r.val : ℤ))⟩
  let values (i : ℕ) (j : Fin k) (n : Positive) : D :=
    ⟨affineUntwisted (rows i) (χ i) (t i) j n, by
      simpa [D, Metric.mem_closedBall, dist_eq_norm, untwisted_norm] using ((rows i).bounded j n)⟩
  let v (i : ℕ) : (ZMod q.val → D) × (Fin k → Positive → D) := (weight i, values i)
  obtain ⟨a, -, φ, hφ, ha⟩ := isCompact_univ.isSeqCompact (x := v) (fun _ => Set.mem_univ _)
  change Tendsto (fun i => v (φ i)) atTop (𝓝 (a.1, a.2)) at ha
  rw [nhds_prod_eq] at ha
  have hweight : Tendsto (fun i => weight (φ i)) atTop (𝓝 a.1) := ha.fst
  have hvalues : Tendsto (fun i => values (φ i)) atTop (𝓝 a.2) := ha.snd
  let ψ (n : ℤ) : ℂ := (a.1 (n : ZMod q.val)).val
  refine ⟨φ, ψ, fun j n => (a.2 j n).val, hφ, ?_, ?_, ?_, ?_⟩
  · intro n
    simp [ψ, Int.cast_add]
  · intro n
    have hh : dist (ψ n) 0 ≤ 1 := (a.1 (n : ZMod q.val)).property
    simpa [dist_eq_norm] using hh
  · have hcoord (r : ZMod q.val) :
        Tendsto (fun i => ‖(rows (φ i)).weight (r.val : ℤ) - ψ (r.val : ℤ)‖) atTop (𝓝 0) := by
      have hh' : Tendsto (fun i => weight (φ i) r) atTop (𝓝 (a.1 r)) :=
        tendsto_pi_nhds.mp hweight r
      have hh := (continuous_subtype_val (p := (· ∈ D))).continuousAt.tendsto.comp hh'
      have he : ψ (r.val : ℤ) = (a.1 r).val := by simp [ψ]
      rw [he]
      simpa [weight, v, Function.comp_def] using (hh.sub_const (a.1 r).val).norm
    apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall fun i => hb.trans_le (le_ciSup_of_le (Finite.bddAbove_range _) 0
        (norm_nonneg _))
    · intro b hb
      have ha' := Filter.eventually_all.mpr fun r => (tendsto_order.mp (hcoord r)).2 b hb
      filter_upwards [ha'] with i hi
      obtain ⟨r, hr⟩ := Finite.exists_max (fun r : ZMod q.val =>
        ‖(rows (φ i)).weight (r.val : ℤ) - ψ (r.val : ℤ)‖)
      exact (ciSup_le hr).trans_lt (hi r)
  · intro j n
    have hh : Tendsto (fun i => values (φ i) j n) atTop (𝓝 (a.2 j n)) :=
      have hj := tendsto_pi_nhds.mp hvalues j
      tendsto_pi_nhds.mp hj n
    exact (continuous_subtype_val (p := (· ∈ D))).continuousAt.tendsto.comp hh

private theorem prime_distance_sum {k : ℕ} {q : Positive} (N : ℕ → Positive)
    (rows : ℕ → AffineRow k q) (χ : ℕ → Fin k → ModelCharacter) (t : ℕ → Fin k → ℝ)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop) (C : ℝ) (j : Fin k)
    (hb : ∀ i, affineDistance (N i) ((rows i).functions j) (χ i j) (t i j) ≤ C)
    (h : Positive → ℂ)
    (hh : ∀ n, Tendsto (fun i => affineUntwisted (rows i) (χ i) (t i) j n) atTop (𝓝 (h n))) :
    ∀ S : Finset Nat.Primes,
      (∑ p ∈ S, (1 - (h (affinePrimePower p 1)).re) / (p.val : ℝ)) ≤ C := by
  classical
  let cost (i : ℕ) (p : Nat.Primes) :=
    (1 - (affineUntwisted (rows i) (χ i) (t i) j (affinePrimePower p 1)).re) / (p.val : ℝ)
  intro S
  have ht' : Tendsto (fun i => ∑ p ∈ S, cost i p) atTop
      (𝓝 (∑ p ∈ S, (1 - (h (affinePrimePower p 1)).re) / (p.val : ℝ))) := by
    apply tendsto_finsetSum
    intro p _
    exact (tendsto_const_nhds.sub (Complex.continuous_re.continuousAt.tendsto.comp
      (hh (affinePrimePower p 1)))).div_const _
  apply le_of_tendsto ht'
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  filter_upwards [hN.eventually_ge_atTop (S.sup fun p => p.val)] with i hi
  let d (p : ℕ) := (1 - ((rows i).functions j ⟨max p 1, by omega⟩ *
    star (characterStar (χ i j) p : ℂ) * (twist (-t i j) p : ℂ)).re) / (p : ℝ)
  have he (p : Nat.Primes) : cost i p = d p.val := by
    have hp : max p.val 1 = p.val := max_eq_left p.property.one_lt.le
    have hp' : (⟨max p.val 1, by omega⟩ : Positive) = affinePrimePower p 1 := by
      apply Subtype.ext
      simpa [AffineFactorsSpec.affinePrimePower] using hp
    simp only [cost, d, affineUntwisted, AffineFactorsSpec.affineUntwisted]
    rw [hp']
    simp [AffineFactorsSpec.affinePrimePower]
  rw [Finset.sum_congr rfl (fun p _ => he p)]
  change (∑ p ∈ S, d (e p)) ≤ C
  rw [← Finset.sum_map]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (Finset.Icc 1 (N i).val).filter Nat.Prime) ?_
    (fun p hp _ => ?_)).trans (hb i)
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨r.property.one_lt.le,
      (Finset.le_sup hr).trans hi⟩, r.property⟩
  · apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    refine (Complex.re_le_norm _).trans ?_
    simpa [norm_mul] using ((rows i).bounded j ⟨max p 1, by omega⟩)

theorem affineExtract : affineExtractStatement := by
  intro k q N rows K C χ t hN hmodel
  obtain ⟨σ, ξ, hσ, hσχ⟩ := constant_character_subsequence C χ
    (fun i j => (hmodel i j).1)
  obtain ⟨τ, ψ, h, hτ, hψper, hψb, hψlim, hlim⟩ :=
    extract_limits (rows ∘ σ) (χ ∘ σ) (t ∘ σ)
  let φ := σ ∘ τ
  let w (j : Fin k) : Phase := ofPrimeValues fun p =>
    if hp : p.Prime then unitDirection (h j (affinePrimePower ⟨p, hp⟩ 1)) else 1
  let u (j : Fin k) (n : Positive) := h j n * star (w j n.val : ℂ)
  refine ⟨φ, ξ, ψ, h, u, w, hσ.comp hτ, fun i => hσχ (τ i), hψper, hψb, hψlim, ?_⟩
  intro j
  have hmul : IsMultiplicative (h j) := by
    intro m n hc
    apply tendsto_nhds_unique (hlim j (m * n))
    exact ((hlim j m).mul (hlim j n)).congr fun i =>
      (untwisted_mul (rows (φ i)) (χ (φ i)) (t (φ i)) j m n hc).symm
  have hone : h j 1 = 1 := by
    apply tendsto_nhds_unique (hlim j 1)
    exact tendsto_const_nhds.congr fun i => (untwisted_one (rows (φ i)) (χ (φ i)) (t (φ i)) j).symm
  have hnorm (n : Positive) : ‖h j n‖ ≤ 1 :=
    le_of_tendsto' (hlim j n).norm (fun i => by
      simpa only [Function.comp_apply, untwisted_norm] using ((rows (σ (τ i))).bounded j n))
  let f (p : Nat.Primes) := (1 - (h j (affinePrimePower p 1)).re) / (p.val : ℝ)
  have hf : 0 ≤ f := fun p => div_nonneg (sub_nonneg.mpr
    ((Complex.re_le_norm _).trans (hnorm _))) (by positivity)
  have hfs : ∀ S : Finset Nat.Primes, ∑ p ∈ S, f p ≤ C :=
    prime_distance_sum (N ∘ φ) (rows ∘ φ) (χ ∘ φ) (t ∘ φ) (hN.comp (hσ.comp hτ).tendsto_atTop)
      C j (fun i => (hmodel (φ i) j).2.1) (h j) (hlim j)
  have hs := summable_of_sum_le hf hfs
  have hw (p : Nat.Primes) : w j p.val = unitDirection (h j (affinePrimePower p 1)) := by
    change ofPrimeValues (fun r => if hr : r.Prime then
      unitDirection (h j (affinePrimePower ⟨r, hr⟩ 1)) else 1) p.val = _
    rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property, dite_eq_left p.property]
    rfl
  have hu (p : Nat.Primes) : u j (affinePrimePower p 1) = (‖h j (affinePrimePower p 1)‖ : ℂ) := by
    have he : (affinePrimePower p 1).val = p.val := pow_one _
    simpa only [u, he, hw] using radial_direction (h j (affinePrimePower p 1))
  refine ⟨hlim j, hmul, hone, hnorm, hs.tsum_le_of_sum_le hfs, hs, hw, ?_, ?_,
    by simp [u, hone], fun n => by simpa [u, norm_mul] using hnorm n, fun _ => rfl, hu, ?_⟩
  · apply ((hs.mul_left (Real.pi ^ 2))).of_nonneg_of_le
    · intro p
      positivity
    · intro p
      change (Complex.arg (w j p.val : ℂ)) ^ 2 / (p.val : ℝ) ≤ Real.pi ^ 2 * f p
      rw [hw, show Real.pi ^ 2 * f p = (Real.pi ^ 2 *
        (1 - (h j (affinePrimePower p 1)).re)) / (p.val : ℝ) by unfold f; ring]
      exact div_le_div_of_nonneg_right (direction_arg_bound _ (hnorm _)) (by positivity)
  · intro m n hc
    change h j (m * n) * star (w j (m.val * n.val) : ℂ) = _
    rw [hmul m n hc, (w j).map_mul m.pos n.pos]
    simp only [Circle.coe_mul, star_mul, u]
    ring
  · apply hs.of_nonneg_of_le
    · intro p
      rw [hu, Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (hnorm _)) (by positivity)
    · intro p
      rw [hu, Complex.ofReal_re]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (Complex.re_le_norm _) _) (by positivity)

private theorem radial_deviation_le (u : Positive → ℂ) (h₀ : u 1 = 1)
    (hb : ∀ n, ‖u n‖ ≤ 1) (p : Nat.Primes)
    (hr : u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ)) (v : ℕ) :
    ‖u (affinePrimePower p v) - 1‖ ≤
    (if 1 ≤ v then 1 - (u (affinePrimePower p 1)).re else 0) +
    (if 2 ≤ v then 2 else 0) := by
  have hn : 0 ≤ 1 - (u (affinePrimePower p 1)).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb _))
  match v with
  | 0 => simp [show affinePrimePower p 0 = 1 from Subtype.ext (pow_zero _), h₀]
  | 1 =>
    have he : ‖u (affinePrimePower p 1) - 1‖ = 1 - (u (affinePrimePower p 1)).re := by
      conv_lhs => rw [hr]
      conv_rhs => rw [hr, Complex.ofReal_re]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hb _))]
      ring
    simp [he]
  | v + 2 =>
    simp only [show 1 ≤ v + 2 by omega, show 2 ≤ v + 2 by omega, ite_true]
    calc
      _ ≤ ‖u (affinePrimePower p (v + 2))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by simp only [norm_one]; linarith [hb (affinePrimePower p (v + 2))]

private theorem radial_measurable (u : Positive → ℂ) (p : Nat.Primes) :
    Measurable (fun z : ProfiniteInt =>
      ENNReal.ofReal ‖u (affinePrimePower p (valuation p z)) - 1‖) :=
  (measurable_of_countable (fun v : ℕ => ENNReal.ofReal ‖u (affinePrimePower p v) - 1‖)).comp
    (measurableValuation p)

private theorem radial_haar_bound (u : Positive → ℂ) (h₀ : u 1 = 1)
    (hb : ∀ n, ‖u n‖ ≤ 1) (p : Nat.Primes)
    (hr : u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ)) :
    (∫⁻ z, ENNReal.ofReal ‖u (affinePrimePower p (valuation p z)) - 1‖ ∂residueHaar) ≤
    ENNReal.ofReal (affineRadialCost u p) := by
  classical
  let A (d : ℕ) := {z : ProfiniteInt | residue (p.val ^ d) z = 0}
  let a := 1 - (u (affinePrimePower p 1)).re
  have ha : 0 ≤ a := sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb _))
  have hmeas (d : ℕ) : MeasurableSet (A d) :=
    ((OrdinaryV89.ProfiniteInt.isClopen_residue_fiber (p.val ^ d) 0).1).measurableSet
  have hmass (d : ℕ) : residueHaar (A d) = ((p.val : ℝ≥0∞) ^ d)⁻¹ := by
    let : NeZero (p.val ^ d) := ⟨pow_ne_zero _ p.property.ne_zero⟩
    simpa [A] using OrdinaryV89.ProfiniteInt.haar_residue_mass (p.val ^ d) 0
  have hmem (z : ProfiniteInt) (d : ℕ) (hd : d ≤ valuation p z) : z ∈ A d := by
    apply (leExtendedValuationIffResidueZero p z d).mp
    by_cases hz : z p = 0
    · rw [extendedValuationAtZero p z hz]
      exact le_top
    · rw [extendedValuationOfNonzero p z hz]
      exact_mod_cast hd
  let f := (A 1).indicator (fun _ => ENNReal.ofReal a)
  let g := (A 2).indicator (fun _ => (2 : ℝ≥0∞))
  calc
    _ ≤ ∫⁻ z, f z + g z ∂residueHaar := by
      apply lintegral_mono
      intro z
      apply (ENNReal.ofReal_le_ofReal (radial_deviation_le u h₀ hb p hr (valuation p z))).trans
      rw [ENNReal.ofReal_add (by split <;> positivity) (by split <;> positivity)]
      apply add_le_add
      · by_cases h : 1 ≤ valuation p z
        · simp [f, Set.indicator_of_mem (hmem z 1 h), h, a]
        · simp [h]
      · by_cases h : 2 ≤ valuation p z
        · simp [g, Set.indicator_of_mem (hmem z 2 h), h]
        · simp [h]
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator (hmeas 1))]
      change (∫⁻ z, f z ∂residueHaar) + (∫⁻ z, g z ∂residueHaar) = _
      simp only [f, g]
      rw [lintegral_indicator_const (hmeas 1), lintegral_indicator_const (hmeas 2),
        hmass, hmass, pow_one]
      have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
      rw [affineRadialCost, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_pow hp.le, ENNReal.ofReal_natCast]
      simp [div_eq_mul_inv, a]

private theorem radial_integer_bound (u : Positive → ℂ) (h₀ : u 1 = 1)
    (hb : ∀ n, ‖u n‖ ≤ 1) (p : Nat.Primes)
    (hr : u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ)) (M : Positive) :
    (∑ m ∈ Finset.range (M : ℕ), ‖u (affinePrimePower p ((m + 1).factorization p.val)) - 1‖) /
      (M.val : ℝ) ≤ affineRadialCost u p := by
  let a := 1 - (u (affinePrimePower p 1)).re
  have ha : 0 ≤ a := sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb _))
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hM : 0 < (M.val : ℝ) := by exact_mod_cast M.pos
  have hcount (d : ℕ) (c : ℝ) (hc : 0 ≤ c) :
      (∑ m ∈ Finset.range M.val, if d ≤ (m + 1).factorization p.val then c else 0) /
        (M.val : ℝ) ≤ c / (p.val : ℝ) ^ d := by
    have hd (m : ℕ) : d ≤ (m + 1).factorization p.val ↔ p.val ^ d ∣ m + 1 :=
      (p.property.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).symm
    simp_rw [hd,
      ← Finset.sum_filter, Finset.sum_const, Nat.card_multiples, nsmul_eq_mul]
    have hdiv : ((M.val / p.val ^ d : ℕ) : ℝ) ≤ (M.val : ℝ) / (p.val : ℝ) ^ d := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self M.val (p.val ^ d)
    calc
      _ ≤ ((M.val : ℝ) / (p.val : ℝ)^d * c) / (M.val : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hc) hM.le
      _ = _ := by field_simp
  calc
    _ ≤ (∑ m ∈ Finset.range M.val,
        ((if 1 ≤ (m + 1).factorization p.val then a else 0) +
        (if 2 ≤ (m + 1).factorization p.val then 2 else 0))) / (M.val : ℝ) := by
      apply div_le_div_of_nonneg_right _ hM.le
      exact Finset.sum_le_sum fun m _ => radial_deviation_le u h₀ hb p hr _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, add_div]
      exact add_le_add (by simpa [pow_one, a] using hcount 1 a ha) (hcount 2 2 zero_le_two)

theorem affineRadialTail : affineRadialTailStatement := by
  intro u h₀ hb hr hs
  have hn (p : Nat.Primes) : 0 ≤ affineRadialCost u p := by
    have ha := (Complex.re_le_norm (u (affinePrimePower p 1))).trans (hb _)
    unfold affineRadialCost
    positivity
  have hcost : Summable (affineRadialCost u) := by
    apply hs.add
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 2
    change Summable (fun p : {n : ℕ // n.Prime} => 2 / (p.val : ℝ)^2)
    simpa [div_eq_mul_inv, Function.comp_def] using h.subtype (fun n : ℕ => n.Prime)
  have hhaar (p : Nat.Primes) := radial_haar_bound u h₀ hb p (hr p)
  refine ⟨hcost, ?_, ?_, ?_⟩
  · let f (p : Nat.Primes) (z : ProfiniteInt) :=
      ENNReal.ofReal ‖u (affinePrimePower p (valuation p z)) - 1‖
    have hf (p : Nat.Primes) : Measurable (f p) := radial_measurable u p
    have hh : (∫⁻ z, ∑' p, f p z ∂residueHaar) ≠ ∞ := by
      rw [lintegral_tsum (fun p => (hf p).aemeasurable)]
      exact ne_top_of_le_ne_top hcost.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hhaar)
    filter_upwards [ae_lt_top (Measurable.tsum hf) hh] with z hz
    have hs' : Summable (fun p : Nat.Primes => ‖u (affinePrimePower p (valuation p z)) - 1‖) := by
      simpa [f, ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hz.ne
    refine ⟨hs', ?_⟩
    simpa using multipliable_one_add_of_summable hs'
  · intro Y
    rw [lintegral_tsum (fun p : {p : Nat.Primes // Y < p.val} =>
      (radial_measurable u p.val).aemeasurable)]
    exact ENNReal.tsum_le_tsum (fun p => hhaar p.val)
  · intro M Y S hS
    let T := S.subtype (fun p : Nat.Primes => Y < p.val)
    rw [Finset.sum_comm, Finset.sum_div]
    calc
      _ ≤ ∑ p ∈ S, affineRadialCost u p :=
        Finset.sum_le_sum fun p _ => radial_integer_bound u h₀ hb p (hr p) M
      _ = ∑ p ∈ T, affineRadialCost u p.val := by
        simpa only [T] using (Finset.sum_subtype_of_mem (f := affineRadialCost u) hS).symm
      _ ≤ _ := (hcost.subtype _).sum_le_tsum _ (fun p _ => hn p.val)

end
end ComplexShiftLimits
