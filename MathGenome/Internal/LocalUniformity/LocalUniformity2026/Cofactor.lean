import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Cofactor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bands
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dil
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TerminalData
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open Filter Finset
open scoped BigOperators

namespace LocalUniformity.Cofactor

open TerminalDataSpec CofactorSpec
open private dyadic_index_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.TerminalData

noncomputable section

private theorem mem_band₀ {t X p} (hp : p ∈ band t X 0) :
    p.Prime ∧ SpScaleSpec.L X ^ t.b₁ < (p : ℝ) ∧ (p : ℝ) ≤ SpScaleSpec.L X ^ t.B₁ :=
  (mem_completePrimeBand ..).mp (by simpa [band, SpecdefSpec.logPrimeBand] using hp)

private theorem mem_band₁ {t X p} (hp : p ∈ band t X 1) :
    p.Prime ∧ SpScaleSpec.L X ^ t.b₂ < (p : ℝ) ∧ (p : ℝ) ≤ SpScaleSpec.L X ^ t.B :=
  (mem_completePrimeBand ..).mp (by simpa [band, SpecdefSpec.logPrimeBand] using hp)

private theorem mem_drawBand {P : ℝ} {p : ℕ} (hp : p ∈ SpecdefSpec.dyadicPrimeBand P) :
    p.Prime ∧ (p : ℝ) ≤ 2 * P := (mem_primesUpTo ..).mp (mem_filter.mp hp).1

private theorem mem_segment {N n : ℕ} :
    n ∈ initialSegment N ↔ 0 < n ∧ n ≤ N := by
  simp [initialSegment, Nat.succ_le_iff]

private theorem mem_floorSegment {z : ℝ} {n : ℕ} :
    n ∈ initialSegment ⌊z⌋₊ ↔ 0 < n ∧ (n : ℝ) ≤ z := by
  rw [mem_segment]
  by_cases hn : n = 0
  · simp [hn]
  · rw [Nat.le_floor_iff' hn]

private theorem twistedKernel_mul {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (v : ℝ) {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    characterTwist χ v (p * m) / ((p * m : ℕ) : ℂ) =
      (characterTwist χ v p / (p : ℂ)) * (characterTwist χ v m / (m : ℂ)) := by
  simp only [characterTwist, characterSequence, archimedeanTwist, Nat.cast_mul, map_mul]
  rw [Real.log_mul (by exact_mod_cast hp.ne') (by exact_mod_cast hm.ne'), Complex.ofReal_add,
    mul_add, Complex.exp_add, div_mul_div_comm]
  ring

private theorem primeCofactor_expand {S I J : Finset ℕ} {a b K : ArithmeticSequence}
    (hS : ∀ p ∈ S, 0 < p) (hI : ∀ m ∈ I, 0 < m)
    (hJ : ∀ p ∈ S, ∀ m ∈ I, p * m ∈ J)
    (hK : ∀ p m : ℕ, 0 < p → 0 < m → K (p * m) = K p * K m) :
    (∑ p ∈ S, a p * K p) * (∑ m ∈ I, b m * K m) =
      ∑ n ∈ J, primeCofactorCoeff S I a b n * K n := by
  classical
  unfold primeCofactorCoeff
  conv_lhs =>
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  conv_rhs =>
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
  apply Finset.sum_bij (fun m _ => p * m)
  · intro m hm
    exact Finset.mem_filter.mpr ⟨hJ p hp m hm, dvd_mul_right _ _,
      by simpa [Nat.mul_div_cancel_left _ (hS p hp)] using hm⟩
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left (hS p hp) h
  · intro n hn
    obtain ⟨_, hd, hm⟩ := Finset.mem_filter.mp hn
    exact ⟨n / p, hm, Nat.mul_div_cancel' hd⟩
  · intro m hm
    rw [Nat.mul_div_cancel_left _ (hS p hp), hK p m (hS p hp) (hI m hm)]
    ring

private theorem drawWeight_bounds {t P ν} (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν)
    (Q n : ℕ) : 0 ≤ coprimeW₀ t P ν Q n ∧ coprimeW₀ t P ν Q n ≤ W₀ t P ν n := by
  classical
  have hw : ∀ ps ∈ Fintype.piFinset (fun _ : Fin t.sStar => SpecdefSpec.dyadicPrimeBand P),
      0 ≤ ∏ i, ν (ps i) := by
    intro ps hps
    exact Finset.prod_nonneg fun i _ => hν.1 _ (Fintype.mem_piFinset.mp hps i)
  simp only [coprimeW₀, W₀, SpecdefSpec.initialWeight, primeDrawWeight, weightedAverage, smul_eq_mul]
  constructor
  · exact Finset.sum_nonneg fun ps hp => mul_nonneg (hw ps hp) (by split <;> positivity)
  · apply Finset.sum_le_sum
    intro ps hp
    apply mul_le_mul_of_nonneg_left _ (hw ps hp)
    split_ifs <;> (simp_all; try positivity)

private theorem coprimeW₀_mul {t P ν Q p n}
    (hp : ∀ q ∈ SpecdefSpec.dyadicPrimeBand P, q.Coprime p) :
    coprimeW₀ t P ν Q (p * n) = coprimeW₀ t P ν Q n := by
  classical
  unfold coprimeW₀ weightedAverage
  apply Finset.sum_congr rfl
  intro ps hps
  have he : (∏ i, ps i).Coprime p :=
    Nat.coprime_prod_left_iff.mpr fun i _ => hp _ (Fintype.mem_piFinset.mp hps i)
  simp only [he.dvd_mul_left]

private theorem mass_nonneg (S : Finset ℕ) : 0 ≤ harmonicMass S := by
  unfold harmonicMass
  positivity

private theorem mass_mul_bandWeight (S : Finset ℕ) (n : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    harmonicMass S * bandWeight S n = ∑ p ∈ S, if p ∣ n then (1 : ℝ) else 0 := by
  classical
  by_cases he : S.Nonempty
  · have h := (harmonicMass_pos S he hS).ne'
    simp [bandWeight, h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp he, harmonicMass, bandWeight]

private theorem sum_blocks {t X j} (hS : ∀ p ∈ band t X j, p.Prime) (f : ℕ → ℂ) :
    ∑ k ∈ dyadicBlocks t X j, ∑ p ∈ blockBand t X j ((2 : ℝ) ^ k), f p =
      ∑ p ∈ band t X j, f p := by
  classical
  simp only [dyadicBlocks, blockBand]
  have he (k : ℕ) :
      ((band t X j).filter (fun p : ℕ => (2 : ℝ) ^ k < (p : ℝ) ∧
        (p : ℝ) ≤ 2 * (2 : ℝ) ^ k)) =
        (band t X j).filter (fun p => Nat.log 2 (p - 1) = k) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right fun hp => (dyadic_index_eq (hS p hp).two_le).symm
  simp_rw [he]
  exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) f

private theorem scaled_bounds {u z p m : ℝ} (hu : 0 < u) (hz : 0 < z)
    (hp : u < p) (hp' : p ≤ 2 * u) (hm : z / (8 * u) < m) (hm' : m ≤ 4 * z / u) :
    z / 8 < p * m ∧ p * m ≤ 8 * z := by
  have hmpos : 0 < m := (by positivity : 0 < z / (8 * u)).trans hm
  have hlo := (div_lt_iff₀ (by positivity : 0 < 8 * u)).mp hm
  have hhi := (le_div_iff₀ hu).mp hm'
  constructor
  · have := mul_lt_mul_of_pos_right hp hmpos
    linarith
  · have := mul_le_mul_of_nonneg_right hp' hmpos.le
    linarith

private theorem cofactorInterval_bounds {Y : ℝ} {d k₁ k₂ q m : ℕ}
    (hY : 0 < Y) (hd : 0 < d) (hq : (2 : ℝ) ^ k₂ < q ∧ (q : ℝ) ≤ 2 * (2 : ℝ) ^ k₂)
    (hm : m ∈ cofactorInterval (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d) :
    Y / ((d : ℝ) * (2 : ℝ) ^ k₁) / 8 < ((q * m : ℕ) : ℝ) ∧
      ((q * m : ℕ) : ℝ) ≤ 8 * (Y / ((d : ℝ) * (2 : ℝ) ^ k₁)) := by
  obtain ⟨_, hlo, hhi⟩ := TerminalData.mem_cofactorInterval _ _ _ |>.mp hm
  let u : ℝ := 2 ^ k₂
  let z : ℝ := Y / ((d : ℝ) * (2 : ℝ) ^ k₁)
  have hu : 0 < u := by dsimp [u]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hl : z / (8 * u) < (m : ℝ) := by
    convert hlo using 1
    dsimp [z, u, cofactorScale]
    ring
  have hh : (m : ℝ) ≤ 4 * z / u := by
    convert hhi using 1
    dsimp [z, u, cofactorScale]
    ring
  simpa only [Nat.cast_mul] using scaled_bounds hu hz hq.1 hq.2 hl hh

private theorem second_support {t X Y P ν d Q r a k₁ k₂ n}
    (hY : 0 < Y) (hd : 0 < d)
    (hn : secondCoeff t X Y P ν d Q r a k₁ k₂ n ≠ 0) :
    0 < n ∧ Y / ((d : ℝ) * (2 : ℝ) ^ k₁) / 8 < (n : ℝ) ∧
      (n : ℝ) ≤ 8 * (Y / ((d : ℝ) * (2 : ℝ) ^ k₁)) := by
  classical
  unfold secondCoeff primeCofactorCoeff at hn
  obtain ⟨q, hq, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  split at hterm
  next hv =>
    obtain ⟨hdiv, hm⟩ := hv
    have hprod := Nat.mul_div_cancel' hdiv
    have hq' := (Finset.mem_filter.mp hq).2
    have hm' := (TerminalData.mem_cofactorInterval ..).mp hm
    exact ⟨hprod ▸ Nat.mul_pos (mem_band₁ (Finset.mem_filter.mp hq).1).1.pos hm'.1,
      hprod ▸ cofactorInterval_bounds hY hd hq' hm⟩
  next => exact False.elim (hterm rfl)

private theorem second_expand {t X Y P ν d Q r a k₁ k₂}
    [NeZero Q] (χ : DirichletCharacter ℂ Q) (v : ℝ) (hY : 0 < Y) (hd : 0 < d) :
    primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v *
      cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d r χ v =
        ∑ n ∈ initialSegment ⌊8 * (Y / ((d : ℝ) * (2 : ℝ) ^ k₁))⌋₊,
          secondCoeff t X Y P ν d Q r a k₁ k₂ n * characterTwist χ (-v) n / (n : ℂ) := by
  unfold primePolynomial cofactorPolynomial
  simp_rw [mul_div_assoc, secondCoeff]
  have h := primeCofactor_expand
    (S := blockBand t X 1 ((2 : ℝ) ^ k₂))
    (I := cofactorInterval (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d)
    (a := a) (b := cofactorCoeff t P ν Q r) (K := fun n => characterTwist χ (-v) n / (n : ℂ))
    (J := initialSegment ⌊8 * (Y / ((d : ℝ) * (2 : ℝ) ^ k₁))⌋₊)
    (fun q hq => (mem_band₁ (Finset.mem_filter.mp hq).1).1.pos)
    (fun m hm => ((TerminalData.mem_cofactorInterval ..).mp hm).1)
    (fun q hq m hm => mem_floorSegment.mpr ⟨
      Nat.mul_pos (mem_band₁ (Finset.mem_filter.mp hq).1).1.pos
        ((TerminalData.mem_cofactorInterval ..).mp hm).1,
      (cofactorInterval_bounds hY hd (Finset.mem_filter.mp hq).2 hm).2⟩)
    (fun _ _ hp hm => twistedKernel_mul χ (-v) hp hm)
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  unfold cofactorCoeff
  ring

private theorem eventual_data {t : TerminalParameters} {X Y h P : ℕ → ℝ}
    {ν : ℕ → ℕ → ℝ} (ht : IsTerminalData atTop t X Y h P ν) :
    ∀ᶠ j in atTop, 1 < SpScaleSpec.L (X j) ∧ 0 < Y j ∧
      2 * P j < SpScaleSpec.L (X j) ^ t.b₁ ∧
      IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand (P j)) (ν j) := by
  obtain ⟨ha, ha', hb, hB₁, _, ⟨hb₂, hB⟩, hP, _⟩ := ht.2.2
  obtain ⟨E, _, hY⟩ := ht.2.1.2.1
  have hL := Real.tendsto_log_atTop.comp ht.2.1.1
  have hgap : 0 < t.b₁ - 1 / 10 := by linarith
  have hpow := (tendsto_rpow_atTop hgap).comp hL
  filter_upwards [hL.eventually_gt_atTop 2, ht.2.1.1.eventually_gt_atTop 0, hP, hY,
    hpow.eventually_gt_atTop 2]
    with j hL hX hP hY hpow
  change 2 < SpScaleSpec.L (X j) at hL
  have hL₁ : 1 < SpScaleSpec.L (X j) := by linarith
  have hL₀ : 0 < SpScaleSpec.L (X j) := by linarith
  have hYpos : 0 < Y j := (lt_of_lt_of_le (Real.rpow_pos_of_pos hL₀ _) hY.1
    |> (div_pos_iff_of_pos_right hX).mp)
  refine ⟨hL₁, hYpos, ?_, hP.2.2⟩
  change 2 < SpScaleSpec.L (X j) ^ (t.b₁ - 1 / 10) at hpow
  calc
    2 * P j ≤ 2 * SpScaleSpec.L (X j) ^ (1 / 10 : ℝ) := by gcongr; exact hP.2.1
    _ < SpScaleSpec.L (X j) ^ (t.b₁ - 1 / 10) *
          SpScaleSpec.L (X j) ^ (1 / 10 : ℝ) :=
      mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hL₀ _)
    _ = SpScaleSpec.L (X j) ^ t.b₁ := by rw [← Real.rpow_add hL₀]; ring_nf

private theorem bandCoprimeDraw {t X P p q j} (hL : 1 < SpScaleSpec.L X)
    (hgap : 2 * P < SpScaleSpec.L X ^ t.b₁) (hb : t.b₁ ≤ t.b₂)
    (hp : p ∈ band t X j) (hq : q ∈ SpecdefSpec.dyadicPrimeBand P) : q.Coprime p := by
  have hq' := mem_drawBand hq
  have hj : j = 0 ∨ j = 1 := by omega
  have hp' : p.Prime ∧ SpScaleSpec.L X ^ t.b₁ < (p : ℝ) := by
    rcases hj with rfl | rfl
    · exact ⟨(mem_band₀ hp).1, (mem_band₀ hp).2.1⟩
    · exact ⟨(mem_band₁ hp).1,
        (Real.rpow_le_rpow_of_exponent_le hL.le hb).trans_lt (mem_band₁ hp).2.1⟩
  exact (Nat.coprime_primes hq'.1 hp'.1).mpr (by
    intro he
    rw [he] at hq'
    linarith [hp'.2])

private theorem coeff_le_weight {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (n : ℕ) (c : ℂ) : ‖c * characterSequence χ n‖ ≤ ‖c‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

theorem second_majorant : secondMajorantStatement := by
  intro t X Y h P ν r a ht hr
  obtain ⟨_, _, _, hB₁, _, ⟨hb₂, _⟩, _, _⟩ := ht.2.2
  filter_upwards [eventual_data ht, hr] with j hj hr
  obtain ⟨hL, hY, hgap, hν⟩ := hj
  intro Q _ _ χ d hd _ k₁ _ k₂ _
  dsimp only
  refine ⟨fun v => second_expand χ v hY hd.1, ?_, ?_⟩
  · intro n
    apply (coeff_le_weight χ n _).trans
    unfold secondCoeff primeCofactorCoeff
    change _ ≤ harmonicMass (band t (X j) 1) * W₀ t (P j) (ν j) n *
      bandWeight (band t (X j) 1) n
    rw [mul_comm (harmonicMass _), mul_assoc,
      mass_mul_bandWeight _ _ (fun p hp => (mem_band₁ hp).1), Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    classical
    have hW := drawWeight_bounds (t := t) hν Q n
    have hnorm (q : ℕ) (hq : q ∈ blockBand t (X j) 1 ((2 : ℝ) ^ k₂)) :
        ‖if q ∣ n ∧ n / q ∈ cofactorInterval
            (cofactorScale (Y j) ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d then
          a j q * cofactorCoeff t (P j) (ν j) Q (r j) (n / q) else 0‖ ≤
            W₀ t (P j) (ν j) n * (if q ∣ n then 1 else 0) := by
      obtain ⟨hqb, _⟩ := Finset.mem_filter.mp hq
      have hqp := mem_band₁ hqb
      have ha := (hr.2 q hqp.1 (hqp.2.2.trans
        (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)))).1
      split_ifs with he hdv hdv
      · have hm := ((TerminalData.mem_cofactorInterval ..).mp he.2).1
        have hc : coprimeW₀ t (P j) (ν j) Q (n / q) = coprimeW₀ t (P j) (ν j) Q n := by
          rw [← coprimeW₀_mul (n := n / q)
            (fun p hp => bandCoprimeDraw hL hgap (hB₁.le.trans hb₂.le) hqb hp),
            Nat.mul_div_cancel' he.1]
        rw [cofactorCoeff, hc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hW.1, mul_one, ← mul_assoc]
        exact (mul_le_of_le_one_left hW.1
          ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (hr.1 _ hm))).trans hW.2
      · exact False.elim (hdv he.1)
      · simp [hW.1.trans hW.2]
      · simp
    refine (Finset.sum_le_sum hnorm).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) ?_)
    intro q _ _
    exact mul_nonneg (hW.1.trans hW.2) (by split <;> norm_num)
  · intro n hn
    have hs := second_support hY hd.1 (left_ne_zero_of_mul hn)
    exact ⟨hs.2.1.le, hs.2.2⟩

private theorem upper_pair {Y : ℝ} {d k p m : ℕ}
    (hp : (p : ℝ) ≤ 2 * (2 : ℝ) ^ k)
    (hm : m ∈ initialSegment ⌊8 * (Y / ((d : ℝ) * (2 : ℝ) ^ k))⌋₊) :
    ((p * m : ℕ) : ℝ) ≤ 16 * (Y / (d : ℝ)) := by
  obtain ⟨hm₀, hm₁⟩ := mem_floorSegment.mp hm
  calc
    ((p * m : ℕ) : ℝ) = (p : ℝ) * (m : ℝ) := Nat.cast_mul .. 
    _ ≤ (2 * (2 : ℝ) ^ k) * (8 * (Y / ((d : ℝ) * (2 : ℝ) ^ k))) := by gcongr
    _ = _ := by field_simp; ring

private theorem blockPair_expand {t X Y P ν d Q r a k₁ k₂}
    [NeZero Q] (χ : DirichletCharacter ℂ Q) (v : ℝ) (hY : 0 < Y) (hd : 0 < d) :
    primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
      primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v *
      cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d r χ v =
        ∑ n ∈ initialSegment ⌊16 * (Y / (d : ℝ))⌋₊,
          blockPairCoeff t X Y P ν d Q r a k₁ k₂ n * characterTwist χ (-v) n / (n : ℂ) := by
  rw [mul_assoc, second_expand χ v hY hd]
  unfold primePolynomial blockPairCoeff
  -- Fix the association of the cutoff before invoking the convolution identity.
  have hcut : 8 * Y / ((d : ℝ) * (2 : ℝ) ^ k₁) =
      8 * (Y / ((d : ℝ) * (2 : ℝ) ^ k₁)) := by ring
  simp_rw [hcut, mul_div_assoc]
  exact primeCofactor_expand
    (fun p hp => (mem_band₀ (Finset.mem_filter.mp hp).1).1.pos)
    (fun _ hm => (mem_floorSegment.mp hm).1)
    (fun p hp m hm => mem_floorSegment.mpr ⟨
      Nat.mul_pos (mem_band₀ (Finset.mem_filter.mp hp).1).1.pos (mem_floorSegment.mp hm).1,
      upper_pair (Finset.mem_filter.mp hp).2.2 hm⟩)
    (fun _ _ hp hm => twistedKernel_mul χ (-v) hp hm)

private theorem pair_support {t X Y P ν d Q r a k₁ k₂ n}
    (hY : 0 < Y) (hd : 0 < d) (hn : blockPairCoeff t X Y P ν d Q r a k₁ k₂ n ≠ 0) :
    (n : ℝ) ∈ Set.Icc (Y / (d : ℝ) / 8) (16 * (Y / (d : ℝ))) := by
  classical
  unfold blockPairCoeff primeCofactorCoeff at hn
  obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  split at hterm
  next hv =>
    obtain ⟨hdiv, hm⟩ := hv
    have hs := second_support hY hd (right_ne_zero_of_mul hterm)
    have hprod := Nat.mul_div_cancel' hdiv
    have hp' := (Finset.mem_filter.mp hp).2
    have hu : 0 < (2 : ℝ) ^ k₁ := by positivity
    have hlow := (div_lt_iff₀ hu).mp
      (show Y / (d : ℝ) / 8 / ((2 : ℝ) ^ k₁) < (↑(n / p) : ℝ) by
        convert hs.2.1 using 1
        ring)
    have hup := upper_pair hp'.2 (show n / p ∈
        initialSegment ⌊8 * (Y / ((d : ℝ) * (2 : ℝ) ^ k₁))⌋₊ by
          convert hm using 2
          ring)
    rw [← hprod]
    refine ⟨?_, hup⟩
    push_cast
    exact hlow.le.trans (by simpa [mul_comm] using
      mul_le_mul_of_nonneg_right hp'.1.le (by positivity : 0 ≤ (↑(n / p) : ℝ)))
  next => exact False.elim (hterm rfl)

private abbrev keepsPair (Y : ℝ) (d k₁ k₂ n p q : ℕ) : Prop :=
  (p ∣ n ∧ n / p ∈ initialSegment ⌊8 * Y / ((d : ℝ) * (2 : ℝ) ^ k₁)⌋₊) ∧
  (q ∣ n / p ∧ n / p / q ∈
    cofactorInterval (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d)

private theorem pair_formula {t X Y P ν d Q r a k₁ k₂ n}
    (hDil : IsRemainder t X r a)
    (hCap : ∀ j p, p ∈ band t X j → (p : ℝ) ≤ Real.log X ^ (t.B + 1))
    (hCop : ∀ j p, p ∈ band t X j →
      ∀ q ∈ SpecdefSpec.dyadicPrimeBand P, q.Coprime p) :
    blockPairCoeff t X Y P ν d Q r a k₁ k₂ n =
      ∑ p ∈ blockBand t X 0 ((2 : ℝ) ^ k₁), ∑ q ∈ blockBand t X 1 ((2 : ℝ) ^ k₂),
        if keepsPair Y d k₁ k₂ n p q then cofactorCoeff t P ν Q r n else 0 := by
  classical
  unfold blockPairCoeff secondCoeff primeCofactorCoeff
  apply Finset.sum_congr rfl
  intro p hp
  have hpB := (Finset.mem_filter.mp hp).1
  by_cases h₁ : p ∣ n ∧ n / p ∈ initialSegment ⌊8 * Y / ((d : ℝ) * (2 : ℝ) ^ k₁)⌋₊
  · simp only [h₁, ite_true, keepsPair, true_and, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqB := (Finset.mem_filter.mp hq).1
    by_cases h₂ : q ∣ n / p ∧ n / p / q ∈
        cofactorInterval (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d
    · rw [ite_eq_left h₂, ite_eq_left h₂]
      have hn₁ := (mem_floorSegment.mp h₁.2).1
      have hn₂ := ((TerminalData.mem_cofactorInterval ..).mp h₂.2).1
      have hr₁ : r n = a p * r (n / p) := by
        rw [← (hDil.2 p (mem_band₀ hpB).1 (hCap 0 p hpB)).2 _ hn₁,
          Nat.mul_div_cancel' h₁.1]
      have hr₂ : r (n / p) = a q * r (n / p / q) := by
        rw [← (hDil.2 q (mem_band₁ hqB).1 (hCap 1 q hqB)).2 _ hn₂,
          Nat.mul_div_cancel' h₂.1]
      have hw₁ := coprimeW₀_mul (t := t) (ν := ν) (Q := Q) (n := n / p) (hCop 0 p hpB)
      have hw₂ := coprimeW₀_mul (t := t) (ν := ν) (Q := Q) (n := n / p / q) (hCop 1 q hqB)
      rw [Nat.mul_div_cancel' h₁.1] at hw₁
      rw [Nat.mul_div_cancel' h₂.1] at hw₂
      simp only [cofactorCoeff, hw₁, hw₂]
      rw [hr₁, hr₂, mul_assoc, mul_assoc]
    · simp [h₂]
  · simp [h₁, keepsPair]

private theorem keepsPair_dvd {Y d k₁ k₂ n p q} (h : keepsPair Y d k₁ k₂ n p q) :
    p ∣ n ∧ q ∣ n := ⟨h.1.1, (dvd_mul_of_dvd_right h.2.1 p).trans
      (dvd_of_eq (Nat.mul_div_cancel' h.1.1))⟩

private theorem keepsPair_of_central {Y : ℝ} {d k₁ k₂ n p q : ℕ}
    (hY : 0 < Y) (hd : 0 < d) (hn : (n : ℝ) ∈ Set.Icc (Y / (d : ℝ)) (3 * (Y / (d : ℝ))))
    (hp : (2 : ℝ) ^ k₁ < p ∧ (p : ℝ) ≤ 2 * (2 : ℝ) ^ k₁)
    (hq : (2 : ℝ) ^ k₂ < q ∧ (q : ℝ) ≤ 2 * (2 : ℝ) ^ k₂)
    (hc : q.Coprime p) (hpD : p ∣ n) (hqD : q ∣ n) : keepsPair Y d k₁ k₂ n p q := by
  have hu₁ : 0 < (2 : ℝ) ^ k₁ := by positivity
  have hu₂ : 0 < (2 : ℝ) ^ k₂ := by positivity
  have hdc : 0 < (d : ℝ) := by positivity
  have hYd : 0 < Y / (d : ℝ) := by positivity
  have hn' : 0 < n := by exact_mod_cast hYd.trans_le hn.1
  have hqD' : q ∣ n / p := hc.dvd_mul_left.mp (by rwa [Nat.mul_div_cancel' hpD])
  have hn₁ : 0 < n / p := by
    have h := Nat.mul_div_cancel' hpD
    by_contra! hbad
    simp only [Nat.le_zero.mp hbad, mul_zero] at h
    omega
  have hn₂ : 0 < n / p / q := by
    have h := Nat.mul_div_cancel' hqD'
    by_contra! hbad
    simp only [Nat.le_zero.mp hbad, mul_zero] at h
    omega
  have he₁ : (p : ℝ) * (↑(n / p) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hpD
  have he₂ : (q : ℝ) * (↑(n / p / q) : ℝ) = (↑(n / p) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hqD'
  refine ⟨⟨hpD, mem_floorSegment.mpr ⟨hn₁, ?_⟩⟩,
    ⟨hqD', (TerminalData.mem_cofactorInterval ..).mpr ⟨hn₂, ?_, ?_⟩⟩⟩
  · rw [le_div_iff₀ (mul_pos hdc hu₁)]
    have hupper := (le_div_iff₀ hdc).mp
      (show (n : ℝ) / 3 ≤ Y / (d : ℝ) by linarith [hn.2])
    have h₃ := mul_le_mul_of_nonneg_right hp.1.le (by positivity : 0 ≤ (↑(n / p) : ℝ))
    nlinarith [mul_le_mul_of_nonneg_left h₃ hdc.le, mul_pos hY (by norm_num : 0 < (5 : ℝ))]
  · change Y / (((2 : ℝ) ^ k₁) * ((2 : ℝ) ^ k₂)) / (8 * (d : ℝ)) < _
    rw [div_div, div_lt_iff₀ (by positivity)]
    have hl := (div_le_iff₀ hdc).mp (show Y / (d : ℝ) ≤ (n : ℝ) from hn.1)
    have h₁ := mul_le_mul_of_nonneg_right hp.2 (by positivity : 0 ≤ (↑(n / p) : ℝ))
    have h₂ := mul_le_mul_of_nonneg_right hq.2 (by positivity : 0 ≤ (↑(n / p / q) : ℝ))
    rw [he₁] at h₁
    rw [← he₂] at h₁
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
    have h₄ := mul_le_mul_of_nonneg_right h₃ hdc.le
    nlinarith
  · change _ ≤ 4 * (Y / (((2 : ℝ) ^ k₁) * ((2 : ℝ) ^ k₂))) / (d : ℝ)
    rw [← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    have hu := (le_div_iff₀ hdc).mp (show (n : ℝ) / 3 ≤ Y / (d : ℝ) by linarith [hn.2])
    have h₁ := mul_le_mul_of_nonneg_right hp.1.le (by positivity : 0 ≤ (↑(n / p) : ℝ))
    have h₂ := mul_le_mul_of_nonneg_right hq.1.le (by positivity : 0 ≤ (↑(n / p / q) : ℝ))
    rw [he₁] at h₁
    rw [← he₂] at h₁
    have h₃ := (mul_le_mul_of_nonneg_left h₂ hu₁.le).trans h₁
    have h₄ := mul_le_mul_of_nonneg_right h₃ hdc.le
    nlinarith

private def pairCount (t : TerminalParameters) (X : ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
    ∑ p ∈ blockBand t X 0 ((2 : ℝ) ^ k₁), ∑ q ∈ blockBand t X 1 ((2 : ℝ) ^ k₂),
      f k₁ k₂ p q

private theorem pairCount_plain (t : TerminalParameters) (X : ℝ) (n : ℕ) :
    pairCount t X (fun _ _ p q => (if p ∣ n then 1 else 0) * (if q ∣ n then 1 else 0)) =
      (∑ p ∈ band t X 0, if p ∣ n then (1 : ℝ) else 0) *
      (∑ q ∈ band t X 1, if q ∣ n then (1 : ℝ) else 0) := by
  -- The dyadic blocks partition each prime band.
  unfold pairCount
  have partition {j} (hj : ∀ p ∈ band t X j, p.Prime) :
      ∑ k ∈ dyadicBlocks t X j, ∑ p ∈ blockBand t X j ((2 : ℝ) ^ k),
        (if p ∣ n then (1 : ℝ) else 0) = ∑ p ∈ band t X j, if p ∣ n then 1 else 0 := by
    exact_mod_cast sum_blocks hj (fun p => if p ∣ n then 1 else 0)
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, partition (fun _ hp => (mem_band₁ hp).1),
    ← Finset.sum_mul, partition (fun _ hp => (mem_band₀ hp).1)]

theorem recombination : recombinationStatement := by
  intro t X Y h P ν r a ht hr
  obtain ⟨_, _, _, hB₁, _, ⟨hb₂, hB⟩, _, _⟩ := ht.2.2
  filter_upwards [eventual_data ht, hr] with j hj hr
  obtain ⟨hL, hY, hgap, hν⟩ := hj
  intro Q _ _ χ d hd _
  dsimp only
  have hCap : ∀ i p, p ∈ band t (X j) i → (p : ℝ) ≤ Real.log (X j) ^ (t.B + 1) := by
    intro i p hp
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact (mem_band₀ hp).2.2.trans (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith))
    · exact (mem_band₁ hp).2.2.trans (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith))
  have hCop : ∀ i p, p ∈ band t (X j) i →
      ∀ q ∈ SpecdefSpec.dyadicPrimeBand (P j), q.Coprime p :=
    fun _ _ hp _ hq => bandCoprimeDraw hL hgap (hB₁.le.trans hb₂.le) hp hq
  have hcount (n : ℕ) :
      recombinedCoeff t (X j) (Y j) (P j) (ν j) d Q (r j) (a j) n =
        cofactorCoeff t (P j) (ν j) Q (r j) n *
          (((mass t (X j) 0 * mass t (X j) 1)⁻¹ *
            pairCount t (X j) (fun k₁ k₂ p q => if keepsPair (Y j) d k₁ k₂ n p q then 1 else 0) : ℝ) : ℂ) := by
    unfold recombinedCoeff pairCount
    push_cast
    simp_rw [pair_formula hr hCap hCop, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    split <;> (try simp_all) <;> ring
  have hplain (n : ℕ) :
      (mass t (X j) 0 * mass t (X j) 1)⁻¹ *
        pairCount t (X j) (fun _ _ p q => (if p ∣ n then 1 else 0) * (if q ∣ n then 1 else 0)) =
        bandMark t (X j) 1 n * bandMark t (X j) 0 n := by
    rw [pairCount_plain]
    simp only [mass, bandMark, bandWeight, mul_inv_rev]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    unfold recombinedCoeff
    simp_rw [blockPair_expand χ v hY hd.1, div_eq_mul_inv]
    conv_rhs =>
      simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    conv_lhs =>
      enter [2, k₁]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Finset.sum_mul, mul_assoc]
  · intro n hn
    have he : pairCount t (X j) (fun k₁ k₂ p q => if keepsPair (Y j) d k₁ k₂ n p q then 1 else 0) =
        pairCount t (X j) (fun _ _ p q => (if p ∣ n then 1 else 0) * (if q ∣ n then 1 else 0)) := by
      unfold pairCount
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      rename_i k₁ hk₁ k₂ hk₂ p hp q hq
      have hpb := mem_band₀ (Finset.mem_filter.mp hp).1
      have hqb := mem_band₁ (Finset.mem_filter.mp hq).1
      have hpq : q.Coprime p := (Nat.coprime_primes hqb.1 hpb.1).mpr (by
        intro he
        rw [he] at hqb
        exact (not_lt_of_ge (hpb.2.2.trans (Real.rpow_le_rpow_of_exponent_le hL.le hb₂.le))) hqb.2.1)
      have hiff : keepsPair (Y j) d k₁ k₂ n p q ↔ p ∣ n ∧ q ∣ n :=
        ⟨keepsPair_dvd, fun ⟨hpD, hqD⟩ => keepsPair_of_central hY hd.1 hn
          (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq hpD hqD⟩
      dsimp only
      by_cases hpD : p ∣ n <;> by_cases hqD : q ∣ n <;> simp [hiff, hpD, hqD]
    rw [hcount, he, hplain]
    unfold cofactorCoeff coprimeW
    push_cast
    ring
  · intro n
    have hM : 0 ≤ (mass t (X j) 0 * mass t (X j) 1)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (mass_nonneg _) (mass_nonneg _))
    have hle : pairCount t (X j) (fun k₁ k₂ p q => if keepsPair (Y j) d k₁ k₂ n p q then 1 else 0)
        ≤ pairCount t (X j) (fun _ _ p q => (if p ∣ n then 1 else 0) * (if q ∣ n then 1 else 0)) := by
      unfold pairCount
      repeat' (apply Finset.sum_le_sum; intro _ _)
      dsimp only
      split
      next he => simp [(keepsPair_dvd he).1, (keepsPair_dvd he).2]
      next =>
        exact mul_nonneg (by split <;> norm_num) (by split <;> norm_num)
    have hnon : 0 ≤ pairCount t (X j)
        (fun k₁ k₂ p q => if keepsPair (Y j) d k₁ k₂ n p q then 1 else 0) := by
      unfold pairCount
      repeat' (apply Finset.sum_nonneg; intro _ _)
      dsimp only
      split <;> norm_num
    have hmark := mul_le_mul_of_nonneg_left hle hM
    rw [hplain] at hmark
    have hW := drawWeight_bounds (t := t) hν Q n
    have hfactor := mul_nonneg hM hnon
    have hmark₀ := hfactor.trans hmark
    by_cases hn : n = 0
    · have hz : recombinedCoeff t (X j) (Y j) (P j) (ν j) d Q (r j) (a j) n = 0 := by
        unfold recombinedCoeff
        apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro k₁ _
        apply Finset.sum_eq_zero
        intro k₂ _
        by_contra hne
        have hl := (pair_support hY hd.1 hne).1
        rw [hn, Nat.cast_zero] at hl
        have hdpos := hd.1
        exact (not_le_of_gt (by positivity : 0 < Y j / (d : ℝ) / 8)) hl
      simpa [hz, W, W₀, mul_assoc, SpecdefSpec.terminalWeight, SpecdefSpec.intermediateWeight,
        SpecdefSpec.logPrimeBandWeight, bandMark, band] using mul_nonneg (hW.1.trans hW.2) hmark₀
    · apply (coeff_le_weight χ n _).trans
      rw [hcount, cofactorCoeff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hW.1, abs_of_nonneg hfactor]
      have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hr.1 n (Nat.pos_of_ne_zero hn)) hW.1)
        hmark hfactor (mul_nonneg zero_le_one hW.1)
      simp only [one_mul] at hh
      refine hh.trans ?_
      have hf := mul_le_mul_of_nonneg_right hW.2 hmark₀
      simpa [W, W₀, SpecdefSpec.terminalWeight, SpecdefSpec.intermediateWeight,
        SpecdefSpec.logPrimeBandWeight, bandMark, band, mul_assoc] using hf
  · intro n hn
    have h := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
    obtain ⟨k₁, _, hk₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨k₂, _, hk₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk₁
    exact pair_support hY hd.1 hk₂

private theorem prefix_eq_range (f : ArithmeticSequence) (g : ℕ → ℂ)
    (hg : ∀ n, 0 < n → g n = f n) (h0 : g 0 = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), g i = ∑ i ∈ initialSegment n, f i := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1), h0, zero_add]
  rw [Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_congr rfl fun i hi => hg i (by have := (Finset.mem_Icc.mp hi).1; omega)

private theorem reciprocal_sum_bound (f : ArithmeticSequence) (z w B : ℝ)
    (hz : 0 < z) (hw : z ≤ w) (hB : 0 ≤ B)
    (hprefix : ∀ y ∈ Set.Icc z w, ‖∑ n ∈ initialSegment ⌊y⌋₊, f n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, f n / (n : ℂ)‖ ≤ 2 * B / z := by
  let lo := ⌊z⌋₊
  let hi := ⌊w⌋₊
  change ‖∑ n ∈ Finset.Ioc lo hi, f n / (n : ℂ)‖ ≤ _
  by_cases h : lo < hi
  · let g : ℕ → ℂ := fun n => if n = 0 then 0 else f n
    let u : ℕ → ℝ := fun n => (n : ℝ)⁻¹
    let G : ℕ → ℂ := fun n => ∑ i ∈ Finset.range (n + 1), g i
    have hG (n : ℕ) (hn : lo ≤ n) (hn' : n ≤ hi) : ‖G n‖ ≤ B := by
      dsimp only [G]
      rw [prefix_eq_range f g (fun _ hm => ite_eq_right hm.ne') (by simp [g])]
      by_cases he : n = lo
      · subst n
        exact hprefix z ⟨le_rfl, hw⟩
      · have hzn : z ≤ (n : ℝ) := by
          have h₁ := Nat.lt_floor_add_one z
          have h₂ : lo + 1 ≤ n := by omega
          exact h₁.le.trans (by exact_mod_cast h₂)
        have hwn : (n : ℝ) ≤ w :=
          (show (n : ℝ) ≤ (hi : ℝ) by exact_mod_cast hn').trans (Nat.floor_le (hz.le.trans hw))
        simpa using hprefix (n : ℝ) ⟨hzn, hwn⟩
    have he :
        ∑ n ∈ Finset.Ioc lo hi, f n / (n : ℂ) =
          ∑ n ∈ Finset.Ioc lo hi, u n • g n := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
      simp [u, g, hn', Complex.real_smul, div_eq_mul_inv, mul_comm]
    rw [he, Finset.sum_Ioc_by_parts u g h]
    change ‖u hi • G hi - u (lo + 1) • G lo -
      ∑ i ∈ Finset.Ioc lo (hi - 1), (u (i + 1) - u i) • G i‖ ≤ _
    have hu (i : ℕ) : 0 ≤ u i := by dsimp [u]; positivity
    have hanti {i k : ℕ} (hik : i ≤ k) (hi : 0 < i) : u k ≤ u i :=
      inv_anti₀ (by exact_mod_cast hi) (by exact_mod_cast hik)
    have htop : ‖u hi • G hi‖ ≤ u hi * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu _)]
      exact mul_le_mul_of_nonneg_left (hG hi h.le le_rfl) (hu _)
    have hbot : ‖u (lo + 1) • G lo‖ ≤ u (lo + 1) * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu _)]
      exact mul_le_mul_of_nonneg_left (hG lo le_rfl h.le) (hu _)
    have htel : ∑ i ∈ Finset.Ioc lo (hi - 1), (u i - u (i + 1)) = u (lo + 1) - u hi := by
      rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ hi)]
      have hh := Finset.sum_Ico_sub u (show lo + 1 ≤ hi by omega)
      rw [Finset.sum_sub_distrib] at hh ⊢
      linarith
    have hsum : ‖∑ i ∈ Finset.Ioc lo (hi - 1), (u (i + 1) - u i) • G i‖ ≤
        (u (lo + 1) - u hi) * B := by
      rw [← htel, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i hi'
      obtain ⟨hil, hih⟩ := Finset.mem_Ioc.mp hi'
      have hd := sub_nonneg.mpr (hanti (Nat.le_succ _) (by omega : 0 < i))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hd)), neg_sub]
      exact mul_le_mul_of_nonneg_left (hG i hil.le (by omega)) hd
    calc
      _ ≤ (u hi * B + u (lo + 1) * B) + (u (lo + 1) - u hi) * B :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add htop hbot)) hsum)
      _ = (2 * B) * u (lo + 1) := by ring
      _ ≤ 2 * B / z := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [u]
        exact inv_anti₀ hz (by simpa [lo] using (Nat.lt_floor_add_one z).le)
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity

private theorem archimedean_norm (v : ℝ) (n : ℕ) : ‖archimedeanTwist v n‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring_nf
  exact Real.exp_zero

private theorem twist_norm {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (v : ℝ) (n : ℕ) :
    ‖characterTwist χ v n‖ ≤ 1 := by
  rw [characterTwist, norm_mul, archimedean_norm, mul_one]
  exact χ.norm_le_one _

private theorem cofactor_reindex {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    {r a : ArithmeticSequence} {R Z v : ℝ} {d e : ℕ}
    (hd : 0 < d) (he : 0 < e)
    (hDil : DilSpec.ExactPrimeDilations R r a)
    (hSmooth : ∀ p : ℕ, p.Prime → p ∣ e → (p : ℝ) ≤ R) :
    (∑ m ∈ (cofactorInterval Z d).filter (e ∣ ·),
        (e : ℂ) * (r m * characterTwist χ (-v) m / (m : ℂ))) =
      (DilSpec.dilationCoefficient a e * characterTwist χ (-v) e) *
      ∑ n ∈ Finset.Ioc ⌊Z / (8 * (d : ℝ) * (e : ℝ))⌋₊ ⌊4 * Z / ((d : ℝ) * (e : ℝ))⌋₊,
        r n * characterTwist χ (-v) n / (n : ℂ) := by
  have hdc : 0 < (d : ℝ) := by positivity
  have hec : 0 < (e : ℝ) := by positivity
  have hmem (n : ℕ) : n ∈ Finset.Ioc ⌊Z / (8 * (d : ℝ) * (e : ℝ))⌋₊
        ⌊4 * Z / ((d : ℝ) * (e : ℝ))⌋₊ ↔ e * n ∈ cofactorInterval Z d := by
    rw [Finset.mem_Ioc, TerminalData.mem_cofactorInterval]
    constructor
    · intro ⟨hlo, hhi⟩
      have hn : 0 < n := by omega
      refine ⟨Nat.mul_pos he hn, ?_, ?_⟩
      · have hh := (div_lt_iff₀ hec).mp
          (show Z / (8 * (d : ℝ)) / (e : ℝ) < (n : ℝ) by
            rw [div_div]
            exact Nat.lt_of_floor_lt hlo)
        simpa [Nat.cast_mul, mul_comm] using hh
      · have hh := (Nat.le_floor_iff' hn.ne').mp hhi
        rw [← div_div, le_div_iff₀ hec] at hh
        simpa [Nat.cast_mul, mul_comm] using hh
    · rintro ⟨hm, hlo, hhi⟩
      have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      refine ⟨(Nat.floor_lt' hn.ne').mpr ?_, (Nat.le_floor_iff' hn.ne').mpr ?_⟩
      · rw [← div_div, div_lt_iff₀ hec]
        simpa [Nat.cast_mul, mul_comm] using hlo
      · rw [← div_div, le_div_iff₀ hec]
        simpa [Nat.cast_mul, mul_comm] using hhi
  symm
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun n _ => e * n)
  · intro n hn
    exact Finset.mem_filter.mpr ⟨(hmem n).mp hn, dvd_mul_right _ _⟩
  · intro n _ m _ hh
    exact Nat.eq_of_mul_eq_mul_left he hh
  · intro m hm
    obtain ⟨hm, hdiv⟩ := Finset.mem_filter.mp hm
    exact ⟨m / e, (hmem _).mpr (by rwa [Nat.mul_div_cancel' hdiv]), Nat.mul_div_cancel' hdiv⟩
  · intro n hn
    have hn' : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have h := Dil.dilationOfProduct R r a e hDil he hSmooth
    rw [h.2 _ hn']
    simp only [mul_div_assoc]
    rw [twistedKernel_mul χ (-v) he hn']
    have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    field_simp

private theorem cofactor_bound_at_scale {t : TerminalParameters} {P Z X κ K v D : ℝ}
    {ν : ℕ → ℝ} {r a : ArithmeticSequence} {Q d : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (hZ : 0 < Z) (hd : 0 < d)
    (hL : 0 < Real.log X) (hK : 0 < K)
    (hχ : (Q : ℝ) ≤ Real.log X ^ t.C) (hv : |v| ≤ X ^ t.A)
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν)
    (hDil : IsRemainder t X r a)
    (hLong : DilSpec.LongTwistBound t.A t.C D κ K X r)
    (hCap : ∀ p ∈ SpecdefSpec.dyadicPrimeBand P, (p : ℝ) ≤ Real.log X ^ (t.B + 1))
    (hEnds : ∀ ps ∈ Fintype.piFinset (fun _ : Fin t.sStar => SpecdefSpec.dyadicPrimeBand P),
      let e : ℝ := ((∏ i, ps i : ℕ) : ℝ)
      X * Real.log X ^ (-D) ≤ Z / (8 * (d : ℝ) * e) ∧
        4 * Z / ((d : ℝ) * e) ≤ X * Real.log X ^ D) :
    ‖cofactorPolynomial t P ν Z d r χ v‖ ≤ (64 * K) * Real.log X ^ (-κ) := by
  classical
  let S := Fintype.piFinset (fun _ : Fin t.sStar => SpecdefSpec.dyadicPrimeBand P)
  let w : (Fin t.sStar → ℕ) → ℝ := fun ps => ∏ i, ν (ps i)
  let E : (Fin t.sStar → ℕ) → ℕ := fun ps => ∏ i, ps i
  let F : ℕ → ℂ := fun m => r m * characterTwist χ (-v) m / (m : ℂ)
  let T : (Fin t.sStar → ℕ) → ℂ := fun ps =>
    ∑ m ∈ cofactorInterval Z d,
      if E ps ∣ m ∧ (E ps).Coprime Q then (E ps : ℂ) * F m else 0
  have hT : cofactorPolynomial t P ν Z d r χ v = ∑ ps ∈ S, (w ps : ℂ) * T ps := by
    unfold cofactorPolynomial coprimeW₀ weightedAverage
    simp only [smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [T, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ps _
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [E, F, w]
    split <;> simp_all <;> ring
  rw [hT]
  have hwt : ∑ ps ∈ S, w ps = 1 := by
    dsimp only [S, w]
    rw [Finset.sum_prod_piFinset]
    simp [hν.2]
  have hw (ps : Fin t.sStar → ℕ) (hps : ps ∈ S) : 0 ≤ w ps :=
    Finset.prod_nonneg fun i _ => hν.1 _ (Fintype.mem_piFinset.mp hps i)
  have hB (ps : Fin t.sStar → ℕ) (hps : ps ∈ S) : ‖T ps‖ ≤ (64 * K) * Real.log X ^ (-κ) := by
    let e := E ps
    have he : 0 < e := Finset.prod_pos fun i _ =>
      (mem_drawBand (Fintype.mem_piFinset.mp hps i)).1.pos
    have hSm (p : ℕ) (hp : p.Prime) (hpe : p ∣ e) : (p : ℝ) ≤ Real.log X ^ (t.B + 1) := by
      obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff ps).mp hpe
      have hi' := (mem_drawBand (Fintype.mem_piFinset.mp hps i)).1
      have heq := (Nat.prime_dvd_prime_iff_eq hp hi').mp hi
      exact heq ▸ hCap _ (Fintype.mem_piFinset.mp hps i)
    change ‖∑ m ∈ cofactorInterval Z d, if e ∣ m ∧ e.Coprime Q then (e : ℂ) * F m else 0‖ ≤ _
    by_cases hCo : e.Coprime Q
    · simp only [F, ← Finset.sum_filter]
      have hfilter : (cofactorInterval Z d).filter (fun m => e ∣ m ∧ e.Coprime Q) =
          (cofactorInterval Z d).filter (e ∣ ·) := by
        ext m
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hCo⟩⟩
      rw [hfilter]
      rw [cofactor_reindex χ hd he hDil.2 hSm, norm_mul, norm_mul]
      have hcoef : ‖DilSpec.dilationCoefficient a e‖ ≤ 1 :=
        (Dil.dilationOfProduct _ _ _ e hDil.2 he hSm).1
      refine (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_right (norm_nonneg _) (twist_norm χ _ _)).trans hcoef)).trans ?_
      let z := Z / (8 * (d : ℝ) * (e : ℝ))
      let u := 4 * Z / ((d : ℝ) * (e : ℝ))
      have hz : 0 < z := by dsimp [z]; positivity
      have hu : u = 32 * z := by dsimp [u, z]; ring
      have hb : 0 ≤ K * (u * Real.log X ^ (-κ)) := by rw [hu]; positivity
      have hh := reciprocal_sum_bound (fun n => r n * characterTwist χ (-v) n)
        z u (K * (u * Real.log X ^ (-κ))) hz (by linarith) hb (by
          intro y hy
          have hEnd := hEnds ps hps
          exact (hLong y v (hEnd.1.trans hy.1) (hy.2.trans hEnd.2) hv Q hχ χ).trans
            (by gcongr; exact hy.2))
      refine hh.trans_eq ?_
      rw [hu]
      field_simp
      ring
    · simp [hCo]
      positivity
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real]
  calc
    _ ≤ ∑ ps ∈ S, w ps * ((64 * K) * Real.log X ^ (-κ)) := by
      apply Finset.sum_le_sum
      intro ps hps
      rw [Real.norm_eq_abs, abs_of_nonneg (hw ps hps)]
      exact mul_le_mul_of_nonneg_left (hB ps hps) (hw ps hps)
    _ = _ := by rw [← Finset.sum_mul, hwt, one_mul]

theorem cofactor_bound : cofactorBoundStatement := by
  intro t X Y h P ν r a κ ht hr hκ hLong
  obtain ⟨_, _, hC₁, _, hA, _⟩ := ht.1
  obtain ⟨_, _, hb₁, hB₁, _, ⟨hb₂, hB⟩, _, _⟩ := ht.2.2
  obtain ⟨E, hE, hY⟩ := ht.2.1.2.1
  let G : ℝ := t.b₁ * (t.sStar : ℝ)
  let D : ℝ := E + (4 + t.B + t.B + G)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hB₀ : 0 ≤ t.B := by linarith
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨K, hK, hLong⟩ := hLong D hD
  let δ : ℝ := 1 / (t.C₁ + 3)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hh := ht.2.1.1.eventually ((isLittleO_log_rpow_rpow_atTop E hδ).def (c := 1) zero_lt_one)
  have hL := Real.tendsto_log_atTop.comp ht.2.1.1
  refine ⟨64 * K, by positivity, ?_⟩
  filter_upwards [eventual_data ht, hL.eventually_ge_atTop 2, ht.2.1.1.eventually_gt_atTop 1,
    hr, hY, hh, hLong] with j hj hL hX hr hY hh hLong
  obtain ⟨hL₁, hY₀, hgap, hν⟩ := hj
  let L := Real.log (X j)
  have hL₂ : 2 ≤ L := hL
  have hL₀ : 0 < L := by linarith
  have hX₀ : 0 < X j := by linarith
  have hYlo : X j * L ^ (-E) ≤ Y j := by
    rw [mul_comm, ← le_div_iff₀ hX₀]
    exact hY.1
  have hYhi : Y j ≤ X j * L ^ E := by
    rw [mul_comm, ← div_le_iff₀ hX₀]
    exact hY.2
  have hLpow : L ^ E ≤ (X j) ^ δ := by
    change ‖L ^ E‖ ≤ 1 * ‖(X j) ^ δ‖ at hh
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX₀.le _), one_mul] using hh
  have hheight : (Y j) ^ (t.C₁ + 3) ≤ (X j) ^ t.A := calc
    _ ≤ ((X j) * (X j) ^ δ) ^ (t.C₁ + 3) := by
      gcongr
      exact hYhi.trans (mul_le_mul_of_nonneg_left hLpow hX₀.le)
    _ = (X j) ^ (t.C₁ + 4) := by
      have he : X j * (X j) ^ δ = (X j) ^ (1 + δ) := by rw [Real.rpow_add hX₀, Real.rpow_one]
      rw [he, ← Real.rpow_mul hX₀.le]
      congr 1
      dsimp [δ]
      field_simp
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
  intro Q _ hQ χ d hd hdL k₁ hk₁ k₂ hk₂ v hv
  let U₁ : ℝ := 2 ^ k₁
  let U₂ : ℝ := 2 ^ k₂
  let Z := cofactorScale (Y j) U₁ U₂
  have hU₁ : 1 ≤ U₁ := one_le_pow₀ (by norm_num)
  have hU₂ : 1 ≤ U₂ := one_le_pow₀ (by norm_num)
  have hU₁₀ : 0 < U₁ := zero_lt_one.trans_le hU₁
  have hU₂₀ : 0 < U₂ := zero_lt_one.trans_le hU₂
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd.1
  have hd₀ : 0 < (d : ℝ) := zero_lt_one.trans_le hd₁
  have hZ : 0 < Z := by dsimp [Z, cofactorScale]; positivity
  have hU₁L : U₁ ≤ L ^ t.B := by
    obtain ⟨p, hp⟩ := (TerminalData.mem_dyadicBlocks ..).mp hk₁
    exact (Finset.mem_filter.mp hp).2.1.le.trans ((mem_band₀ (Finset.mem_filter.mp hp).1).2.2.trans
      (Real.rpow_le_rpow_of_exponent_le hL₁.le (by linarith)))
  have hU₂L : U₂ ≤ L ^ t.B := by
    obtain ⟨p, hp⟩ := (TerminalData.mem_dyadicBlocks ..).mp hk₂
    exact (Finset.mem_filter.mp hp).2.1.le.trans (mem_band₁ (Finset.mem_filter.mp hp).1).2.2
  apply cofactor_bound_at_scale χ hZ hd.1 hL₀ hK hQ.2 (hv.trans hheight) hν hr hLong
  · intro p hp
    exact ((mem_drawBand hp).2.trans hgap.le).trans
      (Real.rpow_le_rpow_of_exponent_le hL₁.le (by linarith))
  · intro ps hps
    let e : ℝ := ((∏ i, ps i : ℕ) : ℝ)
    change X j * L ^ (-D) ≤ Z / (8 * (d : ℝ) * e) ∧ 4 * Z / ((d : ℝ) * e) ≤ X j * L ^ D
    have he₁ : 1 ≤ e := by
      have hpos : 0 < ∏ i, ps i := Finset.prod_pos fun i _ =>
        (mem_drawBand (Fintype.mem_piFinset.mp hps i)).1.pos
      dsimp only [e]
      exact_mod_cast hpos
    have he₀ : 0 < e := zero_lt_one.trans_le he₁
    have heL : e ≤ L ^ G := by
      dsimp only [e, G]
      push_cast
      rw [Real.rpow_mul_natCast hL₀.le]
      calc
        _ ≤ ∏ _i : Fin t.sStar, L ^ t.b₁ :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
            (mem_drawBand (Fintype.mem_piFinset.mp hps i)).2.trans hgap.le
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h8 : (8 : ℝ) ≤ L ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc
        (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
        _ ≤ _ := by gcongr
    have h4 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc
        (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        _ ≤ _ := by gcongr
    constructor
    · dsimp only [Z, cofactorScale]
      rw [div_div, le_div_iff₀ (by positivity)]
      have hden : U₁ * U₂ * (8 * (d : ℝ) * e) ≤ L ^ (4 + t.B + t.B + G) := calc
        _ ≤ L ^ t.B * L ^ t.B * (L ^ (3 : ℝ) * L * L ^ G) := by gcongr; exact hdL
        _ = _ := by
          conv_lhs =>
            enter [2, 1, 2]
            rw [← Real.rpow_one L]
          simp_rw [← Real.rpow_add hL₀]
          ring_nf
      calc
        _ ≤ (X j * L ^ (-D)) * L ^ (4 + t.B + t.B + G) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ = X j * L ^ (-E) := by
          rw [mul_assoc, ← Real.rpow_add hL₀]
          congr 2
          dsimp [D]
          ring
        _ ≤ _ := hYlo
    · dsimp only [Z, cofactorScale]
      rw [← mul_div_assoc, div_div]
      have hden : 1 ≤ U₁ * U₂ * ((d : ℝ) * e) := by
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hU₁ hU₂)
          (one_le_mul_of_one_le_of_one_le hd₁ he₁)
      calc
        _ ≤ 4 * Y j := div_le_self (by positivity) hden
        _ ≤ L ^ (2 : ℝ) * (X j * L ^ E) := by gcongr
        _ = X j * L ^ (2 + E) := by rw [Real.rpow_add hL₀]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL₁.le
          (by dsimp [D]; linarith : 2 + E ≤ D)) hX₀.le

end
end LocalUniformity.Cofactor
