import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PoissonPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.LevyConvergence

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace ComplexShiftLimits.PoissonPrimes

open PoissonPrimesSpec ResidueSpec
noncomputable section

private theorem largePrimeMass (K : ℕ) (r : ℝ) :
    ∃ s : Finset Nat.Primes, (∀ p ∈ s, K < p.val) ∧ r ≤ ∑ p ∈ s, (p.val : ℝ)⁻¹ := by
  classical
  by_contra! hn
  apply Nat.Primes.not_summable_one_div
  simp only [one_div]
  let small := primesThrough K
  refine summable_of_sum_le (c := r + ∑ p ∈ small, (p.val : ℝ)⁻¹)
    (fun p => by positivity) (fun s => ?_)
  have hlarge : ∀ p ∈ s.filter (fun p : Nat.Primes => K < p.val), K < p.val := by
    simp
  have hsmall : s.filter (fun p : Nat.Primes => ¬ K < p.val) ⊆ small := by
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_gt this)))
  rw [← Finset.sum_filter_add_sum_filter_not s (fun p : Nat.Primes => K < p.val)]
  exact add_le_add (hn _ hlarge).le
    (Finset.sum_le_sum_of_subset_of_nonneg hsmall (fun _ _ _ => by positivity))

private theorem primeBlockNear (K : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ s : Finset Nat.Primes, (∀ p ∈ s, K < p.val) ∧
      r ≤ ∑ p ∈ s, (p.val : ℝ)⁻¹ ∧
      (∑ p ∈ s, (p.val : ℝ)⁻¹) ≤ r + ((K : ℝ) + 1)⁻¹ := by
  classical
  obtain ⟨s, hs, hsum⟩ := largePrimeMass K r
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases h : ∃ p ∈ s, r ≤ ∑ q ∈ s.erase p, (q.val : ℝ)⁻¹
  · obtain ⟨p, hp, he⟩ := h
    exact ih _ (Finset.erase_ssubset hp) (fun q hq => hs q (Finset.mem_of_mem_erase hq)) he
  · refine ⟨s, hs, hsum, ?_⟩
    obtain rfl | ⟨p, hp⟩ := s.eq_empty_or_nonempty
    · simpa using add_nonneg hr (by positivity : 0 ≤ ((K : ℝ) + 1)⁻¹)
    · have hlt := not_le.mp (fun hsum' => h ⟨p, hp, hsum'⟩)
      have hp' : (K : ℝ) + 1 ≤ p.val := by exact_mod_cast Nat.succ_le_of_lt (hs p hp)
      have hrec := inv_anti₀ (by positivity : 0 < (K : ℝ) + 1) hp'
      rw [← Finset.sum_erase_add _ _ hp]
      exact add_le_add hlt.le hrec

private theorem disjointBlocks {ι : Type} (I : Finset ι) (K : ℕ) (b : ι → ℝ≥0) :
    ∃ B : ι → Finset Nat.Primes,
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i ∈ I, ∀ p ∈ B i, K < p.val) ∧
      (∀ i ∈ I, (b i : ℝ) ≤ ∑ p ∈ B i, (p.val : ℝ)⁻¹) ∧
      (∀ i ∈ I, (∑ p ∈ B i, (p.val : ℝ)⁻¹) ≤ (b i : ℝ) + ((K : ℝ) + 1)⁻¹) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨C, hd, hC, hlo, hhi⟩ := ih
    let L := max K ((I.biUnion C).sup (fun p : Nat.Primes => p.val))
    obtain ⟨s, hs, hsl, hsu⟩ := primeBlockNear L (b i) (b i).property
    have hKL : K ≤ L := le_max_left _ _
    have hdc (j : ι) (hj : j ∈ I) : Disjoint s (C j) := by
      apply Finset.disjoint_left.mpr
      intro p hp hpc
      exact (not_le_of_gt (hs p hp)) <|
        (Finset.le_sup (f := (fun p : Nat.Primes => p.val)) (Finset.mem_biUnion.mpr ⟨j, hj, hpc⟩)).trans
          (le_max_right _ _)
    have hinv : ((L : ℝ) + 1)⁻¹ ≤ ((K : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hKL)
    let B (j : ι) := if j = i then s else C j
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro j hj k hk hjk
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hki := Ne.symm hjk
        simpa [B, hki] using hdc k (Finset.mem_of_mem_insert_of_ne hk hki)
      · have hji : j ≠ i := fun he => hi (he ▸ hj)
        rcases Finset.mem_insert.mp hk with he | hk
        · subst k
          simpa [B, hji] using (hdc j hj).symm
        · have hki : k ≠ i := fun he => hi (he ▸ hk)
          simpa [B, hji, hki] using hd j hj k hk hjk
    · intro j hj p hp
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hKL.trans_lt (hs p (by simpa [B] using hp))
      · have hji : j ≠ i := fun he => hi (he ▸ hj)
        exact hC j hj p (by simpa [B, hji] using hp)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [B] using hsl
      · have hji : j ≠ i := fun he => hi (he ▸ hj)
        simpa [B, hji] using hlo j hj
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [B] using hsu.trans (add_le_add_right hinv (b j : ℝ))
      · have hji : j ≠ i := fun he => hi (he ▸ hj)
        simpa [B, hji] using hhi j hj

theorem primeBlock : primeBlockStatement := by
  classical
  intro ι _ H B₀ b
  let D := 2 * H.sup Int.natAbs
  let K (n : ℕ) := max (max B₀ n) D
  choose B hd hlarge hlo hhi using fun n => disjointBlocks (Finset.univ : Finset ι) (K n) b
  refine ⟨B, fun n i j hij => hd n i (Finset.mem_univ i) j (Finset.mem_univ j) hij, ?_, ?_⟩
  · intro n i p hp
    have ht := hlarge n i (Finset.mem_univ i) p hp
    refine ⟨(le_max_left _ _).trans_lt ht, fun h hh k hk _ => ?_⟩
    have hb : (h - k).natAbs ≤ D := calc
      _ ≤ h.natAbs + k.natAbs := by simpa [sub_eq_add_neg] using Int.natAbs_add_le h (-k)
      _ ≤ D := by
        have h₁ := Finset.le_sup (f := Int.natAbs) hh
        have h₂ := Finset.le_sup (f := Int.natAbs) hk
        dsimp [D]
        omega
    exact hb.trans_lt ((le_max_right _ _).trans_lt ht)
  · intro i
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    have hU : Tendsto (fun n : ℕ => (b i : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (b i : ℝ)) := by
      simpa using ht.const_add (b i : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
      (fun n => hlo n i (Finset.mem_univ i)) (fun n => ?_)
    have hn : n ≤ K n := (le_max_right _ _).trans (le_max_left _ _)
    exact (hhi n i (Finset.mem_univ i)).trans
      (add_le_add_right (inv_anti₀ (by positivity : 0 < (n : ℝ) + 1)
        (by exact_mod_cast Nat.succ_le_succ hn)) _)

theorem higherValuationBound : higherValuationBoundStatement := by
  intro H B
  let A (p : Nat.Primes) (h : ℤ) :=
    {z : ProfiniteInt | (2 : WithTop ℤ) ≤ extendedValuation p (translate h z)}
  have hA : {z : ProfiniteInt | ∃ p ∈ B, ∃ h ∈ H,
      (2 : WithTop ℤ) ≤ extendedValuation p (translate h z)} = ⋃ p ∈ B, ⋃ h ∈ H, A p h := by
    ext z
    simp [A]
  rw [hA]
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => (measure_biUnion_finset_le _ _).trans_eq ?_
  simp only [A]
  have ht (h : ℤ) : residueHaar {z | (2 : WithTop ℤ) ≤
      extendedValuation p (translate h z)} = ((p.val : ℝ≥0∞) ^ 2)⁻¹ :=
    ResidueBasics.extendedValuationTail p h 2
  simp [ht, nsmul_eq_mul]

private instance primeNeZero (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

private def hitRegion (p : Nat.Primes) (h : ℤ) : Set ProfiniteInt :=
  {z | residue p.val (translate h z) = 0}

private theorem hitRegion_eq (p : Nat.Primes) (h : ℤ) :
    hitRegion p h = {z | residue p.val z = -(h : ZMod p.val)} := by
  ext z
  change residue p.val (z + (h : ProfiniteInt)) = 0 ↔
    residue p.val z = -(h : ZMod p.val)
  rw [map_add, map_intCast, eq_neg_iff_add_eq_zero]

private theorem measurableHitRegion (p : Nat.Primes) (h : ℤ) :
    MeasurableSet (hitRegion p h) := by
  rw [hitRegion_eq]
  exact (OrdinaryV89.ProfiniteInt.continuous_residue p.val).measurable (measurableSet_singleton _)

private theorem hitRegion_mass (p : Nat.Primes) (h : ℤ) :
    residueHaar (hitRegion p h) = (p.val : ℝ≥0∞)⁻¹ := by
  rw [hitRegion_eq]
  exact OrdinaryV89.ProfiniteInt.haar_residue_mass _ _

private theorem hitRegion_unique {H : Finset ℤ} {p : Nat.Primes} (hp : Separated H p)
    {z : ProfiniteInt} (h k : H) (hh : z ∈ hitRegion p h.val)
    (hk : z ∈ hitRegion p k.val) : h = k := by
  by_contra hne
  have hne' : h.val ≠ k.val := fun e => hne (Subtype.ext e)
  rw [hitRegion_eq] at hh hk
  have he : (h.val : ZMod p.val) = (k.val : ZMod p.val) := by
    exact neg_injective (hh.symm.trans hk)
  have hd : (p.val : ℤ) ∣ h.val - k.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [he]
  have hle := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne')
  exact (not_le_of_gt (hp h h.property k k.property hne')) (by simpa using hle)

private def localMoment (H : Finset ℤ) (w : H → ℂ) (p : Nat.Primes) (z : ProfiniteInt) : ℂ := by
  classical
  exact ∏ h : H, if z ∈ hitRegion p h.val then w h else 1

private theorem integral_localMoment (H : Finset ℤ) (w : H → ℂ) (p : Nat.Primes)
    (hp : Separated H p) :
    (∫ z, localMoment H w p z ∂residueHaar) = 1 + (p.val : ℂ)⁻¹ * ∑ h : H, (w h - 1) := by
  classical
  let g (h : H) := (hitRegion p h.val).indicator (fun _ => w h - 1)
  have hg (h : H) : Integrable (g h) residueHaar :=
    (integrable_const _).indicator (measurableHitRegion p h.val)
  have he (z : ProfiniteInt) : localMoment H w p z = 1 + ∑ h : H, g h z := by
    by_cases he : ∃ h : H, z ∈ hitRegion p h.val
    · obtain ⟨h, hh⟩ := he
      rw [localMoment, Finset.prod_eq_single h, Finset.sum_eq_single h]
      · simp [g, hh]
      · intro k _ hkh
        have hn : z ∉ hitRegion p k.val := fun hk => hkh (hitRegion_unique hp k h hk hh)
        simp [g, hn]
      · simp
      · intro k _ hkh
        have hn : z ∉ hitRegion p k.val := fun hk => hkh (hitRegion_unique hp k h hk hh)
        simp [hn]
      · simp
    · push Not at he
      simp [localMoment, g, he]
  simp_rw [he]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun h _ => hg h)),
    integral_finsetSum _ (fun h _ => hg h), Finset.mul_sum]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  dsimp only [g]
  rw [integral_indicator_const _ (measurableHitRegion p h.val), measureReal_def, hitRegion_mass]
  simp [ENNReal.toReal_inv, Complex.real_smul]

theorem generatingProduct : generatingProductStatement := by
  classical
  intro ι _ H B hB hsep w _
  let J := Σ i, ↥(B i)
  let prime (j : J) : Nat.Primes := j.2.val
  have hinj : Function.Injective prime := by
    intro ⟨i, p⟩ ⟨j, q⟩ he
    change p.val = q.val at he
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hB hne) p.property (he ▸ q.property)
    subst j
    have hpq : p = q := Subtype.ext he
    subst q
    rfl
  let f (j : J) (a : ZMod (prime j).val) : ℂ :=
    ∏ h : H, if a = -(h.val : ZMod (prime j).val) then w j.1 h else 1
  let X (j : J) := fun z => localMoment H (w j.1) (prime j) z
  have hX (j : J) : X j = f j ∘ residue (prime j).val := by
    funext z
    change (∏ h : H, if z ∈ hitRegion (prime j) h.val then w j.1 h else 1) =
      ∏ h : H, if residue (prime j).val z = -(h.val : ZMod (prime j).val) then w j.1 h else 1
    exact Finset.prod_congr rfl fun h _ => by simp [hitRegion_eq]
  have hcop : Pairwise (fun i j : J => (prime i).val.Coprime (prime j).val) :=
    fun i j hij => (Nat.coprime_primes (prime i).property (prime j).property).2
      (fun he => hij (hinj (Subtype.ext he)))
  have hind : iIndepFun X residueHaar := by
    rw [show X = fun j => f j ∘ residue (prime j).val from funext hX]
    exact (ResidueHaar.coprimeResidues (fun j : J => (prime j).val) hcop).1.comp f
      (fun _ => measurable_of_finite _)
  have hm (j : J) : Measurable (X j) := by
    rw [hX]
    exact (measurable_of_finite _).comp (OrdinaryV89.ProfiniteInt.continuous_residue _).measurable
  have hsplit (g : ι → Nat.Primes → ℂ) :
      (∏ j : J, g j.1 (prime j)) = ∏ i, ∏ p ∈ B i, g i p := by
    rw [Fintype.prod_sigma]
    congr with i
    exact Finset.prod_coe_sort (B i) (g i)
  have he (z : ProfiniteInt) :
      (∏ i, ∏ h : H, w i h ^ firstHitCount (B i) h.val z) = ∏ j : J, X j z := by
    rw [hsplit (fun i p => localMoment H (w i) p z)]
    congr with i
    simp only [firstHitCount, ← Finset.prod_pow_eq_pow_sum, localMoment]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl (fun p _ => Finset.prod_congr rfl fun h _ => ?_)
    by_cases hh : residue p.val (translate h.val z) = 0 <;> simp [hitRegion, hh]
  unfold countMoment
  simp_rw [he]
  rw [hind.integral_fun_prod_eq_prod_integral (fun j => (hm j).aestronglyMeasurable)]
  have hi (j : J) := integral_localMoment H (w j.1) (prime j) (hsep j.1 j.2.val j.2.property)
  simp_rw [X, hi]
  exact hsplit (fun i p => 1 + (p.val : ℂ)⁻¹ * ∑ h : H, (w i h - 1))

private theorem norm_prod_difference {α : Type} (s : Finset α) (a b : α → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have htail : ‖∏ j ∈ s, b j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have ha' := ha i (Finset.mem_insert_self _ _)
    have hih := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      _ = ‖a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j‖ := by
        congr 1; ring
      _ ≤ ‖a i‖ * ‖(∏ j ∈ s, a j) - ∏ j ∈ s, b j‖ +
          ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ := by
        simpa only [norm_mul] using norm_add_le
          (a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)) ((a i - b i) * ∏ j ∈ s, b j)
      _ ≤ 1 * (∑ j ∈ s, ‖a j - b j‖) + ‖a i - b i‖ * 1 := by
        gcongr
      _ = _ := by simp [add_comm]

private theorem norm_local_factor (H : Finset ℤ) (w : H → ℂ) (hw : ∀ h, ‖w h‖ = 1)
    (p : Nat.Primes) (hp : Separated H p) :
    ‖1 + (p.val : ℂ)⁻¹ * ∑ h : H, (w h - 1)‖ ≤ 1 := by
  rw [← integral_localMoment H w p hp]
  have hnorm (z : ProfiniteInt) : ‖localMoment H w p z‖ ≤ 1 := by
    classical
    rw [localMoment, norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro h _
    split <;> simp [hw]
  simpa using norm_integral_le_of_norm_le_const (μ := residueHaar) (ae_of_all _ hnorm)

private theorem tendsto_group_product (H : Finset ℤ) (w : H → ℂ) (hw : ∀ h, ‖w h‖ = 1)
    (B : ℕ → Finset Nat.Primes) (r : ℝ)
    (hsep : ∀ n p, p ∈ B n → Separated H p)
    (hlarge : ∀ K : ℕ, ∀ᶠ n in atTop, ∀ p ∈ B n, K < p.val)
    (hmass : Tendsto (fun n => ∑ p ∈ B n, (p.val : ℝ)⁻¹) atTop (𝓝 r)) :
    Tendsto (fun n => ∏ p ∈ B n, (1 + (p.val : ℂ)⁻¹ * ∑ h : H, (w h - 1))) atTop
      (𝓝 (Complex.exp ((r : ℂ) * ∑ h : H, (w h - 1)))) := by
  let c := ∑ h : H, (w h - 1)
  let x (p : Nat.Primes) := (p.val : ℂ)⁻¹ * c
  have hn (p : Nat.Primes) : ‖x p‖ = (p.val : ℝ)⁻¹ * ‖c‖ := by
    simp [x]
  have hc : c.re ≤ 0 := by
    change Complex.reCLM (∑ h : H, (w h - 1)) ≤ 0
    rw [map_sum]
    exact Finset.sum_nonpos fun h _ => by
      change (w h - 1).re ≤ 0
      have := (Complex.re_le_norm (w h)).trans_eq (hw h)
      simpa using sub_nonpos.mpr this
  have hx (p : Nat.Primes) : x p = (((p.val : ℝ)⁻¹ : ℝ) : ℂ) * c := by push_cast; rfl
  have hnorm (p : Nat.Primes) : ‖Complex.exp (x p)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, hx]
    simpa using mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (p.val : ℝ)⁻¹) hc
  have hsum (n : ℕ) :
      (∑ p ∈ B n, x p) = ((∑ p ∈ B n, (p.val : ℝ)⁻¹ : ℝ) : ℂ) * c := by
    simp only [hx, Complex.ofReal_sum, Finset.sum_mul]
  have he : Tendsto (fun n => ∏ p ∈ B n, Complex.exp (x p)) atTop
      (𝓝 (Complex.exp ((r : ℂ) * c))) := by
    simp_rw [← Complex.exp_sum, hsum]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hmass).mul_const c)
  apply he.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max (‖c‖ + 1) (‖c‖ ^ 2 * (|r| + 1) / ε))
  have hKpos : 0 < (K : ℝ) := (by positivity : 0 < ‖c‖ + 1).trans
    ((le_max_left _ _).trans_lt hK)
  have hmass' : ∀ᶠ n in atTop, ∑ p ∈ B n, (p.val : ℝ)⁻¹ < |r| + 1 :=
    (tendsto_order.1 hmass).2 _ (lt_add_of_le_of_pos (le_abs_self _) zero_lt_one)
  filter_upwards [hlarge K, hmass'] with n hnlarge hnmass
  have hinv (p : Nat.Primes) (hp : p ∈ B n) : (p.val : ℝ)⁻¹ ≤ (K : ℝ)⁻¹ :=
    inv_anti₀ hKpos (by exact_mod_cast (hnlarge p hp).le)
  have hone (p : Nat.Primes) (hp : p ∈ B n) : ‖x p‖ ≤ 1 := by
    rw [hn]
    apply (mul_le_mul_of_nonneg_right (hinv p hp) (norm_nonneg _)).trans
    rw [inv_mul_le_iff₀ hKpos, mul_one]
    linarith [(le_max_left (‖c‖ + 1) (‖c‖ ^ 2 * (|r| + 1) / ε)).trans_lt hK]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm, norm_sub_rev]
  calc
    _ ≤ ∑ p ∈ B n, ‖1 + x p - Complex.exp (x p)‖ :=
      norm_prod_difference _ _ _ (fun p hp => norm_local_factor H w hw p (hsep n p hp))
        (fun p _ => hnorm p)
    _ ≤ ∑ p ∈ B n, ‖x p‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro p hp
      convert Complex.norm_exp_sub_one_sub_id_le (hone p hp) using 1
      rw [← norm_neg]
      congr 1
      ring
    _ ≤ ((K : ℝ)⁻¹ * ‖c‖ ^ 2) * ∑ p ∈ B n, (p.val : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      rw [hn]
      calc
        _ = (p.val : ℝ)⁻¹ * (p.val : ℝ)⁻¹ * ‖c‖ ^ 2 := by ring
        _ ≤ (p.val : ℝ)⁻¹ * (K : ℝ)⁻¹ * ‖c‖ ^ 2 := by gcongr; exact_mod_cast (hnlarge p hp).le
        _ = _ := by ring
    _ ≤ ((K : ℝ)⁻¹ * ‖c‖ ^ 2) * (|r| + 1) :=
      mul_le_mul_of_nonneg_left hnmass.le (by positivity)
    _ < ε := by
      rw [mul_assoc, inv_mul_lt_iff₀ hKpos, mul_comm (K : ℝ) ε]
      simpa [mul_comm] using (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hK)

private theorem measurableFirstHitCount (B : Finset Nat.Primes) (h : ℤ) :
    Measurable (firstHitCount B h) := by
  unfold firstHitCount
  refine Finset.measurable_fun_sum _ fun p _ => ?_
  exact Measurable.ite (measurableHitRegion p h) measurable_const measurable_const

private theorem measurableCountVector {ι : Type} [Fintype ι] (H : Finset ℤ)
    (B : ι → Finset Nat.Primes) : Measurable (countVector H B) :=
  (WithLp.measurable_toLp _ _).comp <| Measurable.of_eval fun (ih : ι × H) =>
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurableFirstHitCount (B ih.1) ih.2.val)

private theorem charFun_countVector {ι : Type} [Fintype ι] (H : Finset ℤ) (B : ι → Finset Nat.Primes)
    (t : EuclideanSpace ℝ (ι × H)) :
    charFun (residueHaar.map (countVector H B)) t =
      countMoment H B (fun i h => Complex.exp ((t (i, h) : ℂ) * Complex.I)) := by
  rw [charFun_apply, integral_map (measurableCountVector H B).aemeasurable (by fun_prop)]
  unfold countMoment
  congr 1
  funext z
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun h _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 1
  simp [countVector, mul_comm, mul_left_comm]

private theorem charFun_poissonVector {ι : Type} [Fintype ι] (H : Finset ℤ) (b : ι → ℝ≥0)
    (t : EuclideanSpace ℝ (ι × H)) :
    charFun (poissonVector H b : Measure _) t =
      ∏ i, Complex.exp ((b i : ℂ) * ∑ h : H, (Complex.exp ((t (i, h) : ℂ) * Complex.I) - 1)) := by
  let ν (ih : ι × H) := (poissonMeasure (b ih.1)).map (Nat.cast : ℕ → ℝ)
  have he : (poissonVector H b : Measure _) = (Measure.pi ν).map (WithLp.toLp 2) := by
    change (Measure.pi (fun ih : ι × H => poissonMeasure (b ih.1))).map
      ((WithLp.toLp 2) ∘ (fun (x : ι × H → ℕ) ih => (x ih : ℝ))) = _
    rw [← Measure.map_map (WithLp.measurable_toLp _ _) Measurable.of_discrete,
      Measure.pi_map_pi (fun _ => Measurable.of_discrete.aemeasurable)]
  rw [he, charFun_pi, Fintype.prod_prod_type]
  simp only [ν, charFun_map_cast_poissonMeasure]
  congr with i
  rw [Finset.mul_sum, Complex.exp_sum]

theorem poissonLimit : poissonLimitStatement := by
  intro ι _ H B b hdisj hsep hlarge hmass
  let μ (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (ι × H)) :=
    ⟨residueHaar.map (countVector H (B n)),
      (Measure.isProbabilityMeasure_map_iff (measurableCountVector H (B n)).aemeasurable).2
        inferInstance⟩
  refine ⟨μ, fun _ => rfl, ?_⟩
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let w (i : ι) (h : H) := Complex.exp ((t (i, h) : ℂ) * Complex.I)
  have hw (i : ι) (h : H) : ‖w i h‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hf (n : ℕ) : charFun (μ n : Measure _) t =
      ∏ i, ∏ p ∈ B n i, (1 + (p.val : ℂ)⁻¹ * ∑ h : H, (w i h - 1)) :=
    (charFun_countVector H (B n) t).trans (generatingProduct H (B n) (hdisj n) (hsep n) w hw)
  simp_rw [hf, charFun_poissonVector]
  exact tendsto_finsetProd _ fun i _ =>
    tendsto_group_product H (w i) (hw i) (fun n => B n i) (b i) (fun n => hsep n i)
      (fun K => (hlarge K).mono fun _ hn p hp => hn i p hp) (hmass i)

end
end ComplexShiftLimits.PoissonPrimes
