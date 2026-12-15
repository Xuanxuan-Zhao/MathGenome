import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordCost
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordCode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineGates
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace OrdinaryV89.AffineRecordCost

open AffineRecords AffineModelSpec CodingModelSpec AffineRecordCodeSpec
open AffineCentreSpec AffineGatesSpec AffineRecordCostSpec
open private haar_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private measurable_divisibilityCount from MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCentre

noncomputable section

private abbrev localResidue (p : Nat.Primes) :=
  LocalUniformity.Compatible.residue p.val 1

private theorem local_affine_law (p : Nat.Primes) (a : ℕ) (j : ℤ)
    (ha : ¬ p.val ∣ a) :
    (LocalUniformity.Compatible.haar p.val).map
      (fun x : PrimeIntegers p => localResidue p ((a : PrimeIntegers p) * x + j)) =
      (LocalUniformity.Compatible.haar p.val).map (localResidue p) := by
  let R := ZMod (p.val ^ 1)
  have hm : Measurable (localResidue p) :=
    (LocalUniformity.Compatible.Results.residue_continuous p.val 1).measurable
  have hu : IsUnit (a : R) :=
    (ZMod.isUnit_iff_coprime a _).2
      ((p.property.coprime_iff_not_dvd.mpr ha).symm.pow_right 1)
  obtain ⟨u, hu⟩ := hu
  let e : R ≃ R := u.mulLeft.trans (Equiv.addRight (j : R))
  have he (x : PrimeIntegers p) :
      localResidue p ((a : PrimeIntegers p) * x + j) = e (localResidue p x) := by
    simp [e, ← hu]
  have hm₁ : Measurable (fun x : PrimeIntegers p =>
      localResidue p ((a : PrimeIntegers p) * x + j)) :=
    hm.comp ((measurable_const.mul measurable_id).add measurable_const)
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply hm₁ (measurableSet_singleton b),
    Measure.map_apply hm (measurableSet_singleton b)]
  have hpre : {x : PrimeIntegers p | localResidue p ((a : PrimeIntegers p) * x + j) = b} =
      (localResidue p) ⁻¹' {e.symm b} := by
    ext x
    change localResidue p ((a : PrimeIntegers p) * x + j) = b ↔ _
    rw [he]
    exact e.eq_symm_apply.symm
  change LocalUniformity.Compatible.haar p.val
      {x : PrimeIntegers p | localResidue p ((a : PrimeIntegers p) * x + j) = b} = _
  rw [hpre, LocalUniformity.Compatible.Results.cylinderMass,
    LocalUniformity.Compatible.Results.cylinderMass]

/-- The joint residue law is unchanged by the affine map on a window of primes
coprime to its slope. Outside the window we leave the residues alone. -/
private theorem affine_count_mass (P : Finset Nat.Primes) (a : ℕ) (j : ℤ)
    (ha : ∀ p ∈ P, ¬ p.val ∣ a) (t : ℕ) :
    ProfiniteInt.haar {z | t ≤ divisibilityCount P ((a : ProfiniteInt) * z + j)} =
      ProfiniteInt.haar {z | t ≤ divisibilityCount P z} := by
  classical
  let f (p : Nat.Primes) (x : PrimeIntegers p) :=
    if p ∈ P then localResidue p ((a : PrimeIntegers p) * x + j) else localResidue p x
  have hres (p : Nat.Primes) : Measurable (localResidue p) :=
    (LocalUniformity.Compatible.Results.residue_continuous p.val 1).measurable
  have hf (p : Nat.Primes) : Measurable (f p) := by
    by_cases hp : p ∈ P
    · have hm : Measurable (fun x : PrimeIntegers p =>
          localResidue p ((a : PrimeIntegers p) * x + j)) :=
        (hres p).comp ((measurable_const.mul measurable_id).add measurable_const)
      simpa only [f, ite_eq_left hp] using hm
    · simpa [f, hp] using hres p
  have hmap :
      ProfiniteInt.haar.map (fun z p => f p (z p)) =
        ProfiniteInt.haar.map (fun z p => localResidue p (z p)) := by
    unfold ProfiniteInt.haar
    rw [Measure.infinitePi_map_pi _ hf, Measure.infinitePi_map_pi _ hres]
    congr 1
    funext p
    by_cases hp : p ∈ P
    · simpa [f, hp] using local_affine_law p a j (ha p hp)
    · simp [f, hp]
  let s : Set ((p : Nat.Primes) → ZMod (p.val ^ 1)) :=
    {w | t ≤ (P.filter fun p => w p = 0).card}
  have hs : MeasurableSet s := by
    have hfilter : Measurable (fun (w : (p : Nat.Primes) → ZMod (p.val ^ 1)) =>
        P.filter fun p => w p = 0) := by
      apply measurable_finset_iff.mpr
      intro p
      by_cases hp : p ∈ P
      · simp only [Finset.mem_filter, hp, true_and]
        exact measurableSet_setOfPred.mp (measurable_pi_apply p (measurableSet_singleton 0))
      · simp [hp]
    exact ((measurable_of_countable Finset.card).comp hfilter) measurableSet_Ici
  have heq := congrArg (fun μ : Measure ((p : Nat.Primes) → ZMod (p.val ^ 1)) => μ s) hmap
  have hm₁ : Measurable (fun (z : ProfiniteInt) p => f p (z p)) :=
    Measurable.of_eval fun p => (hf p).comp (measurable_pi_apply p)
  have hm₂ : Measurable (fun (z : ProfiniteInt) p => localResidue p (z p)) :=
    Measurable.of_eval fun p => (hres p).comp (measurable_pi_apply p)
  rw [Measure.map_apply hm₁ hs, Measure.map_apply hm₂ hs] at heq
  convert heq using 2
  all_goals
    ext z
    unfold s divisibilityCount dividingPrimes
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, valuation_ge_one_iff_local]
  have hfilter :
      (P.filter fun p => localResidue p (((a : ProfiniteInt) * z + j) p) = 0) =
        P.filter (fun p => f p (z p) = 0) := by
    ext p
    simp only [Finset.mem_filter]
    by_cases hp : p ∈ P <;> simp [f, hp]
  rw [hfilter]

theorem recordingProbability : recordingProbabilityStatement := by
  intro k v A r R lambda₀ Y B T₀ hbelow l j
  let P := A.prefixModel.toPrefixData
  let a := (R.forms l).slope.val
  let W := primeWindow lambda₀ Y
  let t := productLength Y + extraCount lambda₀
  have ha (p : Nat.Primes) (hp : p ∈ W) : ¬ p.val ∣ a := by
    have hlt : (a : ℝ) < p.val :=
      (hbelow l).1.trans ((AffineCentre.mem_primeWindow lambda₀ Y p).1 hp).1
    exact fun hd => (not_lt_of_ge (Nat.le_of_dvd (R.forms l).slope.pos hd))
      (by exact_mod_cast hlt)
  have hs : MeasurableSet {z : ProfiniteInt |
      t ≤ divisibilityCount W ((a : ProfiniteInt) * z + j)} :=
    measurableSet_le measurable_const ((measurable_divisibilityCount W).comp
      ((measurable_const.mul measurable_id).add measurable_const))
  change (P.M (scaledCutoff B T₀) (P.z ⁻¹'
    {z : ProfiniteInt | t ≤ divisibilityCount W ((a : ProfiniteInt) * z + j)})).toReal =
      (ProfiniteInt.haar {z | t ≤ divisibilityCount W z}).toReal
  rw [← Measure.map_apply P.measurable_z hs, haar_map, affine_count_mass W a j ha]


open ApEntropyDefsSpec in
private theorem entropy_le_recorded_sum {Ω ι α : Type*} [m : MeasurableSpace Ω]
    [Fintype ι] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ m)
    {C : Ω → α} (hC : Measurable[m] C) (N : ι → ℕ)
    (decode : α ≃ ((d : ι) → Fin (N d + 1))) (s : ι → Set Ω)
    (hs : ∀ d, MeasurableSet[G] (s d))
    (hmiss : ∀ x d, x ∉ s d → decode (C x) d = 0) :
    @conditionalEntropyReal α Ω m μ G C ≤
      ∑ d, Real.log (N d + 1) * @Measure.real Ω m μ (s d) := by
  let : MeasurableSpace Ω := m
  classical
  let p := @conditionalLaw α Ω m μ G C
  have hzero : ∀ᵐ x ∂μ, ∀ a d, x ∉ s d → decode a d ≠ 0 → p x a = 0 := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro d
    by_cases ha : decode a d = 0
    · exact ae_of_all _ fun _ _ hn => (hn ha).elim
    have hempty : (s d)ᶜ ∩ C ⁻¹' {a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ha ((Set.mem_singleton_iff.mp hx.2) ▸ hmiss x d hx.1)
    have hi := OrdinaryV89.conditionalLaw_setLIntegral μ hG hC a (hs d).compl
    rw [hempty, measure_empty, lintegral_eq_zero_iff'
      (((OrdinaryV89.conditionalLaw_measurable μ G C a).mono hG le_rfl).ennreal_ofReal.aemeasurable)] at hi
    have hae := (ae_restrict_iff' (hG _ (hs d).compl)).mp hi
    filter_upwards [hae] with x hx hxd _
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hxd)) ENNReal.toReal_nonneg
  let g (d : ι) := (s d).indicator (fun _ : Ω => Real.log (N d + 1))
  have hint (d : ι) : Integrable (g d) μ :=
    (integrable_const _).indicator (hG _ (hs d))
  have hpoint : ∀ᵐ x ∂μ, entropyReal (p x) ≤ ∑ d, g d x := by
    filter_upwards [OrdinaryV89.conditionalLaw_ae_isProbabilityVector μ hG hC, hzero]
      with x hp hz
    let allowed (d : ι) : Finset (Fin (N d + 1)) :=
      if x ∈ s d then Finset.univ else {0}
    let Q := Fintype.piFinset allowed
    have hsub : ∀ a ∈ Function.support (p x), decode a ∈ Q := by
      intro a ha
      apply Fintype.mem_piFinset.mpr
      intro d
      by_cases hxd : x ∈ s d
      · simp [allowed, hxd]
      · have hd : decode a d = 0 := by
          by_contra hne
          exact ha (hz a d hxd hne)
        simp [allowed, hxd, hd]
    have hcard : (Function.support (p x)).ncard ≤ Q.card := by
      let S := (Set.toFinite (Function.support (p x))).toFinset
      rw [Set.ncard_eq_toFinset_card]
      exact (Finset.card_map (s := S) decode.toEmbedding).symm.le.trans
        (Finset.card_le_card fun b hb => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
          exact hsub a (by simpa [S] using ha))
    have hpos : 0 < (Function.support (p x)).ncard := by
      apply (Set.ncard_pos (Set.toFinite _)).2
      by_contra hn
      have hall : ∀ a, p x a = 0 := fun a => by
        by_contra hne
        exact hn ⟨a, hne⟩
      have hsum : (∑' a, ENNReal.ofReal (p x a)) = 1 := hp.2
      simp [hall] at hsum
    have hlog : Real.log (Q.card : ℝ) = ∑ d, g d x := by
      rw [Fintype.card_piFinset, Nat.cast_prod, Real.log_prod]
      · apply Finset.sum_congr rfl
        intro d _
        by_cases hxd : x ∈ s d <;> simp [allowed, g, hxd]
      · intro d _
        by_cases hxd : x ∈ s d
        · simp [allowed, hxd, ne_of_gt (show 0 < (N d : ℝ) + 1 by positivity)]
        · simp [allowed, hxd]
    rw [← hlog]
    have hlog₀ : 0 ≤ Real.log (Q.card : ℝ) := Real.log_nonneg
      (by exact_mod_cast hpos.trans_le hcard)
    apply ENNReal.toReal_le_of_le_ofReal hlog₀
    exact (ApEntropy.entropySupportBound hp (Set.toFinite _)).trans
      (ENNReal.ofReal_le_ofReal (Real.log_le_log (by exact_mod_cast hpos)
        (by exact_mod_cast hcard)))
  rw [OrdinaryV89.conditionalEntropyReal_eq_integral μ hG C
    (OrdinaryV89.conditionalEntropy_ne_top_of_finite μ G C)]
  calc
    _ ≤ ∫ x, ∑ d, g d x ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        (integrable_finsetSum _ fun d _ => hint d) hpoint
    _ = _ := by
      rw [integral_finsetSum _ fun d _ => hint d]
      apply Finset.sum_congr rfl
      intro d _
      rw [integral_indicator_const _ (hG _ (hs d)), smul_eq_mul, mul_comm]


private theorem row_card_le (T₀ : Cutoff) (n : ℕ) (form : AffineGroupsSpec.Reading) :
    ((rowPositions T₀ n form).card : ℝ) ≤
      ((form.slope.val : ℝ) + 4 * form.intercept.natAbs + 1) * ((n : ℝ) + T₀.val + 1) := by
  let x : ℝ := -2 * (form.intercept.natAbs : ℝ) * T₀.val
  let y : ℝ := (form.slope.val : ℝ) * n + 2 * (form.intercept.natAbs : ℝ) * T₀.val
  let w := ⌊y⌋ + 1 - ⌈x⌉
  change ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) ≤ _
  rw [Int.card_Icc]
  change (w.toNat : ℝ) ≤ _
  have hT := T₀.property
  have ha : 0 ≤ (form.slope.val : ℝ) := by positivity
  have hb : 0 ≤ (form.intercept.natAbs : ℝ) := by positivity
  have hn : 0 ≤ (n : ℝ) := by positivity
  by_cases hw : 0 ≤ w
  · have he : (w.toNat : ℝ) = (w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw
    have hf := Int.floor_le y
    have hc := Int.le_ceil x
    rw [he]
    simp only [w, Int.cast_sub, Int.cast_add, Int.cast_one]
    dsimp [x, y] at hf hc
    nlinarith [mul_nonneg ha hT.le, mul_nonneg hb hn, mul_nonneg hb hT.le]
  · rw [Int.toNat_of_nonpos (le_of_not_ge hw), Nat.cast_zero]
    positivity

theorem entropyBound : entropyBoundStatement := by
  intro k v A r R
  let D (l : Fin r) : ℝ :=
    (R.forms l).slope.val + 4 * (R.forms l).intercept.natAbs + 1
  let L (l : Fin r) : ℝ := Real.log ((R.alphabet l : ℝ) + 1)
  have hL (l : Fin r) : 0 ≤ L l :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  let C := 1 + ∑ l, D l * L l
  have hsum : 0 ≤ ∑ l, D l * L l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (by unfold D; positivity) (hL l)
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro lambda₀ Y B T₀ q₀ F₀ hbelow hcover n
  let P := A.prefixModel.toPrefixData
  let t := scaledCutoff B T₀
  let μ : Measure[P.completedSpace] (PositiveRecord k) := CodingSeedSpec.completedPrefix P t
  let : IsProbabilityMeasure μ := CodingSeed.completedPrefix_probability P t
  let s (d : Address R T₀ n) := {y | RecordsAt R lambda₀ Y d.1 d.2.val y}
  have hG : P.lowPrimeInformation F₀ ≤ P.completedSpace := CodingModel.information_le_completed P F₀
  have hs (d : Address R T₀ n) : MeasurableSet[P.lowPrimeInformation F₀] (s d) :=
    AffineRecordCode.recordsAt_prior R lambda₀ Y F₀ d.1 d.2.val hcover.1
  have hC := AffineRecordCode.measurable_message R lambda₀ Y T₀ n
  have hmiss (x : PositiveRecord k) (d : Address R T₀ n) (hx : x ∉ s d) :
      (reportEquiv R T₀ n).symm (message R lambda₀ Y T₀ n x) d = 0 := by
    classical
    have hx' : ¬ RecordsAt R lambda₀ Y d.1 d.2.val x := hx
    simp only [message, Equiv.symm_apply_apply, reports, ite_eq_right hx']
  have hb := @entropy_le_recorded_sum _ _ _ P.completedSpace _ _ _ _ μ _
    (P.lowPrimeInformation F₀) hG _ hC (fun d => R.alphabet d.1) (reportEquiv R T₀ n).symm s hs hmiss
  let τ := countTail (primeWindow lambda₀ Y) (productLength Y + extraCount lambda₀)
  have hτ : 0 ≤ τ := ENNReal.toReal_nonneg
  have hprob (d : Address R T₀ n) : @Measure.real _ P.completedSpace μ (s d) = τ := by
    unfold Measure.real
    rw [CodingSeed.completedPrefix_apply P t (hG _ (hs d))]
    exact recordingProbability R lambda₀ Y B T₀ hbelow d.1 d.2.val
  change K₀ R lambda₀ Y B T₀ n F₀ ≤ _
  calc
    K₀ R lambda₀ Y B T₀ n F₀ ≤ ∑ d : Address R T₀ n, L d.1 * τ := by
      simpa only [hprob, L, K₀, CodingSeedSpec.messageEntropy] using hb
    _ = (∑ l : Fin r, ((rowPositions T₀ n (R.forms l)).card : ℝ) * L l) * τ := by
      rw [Fintype.sum_sigma, Finset.sum_mul]
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ C * ((n : ℝ) + T₀.val + 1) * τ := by
      apply mul_le_mul_of_nonneg_right _ hτ
      have hnt : 0 ≤ (n : ℝ) + T₀.val + 1 := by linarith [T₀.property, Nat.cast_nonneg (α := ℝ) n]
      calc
        _ ≤ ∑ l : Fin r, (D l * L l) * ((n : ℝ) + T₀.val + 1) := by
          apply Finset.sum_le_sum
          intro l _
          rw [mul_right_comm (D l)]
          exact mul_le_mul_of_nonneg_right (row_card_le T₀ n (R.forms l)) (hL l)
        _ = (∑ l, D l * L l) * ((n : ℝ) + T₀.val + 1) := (Finset.sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hnt

theorem eventualEntropy : eventualEntropyStatement := by
  intro k v A r R B q₀ η hη hη'
  obtain ⟨C, hC, hbound⟩ := entropyBound R
  obtain ⟨L, hL, hgate⟩ := AffineGates.countingEstimates η hη hη'
  refine ⟨L, hL, ?_⟩
  intro lambda₀ hlam c hc
  let ε := η / (4 * C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let U := 1 + ∑ l : Fin r, ((R.forms l).slope.val + (R.forms l).intercept.natAbs : ℕ)
  filter_upwards [hgate lambda₀ hlam c hc ε hε, eventually_ge_atTop (U : ℝ)]
    with Y htail hY
  have hbelow : AffineGroupsSpec.readingsBelow R.forms Y := by
    intro l
    have hs : (R.forms l).slope.val + (R.forms l).intercept.natAbs ≤ U - 1 := by
      simp only [U, Nat.add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun l => (R.forms l).slope.val +
        (R.forms l).intercept.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have hlt : (R.forms l).slope.val + (R.forms l).intercept.natAbs < U := by
      have : 0 < U := by dsimp [U]; positivity
      omega
    have ha : ((R.forms l).slope.val : ℝ) < (U : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ _).trans_lt hlt
    have hb : ((R.forms l).intercept.natAbs : ℝ) < (U : ℝ) := by
      exact_mod_cast (Nat.le_add_left _ _).trans_lt hlt
    exact ⟨ha.trans_le hY, hb.trans_le hY⟩
  intro T₀ hm F₀ hcover
  let K := productLength Y
  let E := divisorSet (primeWindow lambda₀ Y) K T₀.val
  let M₀ := weightCap E K (cutoffCount lambda₀)
  let τ := countTail (primeWindow lambda₀ Y) (K + extraCount lambda₀)
  have htail' : M₀ * τ ≤ ε := (htail T₀.val hm).1
  have hM : 0 ≤ M₀ := zero_le_one.trans (le_max_left _ _)
  have hτ : 0 ≤ τ := ENNReal.toReal_nonneg
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (T₀.val + 1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * M₀ / η)] with n hn hN
  have hn' : 0 < (n : ℝ) := by linarith [T₀.property]
  refine ⟨by exact_mod_cast hn', (div_le_iff₀ hn').2 ?_⟩
  have hfirst :
      M₀ * K₀ R lambda₀ Y B T₀ n F₀ ≤ η * n / 2 := by
    calc
      _ ≤ M₀ * (C * ((n : ℝ) + T₀.val + 1) * τ) :=
        mul_le_mul_of_nonneg_left (hbound lambda₀ Y B T₀ q₀ F₀ hbelow hcover n) hM
      _ = (M₀ * τ) * (C * ((n : ℝ) + T₀.val + 1)) := by ring
      _ ≤ ε * (C * ((n : ℝ) + T₀.val + 1)) :=
        mul_le_mul_of_nonneg_right htail' (mul_nonneg hC.le (by linarith [T₀.property] : 0 ≤ (n : ℝ) + T₀.val + 1))
      _ ≤ ε * (C * (2 * n)) := by gcongr; linarith
      _ = _ := by dsimp [ε]; field_simp; ring
  have hsecond : M₀ ≤ η * n / 2 := by
    have hh := (div_le_iff₀ hη).mp hN
    nlinarith
  rw [mul_add, mul_one]
  linarith

end

end OrdinaryV89.AffineRecordCost
