import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineMixGate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineGroups
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCondLimit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace OrdinaryV89.AffineMixGate

open AffineGroupsSpec AffineCentreSpec

noncomputable section

@[instance_reducible] private def coordinateField {Ω : Type*} (z : Ω → ProfiniteInt)
    (S : Set Nat.Primes) : MeasurableSpace Ω :=
  ⨆ p ∈ S, MeasurableSpace.comap (fun x => z x p) inferInstance

private theorem coordinateField_mono {Ω : Type*} (z : Ω → ProfiniteInt) :
    Monotone (coordinateField z) :=
  fun _ _ h => iSup₂_le fun p hp => le_iSup₂_of_le p (h hp) le_rfl

private theorem coordinateField_le {Ω : Type*} [MeasurableSpace Ω]
    {z : Ω → ProfiniteInt} (hz : Measurable z) (S : Set Nat.Primes) :
    coordinateField z S ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun p _ => ((measurable_pi_apply p).comp hz).comap_le

private theorem independent_coordinates {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ProfiniteInt} (hz : Measurable z)
    (hmap : μ.map z = ProfiniteInt.haar) :
    iIndepFun (fun p x => z x p) μ := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun p => (measurable_pi_apply p).comp hz)).2
  have hlaw := ApResidueLaws.coordinateLaws
  change μ.map z = Measure.infinitePi (fun p => μ.map (fun x => z x p))
  rw [hmap, ProfiniteInt.haar]
  congr 1
  funext p
  rw [← Function.comp_def (f := fun w : ProfiniteInt => w p),
    ← Measure.map_map (measurable_pi_apply p) hz, hmap, hlaw.2 p]

private theorem independent_fields {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ProfiniteInt} (hz : Measurable z)
    (hmap : μ.map z = ProfiniteInt.haar) {S T : Set Nat.Primes} (hd : Disjoint S T) :
    Indep (coordinateField z S) (coordinateField z T) μ :=
  indep_iSup_of_disjoint (fun p => ((measurable_pi_apply p).comp hz).comap_le)
    (independent_coordinates hz hmap).iIndep hd

private def primeHit {Ω : Type*} (z : Ω → ProfiniteInt) (a : Reading) (p : Nat.Primes) :
    Set Ω := {x | primeDivides p (affineValue a 1 (z x))}

private instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

private theorem primeHit_eq {Ω : Type*} (z : Ω → ProfiniteInt) (a : Reading)
    (p : Nat.Primes) :
    primeHit z a p = {x | (a.slope.val : ZMod p.val) *
      ProfiniteInt.residue p.val (z x) + (a.intercept : ZMod p.val) = 0} := by
  ext x
  simp [primeHit, primeDivides, ProfiniteInt.Divides, affineValue]

private theorem measurable_primeHit {Ω : Type*} (z : Ω → ProfiniteInt)
    (a : Reading) (p : Nat.Primes) :
    MeasurableSet[MeasurableSpace.comap (fun x => z x p) inferInstance] (primeHit z a p) := by
  rw [primeHit_eq]
  let f : ZMod (p.val ^ 1) →+* ZMod p.val := ZMod.castHom (by simp) _
  have hred (x : Ω) : ProfiniteInt.residue p.val (z x) =
      f (LocalUniformity.Compatible.residue p.val 1 (z x p)) := by
    rw [← ProfiniteInt.residue_at_prime_power]
    exact (ProfiniteInt.residue_compatible p.val (p.val ^ 1) (by simp) (z x)).symm
  simp_rw [hred]
  refine ⟨{w | (a.slope.val : ZMod p.val) *
    f (LocalUniformity.Compatible.residue p.val 1 w) + (a.intercept : ZMod p.val) = 0}, ?_, rfl⟩
  have hf : Measurable (fun w => f (LocalUniformity.Compatible.residue p.val 1 w)) :=
    Measurable.of_discrete.comp
      (LocalUniformity.Compatible.Results.residue_continuous p.val 1).measurable
  exact measurableSet_eq_fun ((measurable_const.mul hf).add measurable_const) measurable_const

private theorem measure_primeHit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {z : Ω → ProfiniteInt} (hz : Measurable z)
    (hmap : μ.map z = ProfiniteInt.haar) (a : Reading) (p : Nat.Primes)
    (ha : a.slope.val < p.val) :
    μ (primeHit z a p) = (p.val : ℝ≥0∞)⁻¹ := by
  let b : ZMod p.val := a.slope.val
  have hb : b ≠ 0 := by
    intro he
    exact (not_le_of_gt ha) (Nat.le_of_dvd a.slope.property ((ZMod.natCast_eq_zero_iff ..).mp he))
  let t : ZMod p.val := -(a.intercept : ZMod p.val) / b
  have he : primeHit z a p = z ⁻¹' {w | ProfiniteInt.residue p.val w = t} := by
    rw [primeHit_eq]
    ext x
    change b * ProfiniteInt.residue p.val (z x) + (a.intercept : ZMod p.val) = 0 ↔
      ProfiniteInt.residue p.val (z x) = t
    rw [← eq_neg_iff_add_eq_zero, mul_comm, eq_div_iff hb]
  rw [he, ← Measure.map_apply hz (ProfiniteInt.isClopen_residue_fiber p.val t).1.measurableSet,
    hmap, ProfiniteInt.haar_residue_mass]

private theorem measure_block_intersection {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ProfiniteInt}
    (hz : Measurable z) (hmap : μ.map z = ProfiniteInt.haar)
    (S : ι → Set Nat.Primes) (A : ι → Set Ω)
    (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (hA : ∀ i, MeasurableSet[coordinateField z (S i)] (A i)) (s : Finset ι) :
    μ (⋂ i ∈ s, A i) = ∏ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hd : Disjoint (S j) (⋃ i ∈ s, S i) := by
      simp only [Set.disjoint_iUnion_right]
      exact fun i hi => hS (fun h => hj (h ▸ hi))
    have hm : MeasurableSet[coordinateField z (⋃ i ∈ s, S i)] (⋂ i ∈ s, A i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi =>
        coordinateField_mono z (subset_iUnion₂ i hi) _ (hA i)
    rw [Finset.set_biInter_insert, Finset.prod_insert hj,
      (Indep_iff _ _ _).mp (independent_fields hz hmap hd) _ _ (hA j) hm, ih]

private def groupHit {Ω : Type*} (z : Ω → ProfiniteInt) (a : Reading)
    (S : Finset Nat.Primes) : Set Ω :=
  ⋃ p ∈ S, primeHit z a p

private theorem measurable_groupHit {Ω : Type*} (z : Ω → ProfiniteInt) (a : Reading)
    (S : Finset Nat.Primes) :
    MeasurableSet[coordinateField z (S : Set Nat.Primes)] (groupHit z a S) :=
  MeasurableSet.biUnion S.countable_toSet fun p hp =>
    (le_iSup₂_of_le p hp le_rfl : MeasurableSpace.comap (fun x => z x p) inferInstance ≤
      coordinateField z (S : Set Nat.Primes)) _ (measurable_primeHit z a p)

private theorem real_group_hit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ProfiniteInt}
    (hz : Measurable z) (hmap : μ.map z = ProfiniteInt.haar)
    (a : Reading) (S : Finset Nat.Primes) (ha : ∀ p ∈ S, a.slope.val < p.val) :
    μ.real (groupHit z a S) = 1 - ∏ p ∈ S, (1 - (p.val : ℝ)⁻¹) := by
  have hmiss : (groupHit z a S)ᶜ = ⋂ p ∈ S, (primeHit z a p)ᶜ := by
    simp [groupHit]
  have hm (p : Nat.Primes) : MeasurableSet (primeHit z a p) :=
    ((measurable_pi_apply p).comp hz).comap_le _ (measurable_primeHit z a p)
  have hp : μ (⋂ p ∈ S, (primeHit z a p)ᶜ) = ∏ p ∈ S, μ (primeHit z a p)ᶜ :=
    (independent_coordinates hz hmap).meas_biInter fun p _ => (measurable_primeHit z a p).compl
  have hgroup := coordinateField_le hz (S : Set Nat.Primes) _ (measurable_groupHit z a S)
  rw [← compl_compl (groupHit z a S), measureReal_compl hgroup.compl, probReal_univ,
    hmiss, measureReal_def, hp, ENNReal.toReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro p hps
  rw [← measureReal_def, measureReal_compl (hm p), probReal_univ, measureReal_def,
    measure_primeHit hz hmap a p (ha p hps), ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem group_subset {P : Finset Nat.Primes} {r h : ℕ} (D : PrimePartition P r h)
    (i : Fin r × Fin h) : D.groups i ⊆ P := by
  intro p hp
  rw [← D.cover]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩

private def gateEvent {Ω : Type*} (z : Ω → ProfiniteInt)
    {P : Finset Nat.Primes} {r h : ℕ} (D : PrimePartition P r h)
    (readings : Fin r → Reading) : Set Ω := ⋂ i, groupHit z (readings i.1) (D.groups i)

private theorem measurable_gateEvent {Ω : Type*} (z : Ω → ProfiniteInt)
    {P : Finset Nat.Primes} {r h : ℕ} (D : PrimePartition P r h) (readings : Fin r → Reading) :
    MeasurableSet[coordinateField z (P : Set Nat.Primes)] (gateEvent z D readings) :=
  MeasurableSet.iInter fun i => coordinateField_mono z (group_subset D i) _
    (measurable_groupHit z (readings i.1) (D.groups i))

private theorem gate_eq_indicator {Ω : Type*} (z : Ω → ProfiniteInt)
    {P : Finset Nat.Primes} {r h : ℕ} (D : PrimePartition P r h)
    (readings : Fin r → Reading) :
    (fun x => gate D readings (z x)) = (gateEvent z D readings).indicator (1 : Ω → ℝ) := by
  classical
  funext x
  have hx : x ∈ gateEvent z D readings ↔ hit D readings (z x) := by
    simp [gateEvent, groupHit, primeHit, hit]
  simp [gate, Set.indicator, hx]

private theorem integral_gate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ProfiniteInt}
    (hz : Measurable z) (hmap : μ.map z = ProfiniteInt.haar)
    {P : Finset Nat.Primes} {r h : ℕ} (D : PrimePartition P r h) (readings : Fin r → Reading)
    (ha : ∀ i : Fin r, ∀ p ∈ P, (readings i).slope.val < p.val) :
    (∫ x, gate D readings (z x) ∂μ) =
      ∏ i, (1 - ∏ p ∈ D.groups i, (1 - (p.val : ℝ)⁻¹)) := by
  rw [gate_eq_indicator, integral_indicator_one
    (coordinateField_le hz (P : Set Nat.Primes) _ (measurable_gateEvent z D readings))]
  have hp := measure_block_intersection hz hmap
    (fun i => (D.groups i : Set Nat.Primes)) (fun i => groupHit z (readings i.1) (D.groups i))
    (fun _ _ hij => Finset.disjoint_coe.mpr (D.disjoint hij))
    (fun i => measurable_groupHit z (readings i.1) (D.groups i)) Finset.univ
  have hp' : μ (gateEvent z D readings) = ∏ i, μ (groupHit z (readings i.1) (D.groups i)) := by
    simpa [gateEvent] using hp
  rw [measureReal_def, hp', ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact real_group_hit hz hmap _ _ fun p hp => ha i.1 p (group_subset D i hp)

private theorem miss_product_tendsto (S : ℝ → Finset Nat.Primes) (b : ℝ)
    (hS : ∀ Y p, p ∈ S Y → Y < (p.val : ℝ))
    (hb : Tendsto (fun Y => reciprocalSum (S Y)) atTop (𝓝 b)) :
    Tendsto (fun Y => ∏ p ∈ S Y, (1 - (p.val : ℝ)⁻¹)) atTop (𝓝 (Real.exp (-b))) := by
  let x (p : Nat.Primes) : ℝ := (p.val : ℝ)⁻¹
  let L (Y : ℝ) := ∑ p ∈ S Y, Real.log (1 - x p)
  have hd : Tendsto (fun Y : ℝ => 1 - Y⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hlo : Tendsto (fun Y => -(reciprocalSum (S Y) / (1 - Y⁻¹))) atTop (𝓝 (-b)) := by
    simpa using (hb.div hd one_ne_zero).neg
  have hlim : Tendsto L atTop (𝓝 (-b)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hb.neg ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
      have hdpos : 0 < 1 - Y⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hY)
      have hl (p : Nat.Primes) (hp : p ∈ S Y) :
          -(x p / (1 - Y⁻¹)) ≤ Real.log (1 - x p) := by
        have hx : 0 ≤ x p := by dsimp [x]; positivity
        have hxY : x p ≤ Y⁻¹ :=
          (inv_le_inv₀ ((zero_lt_one.trans hY).trans (hS Y p hp)) (zero_lt_one.trans hY)).2
            (hS Y p hp).le
        have hpos : 0 < 1 - x p := by linarith
        have hlog := Real.one_sub_inv_le_log_of_pos hpos
        have hdiv : x p / (1 - Y⁻¹) ≥ x p / (1 - x p) :=
          div_le_div_of_nonneg_left hx hdpos (by linarith)
        calc
          -(x p / (1 - Y⁻¹)) ≤ -(x p / (1 - x p)) := neg_le_neg hdiv
          _ = 1 - (1 - x p)⁻¹ := by field_simp; ring
          _ ≤ _ := hlog
      simpa only [reciprocalSum, x, Finset.sum_div, Finset.sum_neg_distrib, L] using
        Finset.sum_le_sum (fun p hp => hl p hp)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
      have hl (p : Nat.Primes) (hp : p ∈ S Y) : Real.log (1 - x p) ≤ -x p := by
        have hpos : 0 < 1 - x p :=
          sub_pos.mpr (inv_lt_one_of_one_lt₀ (hY.trans (hS Y p hp)))
        linarith [Real.log_le_sub_one_of_pos hpos]
      simpa only [reciprocalSum, x, Finset.sum_neg_distrib, L] using
        Finset.sum_le_sum (fun p hp => hl p hp)
  refine ((Real.continuous_exp.tendsto _).comp hlim).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
  have hp (p : Nat.Primes) (hps : p ∈ S Y) : 0 < 1 - x p :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (hY.trans (hS Y p hps)))
  change Real.exp (L Y) = _
  rw [show L Y = Real.log (∏ p ∈ S Y, (1 - x p)) from
    (Real.log_prod (fun p hps => (hp p hps).ne')).symm,
    Real.exp_log (Finset.prod_pos hp)]

private theorem gate_mean_limit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ProfiniteInt}
    (hz : Measurable z) (hmap : μ.map z = ProfiniteInt.haar)
    {lambda₀ : ℝ} {r : ℕ} (readings : Fin r → Reading)
    (D : ∀ Y : ℝ, PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀))
    (hD : ∀ i, Tendsto (fun Y => reciprocalSum ((D Y).groups i)) atTop
      (𝓝 (beta lambda₀ r))) :
    Tendsto (fun Y => ∫ x, gate (D Y) readings (z x) ∂μ) atTop
      (𝓝 (gateConstant lambda₀ r)) := by
  have hwindow (Y : ℝ) (p : Nat.Primes) (hp : p ∈ primeWindow lambda₀ Y) :
      Y < (p.val : ℝ) := ((AffineCentre.mem_primeWindow lambda₀ Y p).mp hp).1
  have hlim := tendsto_finsetProd Finset.univ
    (fun i _ => (tendsto_const_nhds (x := (1 : ℝ))).sub
      (miss_product_tendsto (fun Y => (D Y).groups i) (beta lambda₀ r)
        (fun Y p hp => hwindow Y p (group_subset (D Y) i hp)) (hD i)))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hlim
  refine hlim.congr' ?_
  let B := Finset.univ.sup fun i => (readings i).slope.val
  filter_upwards [eventually_gt_atTop (B : ℝ)] with Y hY
  symm
  apply integral_gate hz hmap
  intro i p hp
  have hB : (readings i).slope.val ≤ B := Finset.le_sup (f := fun j => (readings j).slope.val) (Finset.mem_univ i)
  exact_mod_cast (show ((readings i).slope.val : ℝ) < p.val from
    (Nat.cast_le.mpr hB).trans_lt (hY.trans (hwindow Y p hp)))

private theorem coordinateField_exhaustion {Ω : Type*} (z : Ω → ProfiniteInt) :
    (⨆ n : ℕ, coordinateField z {p | p.val ≤ n}) = coordinateField z univ := by
  apply le_antisymm
  · exact iSup_le fun n => coordinateField_mono z (subset_univ _)
  · refine iSup₂_le fun p _ => le_iSup_of_le p.val ?_
    exact le_iSup₂_of_le p (show p.val ≤ p.val from le_rfl) le_rfl

private theorem norm_gate_le_one {P : Finset Nat.Primes} {r h : ℕ}
    (D : PrimePartition P r h) (readings : Fin r → Reading) (w : ProfiniteInt) :
    ‖gate D readings w‖ ≤ 1 := by
  classical
  unfold gate
  split <;> simp

private theorem mixing_of_gate_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → ProfiniteInt}
    (hz : Measurable z) (hmap : μ.map z = ProfiniteInt.haar)
    {lambda₀ c : ℝ} {r : ℕ} (readings : Fin r → Reading)
    (D : ∀ Y : ℝ, PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀))
    (hmean : Tendsto (fun Y => ∫ x, gate (D Y) readings (z x) ∂μ) atTop (𝓝 c))
    {F : Ω → ℝ} (hF : Integrable F μ) :
    Tendsto (fun Y => ∫ x, F x * gate (D Y) readings (z x) ∂μ)
      atTop (𝓝 (c * ∫ x, F x ∂μ)) := by
  let T (n : ℕ) : Set Nat.Primes := {p | p.val ≤ n}
  let m n := coordinateField z (T n)
  let H := μ[F | coordinateField z univ]
  let Hn n := μ[F | m n]
  let G Y x := gate (D Y) readings (z x)
  have hm n : m n ≤ mΩ := coordinateField_le hz (T n)
  have hmAll := coordinateField_le hz univ
  have hHn (n) : Integrable (Hn n) μ := integrable_condExp
  have hH : Integrable H μ := integrable_condExp
  have hG (Y) :
      @Measurable Ω ℝ (coordinateField z (primeWindow lambda₀ Y : Set Nat.Primes)) _ (G Y) := by
    dsimp only [G]
    rw [gate_eq_indicator]
    exact measurable_const.indicator (measurable_gateEvent z (D Y) readings)
  have hG' Y : Measurable (G Y) :=
    (hG Y).mono (coordinateField_le hz _) le_rfl
  have hgBound Y : ∀ᵐ x ∂μ, ‖G Y x‖ ≤ 1 :=
    Eventually.of_forall fun x => norm_gate_le_one (D Y) readings (z x)
  have hreplace (Y) : (∫ x, F x * G Y x ∂μ) = ∫ x, H x * G Y x ∂μ := by
    let A := gateEvent z (D Y) readings
    have hA : MeasurableSet[coordinateField z univ] A :=
      coordinateField_mono z (subset_univ _) _ (measurable_gateEvent z (D Y) readings)
    have hEq (f : Ω → ℝ) : (fun x => f x * G Y x) = A.indicator f := by
      have hg : G Y = A.indicator (1 : Ω → ℝ) := gate_eq_indicator z (D Y) readings
      rw [hg]
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [hEq F, hEq H, integral_indicator (hmAll _ hA), integral_indicator (hmAll _ hA)]
    exact (setIntegral_condExp hmAll hF hA).symm
  have happrox : Tendsto (fun n => ∫ x, ‖Hn n x - H x‖ ∂μ) atTop (𝓝 0) := by
    have h := ApCondLimit.l1Convergence m hm
      (fun i j hij => coordinateField_mono z (fun _ hp => le_trans hp hij)) F hF
    simpa only [m, T, coordinateField_exhaustion, H, Hn] using h
  have hfactor (n) : ∀ᶠ Y in atTop,
      (∫ x, Hn n x * G Y x ∂μ) = (∫ x, F x ∂μ) * ∫ x, G Y x ∂μ := by
    filter_upwards [eventually_gt_atTop (n : ℝ)] with Y hY
    have hd : Disjoint (T n) (primeWindow lambda₀ Y : Set Nat.Primes) := by
      refine Set.disjoint_left.mpr fun p hp hpy => ?_
      have hp' : (p.val : ℝ) ≤ n := Nat.cast_le.mpr hp
      exact (not_lt_of_ge hp') (hY.trans ((AffineCentre.mem_primeWindow lambda₀ Y p).mp hpy).1)
    have hind : IndepFun (Hn n) (G Y) μ := by
      rw [IndepFun_iff_Indep, Indep_iff]
      have hmeas : @Measurable Ω ℝ (m n) _ (Hn n) := stronglyMeasurable_condExp.measurable
      intro A B hA hB
      exact (Indep_iff _ _ _).mp (independent_fields hz hmap hd) A B
        (hmeas.comap_le _ hA) ((hG Y).comap_le _ hB)
    rw [hind.integral_fun_mul_eq_mul_integral (hHn n).aestronglyMeasurable
      (hG' Y).aestronglyMeasurable, integral_condExp (hm n)]
  have herror n Y : dist (∫ x, H x * G Y x ∂μ) (∫ x, Hn n x * G Y x ∂μ) ≤
      ∫ x, ‖Hn n x - H x‖ ∂μ := by
    have hmul (f : Ω → ℝ) (hf : Integrable f μ) : Integrable (fun x => f x * G Y x) μ :=
      hf.mul_bdd (hG' Y).aestronglyMeasurable (hgBound Y)
    rw [dist_comm, Real.dist_eq, ← integral_sub (hmul _ (hHn n)) (hmul _ hH)]
    simp only [← sub_mul, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono_ae ((hmul _ ((hHn n).sub hH)).norm) (((hHn n).sub hH).norm) ?_
    filter_upwards [hgBound Y] with x hx
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hx
  have ht : Tendsto (fun Y => (∫ x, F x ∂μ) * ∫ x, G Y x ∂μ)
      atTop (𝓝 (c * ∫ x, F x ∂μ)) := by
    simpa only [mul_comm c] using hmean.const_mul (∫ x, F x ∂μ)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.mp happrox).2 _ hhalf).exists
  filter_upwards [hfactor n, Metric.tendsto_nhds.mp ht (ε / 2) hhalf] with Y hfY htY
  rw [hreplace Y]
  calc
    _ ≤ dist (∫ x, H x * G Y x ∂μ) (∫ x, Hn n x * G Y x ∂μ) +
        dist (∫ x, Hn n x * G Y x ∂μ) _ := dist_triangle _ _ _
    _ < ε := by
      have he := herror n Y
      rw [hfY]
      rw [hfY] at he
      linarith

theorem mixGate : AffineMixGateSpec.mixGateStatement := by
  intro Ω mΩ model lambda₀ _ r _ readings D hD
  let t : CodingModelSpec.Cutoff := ⟨1, by norm_num⟩
  change ∀ (F : Ω → ℝ), AEMeasurable F (model.M t) → _
  let μ := model.M t
  let : IsProbabilityMeasure μ := model.probability t
  have hz := model.measurable_z
  have hpair : Measurable (fun x => (model.u x, model.z x)) := model.measurable_u.prodMk hz
  have hlaw := model.joint_law t
  have hmass := congrArg (fun ν : Measure (ℝ × ProfiniteInt) => ν univ) hlaw
  have : IsProbabilityMeasure ProfiniteInt.haar := ProfiniteInt.haar_probability
  rw [Measure.map_apply hpair MeasurableSet.univ, preimage_univ, measure_univ,
    Measure.prod_apply MeasurableSet.univ] at hmass
  have hu : CodingModelSpec.uniformPrefix t univ = 1 := by simpa using hmass.symm
  have hmap : μ.map model.z = ProfiniteInt.haar := by
    change μ.map (Prod.snd ∘ fun x => (model.u x, model.z x)) = _
    rw [← Measure.map_map measurable_snd hpair, hlaw, Measure.map_snd_prod, hu, one_smul]
  intro F hF hBound
  obtain ⟨C, hC⟩ := hBound
  have hInt : Integrable F μ :=
    (integrable_const (|C|)).mono' hF.aestronglyMeasurable
      (hC.mono fun _ hc => hc.trans (le_abs_self C))
  exact mixing_of_gate_mean hz hmap readings D (gate_mean_limit hz hmap readings D hD) hInt

theorem mixGateComplex : AffineMixGateSpec.mixGateComplexStatement := by
  intro Ω mΩ model lambda₀ hlambda r hr readings D hD
  let t : CodingModelSpec.Cutoff := ⟨1, by norm_num⟩
  let μ := model.M t
  change ∀ (F : Ω → ℂ), AEMeasurable F μ → _
  let : IsProbabilityMeasure μ := model.probability t
  intro F hF hBound
  let G Y x := gate (D Y) readings (model.z x)
  let c := gateConstant lambda₀ r
  obtain ⟨C, hC⟩ := hBound
  have hInt : Integrable F μ :=
    (integrable_const (|C|)).mono' hF.aestronglyMeasurable
      (hC.mono fun _ hc => hc.trans (le_abs_self C))
  have hprod (Y : ℝ) : Integrable (fun x => F x * (G Y x : ℂ)) μ := by
    have hg : Measurable (G Y) :=
      (AffineGroups.measurable_gate (D Y) readings).comp model.measurable_z
    refine hInt.mul_bdd (c := 1) (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      simpa only [Complex.norm_real] using norm_gate_le_one (D Y) readings (model.z x)
  have hre := mixGate model lambda₀ hlambda r hr readings D hD (fun x => (F x).re)
    (Complex.continuous_re.measurable.comp_aemeasurable hF)
    ⟨C, hC.mono fun x hx => (Complex.abs_re_le_norm (F x)).trans hx⟩
  have him := mixGate model lambda₀ hlambda r hr readings D hD (fun x => (F x).im)
    (Complex.continuous_im.measurable.comp_aemeasurable hF)
    ⟨C, hC.mono fun x hx => (Complex.abs_im_le_norm (F x)).trans hx⟩
  have hlim := ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  rw [Function.comp_def, Function.comp_def] at hlim
  have hc :
      ((c * ∫ x, (F x).re ∂μ : ℝ) : ℂ) +
        ((c * ∫ x, (F x).im ∂μ : ℝ) : ℂ) * Complex.I = (c : ℂ) * ∫ x, F x ∂μ := by
    push_cast
    rw [mul_assoc, ← mul_add]
    congr 1
    exact integral_re_add_im hInt
  rw [hc] at hlim
  refine hlim.congr fun Y => ?_
  change ((∫ x, (F x).re * G Y x ∂μ : ℝ) : ℂ) +
    ((∫ x, (F x).im * G Y x ∂μ : ℝ) : ℂ) * Complex.I = ∫ x, F x * (G Y x : ℂ) ∂μ
  have h := integral_re_add_im (hprod Y)
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex,
    Complex.re_mul_ofReal, Complex.im_mul_ofReal] at h
  exact h

end

end OrdinaryV89.AffineMixGate
