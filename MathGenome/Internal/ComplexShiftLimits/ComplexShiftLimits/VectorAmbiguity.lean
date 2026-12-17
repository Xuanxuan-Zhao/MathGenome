import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointMasked
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximateSelector
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorAmbiguity
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits.VectorAmbiguity

noncomputable section

open ResidueSpec (ProfiniteInt residueHaar translate)
open JointMaskedSpec (JointMaskedModelData jointMaskedRadius jointMaskedPhase)
open NoiseSpec (Torus torusCharacter)
open LatticeSpec (ExponentVector latticeRowMap)
open ApproximateSelectorSpec (LowerCoefficients fixedTopPaths minimumCost)
open TopCoordinatesSpec (phasePolynomialFiber binomialPhase)

variable {s b l m : ℕ}

abbrev degrees := @VectorAmbiguitySpec.degrees
abbrev localFactors := @VectorAmbiguitySpec.localFactors
abbrev active := @VectorAmbiguitySpec.active
abbrev signal := @VectorAmbiguitySpec.signal
abbrev radiusAgreement := @VectorAmbiguitySpec.radiusAgreement
abbrev admissible := @VectorAmbiguitySpec.admissible
abbrev ambiguity := @VectorAmbiguitySpec.ambiguity
abbrev window := VectorAmbiguitySpec.window
abbrev discrepancy := @VectorAmbiguitySpec.discrepancy
abbrev cost := @VectorAmbiguitySpec.cost
abbrev integratedCost := @VectorAmbiguitySpec.integratedCost
abbrev boundedRadius := VectorAmbiguitySpec.boundedRadius
abbrev radiusCost := @VectorAmbiguitySpec.radiusCost

open VectorAmbiguitySpec (Pair)

open private measurableMultiplier from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointMasked

private theorem measurable_radius (d : JointMaskedModelData s b l) (j : Fin s) :
    Measurable (fun z => jointMaskedRadius d z j) :=
  (measurableMultiplier d j).norm

private theorem measurable_localFactors (d : JointMaskedModelData s b l) :
    Measurable (localFactors d) := by
  apply Measurable.of_eval
  intro i
  exact (ComplexShiftLimits.measurableLocalCharacter _).mul
    (Circle.exp.continuous.measurable.comp (ComplexShiftLimits.measurableCentredSeries _))

private theorem continuous_character (u : ExponentVector m) :
    Continuous (torusCharacter u) :=
  continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (u i)

private theorem measurable_signal (d : JointMaskedModelData s b l) (u) :
    Measurable (signal d u) := by
  apply Measurable.mul
  · apply (continuous_character _).measurable.comp
    exact Measurable.of_eval fun j =>
      ComplexShiftLimits.unitPartMeasurable.comp (measurableMultiplier d j)
  · exact (continuous_character _).measurable.comp (measurable_localFactors d)

private theorem measurable_active (d : JointMaskedModelData s b l) (u) :
    MeasurableSet {z | active d z u} := by
  classical
  let S := fun j : Fin s => {z | latticeRowMap d.phase.basis u j ≠ 0 →
    0 < jointMaskedRadius d z j}
  have hS (j : Fin s) : MeasurableSet (S j) := by
    by_cases hj : latticeRowMap d.phase.basis u j = 0
    · simp [S, hj]
    · simpa [S, hj] using measurableSet_lt (measurable_const (a := (0 : ℝ)))
        (measurable_radius d j)
  by_cases h : NoiseSpec.torusFourierMoment (JointModelSpec.jointNoiseLaw d.phase) u = 0
  · simp [active, VectorAmbiguitySpec.active, h]
  · have he : {z | active d z u} = ⋂ j, S j := by
      ext z
      simp [S, active, VectorAmbiguitySpec.active, h]
    exact he ▸ MeasurableSet.iInter hS

private theorem translate_measurable (h : ℤ) : Measurable (translate h) :=
  (continuous_id.add continuous_const).measurable

private theorem ae_add {P : ProfiniteInt → Prop} (h : ∀ᵐ z ∂residueHaar, P z)
    (a : ProfiniteInt) : ∀ᵐ z ∂residueHaar, P (z + a) :=
  (measurePreserving_add_right residueHaar a).quasiMeasurePreserving.ae h

private theorem window_mono (m : ℕ) : Monotone (window m) := by
  intro n k hnk j hj
  simp only [window, VectorAmbiguitySpec.window, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc,
    Fintype.mem_piFinset] at hj ⊢
  exact ⟨⟨by omega, by omega⟩, fun i => ⟨by have := (hj.2 i).1; omega,
    by have := (hj.2 i).2; omega⟩⟩

private theorem window_exhausts (j : ℤ × ExponentVector m) : ∃ n, j ∈ window m n := by
  let n := j.1.natAbs + ∑ i, (j.2 i).natAbs
  refine ⟨n, ?_⟩
  simp only [window, VectorAmbiguitySpec.window, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc,
    Fintype.mem_piFinset]
  have h₁ : j.1.natAbs ≤ n := Nat.le_add_right _ _
  refine ⟨⟨by omega, by omega⟩, fun i => ?_⟩
  have h₂ : (j.2 i).natAbs ≤ ∑ i, (j.2 i).natAbs :=
    Finset.single_le_sum (fun a _ => Nat.zero_le ((j.2 a).natAbs)) (Finset.mem_univ i)
  have h₃ : (j.2 i).natAbs ≤ n := by dsimp [n]; omega
  exact ⟨by omega, by omega⟩

private theorem disc_nonneg (d : JointMaskedModelData s b l) a j z Q :
    0 ≤ discrepancy d a j z Q := by
  unfold discrepancy VectorAmbiguitySpec.discrepancy
  split <;> positivity

private theorem disc_bound (d : JointMaskedModelData s b l) a j z Q :
    discrepancy d a j z Q ≤ 2 := by
  unfold discrepancy VectorAmbiguitySpec.discrepancy
  split
  · exact norm_sub_le _ _ |>.trans (by norm_num)
  · norm_num

private theorem disc_measurable (d : JointMaskedModelData s b l) a j Q :
    Measurable (fun z => discrepancy d a j z Q) := by
  classical
  unfold discrepancy VectorAmbiguitySpec.discrepancy
  apply Measurable.ite ((measurable_active d j.2).preimage (translate_measurable j.1))
  · apply Measurable.norm
    apply Measurable.sub
    · exact measurable_subtype_coe.comp ((measurable_signal d j.2).comp
        (translate_measurable j.1))
    · exact measurable_subtype_coe.comp
        (((measurable_signal d j.2).comp
          ((translate_measurable j.1).comp (measurable_id.add_const a))).mul_const _)
  · exact measurable_const

private theorem continuous_fixed_character (k : Fin m → ℕ) (t : Torus m)
    (j : ℤ × ExponentVector m) :
    Continuous (fun q : LowerCoefficients k =>
      torusCharacter j.2 (fun i => fixedTopPaths t q i j.1)) := by
  apply (continuous_character j.2).comp
  exact continuous_pi fun i => (continuous_apply j.1).comp
    ((continuous_apply i).comp (ComplexShiftLimits.continuousFixedTopPaths k t))

private theorem disc_continuous (d : JointMaskedModelData s b l) (p : Pair (b + l)) j z :
    Continuous (fun q : LowerCoefficients (degrees d) =>
      discrepancy d p.1.toAdd j z (fixedTopPaths p.2 q)) := by
  classical
  unfold discrepancy VectorAmbiguitySpec.discrepancy
  split
  · apply Continuous.norm
    apply continuous_const.sub
    exact continuous_subtype_val.comp
      (continuous_const.mul (continuous_fixed_character (degrees d) p.2 j))
  · exact continuous_const

private theorem disc_zero_iff (d : JointMaskedModelData s b l) a j z Q :
    discrepancy d a j z Q = 0 ↔
      (active d (translate j.1 z) j.2 →
        signal d j.2 (translate j.1 z) =
          signal d j.2 (translate j.1 (z + a)) * torusCharacter j.2 (fun i => Q i j.1)) := by
  classical
  by_cases hj : active d (translate j.1 z) j.2
  · simp only [discrepancy, VectorAmbiguitySpec.discrepancy, ite_eq_left hj, norm_eq_zero,
      sub_eq_zero]
    exact ⟨fun h _ => Circle.coe_injective h, fun h => congrArg ((↑) : Circle → ℂ) (h hj)⟩
  · simp [VectorAmbiguitySpec.discrepancy, hj]

private theorem cost_nonneg (d : JointMaskedModelData s b l) p n z q :
    0 ≤ cost d p n z q :=
  Finset.sum_nonneg fun j _ => disc_nonneg d _ j z _

private theorem cost_bound (d : JointMaskedModelData s b l) p n z q :
    cost d p n z q ≤ (window (b + l) n).card * 2 := by
  unfold cost VectorAmbiguitySpec.cost
  exact Finset.sum_le_card_nsmul _ _ _ (fun j _ => disc_bound d _ j z _) |>.trans_eq
    (by simp [nsmul_eq_mul])

set_option linter.defProp false in
private def finite_cost_api (d : JointMaskedModelData s b l) (p : Pair (b + l)) :=
  ComplexShiftLimits.fixedTopFiniteCosts residueHaar (degrees d) p.2
    (discrepancy d p.1.toAdd) (window (b + l)) (window_mono _)
    (disc_nonneg d p.1.toAdd) (fun j _ => disc_measurable d p.1.toAdd j _)
    (disc_continuous d p)

private theorem measurable_minimum (d : JointMaskedModelData s b l) p n :
    Measurable (minimumCost (cost d p n)) := by
  obtain ⟨_, _, hm, _, _⟩ := finite_cost_api d p
  exact (hm n).1

private theorem minimum_nonneg (d : JointMaskedModelData s b l) p n z :
    0 ≤ minimumCost (cost d p n) z :=
  le_ciInf (cost_nonneg d p n z)

private theorem minimum_le (d : JointMaskedModelData s b l) p n z q :
    minimumCost (cost d p n) z ≤ cost d p n z q :=
  ciInf_le ⟨0, fun _ ⟨r, hr⟩ => hr ▸ cost_nonneg d p n z r⟩ q

private theorem integrable_minimum (d : JointMaskedModelData s b l) p n :
    Integrable (minimumCost (cost d p n)) residueHaar :=
  (integrable_const ((window (b + l) n).card * 2 : ℝ)).mono_nonneg
    (measurable_minimum d p n).aestronglyMeasurable
    (Eventually.of_forall (minimum_nonneg d p n))
    (Eventually.of_forall fun z => (minimum_le d p n z 1).trans (cost_bound d p n z 1))

theorem finiteCostTest : VectorAmbiguitySpec.finiteCostTestStatement := by
  classical
  intro s b l d p
  obtain ⟨_, _, hm, _, htest⟩ := finite_cost_api d p
  have hreal n :
      integratedCost d p n = 0 ↔
        ∫⁻ z, ENNReal.ofReal (minimumCost (cost d p n) z) ∂residueHaar = 0 :=
    ComplexShiftLimits.integral_minimumCost_eq_zero_iff residueHaar _ _
      (hm n).1 (cost_nonneg d p n) (cost_bound d p n)
  unfold VectorAmbiguitySpec.admissible
  refine and_congr_right fun _ => ?_
  refine (eventually_congr ?_).trans (htest.symm.trans (forall_congr' hreal).symm)
  refine (Eventually.of_forall fun z => ?_)
  constructor
  · rintro ⟨Q, hQ, h⟩
    exact ⟨Q, hQ, fun n j _ => (disc_zero_iff d p.1.toAdd j z Q).2 (h j.1 j.2)⟩
  · rintro ⟨Q, hQ, h⟩
    refine ⟨Q, hQ, fun h₀ u => ?_⟩
    obtain ⟨n, hn⟩ := window_exhausts (h₀, u)
    exact (disc_zero_iff d p.1.toAdd (h₀, u) z Q).1 (h n _ hn)

theorem approximateChoices : VectorAmbiguitySpec.approximateChoicesStatement := by
  intro s b l d p hp n ε hε
  obtain ⟨seq, _, _, hselect, _⟩ := finite_cost_api d p
  obtain ⟨index, _, _, hmeas, hindex⟩ := hselect n ε hε
  have hzero := (integral_eq_zero_iff_of_nonneg (minimum_nonneg d p n)
    (integrable_minimum d p n)).1 ((finiteCostTest d p).1 hp |>.2 n)
  refine ⟨fixedTopPaths p.2 ∘ seq ∘ index, hmeas, fun z =>
    (ComplexShiftLimits.fixedTopPathsRange _ _ _).1 ⟨_, rfl⟩, ?_⟩
  filter_upwards [hzero] with z hz
  have hh : cost d p n z (seq (index z)) < minimumCost (cost d p n) z + ε := (hindex z).1
  change minimumCost (cost d p n) z = (0 : ℝ) at hz
  rw [hz, zero_add] at hh
  exact hh

private theorem bounded_radius_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ boundedRadius x := by
  unfold boundedRadius VectorAmbiguitySpec.boundedRadius
  positivity

private theorem bounded_radius_le_one {x : ℝ} (h : 0 ≤ x) : boundedRadius x ≤ 1 := by
  unfold boundedRadius VectorAmbiguitySpec.boundedRadius
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

private theorem bounded_radius_inj {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : boundedRadius x = boundedRadius y) : x = y := by
  unfold boundedRadius VectorAmbiguitySpec.boundedRadius at h
  have he := (div_eq_div_iff (show 1 + x ≠ 0 by positivity)
    (show 1 + y ≠ 0 by positivity)).1 h
  linarith only [he]

private theorem measurable_bounded_radius (d : JointMaskedModelData s b l) (j : Fin s) :
    Measurable (fun z => boundedRadius (jointMaskedRadius d z j)) :=
  (measurable_radius d j).div (measurable_const.add (measurable_radius d j))

private theorem integrable_bounded_radius (d : JointMaskedModelData s b l) (j : Fin s) :
    Integrable (fun z => boundedRadius (jointMaskedRadius d z j)) residueHaar :=
  (integrable_const (1 : ℝ)).mono_nonneg (measurable_bounded_radius d j).aestronglyMeasurable
    (Eventually.of_forall fun _ => bounded_radius_nonneg (norm_nonneg _))
    (Eventually.of_forall fun _ => bounded_radius_le_one (norm_nonneg _))

theorem radiusTest : VectorAmbiguitySpec.radiusTestStatement := by
  intro s b l d a
  rw [VectorAmbiguitySpec.radiusAgreement, ae_all_iff]
  refine forall_congr' fun j => ?_
  let f := fun z => boundedRadius (jointMaskedRadius d z j)
  have hf : Integrable f residueHaar := integrable_bounded_radius d j
  have hfi : Integrable (fun z => ‖f z - f (z + a)‖) residueHaar := (hf.sub ((measurePreserving_add_right residueHaar a).integrable_comp_of_integrable hf)).norm
  change (∀ᵐ z ∂residueHaar, _) ↔ ∫ z, ‖f z - f (z + a)‖ ∂residueHaar = 0
  rw [integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hfi]
  refine eventually_congr (Eventually.of_forall fun z => ?_)
  change _ ↔ ‖f z - f (z + a)‖ = (0 : ℝ)
  rw [norm_eq_zero, sub_eq_zero]
  exact ⟨congrArg boundedRadius, bounded_radius_inj (norm_nonneg _) (norm_nonneg _)⟩

private theorem char_mul (u : ExponentVector m) (x y : Torus m) :
    torusCharacter u (x * y) = torusCharacter u x * torusCharacter u y := by
  simp [NoiseSpec.torusCharacter, mul_zpow, Finset.prod_mul_distrib]

private theorem char_one (u : ExponentVector m) : torusCharacter u 1 = 1 := by
  simp [NoiseSpec.torusCharacter]

private theorem char_inv (u : ExponentVector m) (x : Torus m) :
    torusCharacter u x⁻¹ = (torusCharacter u x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← char_mul, inv_mul_cancel, char_one]

private theorem binomial_mul {k : ℕ} (x y : Fin (k + 1) → Circle) :
    binomialPhase (x * y) = binomialPhase x * binomialPhase y := by
  funext h
  simp [TopCoordinatesSpec.binomialPhase, mul_zpow, Finset.prod_mul_distrib]

private theorem fiber_one (k : ℕ) : (1 : ShiftSpec.Path Circle) ∈ phasePolynomialFiber k 1 :=
  ⟨1, rfl, by funext h; simp [TopCoordinatesSpec.binomialPhase]⟩

private theorem fiber_mul {k : ℕ} {t₁ t₂ : Circle} {P₁ P₂ : ShiftSpec.Path Circle}
    (h₁ : P₁ ∈ phasePolynomialFiber k t₁) (h₂ : P₂ ∈ phasePolynomialFiber k t₂) :
    P₁ * P₂ ∈ phasePolynomialFiber k (t₁ * t₂) := by
  obtain ⟨x, hx, rfl⟩ := h₁
  obtain ⟨y, hy, rfl⟩ := h₂
  exact ⟨x * y, congrArg₂ (· * ·) hx hy, (binomial_mul x y).symm⟩

private theorem fiber_inv {k : ℕ} {t : Circle} {P : ShiftSpec.Path Circle}
    (h : P ∈ phasePolynomialFiber k t) : P⁻¹ ∈ phasePolynomialFiber k t⁻¹ := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨x⁻¹, congrArg Inv.inv hx, ?_⟩
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← binomial_mul, inv_mul_cancel]
  funext j
  simp [TopCoordinatesSpec.binomialPhase]

private theorem active_congr (d : JointMaskedModelData s b l) {z w : ProfiniteInt}
    (hr : ∀ j, jointMaskedRadius d z j = jointMaskedRadius d w j) (u) :
    active d z u ↔ active d w u := by
  unfold active VectorAmbiguitySpec.active
  simp only [hr]

private theorem radii_at_sites {d : JointMaskedModelData s b l} {a : ProfiniteInt}
    (ha : radiusAgreement d a) :
    ∀ᵐ z ∂residueHaar, ∀ h j,
      jointMaskedRadius d (translate h z) j = jointMaskedRadius d (translate h (z + a)) j := by
  rw [ae_all_iff]
  intro h
  have H := ae_add ha (ResidueSpec.diagonal h)
  simpa [ResidueSpec.translate, add_right_comm] using H

theorem admissibleSubgroup : VectorAmbiguitySpec.admissibleSubgroupStatement := by
  intro s b l d
  refine ⟨{ carrier := {p | admissible d p}
            one_mem' := ?_
            mul_mem' := ?_
            inv_mem' := ?_ }, rfl⟩
  · intro p q hp hq
    change admissible d p at hp
    change admissible d q at hq
    change admissible d (p * q)
    obtain ⟨hrp, hp⟩ := hp
    obtain ⟨hrq, hq⟩ := hq
    let a := p.1.toAdd
    let e := q.1.toAdd
    constructor
    · filter_upwards [hrp, ae_add hrq a] with z h₁ h₂ j
      exact (h₁ j).trans (by simpa [a, e, add_assoc] using h₂ j)
    · filter_upwards [radii_at_sites hrp, hp, ae_add hq a] with z hr h₁ h₂
      obtain ⟨P, hP, h₁⟩ := h₁
      obtain ⟨Q, hQ, h₂⟩ := h₂
      refine ⟨P * Q, fun i => fiber_mul (hP i) (hQ i), fun h u hu => ?_⟩
      have he := h₂ h u ((active_congr d (hr h) u).1 hu)
      change signal d u (translate h z) =
        signal d u (translate h (z + (a + e))) *
          torusCharacter u ((fun i => P i h) * (fun i => Q i h))
      have hP' : signal d u (translate h z) =
          signal d u (translate h (z + a)) * torusCharacter u (fun i => P i h) := h₁ h u hu
      have hQ' : signal d u (translate h (z + a)) =
          signal d u (translate h ((z + a) + e)) * torusCharacter u (fun i => Q i h) := he
      rw [hP', hQ', char_mul, ← add_assoc]
      ac_rfl
  · change admissible d 1
    refine ⟨Eventually.of_forall (fun z j => by simp), Eventually.of_forall fun z => ?_⟩
    refine ⟨1, fun i => fiber_one _, fun h u _ => ?_⟩
    change signal d u (translate h z) = signal d u (translate h (z + 0)) * torusCharacter u 1
    rw [add_zero, char_one, mul_one]
  · intro p hp
    change admissible d p at hp
    change admissible d p⁻¹
    obtain ⟨hrp, hp⟩ := hp
    let a := p.1.toAdd
    constructor
    · filter_upwards [ae_add hrp (-a)] with z hz j
      simpa [a, add_assoc] using (hz j).symm
    · filter_upwards [ae_add (radii_at_sites hrp) (-a), ae_add hp (-a)] with z hr hz
      obtain ⟨P, hP, h⟩ := hz
      refine ⟨P⁻¹, fun i => fiber_inv (hP i), fun j u hu => ?_⟩
      have hr' : ∀ i, jointMaskedRadius d (translate j (z + -a)) i =
          jointMaskedRadius d (translate j z) i := by
        simpa [a, add_assoc] using hr j
      have he := h j u ((active_congr d hr' u).2 hu)
      change signal d u (translate j z) =
        signal d u (translate j (z + -a)) * torusCharacter u (fun i => P i j)⁻¹
      rw [char_inv]
      have he' : signal d u (translate j (z + -a)) =
          signal d u (translate j z) * torusCharacter u (fun i => P i j) := by
        simpa [a, add_assoc] using he
      rw [he']
      simp [mul_assoc]

theorem ambiguityZero : VectorAmbiguitySpec.ambiguityZeroStatement := by
  intro s d
  obtain ⟨H, hH⟩ := admissibleSubgroup d
  ext t
  constructor
  · intro _
    exact Set.mem_singleton_iff.mpr (funext fun i => Fin.elim0 i)
  · rintro rfl
    exact ⟨1, hH ▸ H.one_mem, rfl⟩

private def translationMap (a : ProfiniteInt) : C(ProfiniteInt, ProfiniteInt) :=
  ⟨fun z => z + a, continuous_id.add continuous_const⟩

private theorem continuous_translationMap : Continuous translationMap := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.add continuous_fst

private theorem integrable_translate {E : Type*} [NormedAddCommGroup E]
    {f : ProfiniteInt → E} (hf : Integrable f residueHaar) (a : ProfiniteInt) :
    Integrable (fun z => f (z + a)) residueHaar :=
  (measurePreserving_add_right residueHaar a).integrable_comp_of_integrable hf

/-- Translates of an integrable function vary continuously in the Haar L¹ norm. -/
private theorem continuous_integral_translate_dist {E : Type*} [NormedAddCommGroup E]
    {f g : ProfiniteInt → E} (hf : Integrable f residueHaar) (hg : Integrable g residueHaar) :
    Continuous (fun a : ProfiniteInt => ∫ z, dist (f (z + a)) (g z) ∂residueHaar) := by
  let F := hf.toL1 f
  have hmp (a : ProfiniteInt) : MeasurePreserving (translationMap a) residueHaar residueHaar :=
    measurePreserving_add_right residueHaar a
  have hc : Continuous (fun a => Lp.compMeasurePreserving (translationMap a) (hmp a) F) :=
    continuous_const.compMeasurePreservingLp continuous_translationMap hmp ENNReal.one_ne_top
  have he (a : ProfiniteInt) :
      dist (Lp.compMeasurePreserving (translationMap a) (hmp a) F) (hg.toL1 g) =
        ∫ z, dist (f (z + a)) (g z) ∂residueHaar := by
    let fa := fun z => f (z + a)
    have ha : Integrable fa residueHaar := integrable_translate hf a
    have hfa : Lp.compMeasurePreserving (translationMap a) (hmp a) F = ha.toL1 fa :=
      (Lp.toLp_compMeasurePreserving (memLp_one_iff_integrable.2 hf) (hmp a)).symm
    rw [hfa, dist_eq_norm, ← Integrable.toL1_sub,
      Integrable.norm_toL1_eq_lintegral_enorm]
    calc
      _ = ∫ z, ‖(fa - g) z‖ ∂residueHaar :=
        (integral_norm_eq_lintegral_enorm (ha.sub hg).aestronglyMeasurable).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => (dist_eq_norm _ _).symm)
  simpa only [he] using hc.dist (continuous_const (y := hg.toL1 g))

private theorem continuous_radiusCost (d : JointMaskedModelData s b l) (j : Fin s) :
    Continuous (fun a => radiusCost d a j) := by
  convert continuous_integral_translate_dist (integrable_bounded_radius d j)
    (integrable_bounded_radius d j) using 1
  funext a
  simp only [radiusCost, VectorAmbiguitySpec.radiusCost, Real.dist_eq]
  exact integral_congr_ae (Eventually.of_forall fun z => abs_sub_comm _ _)

private theorem fixedTop_split (k : Fin m → ℕ) (t : Torus m) (q : LowerCoefficients k) :
    fixedTopPaths t q = fixedTopPaths (k := k) 1 q * fixedTopPaths (k := k) t 1 := by
  funext i
  change binomialPhase (Fin.lastCases (t i) (q i)) =
    binomialPhase (Fin.lastCases 1 (q i)) * binomialPhase (Fin.lastCases (t i) 1)
  rw [← binomial_mul]
  congr 1
  funext r
  induction r using Fin.lastCases <;> simp

private def topChar (k : Fin m → ℕ) (j : ℤ × ExponentVector m) (t : Torus m) : Circle :=
  torusCharacter j.2 (fun i => fixedTopPaths (k := k) t 1 i j.1)

private theorem continuous_topChar (k : Fin m → ℕ) (j : ℤ × ExponentVector m) :
    Continuous (topChar k j) := by
  apply (continuous_character j.2).comp
  apply continuous_pi
  intro i
  change Continuous (fun t : Torus m =>
    ∏ r : Fin (k i + 1), (Fin.lastCases (t i) 1 r : Circle) ^
      TopCoordinatesSpec.signedBinomial j.1 r.val)
  apply continuous_finsetProd
  intro r _
  apply Continuous.zpow _ _
  induction r using Fin.lastCases with
  | last => simpa only [Fin.lastCases_last] using (continuous_apply i : Continuous (fun t : Torus m => t i))
  | cast r => simpa only [Fin.lastCases_castSucc] using
      (continuous_const : Continuous (fun _ : Torus m => (1 : Fin (k i) → Circle) r))

private theorem char_fixedTop_split (k : Fin m → ℕ) (t : Torus m) (q : LowerCoefficients k)
    (j : ℤ × ExponentVector m) :
    torusCharacter j.2 (fun i => fixedTopPaths t q i j.1) =
      torusCharacter j.2 (fun i => fixedTopPaths (k := k) 1 q i j.1) * topChar k j t := by
  rw [fixedTop_split k t q]
  exact char_mul j.2 _ _

private theorem circle_dist_mul (x y r : Circle) :
    dist (↑(x * r) : ℂ) ↑(y * r) = dist (x : ℂ) (y : ℂ) := by
  rw [dist_eq_norm, Circle.coe_mul, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one,
    ← dist_eq_norm]

private def siteSignal (d : JointMaskedModelData s b l)
    (j : ℤ × ExponentVector (b + l)) (z : ProfiniteInt) : ℂ :=
  signal d j.2 (translate j.1 z)

private theorem integrable_siteSignal (d : JointMaskedModelData s b l) j :
    Integrable (siteSignal d j) residueHaar :=
  (integrable_const (1 : ℝ)).mono'
    (measurable_subtype_coe.comp ((measurable_signal d j.2).comp
      (translate_measurable j.1))).aestronglyMeasurable
    (Eventually.of_forall (fun z => (Circle.norm_coe (signal d j.2 (translate j.1 z))).le))

/-- A bound on the discrepancy change independent of the lower coefficients. -/
private def discrepancyBound (d : JointMaskedModelData s b l) (p q : Pair (b + l))
    (j : ℤ × ExponentVector (b + l)) (z : ProfiniteInt) : ℝ :=
  dist (siteSignal d j (z + p.1.toAdd)) (siteSignal d j (z + q.1.toAdd)) +
    dist (topChar (degrees d) j p.2 : ℂ) (topChar (degrees d) j q.2 : ℂ)

private theorem discrepancy_le_add_bound (d : JointMaskedModelData s b l) (p q : Pair (b + l))
    (j : ℤ × ExponentVector (b + l)) (z : ProfiniteInt) (v : LowerCoefficients (degrees d)) :
    discrepancy d p.1.toAdd j z (fixedTopPaths p.2 v) ≤
      discrepancy d q.1.toAdd j z (fixedTopPaths q.2 v) + discrepancyBound d p q j z := by
  classical
  by_cases h : VectorAmbiguitySpec.active d (translate j.1 z) j.2
  · simp only [discrepancy, VectorAmbiguitySpec.discrepancy, h, ite_true]
    let S := signal d j.2 (translate j.1 z)
    let U := signal d j.2 (translate j.1 (z + p.1.toAdd))
    let V := signal d j.2 (translate j.1 (z + q.1.toAdd))
    let K := torusCharacter j.2 (fun i => fixedTopPaths (k := degrees d) 1 v i j.1)
    let T := topChar (degrees d) j p.2
    let T' := topChar (degrees d) j q.2
    let P := torusCharacter j.2 (fun i => fixedTopPaths p.2 v i j.1)
    let Q := torusCharacter j.2 (fun i => fixedTopPaths q.2 v i j.1)
    have hP : P = K * T := char_fixedTop_split (degrees d) p.2 v j
    have hQ : Q = K * T' := char_fixedTop_split (degrees d) q.2 v j
    change ‖(S : ℂ) - ↑(U * P)‖ ≤ ‖(S : ℂ) - ↑(V * Q)‖ +
      (dist (U : ℂ) (V : ℂ) + dist (T : ℂ) (T' : ℂ))
    rw [hP, hQ, ← dist_eq_norm, ← dist_eq_norm]
    refine (dist_triangle _ (↑(V * (K * T')) : ℂ) _).trans (add_le_add (le_refl _) ?_)
    calc
      dist (↑(V * (K * T')) : ℂ) ↑(U * (K * T)) ≤
          dist (↑(V * (K * T')) : ℂ) ↑(V * (K * T)) +
            dist (↑(V * (K * T)) : ℂ) ↑(U * (K * T)) := dist_triangle _ _ _
      _ = _ := by
        rw [show V * (K * T') = T' * (V * K) by ac_rfl,
          show V * (K * T) = T * (V * K) by ac_rfl, circle_dist_mul,
          show T * (V * K) = V * (K * T) by ac_rfl, circle_dist_mul,
          dist_comm (T' : ℂ), dist_comm (V : ℂ), add_comm]
  · simp only [discrepancy, VectorAmbiguitySpec.discrepancy, h, ite_false, zero_add]
    exact add_nonneg dist_nonneg dist_nonneg

private theorem integrable_dist {E : Type*} [NormedAddCommGroup E] {f g : ProfiniteInt → E}
    (hf : Integrable f residueHaar) (hg : Integrable g residueHaar) :
    Integrable (fun z => dist (f z) (g z)) residueHaar := by
  rw [show (fun z => dist (f z) (g z)) = (fun z => ‖(f - g) z‖) from
    funext fun z => dist_eq_norm _ _]
  exact (hf.sub hg).norm

private theorem integrable_discrepancyBound (d : JointMaskedModelData s b l) p q j :
    Integrable (discrepancyBound d p q j) residueHaar := by
  unfold discrepancyBound
  exact (integrable_dist (integrable_translate (integrable_siteSignal d j) p.1.toAdd)
    (integrable_translate (integrable_siteSignal d j) q.1.toAdd)).add (integrable_const _)

private theorem continuous_integratedBound (d : JointMaskedModelData s b l) p j :
    Continuous (fun q => ∫ z, discrepancyBound d p q j z ∂residueHaar) := by
  have he (q : Pair (b + l)) : (∫ z, discrepancyBound d p q j z ∂residueHaar) =
      (∫ z, dist (siteSignal d j (z + q.1.toAdd)) (siteSignal d j (z + p.1.toAdd)) ∂residueHaar) +
        dist (topChar (degrees d) j p.2 : ℂ) (topChar (degrees d) j q.2 : ℂ) := by
    have hi := integrable_dist (integrable_translate (integrable_siteSignal d j) p.1.toAdd)
      (integrable_translate (integrable_siteSignal d j) q.1.toAdd)
    simp only [discrepancyBound]
    rw [integral_add hi (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun _ => dist_comm _ _)
  simp only [he]
  apply Continuous.add
  · exact (continuous_integral_translate_dist (integrable_siteSignal d j)
      (integrable_translate (integrable_siteSignal d j) p.1.toAdd)).comp
      ((show Continuous (Multiplicative.toAdd : Multiplicative ProfiniteInt → ProfiniteInt) from
        continuous_id).comp continuous_fst)
  · exact continuous_const.dist
      (continuous_subtype_val.comp ((continuous_topChar (degrees d) j).comp continuous_snd))

private theorem integratedCost_le_bound (d : JointMaskedModelData s b l) p q n
    (hq : integratedCost d q n = 0) :
    integratedCost d p n ≤ ∑ j ∈ window (b + l) n,
      ∫ z, discrepancyBound d p q j z ∂residueHaar := by
  obtain ⟨_, _, hm, _, _⟩ := finite_cost_api d q
  have hz := (integral_eq_zero_iff_of_nonneg (minimum_nonneg d q n) (integrable_minimum d q n)).1 hq
  rw [← integral_finsetSum _ (fun j _ => integrable_discrepancyBound d p q j)]
  apply integral_mono_ae (integrable_minimum d p n)
    (integrable_finsetSum _ (fun j _ => integrable_discrepancyBound d p q j))
  filter_upwards [hz] with z hz
  obtain ⟨v, hv⟩ := ((hm n).2 z).1
  have hv' : cost d q n z v = 0 := hv.trans hz
  calc
    minimumCost (cost d p n) z ≤ cost d p n z v := minimum_le d p n z v
    _ ≤ cost d q n z v + ∑ j ∈ window (b + l) n, discrepancyBound d p q j z := by
      unfold cost VectorAmbiguitySpec.cost
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _ => discrepancy_le_add_bound d p q j z v)
    _ = _ := by rw [hv', zero_add]

theorem admissibleClosed : VectorAmbiguitySpec.admissibleClosedStatement := by
  intro s b l d
  apply isClosed_iff_clusterPt.mpr
  intro p hp
  let F := 𝓝 p ⊓ 𝓟 {q : Pair (b + l) | admissible d q}
  have : NeBot F := hp
  have hmem : ∀ᶠ q in F, admissible d q :=
    mem_of_superset (mem_inf_of_right (mem_principal_self _)) (fun _ h => h)
  change admissible d p
  refine (finiteCostTest d p).2 ⟨(radiusTest d p.1.toAdd).2 ?_, ?_⟩
  · intro j
    have hlim : Tendsto (fun q : Pair (b + l) => radiusCost d q.1.toAdd j) F
        (𝓝 (radiusCost d p.1.toAdd j)) :=
      (((continuous_radiusCost d j).comp
        ((show Continuous (Multiplicative.toAdd : Multiplicative ProfiniteInt → ProfiniteInt) from
        continuous_id).comp continuous_fst)).tendsto p).mono_left inf_le_left
    exact tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
      (hmem.mono fun q hq => (radiusTest d q.1.toAdd).1 hq.1 j)
  · intro n
    have hc : Continuous (fun q => ∑ j ∈ window (b + l) n,
        ∫ z, discrepancyBound d p q j z ∂residueHaar) :=
      continuous_finsetSum _ fun j _ => continuous_integratedBound d p j
    have h0 : (∑ j ∈ window (b + l) n, ∫ z, discrepancyBound d p p j z ∂residueHaar) = 0 := by
      simp [discrepancyBound]
    have hlim := (hc.tendsto p).mono_left (show F ≤ 𝓝 p from inf_le_left)
    rw [h0] at hlim
    exact le_antisymm (ge_of_tendsto hlim (hmem.mono fun q hq =>
      integratedCost_le_bound d p q n ((finiteCostTest d q).1 hq |>.2 n)))
      (integral_nonneg (minimum_nonneg d p n))

theorem admissibleCompact (d : JointMaskedModelData s b l) :
    IsCompact {p : Pair (b + l) | admissible d p} :=
  (admissibleClosed d).isCompact

end
end ComplexShiftLimits.VectorAmbiguity
