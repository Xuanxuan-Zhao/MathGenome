import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RescalePrefix
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EndpointAction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace ComplexShiftLimits

open EndpointActionSpec ComplexModelSpec ComplexNecessitySpec PolynomialSpec
open PhaseModelSpec RadialSpec RescalePrefixSpec ResidueSpec
open ShiftLimits.ProcessSpec (shiftedRow)
open private rescaledWindow from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EndpointAction
open private norm_radius_limit from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
open private tendsto_map_parameter map_normalized_cancel from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift

noncomputable section

private theorem tendsto_cutoff_of_ratio {N M : ℕ → Positive} {c : ℝ}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hc : 0 < c)
    (hr : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun j => (M j : ℕ)) atTop atTop := by
  have hN' : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply tendsto_atTop_mono' _ ?_ (hN'.const_mul_atTop (half_pos hc))
  filter_upwards [hr.eventually_const_lt (half_lt_self hc)] with j hj
  exact ((lt_div_iff₀ (by positivity)).mp hj).le

/-- The integer part of a positive fraction of the cutoff has the prescribed
limiting ratio. The positive-natural correction only affects initial terms. -/
theorem floorPrefix_ratio {N : ℕ → Positive} {c : ℝ} (hc : 0 < c)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => ((⌊c * (N j : ℝ)⌋₊.toPNat' : Positive) : ℝ) / (N j : ℝ))
      atTop (𝓝 c) := by
  have hN' : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
  have hfloor : ∀ᶠ j in atTop, 1 ≤ c * (N j : ℝ) :=
    (hN'.const_mul_atTop hc).eventually_ge_atTop 1
  have hupper : ∀ᶠ j in atTop,
      ((⌊c * (N j : ℝ)⌋₊.toPNat' : Positive) : ℝ) = (⌊c * (N j : ℝ)⌋₊ : ℝ) := by
    filter_upwards [hfloor] with j hj
    have hfl : 0 < ⌊c * (N j : ℝ)⌋₊ :=
      Nat.floor_pos.mpr hj
    change (((⌊c * (N j : ℝ)⌋₊.toPNat' : ℕ) : ℝ)) = _
    rw [PNat.toPNat'_coe hfl]
  have hlow : Tendsto (fun j => c - (N j : ℝ)⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hN')
  apply hlow.squeeze' tendsto_const_nhds
  · filter_upwards [hupper] with j hj
    rw [hj, le_div_iff₀ (by positivity)]
    have hn : (N j : ℝ) ≠ 0 := by positivity
    rw [sub_mul, inv_mul_cancel₀ hn]
    linarith [Nat.lt_floor_add_one (c * (N j : ℝ))]
  · filter_upwards [hupper] with j hj
    rw [hj, div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)

private theorem prefix_measure (N : Positive) :
    (uniformPrefix N : Measure ℕ) = (N.val : ℝ≥0∞)⁻¹ • Measure.count.restrict (Icc 1 N.val) := by
  change uniformOn (Icc 1 N.val) = _
  rw [uniformOn, ProbabilityTheory.cond, ← Finset.coe_Icc, Measure.count_apply_finset]
  simp [Nat.card_Icc]

private theorem prefix_restrict (M N : Positive) (hle : M ≤ N) :
    (uniformPrefix N : Measure ℕ).restrict (Iic M.val) =
      ((M.val : ℝ≥0∞) / N.val) • (uniformPrefix M : Measure ℕ) := by
  have he : Iic M.val ∩ Icc 1 N.val = Icc 1 M.val := by
    ext n
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hle⟩⟩
  rw [prefix_measure N, prefix_measure M, Measure.restrict_smul, Measure.restrict_restrict
    measurableSet_Iic, he, smul_smul]
  congr 1
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_inv_cancel]
  · simp
  · exact_mod_cast M.ne_zero
  · simp

private theorem observed_le_prefix (a : Path ℂ) (M N : Positive) (hle : M ≤ N) :
    (empiricalLaw a M : Measure (Path ℂ)) ≤
      ((N.val : ℝ≥0∞) / M.val) • (empiricalLaw a N : Measure (Path ℂ)) := by
  have hs : (uniformPrefix M : Measure ℕ) ≤
      ((N.val : ℝ≥0∞) / M.val) • (uniformPrefix N : Measure ℕ) := by
    rw [prefix_measure M, prefix_measure N, smul_smul, ENNReal.div_eq_inv_mul,
      mul_assoc, ENNReal.mul_inv_cancel]
    · simp only [mul_one]
      exact Measure.le_iff'.2 fun s => by
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact hle
    · exact_mod_cast N.ne_zero
    · simp
  simp only [ShiftLimits.ProcessSpec.empiricalLaw, ProbabilityMeasure.toMeasure_map]
  rw [← Measure.map_smul _ (measurable_of_countable (shiftedRow a)).aemeasurable]
  exact Measure.map_mono hs (measurable_of_countable (shiftedRow a))

private theorem ratio_ennreal {N M : ℕ → Positive} {c : ℝ}
    (h : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun j => ((M j).val : ℝ≥0∞) / (N j).val) atTop (𝓝 (ENNReal.ofReal c)) := by
  have hm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  apply hm.congr
  intro j
  change ENNReal.ofReal (((M j).val : ℝ) / (N j).val) = _
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem ratio_inv {N M : ℕ → Positive} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun j => (N j : ℝ) / (M j : ℝ)) atTop (𝓝 c⁻¹) := by
  simpa only [inv_div] using h.inv₀ hc.ne'

private theorem limsup_mul_bound {a b : ℕ → ℝ≥0∞} {A B : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 A)) (hA : A ≠ ∞)
    (hb : limsup b atTop ≤ B) (hB : B ≠ ∞) :
    limsup (fun j => a j * b j) atTop ≤ A * B := by
  have ha' : limsup a atTop = A := ha.limsup_eq
  have hm : limsup (fun j => a j * b j) atTop ≤ A * limsup b atTop := by
    rw [← ha']
    exact ENNReal.limsup_mul_le' (Or.inr (ne_top_of_le_ne_top hB hb))
      (Or.inl (ha'.trans_ne hA))
  exact hm.trans (by gcongr)


private def positionSet {E : Type*} (c : ℝ) : Set (ProfiniteInt × ℝ × E) :=
  {x | x.2.1 ≤ c}

private theorem measurable_positionSet {E : Type*} [MeasurableSpace E] (c : ℝ) :
    MeasurableSet (positionSet (E := E) c) :=
  (measurable_fst.comp measurable_snd) measurableSet_Iic

/-- Restricting the uniform position to `U ≤ c` gives mass `c` times the dilated uniform law. -/
private theorem unitIntervalScale {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    (unitIntervalUniform : Measure ℝ).restrict (Iic c) =
      ENNReal.ofReal c • (unitIntervalUniform : Measure ℝ).map (c * ·) := by
  let g : ℝ → ℝ := (c * ·)
  have hg : Measurable g := measurable_const_mul c
  have hs : g ⁻¹' Ioo 0 c = Ioo 0 1 := by
    ext u
    change (0 < c * u ∧ c * u < c) ↔ (0 < u ∧ u < 1)
    rw [mul_pos_iff_of_pos_left hc]
    have he : c * u < c ↔ u < 1 := by
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ hc : c * u < c * 1 ↔ u < 1)
    rw [he]
  change (volume.restrict (Ioo 0 1)).restrict (Iic c) =
    ENNReal.ofReal c • (volume.restrict (Ioo 0 1)).map g
  conv_rhs =>
    rw [← hs, ← Measure.restrict_map hg measurableSet_Ioo, ← Measure.restrict_smul]
  change _ = (ENNReal.ofReal c • Measure.map (c * ·) volume).restrict _
  rw [show ENNReal.ofReal c • Measure.map (c * ·) volume = volume from by
    simpa only [abs_of_pos hc] using Real.smul_map_volume_mul_left hc.ne',
    Measure.restrict_restrict measurableSet_Iic]
  apply Measure.restrict_congr_set
  filter_upwards [show ∀ᵐ u ∂(volume : Measure ℝ), u ≠ c from
    ae_iff.mpr (by simp)] with u hu
  simp only [mem_inter_iff, mem_Iic, mem_Ioo]
  apply propext
  exact ⟨fun h => ⟨h.2.1, lt_of_le_of_ne h.1 hu⟩,
    fun h => ⟨h.2.le, h.1, h.2.trans_le hc₁⟩⟩

private theorem uniform_positive :
    ∀ᵐ u ∂(unitIntervalUniform : Measure ℝ), 0 < u :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.1

private theorem restrict_product_left {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] (s : Set A) :
    (μ.prod ν).restrict (Prod.fst ⁻¹' s) = (μ.restrict s).prod ν := by
  rw [Measure.restrict_prod_eq_prod_univ]
  congr 1
  ext x
  simp

private theorem restrict_product_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] (s : Set B) :
    (μ.prod ν).restrict (Prod.snd ⁻¹' s) = μ.prod (ν.restrict s) := by
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
  simp only [Measure.restrict_univ]
  congr 1
  ext x
  simp

private theorem prod_smul_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] (k : ℝ≥0∞) :
    μ.prod (k • ν) = k • μ.prod ν := by
  ext s hs
  simp only [Measure.prod_apply hs, Measure.smul_apply, smul_eq_mul]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs)]

private theorem positionLaw_cut {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (ρ : ProbabilityMeasure A) {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (F G : ℝ × A → E) (hF : Measurable F)
    (hFG : ∀ u a, 0 < u → F (c * u, a) = G (u, a)) :
    let μ := (unitIntervalUniform : Measure ℝ).prod (ρ : Measure A)
    ((μ.map fun x => (x.1, F x)).restrict (Prod.fst ⁻¹' Iic c)) =
      ENNReal.ofReal c • (μ.map fun x => (c * x.1, G x)) := by
  dsimp only
  rw [Measure.restrict_map (measurable_fst.prodMk hF) (measurable_fst measurableSet_Iic)]
  change (((unitIntervalUniform : Measure ℝ).prod (ρ : Measure A)).restrict
      (Prod.fst ⁻¹' Iic c)).map (fun x => (x.1, F x)) = _
  rw [restrict_product_left, unitIntervalScale hc hc₁, Measure.prod_smul_left,
    Measure.map_smul _ (measurable_fst.prodMk hF).aemeasurable]
  have hh := Measure.map_prod_map (unitIntervalUniform : Measure ℝ) (ρ : Measure A)
    (measurable_const_mul c) (measurable_id : Measurable (@id A))
  rw [Measure.map_id] at hh
  rw [hh, Measure.map_map (measurable_fst.prodMk hF)
    ((measurable_const_mul c).prodMap measurable_id)]
  congr 1
  apply Measure.map_congr
  have hp : ∀ᵐ x ∂((unitIntervalUniform : Measure ℝ).prod (ρ : Measure A)), 0 < x.1 := by
    exact (measurePreserving_fst (μ := (unitIntervalUniform : Measure ℝ))
      (ν := (ρ : Measure A))).quasiMeasurePreserving.ae uniform_positive
  filter_upwards [hp] with x hx
  exact Prod.ext rfl (hFG x.1 x.2 hx)

private theorem fixedPosition_cut {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (t : ℝ) (η : Circle) :
    (fixedPhasePositionLaw t η : Measure (ℝ × Path Circle)).restrict (Prod.fst ⁻¹' Iic c) =
      ENNReal.ofReal c •
        (fixedPhasePositionLaw t (η * Circle.exp (t * Real.log c)) : Measure (ℝ × Path Circle)).map
          (fun x => (c * x.1, x.2)) := by
  let F (u : ℝ) := (u, fixedPhasePath t η u)
  let G (u : ℝ) := (u, fixedPhasePath t (η * Circle.exp (t * Real.log c)) u)
  have hF : Measurable F := measurable_id.prodMk (measurable_fixedPhasePath t η)
  have hG : Measurable G := measurable_id.prodMk (measurable_fixedPhasePath _ _)
  simp only [PolynomialSpec.fixedPhasePositionLaw, ProbabilityMeasure.toMeasure_map]
  change ((unitIntervalUniform : Measure ℝ).map F).restrict (Prod.fst ⁻¹' Iic c) =
    ENNReal.ofReal c • ((unitIntervalUniform : Measure ℝ).map G).map (fun x => (c * x.1, x.2))
  rw [Measure.restrict_map hF (measurable_fst measurableSet_Iic)]
  change ((unitIntervalUniform : Measure ℝ).restrict (Iic c)).map F = _
  have hD : Measurable (fun x : ℝ × Path Circle => (c * x.1, x.2)) := by fun_prop
  rw [unitIntervalScale hc hc₁, Measure.map_smul _ hF.aemeasurable, Measure.map_map hF
    (measurable_const_mul c), Measure.map_map hD hG]
  congr 1
  apply Measure.map_congr
  filter_upwards [uniform_positive] with u hu
  refine Prod.ext (by rfl) ?_
  funext i
  simp only [PolynomialSpec.fixedPhasePath, F, G, Function.comp_apply]
  rw [Real.log_mul hc.ne' hu.ne', mul_add, Circle.exp_add, mul_assoc]

private theorem polynomialPosition_cut {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (d : Positive) (β : ℝ) :
    (polynomialPhasePositionLaw d β : Measure (ℝ × Path Circle)).restrict (Prod.fst ⁻¹' Iic c) =
      ENNReal.ofReal c •
        (polynomialPhasePositionLaw d ((c ^ (d : ℕ))⁻¹ * β) : Measure (ℝ × Path Circle)).map
          (fun x => (c * x.1, x.2)) := by
  let F (x : ℝ × (Fin (d : ℕ) → ℝ)) := polynomialPhasePath d β x.1 x.2
  let G (x : ℝ × (Fin (d : ℕ) → ℝ)) :=
    polynomialPhasePath d ((c ^ (d : ℕ))⁻¹ * β) x.1 x.2
  have hF : Measurable F := measurable_polynomialPhasePath _ _
  have hG : Measurable G := measurable_polynomialPhasePath _ _
  simp only [PolynomialSpec.polynomialPhasePositionLaw, ProbabilityMeasure.toMeasure_map]
  have hD : Measurable (fun x : ℝ × Path Circle => (c * x.1, x.2)) := by fun_prop
  rw [Measure.map_map hD (measurable_fst.prodMk hG)]
  apply positionLaw_cut (lowerAngleLaw d) hc hc₁ F G hF
  intro u θ hu
  funext i
  have he : PolynomialSpec.leadingPhaseCoefficient d β (c * u) =
      PolynomialSpec.leadingPhaseCoefficient d ((c ^ (d : ℕ))⁻¹ * β) u := by
    unfold PolynomialSpec.leadingPhaseCoefficient
    rw [mul_pow]
    field_simp
  simp only [F, G, PolynomialSpec.polynomialPhasePath, he]

private theorem map_prod_left {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν] {f : A → A} (hf : Measurable f) :
    (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
  simpa only [Measure.map_id] using Measure.map_prod_map μ ν hf (measurable_id (α := B))

private theorem map_prod_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν] {f : B → B} (hf : Measurable f) :
    μ.prod (ν.map f) = (μ.prod ν).map (Prod.map id f) := by
  simpa only [Measure.map_id] using Measure.map_prod_map μ ν (measurable_id (α := A)) hf

private theorem scale_product_cut (μ : Measure ProfiniteInt) (ν : Measure ℝ)
    (ρ : Measure (Path Circle)) [SFinite μ] [SFinite ν] [SFinite ρ]
    {c : ℝ} (hν : ν.restrict (Iic c) = ENNReal.ofReal c • ν.map (c * ·)) :
    let D : ProfiniteInt × ℝ × Path Circle → ProfiniteInt × ℝ × Path Circle :=
      Prod.map id (Prod.map (c * ·) id)
    (μ.prod (ν.prod ρ)).restrict (positionSet c) =
      ENNReal.ofReal c • (μ.prod (ν.prod ρ)).map D := by
  change (μ.prod (ν.prod ρ)).restrict (Prod.snd ⁻¹' (Prod.fst ⁻¹' Iic c)) = _
  rw [restrict_product_right, restrict_product_left, hν, Measure.prod_smul_left,
    prod_smul_right, map_prod_left ν ρ (measurable_const_mul c),
    map_prod_right μ _ ((measurable_const_mul c).prodMap measurable_id)]

private theorem scale_nested_product_cut
    (μ : Measure ProfiniteInt) (ν ν' : Measure (ℝ × Path Circle))
    (ρ τ : Measure (Path Circle)) [SFinite μ] [SFinite ν] [SFinite ν'] [SFinite ρ] [SFinite τ]
    {c : ℝ}
    (hν : ν.restrict (Prod.fst ⁻¹' Iic c) = ENNReal.ofReal c • ν'.map (fun x => (c * x.1, x.2))) :
    let D := Prod.map (Prod.map id (Prod.map (fun x : ℝ × Path Circle => (c * x.1, x.2)) id)) id
    ((μ.prod (ν.prod ρ)).prod τ).restrict (Prod.fst ⁻¹' (Prod.snd ⁻¹' (Prod.fst ⁻¹'
      (Prod.fst ⁻¹' Iic c)))) = ENNReal.ofReal c • ((μ.prod (ν'.prod ρ)).prod τ).map D := by
  dsimp only
  have hD : Measurable (fun x : ℝ × Path Circle => (c * x.1, x.2)) := by fun_prop
  rw [restrict_product_left, restrict_product_right, restrict_product_left, hν,
    Measure.prod_smul_left, prod_smul_right, Measure.prod_smul_left,
    map_prod_left ν' ρ hD, map_prod_right μ _ (hD.prodMap measurable_id),
    map_prod_left _ τ (measurable_id.prodMap (hD.prodMap measurable_id))]

private theorem cut_map_forget {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {F : A → B} {G : B → C} {T : A → A}
    {μ ν : Measure A} {s : Set B} {k : ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (hT : Measurable T) (hs : MeasurableSet s)
    (h : μ.restrict (F ⁻¹' s) = k • ν.map T) (hforget : G ∘ F ∘ T = G ∘ F) :
    ((μ.map F).restrict s).map G = k • (ν.map F).map G := by
  rw [Measure.restrict_map hF hs, Measure.map_map hG hF, Measure.map_map hG hF,
    h, Measure.map_smul _ (hG.comp hF).aemeasurable,
    Measure.map_map (hG.comp hF) hT]
  change k • Measure.map (G ∘ F ∘ T) ν = _
  rw [hforget]

open private PoweredInput measurable_rootedComplexSample
  complexLaw_eq_rootSample from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
open private tagMeasure from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftWithResidues

private theorem rootedModel_cut (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase) (ρ : ProbabilityMeasure Circle)
    (ν ν' : ProbabilityMeasure (ℝ × Path Circle)) (c : ℝ)
    (h : (ν : Measure (ℝ × Path Circle)).restrict (Prod.fst ⁻¹' Iic c) =
      ENNReal.ofReal c • (ν' : Measure (ℝ × Path Circle)).map (fun x => (c * x.1, x.2))) :
    let μ := radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r (poweredPhaseMarkedLaw χ w ν ρ))
    let μ' := radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r (poweredPhaseMarkedLaw χ w ν' ρ))
    ((μ : Measure _).restrict (positionSet c)).map (fun x => x.2.2) =
      ENNReal.ofReal c • ((μ'.map fun x => x.2.2) : Measure (Path ℂ)) := by
  dsimp only
  rw [ProbabilityMeasure.toMeasure_map, complexLaw_eq_rootSample, complexLaw_eq_rootSample]
  have hF := measurable_rootedComplexSample B a ℓ r χ w
  let iidρ := (ShiftLimits.ProcessSpec.iid ρ : Measure (Path Circle))
  have : IsProbabilityMeasure iidρ := inferInstanceAs
    (IsProbabilityMeasure (↑(ShiftLimits.ProcessSpec.iid ρ) : Measure (Path Circle)))
  let D : PoweredInput × Path Circle → PoweredInput × Path Circle :=
    Prod.map (Prod.map id (Prod.map (fun x : ℝ × Path Circle => (c * x.1, x.2)) id)) id
  have hD₀ : Measurable (fun x : ℝ × Path Circle => (c * x.1, x.2)) := by fun_prop
  have hD : Measurable D :=
    (measurable_id.prodMap (hD₀.prodMap measurable_id)).prodMap measurable_id
  have hg : Measurable (fun x : ProfiniteInt × ℝ × Path ℂ => x.2.2) :=
    measurable_snd.comp measurable_snd
  apply cut_map_forget hF hg hD (measurable_positionSet c) _ (by rfl)
  exact scale_nested_product_cut residueHaar (ν : Measure _) (ν' : Measure _)
    iidρ (tagMeasure r) h

private theorem model_cut {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) (phase : PhaseModelData) :
    ((radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw phase) :
        Measure (ProfiniteInt × ℝ × Path ℂ)).restrict (positionSet c)).map (fun x => x.2.2) =
      ENNReal.ofReal c • (complexModelLaw (rescaleModelData c (.nonzero B a ℓ phase)) :
        Measure (Path ℂ)) := by
  cases phase with
  | fixed r χ w t η =>
    exact rootedModel_cut B a ℓ r χ w _ _ _ c (fixedPosition_cut hc hc₁ t η)
  | moving r χ w d β ρ =>
    exact rootedModel_cut B a ℓ r χ w ρ _ _ c (polynomialPosition_cut hc hc₁ d β)
  | haar =>
    let iidρ := (ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar : Measure (Path Circle))
    have : IsProbabilityMeasure iidρ := inferInstanceAs (IsProbabilityMeasure
      (↑(ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar) : Measure (Path Circle)))
    have hF := measurableComplexMarkedWord B a ℓ
    have hg : Measurable (fun x : ProfiniteInt × ℝ × Path ℂ => x.2.2) :=
      measurable_snd.comp measurable_snd
    change (((residueHaar.prod ((unitIntervalUniform : Measure ℝ).prod iidρ)).map
      (complexMarkedWord B a ℓ)).restrict (positionSet c)).map _ =
      ENNReal.ofReal c • ((residueHaar.prod ((unitIntervalUniform : Measure ℝ).prod iidρ)).map
        (complexMarkedWord B a ℓ)).map (fun x => x.2.2)
    have hD : Measurable (Prod.map (id : ProfiniteInt → ProfiniteInt)
        (Prod.map (c * ·) (id : Path Circle → Path Circle))) :=
      measurable_id.prodMap ((measurable_const_mul c).prodMap measurable_id)
    apply cut_map_forget hF hg hD (measurable_positionSet c) _ (by rfl)
    exact scale_product_cut residueHaar (unitIntervalUniform : Measure ℝ) iidρ
      (unitIntervalScale hc hc₁)

private theorem prefix_upper (a : Path ℂ) (M N : Positive) {F : Set (Path ℂ)}
    (hF : MeasurableSet F) :
    (empiricalLaw a M : Measure (Path ℂ)) F ≤
      ((N.val : ℝ≥0∞) / M.val) * (empiricalLaw a N : Measure (Path ℂ)) F +
        (1 - (N.val : ℝ≥0∞) / M.val) := by
  by_cases h : M ≤ N
  · exact (Measure.le_iff'.mp (observed_le_prefix a M N h) F).trans (le_self_add)
  have hNM : N ≤ M := le_of_not_ge h
  let μ := (uniformPrefix M : Measure ℕ)
  let S := Iic N.val
  let T := shiftedRow a ⁻¹' F
  have hm : MeasurableSet T := measurable_of_countable (shiftedRow a) hF
  have he := prefix_restrict N M hNM
  have heS : μ S = (N.val : ℝ≥0∞) / M.val := by
    have hh := congrArg (fun m : Measure ℕ => m univ) he
    simpa only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one] using hh
  have hcomp : μ Sᶜ = 1 - (N.val : ℝ≥0∞) / M.val := by
    rw [← heS]
    have hsum : μ S + μ Sᶜ = 1 := (measure_add_measure_compl measurableSet_Iic).trans
      (measure_univ (μ := μ))
    rw [← hsum, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  simp only [ShiftLimits.ProcessSpec.empiricalLaw,
    ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable (shiftedRow a)) hF]
  change μ T ≤ _ * (uniformPrefix N : Measure ℕ) T + _
  rw [← hcomp, ← smul_eq_mul, ← Measure.smul_apply, ← he, Measure.restrict_apply hm]
  exact (measure_mono (t := (T ∩ S) ∪ Sᶜ) (by intro n hn; by_cases hS : n ∈ S <;> simp_all)).trans
    (measure_union_le _ _)

private theorem prefix_at_one {a : Path ℂ} {N M : ℕ → Positive} {X : ProcessLaw ℂ}
    (h : Tendsto (fun j => empiricalLaw a (N j)) atTop (𝓝 X))
    (hr : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => empiricalLaw a (M j)) atTop (𝓝 X) := by
  have hr' := ratio_ennreal (ratio_inv zero_lt_one hr)
  simp only [inv_one, ENNReal.ofReal_one] at hr'
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have hs : Tendsto (fun j => 1 - ((N j).val : ℝ≥0∞) / (M j).val) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_sub (Or.inl ENNReal.one_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds hr')
    change Tendsto (fun j => 1 - ((N j).val : ℝ≥0∞) / (M j).val) atTop (𝓝 (1 - 1)) at ht
    simpa only [tsub_self] using ht
  apply (limsup_le_limsup (Eventually.of_forall fun j => prefix_upper a (M j) (N j)
    hF.measurableSet) (by isBoundedDefault) (by isBoundedDefault)).trans
  erw [ENNReal.limsup_add_of_right_tendsto_zero hs]
  simpa only [one_mul] using limsup_mul_bound hr' ENNReal.one_ne_top
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF) (measure_ne_top _ _)

private theorem zero_short_prefix {a : Path ℂ} {N M : ℕ → Positive} {c : ℝ}
    (hc : 0 < c) (hc₁ : c < 1)
    (h : Tendsto (fun j => empiricalLaw a (N j)) atTop (𝓝 zeroComplexLaw))
    (hr : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun j => empiricalLaw a (M j)) atTop (𝓝 zeroComplexLaw) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  by_cases hz : (0 : Path ℂ) ∈ F
  · rw [show (zeroComplexLaw : Measure (Path ℂ)) F = 1 by simp [ComplexModelSpec.zeroComplexLaw, hz]]
    exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun j =>
      prob_le_one (μ := (empiricalLaw a (M j) : Measure (Path ℂ))))
  have hzF : (zeroComplexLaw : Measure (Path ℂ)) F = 0 := by
    simp [ComplexModelSpec.zeroComplexLaw, hz]
  have he : ∀ᶠ j in atTop, M j ≤ N j := by
    filter_upwards [hr.eventually_lt_const hc₁] with j hj
    have hj' := (div_lt_one (by positivity : 0 < (N j : ℝ))).mp hj
    exact_mod_cast hj'.le
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF
  have ha := ratio_ennreal (ratio_inv hc hr)
  rw [hzF] at hb ⊢
  refine (limsup_le_limsup (he.mono fun j hj => ?_) (by isBoundedDefault)
    (by isBoundedDefault)).trans ((limsup_mul_bound ha ENNReal.ofReal_ne_top hb (by simp)).trans_eq
      (mul_zero _))
  exact Measure.le_iff'.mp (observed_le_prefix a (M j) (N j) hj) F

private def cutEvent (s : ℝ) (F : Set (Path ℂ)) :
    Set (ProfiniteInt × ℝ × Path ℂ) :=
  (fun x : ProfiniteInt × ℝ × Path ℂ => x.2.2) ⁻¹' F ∩ positionSet s

private theorem isClosed_cutEvent (s : ℝ) {F : Set (Path ℂ)} (hF : IsClosed F) :
    IsClosed (cutEvent s F) :=
  (hF.preimage continuous_snd.snd).inter (isClosed_le continuous_snd.fst continuous_const)

private theorem empirical_cut (a : Path ℂ) (M N : Positive) (hle : M ≤ N)
    (F : Set (Path ℂ)) (hF : MeasurableSet F) :
    (markedEmpiricalLaw a N : Measure (ProfiniteInt × ℝ × Path ℂ))
        (cutEvent ((M : ℝ) / (N : ℝ)) F) =
      ((M.val : ℝ≥0∞) / N.val) * (empiricalLaw a M : Measure (Path ℂ)) F := by
  let g : ℕ → ProfiniteInt × ℝ × Path ℂ :=
    fun n => ((n : ProfiniteInt), (n : ℝ) / (N : ℝ), shiftedRow a n)
  have hs : MeasurableSet (cutEvent ((M : ℝ) / (N : ℝ)) F) :=
    ((measurable_snd.comp measurable_snd) hF).inter (measurable_positionSet _)
  change ((uniformPrefix N).map g : Measure (ProfiniteInt × ℝ × Path ℂ)) _ = _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hs]
  have he : g ⁻¹' cutEvent ((M : ℝ) / (N : ℝ)) F =
      (shiftedRow a ⁻¹' F) ∩ Iic M.val := by
    ext n
    change (_ ∧ (n : ℝ) / (N : ℝ) ≤ (M : ℝ) / (N : ℝ)) ↔ (_ ∧ n ≤ M.val)
    rw [div_le_div_iff_of_pos_right (by positivity : 0 < (N : ℝ))]
    norm_cast
  rw [he, ← Measure.restrict_apply (measurable_of_countable _ hF), prefix_restrict M N hle]
  simp [ShiftLimits.ProcessSpec.empiricalLaw,
    Measure.map_apply (measurable_of_countable _) hF, smul_eq_mul]

/-- Portmanteau on closed position cuts, followed by continuity from above. -/
private theorem limsup_empirical_cut {a : Path ℂ} {N M : ℕ → Positive} {c : ℝ}
    {μ : MarkedLaw ℂ} {Y : ProcessLaw ℂ} (hc : 0 < c) (hc₁ : c < 1)
    (hr : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c))
    (h : Tendsto (fun j => markedEmpiricalLaw a (N j)) atTop (𝓝 μ))
    (hcut : ((μ : Measure _).restrict (positionSet c)).map (fun x => x.2.2) =
      ENNReal.ofReal c • (Y : Measure (Path ℂ))) :
    Tendsto (fun j => empiricalLaw a (M j)) atTop (𝓝 Y) := by
  have he : ∀ᶠ j in atTop, M j ≤ N j := by
    filter_upwards [hr.eventually_lt_const hc₁] with j hj
    have hj' := (div_lt_one (by positivity : 0 < (N j : ℝ))).mp hj
    exact_mod_cast hj'.le
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  let D s := cutEvent s F
  let b j := (markedEmpiricalLaw a (N j) : Measure (ProfiniteInt × ℝ × Path ℂ))
    (D ((M j : ℝ) / (N j : ℝ)))
  have hlim : limsup b atTop ≤ (μ : Measure _) (D c) := by
    let s (k : ℕ) : ℝ := c + ((k : ℝ) + 1)⁻¹
    have hs : Tendsto s atTop (𝓝 c) := by
      have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
      simpa only [s, add_zero, Function.comp_apply] using
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ht)
    have hcs (k : ℕ) : c < s k := lt_add_of_pos_right c (by positivity)
    have hDmono : Monotone D := fun v w hv => inter_subset_inter_right _ fun _ hx => hx.trans hv
    have hanti : Antitone (D ∘ s) := hDmono.comp_antitone (by
      intro i j hij
      apply add_le_add_right
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
    have hI : (⋂ k, D (s k)) = D c := by
      ext x
      simp only [mem_iInter]
      exact ⟨fun hx => ⟨(hx 0).1, ge_of_tendsto' hs (fun k => (hx k).2)⟩,
        fun hx k => hDmono (hcs k).le hx⟩
    have hbound := tendsto_measure_iInter_atTop
      (μ := (μ : Measure (ProfiniteInt × ℝ × Path ℂ)))
      (fun k => (isClosed_cutEvent _ hF).measurableSet.nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
    rw [hI] at hbound
    apply ge_of_tendsto' hbound
    intro k
    have hmon : ∀ᶠ j in atTop, b j ≤
        (markedEmpiricalLaw a (N j) : Measure (ProfiniteInt × ℝ × Path ℂ)) (D (s k)) :=
      (hr.eventually_lt_const (hcs k)).mono fun _ hj => measure_mono (hDmono hj.le)
    exact (limsup_le_limsup hmon (by isBoundedDefault) (by isBoundedDefault)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (isClosed_cutEvent _ hF))
  have htarget : (μ : Measure _) (D c) =
      ENNReal.ofReal c * (Y : Measure (Path ℂ)) F := by
    have hh := congrArg (fun m : Measure (Path ℂ) => m F) hcut
    have hm : Measurable (fun x : ProfiniteInt × ℝ × Path ℂ => x.2.2) :=
      measurable_snd.comp measurable_snd
    rw [Measure.map_apply hm hF.measurableSet,
      Measure.restrict_apply (hm hF.measurableSet),
      Measure.smul_apply, smul_eq_mul] at hh
    exact hh
  have ha := ratio_ennreal (ratio_inv hc hr)
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  refine (limsup_le_limsup (he.mono fun j hj => ?_) (by isBoundedDefault)
    (by isBoundedDefault)).trans ((limsup_mul_bound ha ENNReal.ofReal_ne_top hlim
      (measure_ne_top _ _)).trans_eq ?_)
  · dsimp only [b, D]
    rw [empirical_cut a _ _ hj F hF.measurableSet, ← mul_assoc]
    have hk (L : Positive) : (L.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast L.ne_zero
    rw [ENNReal.div_mul_div_cancel (hk (M j)) (by simp), ENNReal.div_self (hk (N j)) (by simp), one_mul]
  · rw [htarget, ENNReal.ofReal_inv_of_pos hc, ← mul_assoc,
      ENNReal.inv_mul_cancel hc' ENNReal.ofReal_ne_top, one_mul]

private theorem ordinary_in_model {f : Positive → ℂ} {N : ℕ → Positive}
    {X : ProcessLaw ℂ} (hf : IsCompletelyMultiplicative f)
    (h : IsOrdinaryShiftLimitAlong f N X) : X ∈ ComplexModelLaws := by
  by_cases hz : X = zeroComplexLaw
  · exact ⟨.zero, trivial, hz.symm⟩
  · obtain ⟨ha, _, _, ℓ, phase, _, _, _, _, hp, _, _, _, he⟩ :=
      complexNecessity f N X hf h hz
    exact ⟨.nonzero _ _ ℓ phase, ⟨ha, hp⟩, he.symm⟩

/-- Taking coordinatewise norms has compact inverse images of compact sets. -/
private theorem modulus_tight {P : ℕ → ProcessLaw ℂ} {R : ProcessLaw ℝ}
    (h : Tendsto (fun j => (P j).map (fun (x : Path ℂ) (i : ℤ) => ‖x i‖)) atTop (𝓝 R)) :
    IsTightMeasureSet (range fun j => (P j : Measure (Path ℂ))) := by
  let Q := fun j => (P j).map (fun (x : Path ℂ) (i : ℤ) => ‖x i‖)
  let := upgradeIsCompletelyMetrizable (Path ℝ)
  have hK : IsCompact (closure (range Q)) :=
    h.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  have hQ := isTightMeasureSet_of_isCompact_closure hK
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hQ ⊢
  intro ε hε
  obtain ⟨K, hkc, hk⟩ := hQ ε hε
  have hm : Continuous (fun (x : Path ℂ) (i : ℤ) => ‖x i‖) := continuous_pi fun i => (continuous_apply i).norm
  have hpre : IsCompact ((fun (x : Path ℂ) (i : ℤ) => ‖x i‖) ⁻¹' K) := by
    apply IsCompact.of_isClosed_subset
      (s := Set.pi univ (fun i : ℤ => Metric.closedBall (0 : ℂ)
        (sSup ((fun x : Path ℝ => x i) '' K))))
    · exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
    · exact hkc.isClosed.preimage hm
    · intro x hx i _
      have hib := ((hkc.image (continuous_apply i)).bddAbove)
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (le_csSup hib (mem_image_of_mem (fun x : Path ℝ => x i) hx))
  refine ⟨_, hpre, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hh := hk (Q j : Measure (Path ℝ)) ⟨Q j, mem_range_self j, rfl⟩
  change (((P j).map (fun (x : Path ℂ) (i : ℤ) => ‖x i‖)) : Measure (Path ℝ)) Kᶜ ≤ ε at hh
  rwa [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm.measurable
      hkc.isClosed.measurableSet.compl, preimage_compl] at hh

private theorem larger_tight {f : Positive → ℂ} {N M : ℕ → Positive} {X : ProcessLaw ℂ}
    {c : ℝ} (hf : IsCompletelyMultiplicative f) (h : IsOrdinaryShiftLimitAlong f N X)
    (hnz : X ≠ zeroComplexLaw) (hc : 1 < c)
    (hr : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c)) :
    IsTightMeasureSet (range fun j => (empiricalLaw (extend f) (M j) : Measure (Path ℂ))) := by
  have hc₀ := zero_lt_one.trans hc
  have hM := tendsto_cutoff_of_ratio h.1 hc₀ hr
  obtain ⟨ha, _, _, ℓ, hℓ⟩ := radialNecessity f N X hf h hnz
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  obtain ⟨A, hA, hwindow⟩ := rescaledWindow hc₀ hr
  have hd : Tendsto (fun j => radialCentre B a (M j) - radialCentre B a (N j))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hb := radialCentreWindow B a ha A hA ε hε
    filter_upwards [h.1.eventually hb, hwindow, hr.eventually_const_lt hc] with j hj hw hjr
    rw [Real.dist_eq, sub_zero]
    have hh := (lt_div_iff₀ (by positivity : 0 < (N j : ℝ))).1 hjr
    apply hj _ _ hw.1
    exact_mod_cast (by simpa using hh.le : (N j : ℝ) ≤ (M j : ℝ))
  change Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ) at hℓ
  have hcentre : Tendsto (fun j => radialCentre B a (M j)) atTop (𝓝 ℓ) := by
    simpa only [sub_add_cancel, zero_add] using hd.add hℓ
  have hrad := norm_radius_limit f M hf hM ha
  have hscale := tendsto_map_parameter hrad (Real.continuous_exp.continuousAt.tendsto.comp hcentre)
    (F := fun p : ℝ × Path ℝ => fun i => p.1 * p.2 i)
    (continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd))
  apply modulus_tight
  exact hscale.congr (fun j => map_normalized_cancel _ (radialCentre B a (M j)))

theorem shorterPrefix : shorterPrefixStatement := by
  intro f N M X c hf h hc hc₁ hr
  let hX := ordinary_in_model hf h
  refine ⟨hX, tendsto_cutoff_of_ratio h.1 hc hr, ?_⟩
  let Y := (endpointAction c ⟨X, hX⟩).val
  change Tendsto (fun j => empiricalLaw (extend f) (M j)) atTop (𝓝 Y)
  rcases hc₁.eq_or_lt with hOne | hlt
  · subst c
    have hY : Y = X := congrArg Subtype.val (endpointActionOne ⟨X, hX⟩)
    rw [hY]
    exact prefix_at_one h.2 hr
  by_cases hz : X = zeroComplexLaw
  · have hY : Y = zeroComplexLaw := by
      dsimp only [Y]
      subst X
      exact endpointActionModel c hc .zero trivial
    rw [hY]
    exact zero_short_prefix hc hlt (hz ▸ h.2) hr
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hn : IsOrdinaryShiftLimitAlong f (N ∘ ns) X :=
    ⟨h.1.comp hns, h.2.comp hns⟩
  obtain ⟨ha, _, _, ℓ, phase, _, σ, _, hσ, hp, _, _, hm, he⟩ :=
    complexNecessity f (N ∘ ns) X hf hn hz
  have hY : Y = complexModelLaw (rescaleModelData c (.nonzero (badPrimeSet f)
      (goodPrimeLogs f) ℓ phase)) := by
    dsimp only [Y]
    subst X
    exact endpointActionModel c hc (.nonzero (badPrimeSet f) (goodPrimeLogs f) ℓ phase)
      ⟨ha, hp⟩
  refine ⟨σ, ?_⟩
  rw [hY]
  exact limsup_empirical_cut hc hlt (hr.comp (hns.comp hσ.tendsto_atTop)) hm.2
    (model_cut hc hlt.le _ _ ℓ phase)

theorem longerPrefix : longerPrefixStatement := by
  intro f N M X c hf h hnz hc hr
  have hc₀ := zero_lt_one.trans hc
  let hX := ordinary_in_model hf h
  refine ⟨hX, tendsto_cutoff_of_ratio h.1 hc₀ hr, ?_⟩
  let P := fun j => empiricalLaw (extend f) (M j)
  let Y := endpointAction c ⟨X, hX⟩
  have hcompact : IsCompact (closure (range P)) := by
    let := upgradeIsCompletelyMetrizable (Path ℂ)
    apply isCompact_closure_of_isTightMeasureSet
    convert larger_tight hf h hnz hc hr using 1
    ext μ
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨P j, mem_range_self j, rfl⟩
  change Tendsto P atTop (𝓝 Y.val)
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun j => subset_closure (mem_range_self j))
  intro W _ hW
  obtain ⟨σ, hσ, hlim⟩ := hW.tendsto_subseq
  have ht := hσ.tendsto_atTop
  have hM : IsOrdinaryShiftLimitAlong f (M ∘ σ) W :=
    ⟨(tendsto_cutoff_of_ratio h.1 hc₀ hr).comp ht, hlim⟩
  obtain ⟨hW', hback⟩ := shorterPrefix f (M ∘ σ) (N ∘ σ) W c⁻¹ hf hM
    (inv_pos.mpr hc₀) (inv_le_one_of_one_le₀ hc.le) ((ratio_inv hc₀ hr).comp ht)
  have he : endpointAction c⁻¹ ⟨W, hW'⟩ = ⟨X, hX⟩ :=
    Subtype.ext (tendsto_nhds_unique hback.2 (h.2.comp ht))
  have he' := congrArg (endpointAction c) he
  have hinv := endpointActionMul c c⁻¹ hc₀ (inv_pos.mpr hc₀) ⟨W, hW'⟩
  rw [mul_inv_cancel₀ hc₀.ne', endpointActionOne ⟨W, hW'⟩] at hinv
  exact congrArg Subtype.val (hinv.symm.trans he')

end
end ComplexShiftLimits
