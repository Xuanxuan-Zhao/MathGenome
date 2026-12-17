import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeApproximation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeBases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits

noncomputable section

open LatticeApproximationSpec
open Companion.ArrayDataSpec MixedInverseSpec ApproximationAlgebra

open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

abbrev phaseMonomial := @LatticeApproximationSpec.phaseMonomial

private def phaseMonomialHom {s : ℕ} (f : Fin s → Phase) :
    ExponentVector s →+ Additive Phase where
  toFun v := Additive.ofMul (phaseMonomial f v)
  map_zero' := by
    change phaseMonomial f 0 = 1
    simp [phaseMonomial, LatticeApproximationSpec.phaseMonomial]
  map_add' v w := by
    change phaseMonomial f (v + w) = phaseMonomial f v * phaseMonomial f w
    simp [phaseMonomial, LatticeApproximationSpec.phaseMonomial, zpow_add, Finset.prod_mul_distrib]

private theorem phaseMonomial_sum {ι : Type} [Fintype ι] {s : ℕ}
    (f : Fin s → Phase) (v : ι → ExponentVector s) (a : ι → ℤ) :
    phaseMonomial f (∑ i, a i • v i) = ∏ i, phaseMonomial f (v i) ^ a i := by
  change (phaseMonomialHom f (∑ i, a i • v i)).toMul = _
  rw [map_sum, toMul_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

private theorem phaseMonomial_apply {s : ℕ} (f : Fin s → Phase)
    (v : ExponentVector s) (n : ℕ) :
    phaseMonomial f v n = torusCharacter v (fun i => f i n) := by
  let ev : Phase →* Circle := (Pi.evalMonoidHom (fun _ : ℕ => Circle) n).comp
    ShiftLimits.phaseSubgroup.subtype
  change ev (∏ i, f i ^ v i) = ∏ i, ev (f i) ^ v i
  simp

private theorem character_extend {s : ℕ} (f : Fin s → Phase) (v : ExponentVector s)
    (h : ℤ) :
    torusCharacter v (ShiftSpec.extend (fun (n : Positive) i => f i (n : ℕ)) h) =
      (phaseMonomial f v).circleExtend h := by
  by_cases hp : 0 < h
  · rw [ShiftSpec.extend, dite_eq_left hp]
    exact (phaseMonomial_apply f v h.toNat).symm
  · rw [ShiftSpec.extend, dite_eq_right hp, ShiftLimits.Phase.circleExtend,
      Int.toNat_of_nonpos (le_of_not_gt hp), ShiftLimits.Phase.zero_apply]
    simp [torusCharacter, NoiseSpec.torusCharacter]

private def oneWeight : PeriodicWeight 1 := fun _ => ⟨1, by simp [OrdinaryV89.K]⟩

private theorem tendsto_mixedCorrelation {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (μ : ProcessLaw (Torus s))
    (hlim : ShiftSpec.IsOrdinaryShiftLimitAlong (fun n i => f i (n : ℕ)) N μ)
    (F : Finset ℤ) (v : ℤ → ExponentVector s)
    (e : Fin F.card ≃ F) :
    Tendsto (fun j => mixedCorrelation (N j) oneWeight (fun i => (e i : ℤ))
      (fun i => phaseMonomial f (v (e i)))) atTop (𝓝 (mixedTorusMoment μ F v)) := by
  let row := ShiftSpec.extend (fun (n : Positive) i => f i (n : ℕ))
  let test (x : Path (Torus s)) : ℂ := ∏ h ∈ F, (torusCharacter (v h) (x h) : ℂ)
  have hc : Continuous test := by
    apply continuous_finsetProd
    intro h _
    apply continuous_subtype_val.comp
    change Continuous (fun x : Path (Torus s) => (∏ i : Fin s, x h i ^ v h i : Circle))
    exact continuous_finsetProd _ fun i _ => ((continuous_apply i).comp (continuous_apply h)).zpow _
  let g : BoundedContinuousFunction (Path (Torus s)) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨test, hc⟩
  have ht : Tendsto (fun j => ∫ x, g x ∂(empiricalLaw row (N j) : Measure _))
      atTop (𝓝 (mixedTorusMoment μ F v)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim.2 g
  refine ht.congr fun j => ?_
  change (∫ x, test x ∂((uniformPrefix (N j) : Measure ℕ).map
    (ShiftLimits.ProcessSpec.shiftedRow row))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable hc.aestronglyMeasurable,
    integral_uniformPrefix]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, mixedCorrelation,
    weightAt, oneWeight, one_mul, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have hsite (h : ℤ) :
      (torusCharacter (v h) (row ((n : ℤ) + h)) : ℂ) =
        ((phaseMonomial f (v h)).circleExtend ((n : ℤ) + h) : ℂ) :=
    congrArg (fun c : Circle => (c : ℂ)) (character_extend f (v h) _)
  simp only [test, ShiftLimits.ProcessSpec.shiftedRow, hsite]
  rw [← Finset.prod_coe_sort F]
  exact (e.prod_comp fun h : F =>
    ((phaseMonomial f (v h)).circleExtend ((n : ℤ) + h) : ℂ)).symm

private theorem survivingApproximation {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (μ : ProcessLaw (Torus s))
    (hlim : ShiftSpec.IsOrdinaryShiftLimitAlong (fun n i => f i (n : ℕ)) N μ)
    (w : ExponentVector s) (hw : w ∈ survivingExponents μ) :
    ∃ (C : ℝ) (d : ℕ) (χ : ℕ → ResidueSpec.ModelCharacter) (t : ℕ → ℝ),
      ∀ᶠ j in atTop,
        ((χ j).character.conductor : ℝ) ≤ C ∧
        delta (N j : ℕ) (phaseMonomial f w) (ResidueSpec.characterStar (χ j) * twist (t j)) ≤ C ∧
        |t j| ≤ C * ((N j : ℕ) : ℝ) ^ d := by
  classical
  obtain ⟨F, v, h, hh, hm, rfl⟩ := hw
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let δ := ‖mixedTorusMoment μ F v‖ / 2
  have hn : 0 < ‖mixedTorusMoment μ F v‖ := norm_pos_iff.mpr hm
  have he : Function.Injective (fun i => (e i : ℤ)) := Subtype.val_injective.comp e.injective
  obtain ⟨C, _, hInv⟩ := mixedInverse F.card (fun i => (e i : ℤ)) 1 δ
    (Finset.card_pos.mpr ⟨h, hh⟩) he (by dsimp [δ]; positivity)
  have ht := (tendsto_mixedCorrelation f N μ hlim F v e).norm
  have hhits := ht.eventually_const_le (show δ < ‖mixedTorusMoment μ F v‖ by
    dsimp [δ]; linarith)
  let i := e.symm ⟨h, hh⟩
  have hi : (e i : ℤ) = h := congrArg Subtype.val (e.apply_symm_apply ⟨h, hh⟩)
  have hExists : ∀ᶠ j in atTop, ∃ (χ : ResidueSpec.ModelCharacter) (t : ℝ),
      (χ.character.conductor : ℝ) ≤ C ∧
        delta (N j : ℕ) (phaseMonomial f (v h)) (ResidueSpec.characterStar χ * twist t) ≤ C ∧
        |t| ≤ C * ((N j : ℕ) : ℝ) ^ (max 2 F.card) := by
    filter_upwards [hhits] with j hj
    obtain ⟨χ, t, hχ, ht, hd⟩ := hInv (N j) oneWeight
      (fun i => phaseMonomial f (v (e i))) hj i
    exact ⟨χ, t, hχ, by simpa only [hi, Companion.AnalyticDataSpec.twistPhase] using hd, ht⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hExists
  choose χ t ht using fun j : ℕ => hJ (j + J) (Nat.le_add_left J j)
  refine ⟨C, max 2 F.card, fun j => χ (j - J), fun j => t (j - J), ?_⟩
  filter_upwards [eventually_ge_atTop J] with j hj
  simpa only [Nat.sub_add_cancel hj] using ht (j - J)

private theorem simultaneousSurvivingApproximations {s : ℕ} (f : Fin s → Phase)
    (N : ℕ → Positive) (μ : ProcessLaw (Torus s))
    (hlim : ShiftSpec.IsOrdinaryShiftLimitAlong (fun n i => f i (n : ℕ)) N μ)
    (G : Finset (ExponentVector s)) (hG : (G : Set _) ⊆ survivingExponents μ) :
    ∃ (σ : ℕ → ℕ) (D : ℕ) (K : ℝ) (χ : G → ResidueSpec.ModelCharacter)
      (t : G → ℕ → ℝ), StrictMono σ ∧ 0 < D ∧
        ∀ᶠ j in atTop, ∀ g : G,
          delta (N (σ j) : ℕ) (phaseMonomial f g)
              (ResidueSpec.characterStar (χ g) * twist (t g j)) ≤ K ∧
            |t g j| ≤ K * ((N (σ j) : ℕ) : ℝ) ^ D := by
  classical
  choose C d χ t ht using fun g : G => survivingApproximation f N μ hlim g (hG g.2)
  let D := 1 + ∑ g : G, d g
  let K := ∑ g : G, max 0 (C g)
  have hd (g : G) : d g ≤ D := by
    exact (Finset.single_le_sum (f := d) (fun i _ => Nat.zero_le (d i))
      (Finset.mem_univ g)).trans (Nat.le_add_left _ _)
  have hC (g : G) : C g ≤ K :=
    (le_max_right 0 (C g)).trans
      (Finset.single_le_sum (fun i _ => le_max_left 0 (C i)) (Finset.mem_univ g))
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hall : ∀ᶠ j in atTop, ∀ g : G,
      ((χ g j).character.conductor : ℝ) ≤ K ∧
      delta (N j : ℕ) (phaseMonomial f g)
          (ResidueSpec.characterStar (χ g j) * twist (t g j)) ≤ K ∧
      |t g j| ≤ K * ((N j : ℕ) : ℝ) ^ D := by
    filter_upwards [Filter.eventually_all.mpr ht] with j hj g
    have hx : (1 : ℝ) ≤ ((N j : ℕ) : ℝ) := Nat.one_le_cast.mpr (N j).pos
    exact ⟨(hj g).1.trans (hC g), (hj g).2.1.trans (hC g), (hj g).2.2.trans
      ((mul_le_mul_of_nonneg_right (hC g) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (hd g)) hK))⟩
  -- The character extraction lemma uses a power bound with coefficient one.
  obtain ⟨B, hB⟩ := exists_nat_ge K
  let E := B + D
  have hnormalize : ∀ᶠ j in atTop, ∀ g : G,
      ((χ g j).character.conductor : ℝ) ≤ (E : ℝ) ∧
      delta (N j : ℕ) (phaseMonomial f g)
          (ResidueSpec.characterStar (χ g j) * twist (t g j)) ≤ (E : ℝ) ∧
      |t g j| ≤ ((N j : ℕ) : ℝ) ^ (E : ℝ) := by
    filter_upwards [hall, hlim.1.eventually_ge_atTop 2] with j hj hjN g
    let x : ℝ := ((N j : ℕ) : ℝ)
    have hx : (2 : ℝ) ≤ x := Nat.cast_le.mpr hjN
    have hKE : K ≤ (E : ℝ) := hB.trans (by exact_mod_cast Nat.le_add_right B D)
    have hKB : K ≤ x ^ B := by
      have hb : (B : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast B.lt_two_pow_self.le
      exact hB.trans (hb.trans (pow_le_pow_left₀ (by norm_num) hx B))
    refine ⟨(hj g).1.trans hKE, (hj g).2.1.trans hKE, (hj g).2.2.trans ?_⟩
    change K * x ^ D ≤ x ^ (E : ℝ)
    calc
      _ ≤ x ^ B * x ^ D := mul_le_mul_of_nonneg_right hKB (pow_nonneg (by linarith) D)
      _ = _ := by rw [Real.rpow_natCast, show E = B + D from rfl, pow_add x B D]
  obtain ⟨σ, ξ, hσ, heq, _⟩ := simultaneousFixedCharacters N
    (fun g : G => phaseMonomial f g) χ t (E : ℝ) hlim.1 hnormalize
  refine ⟨σ, D, K, ξ, fun g j => t g (σ j), hσ, by simp [D], ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually hall] with j hj g
  simpa only [heq] using (hj g).2

theorem latticeApproximation : latticeApproximationStatement := by
  classical
  intro s f N μ hlim
  let L := characterLattice μ
  obtain ⟨m, ⟨b⟩⟩ := finiteLatticeBasis L
  let : Module.Finite ℤ L := Module.Finite.of_basis b
  obtain ⟨G, hG, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (survivingExponents μ)).mp (Submodule.FG.of_finite (N := L))
  obtain ⟨σ, D, K, χ, t, hσ, hD, ht⟩ := simultaneousSurvivingApproximations f N μ hlim G hG
  have hb (i : Fin m) : (b i : ExponentVector s) ∈ Submodule.span ℤ (G : Set _) := by
    rw [← hspan]
    exact (b i).property
  -- Choose generator coefficients on the basis and extend the choice linearly.
  choose c hc using fun i => Submodule.mem_span_finset'.mp (hb i)
  let lift : L →ₗ[ℤ] (G → ℤ) := b.constr ℤ c
  let combine : (G → ℤ) →ₗ[ℤ] ExponentVector s :=
    (Pi.basisFun ℤ G).constr ℤ (fun g => g.val)
  have hcombine (a : G → ℤ) : combine a = ∑ g : G, a g • g.val := by
    simp [combine]
  have hlift : combine.comp lift = L.subtype := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, lift, Module.Basis.constr_basis, hcombine, hc,
      Submodule.subtype_apply]
  let τ (j : ℕ) : L →+ ℝ :=
    { toFun := fun v => ∑ g : G, (lift v g : ℝ) * t g j
      map_zero' := by simp
      map_add' := fun v w => by simp [Int.cast_add, add_mul, Finset.sum_add_distrib] }
  refine ⟨σ, D, τ, hσ, hD, fun v => ?_⟩
  have hv : (∑ g : G, lift v g • g.val) = (v : ExponentVector s) := by
    rw [← hcombine, ← LinearMap.comp_apply, hlift]
    rfl
  have hp : (∏ g : G, phaseMonomial f g ^ lift v g) = phaseMonomial f v := by
    rw [← phaseMonomial_sum, hv]
  obtain ⟨ξ, C, hC⟩ := fixedCharacterCombinationsAtHeight (N ∘ σ)
    (fun g : G => phaseMonomial f g) χ t (lift v) (D : ℝ) K K (by
      simpa only [Function.comp_apply, Real.rpow_natCast] using ht)
  refine ⟨ξ, C, (∑ g : G, ((lift v g).natAbs : ℝ)) * K, ?_⟩
  have hτ (j : ℕ) : τ j v = ∑ g : G, (lift v g : ℝ) * t g j := rfl
  simpa only [Function.comp_apply, Real.rpow_natCast, hp, hτ] using hC

end

end ComplexShiftLimits
