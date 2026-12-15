import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPhaseSingle
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMessage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingHoeffding
import Mathlib.MeasureTheory.Function.FactorsThrough
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Function Topology

namespace OrdinaryV89.CodingPhaseSingle

open CodingModelSpec CodingObservableSpec CodingTableSpec CodingTestsSpec
open CodingInvariantSpec CodingPhaseSingleSpec
open CodingRowsSpec

noncomputable section

abbrev phaseDifference := @CodingPhaseSingleSpec.phaseDifference
abbrev discrepancy := @CodingPhaseSingleSpec.discrepancy

private theorem uniformFinIntegral {n : ℕ} (f : Fin n → ℝ) :
    (∫ x, f x ∂uniformOn univ) = (∑ x, f x) / (n : ℝ) := by
  classical
  rw [integral_fintype (Integrable.of_finite)]
  simp [uniformOn, ProbabilityTheory.cond, Measure.real,
    ENNReal.toReal_inv, ← Finset.mul_sum, div_eq_inv_mul]

theorem uniformMean : uniformMeanStatement := by
  classical
  intro L d v β f
  by_cases hv : 0 < v
  · rw [uniformFinIntegral]
    unfold CodingPhaseSingleSpec.phaseDifference
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun i _ => ?_)))
    have hval (α : Fin v) : i.val % v = α.val ↔ α = ⟨i.val % v, Nat.mod_lt _ hv⟩ := by
      simp [Fin.ext_iff, eq_comm]
    simp only [hval, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp
  · have : v = 0 := by omega
    subst v
    rw [uniformFinIntegral]
    simp

private theorem phaseIndices_card_le (L v : ℕ) (α : Fin v) :
    (phaseIndices L α).card ≤ L / v + 1 := by
  let f (i : ↥(phaseIndices L α)) : Fin (L / v + 1) :=
    ⟨i.val.val / v, Nat.lt_succ_of_le (Nat.div_le_div_right i.val.isLt.le)⟩
  have hmod (i : ↥(phaseIndices L α)) : i.val.val % v = α.val :=
    (Finset.mem_filter.mp i.property).2
  have hinj : Function.Injective f := by
    intro i j hij
    have hdiv : i.val.val / v = j.val.val / v := congrArg Fin.val hij
    apply Subtype.ext
    apply Fin.ext
    calc
      i.val.val = i.val.val % v + v * (i.val.val / v) := (Nat.mod_add_div _ _).symm
      _ = j.val.val % v + v * (j.val.val / v) := by rw [hdiv, hmod i, hmod j]
      _ = j.val.val := Nat.mod_add_div _ _
  simpa using Fintype.card_le_of_injective f hinj

private theorem abs_phaseDifference_le {L d v : ℕ} (hL : 0 < L)
    (β : Fin d) (α : Fin v) (f : Fin L → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hf : ∀ i, |f i| ≤ W) :
    |phaseDifference β α f| ≤ (d : ℝ) * W * (2 + (v : ℝ) / L) := by
  classical
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  let b (i : Fin L) : ℝ := if i.val % d = β.val then (d : ℝ) else 0
  let w (i : Fin L) : ℝ := if i.val % v = α.val then (v : ℝ) else 0
  have hb (i : Fin L) : 0 ≤ b i ∧ b i ≤ d := by dsimp [b]; split <;> constructor <;> first | exact le_rfl | positivity
  have hw (i : Fin L) : 0 ≤ w i := by dsimp [w]; split <;> positivity
  have hsum : (∑ i, w i) ≤ (L : ℝ) + v := by
    have hc : ((phaseIndices L α).card : ℝ) ≤ ((L / v : ℕ) : ℝ) + 1 := by
      exact_mod_cast phaseIndices_card_le L v α
    have hprod : (v : ℝ) * ((L / v : ℕ) : ℝ) ≤ L := by
      exact_mod_cast Nat.mul_div_le L v
    calc
      (∑ i, w i) = (v : ℝ) * (phaseIndices L α).card := by
        simp [w, phaseIndices, ← Finset.sum_filter, mul_comm]
      _ ≤ (v : ℝ) * (((L / v : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ ≤ _ := by linarith
  change |(1 / (L : ℝ)) * ∑ i, b i * (w i - 1) * f i| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (L : ℝ))]
  calc
    _ ≤ (1 / (L : ℝ)) * ∑ i, ((d : ℝ) * W) * (w i + 1) := by
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hs := abs_sub (w i) (1 : ℝ)
      simp only [abs_of_nonneg (hw i), abs_one] at hs
      rw [abs_mul, abs_mul, abs_of_nonneg (hb i).1, mul_right_comm]
      exact mul_le_mul
        (mul_le_mul (hb i).2 (hf i) (abs_nonneg _) (Nat.cast_nonneg _))
        hs (abs_nonneg _) (by positivity)
    _ = (1 / (L : ℝ)) * (((d : ℝ) * W) * ((∑ i, w i) + L)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp
    _ ≤ (1 / (L : ℝ)) * (((d : ℝ) * W) * (((L : ℝ) + v) + L)) := by gcongr
    _ = _ := by field_simp; ring

private theorem isProbability_phaseLaw (F : Finset Nat.Primes) :
    IsProbabilityMeasure (phaseLaw F) := by
  let (i : ↥F) : IsProbabilityMeasure (uniformOn (univ : Set (Fin i.val.val))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨⟨0, i.val.property.pos⟩, mem_univ _⟩
  unfold phaseLaw
  infer_instance

private theorem productTail (F : Finset Nat.Primes) (hF : F.Nonempty)
    {L d : ℕ} (β : Fin d) (f : ↥F → Fin L → ℝ)
    (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (hb : ∀ (v : ↥F) (α : Fin v.val.val), |phaseDifference β α (f v)| ≤ R) :
    (phaseLaw F).real {α | δ < |(∑ v, phaseDifference β (α v) (f v)) / (F.card : ℝ)|} ≤
      2 * Real.exp (-(F.card : ℝ) * δ ^ 2 / (2 * R ^ 2)) := by
  classical
  let μ := phaseLaw F
  let : IsProbabilityMeasure μ := isProbability_phaseLaw F
  let ν (v : ↥F) := uniformOn (univ : Set (Fin v.val.val))
  let (v : ↥F) : IsProbabilityMeasure (ν v) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨⟨0, v.val.property.pos⟩, mem_univ _⟩
  let X (v : ↥F) (α : Values F) := phaseDifference β (α v) (f v)
  have hm (v : ↥F) : Measurable (phaseDifference β (v := v.val.val) · (f v)) :=
    measurable_of_countable _
  have hi : iIndepFun X μ := iIndepFun_pi (μ := ν) (fun v => (hm v).aemeasurable)
  have hc (v : ↥F) : (∫ α, X v α ∂μ) = 0 := by
    change (∫ α, phaseDifference β (α v) (f v) ∂Measure.pi ν) = 0
    rw [← integral_map (μ := Measure.pi ν) (f := fun x => phaseDifference β x (f v)) (measurable_pi_apply v).aemeasurable (hm v).aestronglyMeasurable,
      Measure.pi_map_eval]
    simpa only [measure_univ, Finset.prod_const_one, one_smul] using
      uniformMean L d v.val.val β (f v)
  let e : Fin F.card ≃ ↥F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  have ht := CodingHoeffding.fixedMessageTail (Finset.card_pos.mpr hF)
    (hi.precomp e.injective) (fun i => ((hm (e i)).comp (measurable_pi_apply (e i))).aemeasurable)
    (fun i => hc (e i)) hR hδ
    (fun i => Filter.Eventually.of_forall (fun α => hb (e i) (α (e i))))
  have he (α : Values F) :
      CodingHoeffding.Specs.average (fun i => X (e i)) α =
        (∑ v, X v α) / (F.card : ℝ) := by
    unfold CodingHoeffding.Specs.average
    exact congrArg (fun x : ℝ => x / (F.card : ℝ)) (e.sum_comp (fun v => X v α))
  simpa only [he] using ht

private theorem testPrime_bounds {B P : ℕ} (hB : 64 ≤ B) (A : TestFamily)
    {p : Nat.Primes} (hp : p ∈ testPrimes B P A) : P ≤ p.val ∧ p.val ≤ 2 * B * P := by
  have mem (X : ℕ) : p ∈ intervalPrimes X ↔ X < p.val ∧ p.val ≤ 2 * X := by
    change p ∈ (Finset.Ioc X (2 * X)).subtype Nat.Prime ↔ _
    exact Finset.mem_subtype.trans Finset.mem_Ioc
  have hBP := Nat.mul_le_mul_right P hB
  cases A
  · have h := (mem (B * P)).mp hp
    exact ⟨(Nat.le_mul_of_pos_left _ (by omega)).trans h.1.le, by simpa [Nat.mul_assoc] using h.2⟩
  · have h := (mem P).mp hp
    exact ⟨h.1.le, h.2.trans (by rw [Nat.mul_assoc]; omega)⟩
  · have h := (mem (16 * P)).mp hp
    exact ⟨by omega, h.2.trans (by rw [Nat.mul_assoc]; omega)⟩

theorem fixedTail : fixedTailStatement := by
  classical
  intro κ hk hk' B hB E _ H hH
  obtain ⟨C, hC, hcoeff⟩ := CodingFamilies.coefficients κ hk hk' B hB
  obtain ⟨c₀, C₀, hc₀, _, hscale⟩ := CodingFamilies.logScale κ hk hk'
  let D : ℕ := (insert 1 E).sup id
  have hD : 0 < D := Nat.succ_le_iff.mp (Finset.le_sup (f := id) (Finset.mem_insert_self 1 E))
  let K : ℝ := (D : ℝ) * H * (2 + 2 * (B : ℝ))
  have hK : 0 < K := by dsimp [K]; positivity
  let c : ℝ := c₀ / (2 * K ^ 2 * C)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [hcoeff, hscale, CodingFamilies.nonempty κ hk hk' B hB,
    eventually_ge_atTop (1 : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 : ℝ)]
    with N hcoeff hscale hnon hN hlog a A d hd β f hf
  dsimp only
  let P := scale a
  let F := testPrimes B P A
  have hF : F.Nonempty := hnon.2 a (.inr (.inr A))
  have hP : 0 < (P : ℝ) := by dsimp [P, scale]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N : ℝ) := by linarith
  change 1 ≤ Real.log (N : ℝ) at hlog
  have hl : 0 < Real.log (P : ℝ) :=
    (mul_pos hc₀ (pow_pos (zero_lt_one.trans_le hlog) 5)).trans_le (hscale a).1
  have hm : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hm' : c₀ * (P : ℝ) ≤ C * Real.log (P : ℝ) * F.card := by
    obtain ⟨p, hp⟩ := hF
    have hb := testPrime_bounds hB.2 A hp
    have hcoeff' := (hcoeff a).2.2.2 A p hp
    change (p.val : ℝ) / F.card ≤ _ at hcoeff'
    have hpp : (P : ℝ) ≤ p.val := by exact_mod_cast hb.1
    have hs : c₀ * Real.log (N : ℝ) ^ 5 ≤ Real.log (P : ℝ) := (hscale a).1
    calc
      _ ≤ c₀ * p.val := by gcongr
      _ ≤ c₀ * (C * Real.log (N : ℝ) ^ 5 * F.card) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mp hcoeff') hc₀.le
      _ = C * (c₀ * Real.log (N : ℝ) ^ 5) * F.card := by ring
      _ ≤ _ := by gcongr
  have hR : 0 < K * (N : ℝ) ^ (3 / 8 : ℝ) := by positivity
  have hδ : 0 < (N : ℝ) ^ (-1 / 8 : ℝ) := by positivity
  refine (productTail F hF β f _ _ hR hδ (fun v α => ?_)).trans ?_
  · have hL : 0 < N * P := Nat.mul_pos (by omega) (by dsimp [P, scale]; positivity)
    have hv : (v.val.val : ℝ) ≤ 2 * (B : ℝ) * P := by
      exact_mod_cast (testPrime_bounds hB.2 A v.property).2
    have hv' : (v.val.val : ℝ) / ((N * P : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by
      rw [Nat.cast_mul, div_le_iff₀ (mul_pos hn hP)]
      calc
        _ ≤ 2 * (B : ℝ) * P := hv
        _ ≤ _ := by
          gcongr
          exact le_mul_of_one_le_left hP.le hN'
    have hd' : (d : ℝ) ≤ D := by exact_mod_cast (Finset.le_sup (f := id) hd)
    calc
      _ ≤ (d : ℝ) * (H * (N : ℝ) ^ (3 / 8 : ℝ)) *
          (2 + (v.val.val : ℝ) / ((N * P : ℕ) : ℝ)) :=
        abs_phaseDifference_le hL β α (f v) (by positivity) (hf v)
      _ ≤ (D : ℝ) * (H * (N : ℝ) ^ (3 / 8 : ℝ)) * (2 + 2 * (B : ℝ)) := by gcongr
      _ = _ := by dsimp [K]; ring
  · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hpow : ((N : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 /
        ((N : ℝ) ^ (3 / 8 : ℝ)) ^ 2 = (N : ℝ)⁻¹ := by
      rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_sub hn]
      norm_num [Real.rpow_neg_one]
    have hrewrite : -(F.card : ℝ) * ((N : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 /
        (2 * (K * (N : ℝ) ^ (3 / 8 : ℝ)) ^ 2) =
        -((F.card : ℝ) / (2 * K ^ 2 * N)) := by
      rw [mul_pow, show -(F.card : ℝ) * ((N : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 /
          (2 * (K ^ 2 * ((N : ℝ) ^ (3 / 8 : ℝ)) ^ 2)) =
          (-(F.card : ℝ) / (2 * K ^ 2)) * (((N : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 /
          ((N : ℝ) ^ (3 / 8 : ℝ)) ^ 2) by ring, hpow]
      ring
    rw [hrewrite, neg_mul, neg_div, neg_le_neg_iff]
    change c * (P : ℝ) / ((N : ℝ) * Real.log (P : ℝ)) ≤ _
    have hh : c * (P : ℝ) * (2 * K ^ 2) ≤ Real.log (P : ℝ) * F.card := by
      dsimp [c]
      calc
        _ = c₀ * (P : ℝ) / C := by field_simp
        _ ≤ _ := (div_le_iff₀ hC).mpr (by linarith only [hm'])
    apply (div_le_div_iff₀ (mul_pos hn hl) (by positivity)).mpr
    convert mul_le_mul_of_nonneg_right hh hn.le using 1 <;> ring

private theorem phases_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : PrefixData Ω) (F : Finset Nat.Primes) : Measurable (phases P F) := by
  apply Measurable.of_eval
  intro v
  let s : ℕ+ := ⟨v.val.val, v.val.property.pos⟩
  let : NeZero s.val := ⟨v.val.property.ne_zero⟩
  change Measurable (fun y => CodingRowsSpec.phase s.val (P.z y))
  exact (measurable_of_countable (fun x : ZMod s.val =>
    (⟨(-x).val, ZMod.val_lt _⟩ : Fin s.val))).comp
      ((ProfiniteInt.continuous_residue s.val).measurable.comp P.measurable_z)

private def restrictPhases {F G : Finset Nat.Primes} (h : F ⊆ G) (x : Values G) : Values F :=
  fun i => x ⟨i.val, h i.property⟩

private theorem restrictPhases_preserving {F G : Finset Nat.Primes} (h : F ⊆ G) :
    MeasurePreserving (restrictPhases h) (phaseLaw G) (phaseLaw F) := by
  classical
  let inj (v : ↥F) : ↥G := ⟨v.val, h v.property⟩
  let ν (v : ↥G) := uniformOn (univ : Set (Fin v.val.val))
  let (v : ↥G) : IsProbabilityMeasure (ν v) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨⟨0, v.val.property.pos⟩, mem_univ _⟩
  have hm (v : ↥F) : Measurable (fun x : Values G => x (inj v)) :=
    measurable_pi_apply (inj v)
  have hi : iIndepFun (fun (v : ↥G) (x : Values G) => x v) (phaseLaw G) :=
    iIndepFun_pi (μ := ν) (fun _ => aemeasurable_id)
  have hp := (hi.precomp (g := inj) (fun _ _ he => Subtype.ext (congrArg (fun i : ↥G => i.val) he)))
    |>.map_fun_eq_pi_map (fun v => (hm v).aemeasurable)
  refine ⟨Measurable.of_eval hm, ?_⟩
  change (phaseLaw G).map (fun x v => x (inj v)) = phaseLaw F
  rw [hp]
  change Measure.pi (fun v : ↥F => (Measure.pi ν).map (fun x => x (inj v))) = _
  simp only [Measure.pi_map_eval, measure_univ, Finset.prod_const_one, one_smul]
  rfl

private theorem phaseProduct_preserving {F G U : Finset Nat.Primes}
    (hF : F ⊆ U) (hG : G ⊆ U) (hd : Disjoint F G) :
    MeasurePreserving (fun x => (restrictPhases hF x, restrictPhases hG x))
      (phaseLaw U) ((phaseLaw F).prod (phaseLaw G)) := by
  classical
  let α (i : Nat.Primes) := Fin i.val
  let ν (v : Nat.Primes) := uniformOn (univ : Set (Fin v.val))
  let (v : Nat.Primes) : IsProbabilityMeasure (ν v) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨⟨0, v.property.pos⟩, mem_univ _⟩
  let e := MeasurableEquiv.piFinsetUnion α hd
  have he : MeasurePreserving e ((phaseLaw F).prod (phaseLaw G)) (phaseLaw (F ∪ G)) :=
    measurePreserving_piFinsetUnion hd ν
  have h := (he.symm e).comp (restrictPhases_preserving (Finset.union_subset hF hG))
  convert h using 1
  funext x
  apply e.injective
  rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  funext i
  rcases Finset.mem_union.mp i.property with hi | hi
  · exact Equiv.piFinsetUnion_left α hd hi _
  · exact Equiv.piFinsetUnion_right α hd hi _

private theorem revealedLawAux {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {m : MeasurableSpace Ω}
    (hm : ∀ S, MeasurableSet[m] S → @NullMeasurableSet Ω mΩ S μ)
    {F G U : Finset Nat.Primes} (hF : F ⊆ U) (hG : G ⊆ U) (hd : Disjoint F G)
    (P : @PrefixData Ω mΩ) (H : @ConstantConditionalLaw Ω mΩ _ _ μ m (@phases Ω mΩ P U) (phaseLaw U)) :
    @ConstantConditionalLaw Ω mΩ _ _ μ (m ⊔ MeasurableSpace.comap (@phases Ω mΩ P G) inferInstance)
      (@phases Ω mΩ P F) (phaseLaw F) := by
  classical
  let : MeasurableSpace Ω := mΩ
  let W := phases P F
  let Z := phases P G
  have hW : Measurable W := phases_measurable P F
  have hZ : Measurable Z := phases_measurable P G
  have hp := phaseProduct_preserving hF hG hd
  have prodLaw (S : Set Ω) (hS : MeasurableSet[m] S) :
      (μ.restrict S).map (fun y => (W y, Z y)) =
        μ S • (phaseLaw F).prod (phaseLaw G) := by
    change (μ.restrict S).map ((fun x => (restrictPhases hF x, restrictPhases hG x)) ∘ phases P U) = _
    rw [← Measure.map_map hp.measurable (phases_measurable P U), H S hS,
      Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq]
  have atom (S : Set Ω) (hS : MeasurableSet[m] S) (C : Set (Values F)) (hC : MeasurableSet C)
      (r : Values G) :
      μ ((W ⁻¹' C ∩ Z ⁻¹' {r}) ∩ S) = μ S * (phaseLaw F C * phaseLaw G {r}) := by
    have he := congrArg (fun ν : Measure (Values F × Values G) => ν (C ×ˢ {r})) (prodLaw S hS)
    rw [Measure.map_apply (hW.prodMk hZ) (hC.prod (measurableSet_singleton _))] at he
    change (μ.restrict S) (W ⁻¹' C ∩ Z ⁻¹' {r}) = _ at he
    rw [Measure.restrict_apply ((hW hC).inter (hZ (measurableSet_singleton _))),
      Measure.smul_apply, smul_eq_mul, Measure.prod_prod] at he
    exact he
  let hProb : IsProbabilityMeasure (phaseLaw F) := isProbability_phaseLaw F
  intro S hS
  have hmjoin : (m.prod (inferInstance : MeasurableSpace (Values G))).comap
      (fun y => (id y, Z y)) = m ⊔ MeasurableSpace.comap Z inferInstance := by
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_id]
  change MeasurableSet[m ⊔ MeasurableSpace.comap Z inferInstance] S at hS
  rw [← hmjoin] at hS
  obtain ⟨S', hS', rfl⟩ := hS
  let D (r : Values G) := (fun y : Ω => (y, r)) ⁻¹' S'
  have hD (r : Values G) : MeasurableSet[m] (D r) := @measurable_prodMk_right Ω (Values G) m _ r S' hS'
  let Q (r : Values G) := Z ⁻¹' {r}
  have hQ (r : Values G) : MeasurableSet (Q r) := hZ (measurableSet_singleton _)
  have part (C : Set (Values F)) :
      W ⁻¹' C ∩ (fun y : Ω => (id y, Z y)) ⁻¹' S' =
        ⋃ r, (W ⁻¹' C ∩ Q r) ∩ D r := by
    ext y
    simp [Q, D, and_assoc]
  have disj (C : Set (Values F)) : Pairwise (Disjoint on fun r => (W ⁻¹' C ∩ Q r) ∩ D r) := by
    intro r t hrt
    exact (disjoint_singleton.mpr hrt |>.preimage Z).mono
      (inter_subset_left.trans inter_subset_right) (inter_subset_left.trans inter_subset_right)
  have hsum (C : Set (Values F)) (hC : MeasurableSet C) :
      μ (W ⁻¹' C ∩ (fun y : Ω => (id y, Z y)) ⁻¹' S') =
        ∑ r, μ (D r) * (phaseLaw F C * phaseLaw G {r}) := by
    rw [part, measure_iUnion₀ (fun i j hij => (disj C hij).aedisjoint) (fun r =>
      ((hW hC).inter (hQ r)).nullMeasurableSet.inter (hm _ (hD r))), tsum_fintype]
    exact Finset.sum_congr rfl fun r _ => atom (D r) (hD r) C hC r
  ext C hC
  rw [Measure.map_apply hW hC, Measure.restrict_apply (hW hC), Measure.smul_apply, smul_eq_mul,
    hsum C hC]
  have hall := hsum univ MeasurableSet.univ
  rw [preimage_univ, univ_inter] at hall
  rw [hall, Finset.sum_mul]
  simp only [measure_univ, one_mul]
  exact Finset.sum_congr rfl fun r _ => by ac_rfl

theorem revealedLaw : revealedLawStatement := by
  classical
  intro κ hk hk' B hB
  filter_upwards [CodingMessage.conditionalPhases κ hk hk' B hB] with N h a A G hG hd Ω mΩ P T
  let F := testPrimes B (scale a) A
  have hF : F ⊆ CodingMessageSpec.testPrimesAt B a := by
    intro v hv
    cases A <;> simp_all [F, CodingMessageSpec.testPrimesAt]
  apply revealedLawAux (hF := hF) (hG := hG) (hd := hd.symm) (P := P) _ _
  · intro S hS
    obtain ⟨S', hS', hse⟩ := CodingBackground.initialInformationLeCompleted P a S hS
    exact ⟨S', hS', (CodingModel.prefix_absolutelyContinuous P _).ae_le hse⟩
  · exact h a P T

private theorem phaseDifference_actual {L d v : ℕ} [NeZero L] [NeZero d] [NeZero v]
    (h : d.Coprime v) (z : ProfiniteInt) (f : Fin L → ℝ) :
    phaseDifference (phase d z) (phase v z) f =
      rowAverage ℝ L (d * v) z f -
        intervalAverage ℝ L (fun i => divisibilityWeight ℝ d z i.val * f i) := by
  classical
  let : NeZero (d * v) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne v)⟩
  have hit (s : ℕ) [NeZero s] (i : Fin L) :
      ProfiniteInt.Divides s (z + (i.val : ProfiniteInt)) ↔ i.val % s = (phase s z).val := by
    have he : rowIndices L s z = phaseIndices L (phase s z) := CodingRows.rowIndicesAtPhase L s z
    calc
      _ ↔ i ∈ rowIndices L s z := by simp [rowIndices]
      _ ↔ i ∈ phaseIndices L (phase s z) := by rw [he]
      _ ↔ _ := by simp [phaseIndices]
  rw [CodingRowLaws.rowIntersection ℝ L d v h]
  unfold phaseDifference CodingPhaseSingleSpec.phaseDifference intervalAverage rowAverage divisibilityWeight
  simp only [rowIndices, Finset.sum_filter, hit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> split <;> ring

open private phaseOfCoordinates measurable_phaseOfCoordinates
  phaseOfCoordinates_eval from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant

private theorem basePhase_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : PrefixData Ω) {κ : ℝ} {N : ℕ} (a : Table κ N) (G : Finset Nat.Primes)
    {d : ℕ} [NeZero d] (hd : d ≤ N) :
    Measurable[background P a G] (fun y => phase d (P.z y)) := by
  let S : Set Nat.Primes := {p | (p.val : ℝ) ≤ (N : ℝ)}
  have hs (p : d.primeFactors) : ProfiniteInt.primeIndex p ∈ S := by
    change (p.val : ℝ) ≤ (N : ℝ)
    exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d))
      (Nat.dvd_of_mem_primeFactors p.property)).trans hd
  have hz : @Measurable Ω (OrdinaryV89.ApResidueLawsSpec.RetainedIntegers S)
      (background P a G) inferInstance (fun y p => P.z y p.val) := by
    let : MeasurableSpace Ω := background P a G
    refine Measurable.of_eval fun p => Measurable.of_comap_le ?_
    exact (le_iSup (fun q : S => MeasurableSpace.comap (fun y => (@PrefixData.z Ω mΩ P) y q.val) inferInstance) p)
      |>.trans (le_sup_right.trans (le_sup_left.trans le_sup_left))
  let g (z : OrdinaryV89.ApResidueLawsSpec.RetainedIntegers S) : Fin d :=
    ⟨(phaseOfCoordinates S d hs z).val, ZMod.val_lt _⟩
  have hg : Measurable g :=
    (measurable_of_countable (fun x : ZMod d => (⟨x.val, ZMod.val_lt _⟩ : Fin d))).comp
      (measurable_phaseOfCoordinates S d hs)
  convert hg.comp hz using 1
  funext y
  apply Fin.ext
  exact congrArg ZMod.val (phaseOfCoordinates_eval S d hs (P.z y)).symm

private theorem measurable_phaseDifference {L d v : ℕ} :
    Measurable (fun p : Fin d × Fin v × (Fin L → ℝ) => phaseDifference p.1 p.2.1 p.2.2) := by
  classical
  unfold phaseDifference CodingPhaseSingleSpec.phaseDifference
  refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
  exact (((measurable_of_countable (fun β : Fin d =>
    if i.val % d = β.val then (d : ℝ) else 0)).comp measurable_fst).mul
    (((measurable_of_countable (fun α : Fin v =>
      if i.val % v = α.val then (v : ℝ) else 0)).comp
        (measurable_fst.comp measurable_snd)).sub measurable_const)).mul
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))

private theorem abs_average_le {I : Type*} [Fintype I] (f : I → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ i, |f i| ≤ R) :
    |(∑ i, f i) / (Fintype.card I : ℝ)| ≤ R := by
  by_cases hI : Fintype.card I = 0
  · simp [hI, hR]
  have hI' : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hI
  rw [abs_div, abs_of_pos hI', div_le_iff₀ hI']
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, R := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [mul_comm]

private theorem backgroundProduct {Ω X Y : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] {Z : Ω → Y} (hZ : Measurable Z)
    {X₀ : Ω → X} (hX : AEMeasurable X₀ μ)
    {m : MeasurableSpace Ω} (hXm : Measurable[m] X₀)
    (H : @ConstantConditionalLaw Ω mΩ Y _ μ m Z ν) :
    @Measure.map Ω (X × Y) mΩ _ (fun y => (X₀ y, Z y)) μ =
      (@Measure.map Ω X mΩ _ X₀ μ).prod ν := by
  let : MeasurableSpace Ω := mΩ
  symm
  apply Measure.prod_eq
  intro S C hS hC
  have h := congrArg (fun ρ : Measure Y => ρ C) (H (X₀ ⁻¹' S) (hXm hS))
  rw [Measure.map_apply hZ hC, Measure.restrict_apply (hZ hC),
    Measure.smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply_of_aemeasurable (hX.prodMk hZ.aemeasurable) (hS.prod hC),
    Measure.map_apply_of_aemeasurable hX hS]
  change μ (X₀ ⁻¹' S ∩ Z ⁻¹' C) = _
  rw [inter_comm]
  exact h

private theorem selectedBound {Ω X Y J : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {X₀ : Ω → X} {Z : Ω → Y} {sel : Ω → J}
    (hjoint : μ.map (fun y => (X₀ y, Z y)) = (μ.map X₀).prod ν)
    (hm : AEMeasurable (fun y => (X₀ y, Z y)) μ)
    (g : J → X × Y → ℝ) (hg : ∀ j, Measurable (g j))
    (R δ τ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hb : ∀ j x y, |g j (x, y)| ≤ R)
    (ht : ∀ j x, ν.real {y | δ < |g j (x, y)|} ≤ τ)
    (hsel : AEMeasurable (fun y => g (sel y) (X₀ y, Z y)) μ) :
    (∫ y, |g (sel y) (X₀ y, Z y)| ∂μ) ≤ δ + R * (Fintype.card J : ℝ) * τ := by
  classical
  let S : Set (X × Y) := ⋃ j, {p | δ < |g j p|}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun j =>
    measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using (hg j).norm)
  let A := (fun y => (X₀ y, Z y)) ⁻¹' S
  have hA : NullMeasurableSet A μ := hm.nullMeasurable hS
  have hprob (j : J) : μ.real ((fun y => (X₀ y, Z y)) ⁻¹' {p | δ < |g j p|}) ≤ τ := by
    have hs : MeasurableSet {p | δ < |g j p|} :=
      measurableSet_lt measurable_const (by simpa only [Real.norm_eq_abs] using (hg j).norm)
    have he : μ ((fun y => (X₀ y, Z y)) ⁻¹' {p | δ < |g j p|}) =
        ((μ.map X₀).prod ν) {p | δ < |g j p|} := by
      rw [← hjoint, Measure.map_apply_of_aemeasurable hm hs]
    have hbound (x : X) : ν {y | δ < |g j (x, y)|} ≤ ENNReal.ofReal τ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
      exact ENNReal.ofReal_le_ofReal (ht j x)
    have hle : μ ((fun y => (X₀ y, Z y)) ⁻¹' {p | δ < |g j p|}) ≤ ENNReal.ofReal τ := by
      rw [he, Measure.prod_apply hs]
      refine (lintegral_mono hbound).trans ?_
      rw [lintegral_const]
      have hX : AEMeasurable X₀ μ := measurable_fst.comp_aemeasurable hm
      exact mul_le_of_le_one_right' (by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]; simp)
    simpa only [Measure.real, ENNReal.toReal_ofReal hτ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hmass : μ.real A ≤ (Fintype.card J : ℝ) * τ := by
    unfold A S
    rw [preimage_iUnion]
    exact (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun j _ => hprob j).trans_eq (by simp))
  have hInt : Integrable (fun y => |g (sel y) (X₀ y, Z y)|) μ :=
    Integrable.of_bound (by simpa only [Real.norm_eq_abs] using hsel.norm.aestronglyMeasurable) R
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hb (sel y) (X₀ y) (Z y))
  have hInd : Integrable (A.indicator (fun _ => R)) μ :=
    (integrable_const R).indicator₀ hA
  calc
    _ ≤ ∫ y, δ + A.indicator (fun _ => R) y ∂μ := by
      apply integral_mono hInt ((integrable_const δ).add hInd)
      intro y
      change |g (sel y) (X₀ y, Z y)| ≤ δ + A.indicator (fun _ => R) y
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy]
        linarith [hb (sel y) (X₀ y) (Z y)]
      · rw [Set.indicator_of_notMem hy, add_zero]
        apply le_of_not_gt
        intro hh
        exact hy (Set.mem_iUnion.mpr ⟨sel y, hh⟩)
    _ = δ + R * μ.real A := by
      rw [integral_add (integrable_const δ) hInd, integral_indicator₀ hA, setIntegral_const,
        integral_const]
      simp [Measure.real, mul_comm]
    _ ≤ _ := by rw [mul_assoc]; gcongr

private theorem scaleGrowth {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Table κ N,
      0 < Real.log (scale a : ℝ) ∧ Real.log (scale a : ℝ) ≤ (N : ℝ) ∧
        (N : ℝ) ^ 4 ≤ (scale a : ℝ) := by
  obtain ⟨c, C, hc, hC, hs⟩ := CodingFamilies.logScale κ hk hk'
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hoc := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) zero_lt_one).const_mul_left C
  have ho := hoc.bound (show (0 : ℝ) < 1 by norm_num)
  have ho' := tendsto_natCast_atTop_atTop.eventually ho
  filter_upwards [hs, hlog.eventually_ge_atTop (max 1 (4 / c)), ho',
    eventually_ge_atTop (1 : ℕ)] with N h hs₀ ho₀ hN a
  change max 1 (4 / c) ≤ Real.log (N : ℝ) at hs₀
  have hl := (le_max_left _ _).trans hs₀
  have h₁ : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hl
  have hp : 0 < (scale a : ℝ) := by unfold scale; positivity
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₄ : (4 : ℝ) ≤ c * Real.log (N : ℝ)^4 := by
    calc
      _ ≤ Real.log (N : ℝ) * c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hs₀)
      _ = c * Real.log (N : ℝ) := mul_comm ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) hc.le
  refine ⟨(mul_pos hc (pow_pos h₁ 5)).trans_le (h a).1, (h a).2.trans ?_, ?_⟩
  · simpa [Real.rpow_natCast, abs_of_pos hC, abs_of_pos h₁, abs_of_pos hn, Real.norm_eq_abs]
      using ho₀
  · apply (Real.log_le_log_iff (by positivity) hp).mp
    rw [Real.log_pow]
    calc
      _ ≤ (c * Real.log (N : ℝ)^4) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right h₄ h₁.le
      _ = c * Real.log (N : ℝ)^5 := by ring
      _ ≤ _ := (h a).1

private theorem messageError {c C K ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : ℝ) (m : ℕ),
      0 < Real.log P → Real.log P ≤ N → (N : ℝ)^4 ≤ P →
      Real.log (m : ℝ) ≤ C * P * (N : ℝ)^(-24 : ℝ) →
      (N : ℝ)^(-1 / 8 : ℝ) + K * (N : ℝ)^(3 / 8 : ℝ) *
        (m : ℝ) * (2 * Real.exp (-c * P / ((N : ℝ) * Real.log P))) ≤ ε := by
  have hδ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/8 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have hpow := (tendsto_pow_atTop (show (22 : ℕ) ≠ 0 by decide)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hi := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
    (4 * K / c)
  have hlim : Tendsto (fun N : ℕ => (N : ℝ)^(-(1 / 8) : ℝ) +
      (4 * K / c) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using (hδ.add hi)
  have hsmall := hlim.eventually_le_const he
  filter_upwards [hsmall, hpow.eventually_ge_atTop (2 * C / c), eventually_ge_atTop (1 : ℕ)]
    with N hsmall hlarge hN P m hl hlog hp hm
  change 2 * C / c ≤ (N : ℝ)^22 at hlarge
  change (N : ℝ)^(-(1 / 8) : ℝ) + (4 * K / c) * (N : ℝ)⁻¹ ≤ ε at hsmall
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP : 0 < P := (pow_pos hn 4).trans_le hp
  let Q := P / ((N : ℝ) * Real.log P)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ₂ : (N : ℝ)^2 ≤ Q := by
    apply (le_div_iff₀ (mul_pos hn hl)).mpr
    calc
      _ ≤ (N : ℝ)^2 * ((N : ℝ) * N) := by gcongr
      _ = (N : ℝ)^4 := by ring
      _ ≤ P := hp
  have hratio : C * P * (N : ℝ)^(-24 : ℝ) ≤ (c / 2) * Q := by
    rw [Real.rpow_neg hn.le, show (24 : ℝ) = (24 : ℕ) by norm_num, Real.rpow_natCast]
    change C * P * ((N : ℝ)^24)⁻¹ ≤ c / 2 * (P / ((N : ℝ) * Real.log P))
    have hh : C * ((N : ℝ) * Real.log P) ≤ c / 2 * (N : ℝ)^24 := by
      calc
        _ ≤ C * ((N : ℝ) * N) := by gcongr
        _ ≤ _ := by
          have hh' := (div_le_iff₀ hc).mp hlarge
          nlinarith only [mul_le_mul_of_nonneg_right hh' (show 0 ≤ (N : ℝ)^2 by positivity)]
    rw [← div_eq_mul_inv, ← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    convert mul_le_mul_of_nonneg_right hh hP.le using 1 <;> ring
  by_cases hm₀ : m = 0
  · subst m
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [neg_div]
    have hnrec : 0 ≤ (4 * K / c) * (N : ℝ)⁻¹ := by positivity
    exact (le_add_of_nonneg_right hnrec).trans hsmall
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm₀
  have hprob : (m : ℝ) * (2 * Real.exp (-c * P / ((N : ℝ) * Real.log P))) ≤
      2 * Real.exp (-(c / 2) * (N : ℝ)^2) := by
    rw [← Real.exp_log hmpos, show -c * P / ((N : ℝ) * Real.log P) = -c * Q by
      dsimp [Q]; ring, mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    calc
      _ ≤ (c / 2) * Q + -c * Q := add_le_add (hm.trans hratio) le_rfl
      _ = -(c / 2) * Q := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hQ₂ (by linarith)
  have hR : (N : ℝ)^(3 / 8 : ℝ) ≤ (N : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (3/8 : ℝ) ≤ 1)
  have hx : 0 < (c / 2) * (N : ℝ)^2 := by positivity
  have hx' : Real.exp (-(c / 2) * (N : ℝ)^2) ≤ ((c / 2) * (N : ℝ)^2)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ hx (by linarith [Real.add_one_le_exp ((c / 2) * (N : ℝ)^2)])
  rw [neg_div]
  refine le_trans ?_ hsmall
  refine add_le_add le_rfl ?_
  calc
    _ = (K * (N : ℝ)^(3 / 8 : ℝ)) *
        ((m : ℝ) * (2 * Real.exp (-c * P / ((N : ℝ) * Real.log P)))) := by ring
    _ ≤ (K * (N : ℝ)) * (2 * ((c / 2) * (N : ℝ)^2)⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR hK.le)
        (hprob.trans (mul_le_mul_of_nonneg_left hx' (by norm_num))) (by positivity) (by positivity)
    _ = 4 * K / c * (N : ℝ)⁻¹ := by field_simp; ring

private theorem measurable_clippedAverage {J : Type*} {F : Finset Nat.Primes} {L d : ℕ}
    (W : ℝ) (j : J) :
    Measurable (fun p : (Fin d × (J → ↥F → Fin L → ℝ)) × Values F =>
      (∑ v : ↥F, phaseDifference p.1.1 (p.2 v)
        (fun i => max (-W) (min W (p.1.2 j v i)))) / (F.card : ℝ)) := by
  let X := (Fin d × (J → ↥F → Fin L → ℝ)) × Values F
  let triple (v : ↥F) (p : X) : Fin d × Fin v.val.val × (Fin L → ℝ) :=
    (p.1.1, p.2 v, fun i => max (-W) (min W (p.1.2 j v i)))
  have htriple (v : ↥F) : Measurable (triple v) := by
    refine (measurable_fst.comp measurable_fst).prodMk
      (((measurable_pi_apply v).comp measurable_snd).prodMk ?_)
    apply Measurable.of_eval
    intro i
    have hh : Measurable (fun p : X => p.1.2 j v i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply v).comp
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
    exact measurable_const.max (measurable_const.min hh)
  let summand (v : ↥F) (p : X) :=
    phaseDifference (triple v p).1 (triple v p).2.1 (triple v p).2.2
  have hs (v : ↥F) : Measurable (summand v) :=
    (measurable_phaseDifference (L := L) (d := d) (v := v.val.val)).comp (htriple v)
  exact (Finset.measurable_fun_sum Finset.univ fun v _ => hs v).div_const _

private theorem aeMeasurable_phaseAverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Finset Nat.Primes} {L d : ℕ} (β : Ω → Fin d) (Z : Ω → Values F)
    (f : ↥F → Ω → Fin L → ℝ) (hβ : AEMeasurable β μ) (hZ : Measurable Z)
    (hf : ∀ v i, AEMeasurable (fun y => f v y i) μ) :
    AEMeasurable (fun y => (∑ v, phaseDifference (β y) (Z y v) (f v y)) / (F.card : ℝ)) μ := by
  let summand (v : ↥F) (y : Ω) := phaseDifference (β y) (Z y v) (f v y)
  have hs (v : ↥F) : AEMeasurable (summand v) μ := by
    have ht : AEMeasurable (fun y => (β y, Z y v, f v y)) μ :=
      hβ.prodMk (((measurable_pi_apply v).comp hZ).aemeasurable.prodMk
        (aemeasurable_pi_iff.mpr (hf v)))
    have ht' := (measurable_phaseDifference (L := L) (d := d) (v := v.val.val)).comp_aemeasurable
      (f := fun y : Ω => (β y, Z y v, f v y)) ht
    exact ht'
  exact (Finset.aemeasurable_fun_sum Finset.univ fun v _ => hs v).div_const _

set_option maxHeartbeats 800000 in
theorem singlePhase : singlePhaseStatement := by
  classical
  intro Ω mΩ M V κ hk hk' B hB E hE H hH ε hε
  obtain ⟨c, hc, htail⟩ := fixedTail κ hk hk' B hB E hE H hH
  obtain ⟨C, hC, hcard⟩ := CodingMessage.alphabetLogBound V κ hk hk'
  let D : ℕ := (insert 1 E).sup id
  have hD : 0 < D := Nat.succ_le_iff.mp (Finset.le_sup (f := id) (Finset.mem_insert_self 1 E))
  let K : ℝ := (D : ℝ) * H * (2 + 2 * (B : ℝ))
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [htail, hcard, revealedLaw κ hk hk' B hB, scaleGrowth hk hk',
    messageError hc hC hK hε, eventually_ge_atTop D,
    CodingFamilies.separation κ hk hk' B hB]
    with N htail hcard hcond hscale herror hN hsep hNp a T A G hG hFG d hd hdE
  dsimp only
  intro f hf hbound
  let P := scale a
  let F := testPrimes B P A
  let L := N * P
  let μ := M.M (CodingBackgroundSpec.longCutoff a T)
  let m := background M.toPrefixData a G
  let : MeasurableSpace Ω := mΩ
  let J := ↥(CodingMessageSpec.alphabet V a hk)
  let Msg := ↥(CodingBackgroundSpec.firstSteps a hk) → Fin N → ℝ
  let orig := CodingBackgroundSpec.message V a hk
  let sel (y : Ω) : J := ⟨orig y, CodingMessage.messageMemAlphabet V a hk y⟩
  let : NeZero d := ⟨hd.ne'⟩
  let β (y : Ω) := phase d (M.z y)
  let Z := phases M.toPrefixData F
  let W := H * (N : ℝ) ^ (3 / 8 : ℝ)
  let R := K * (N : ℝ) ^ (3 / 8 : ℝ)
  let δ := (N : ℝ) ^ (-1 / 8 : ℝ)
  let τ := 2 * Real.exp (-c * (P : ℝ) / ((N : ℝ) * Real.log (P : ℝ)))
  let : NeZero L := ⟨Nat.mul_ne_zero hNp.ne' (by dsimp [P, scale]; positivity)⟩
  let : IsProbabilityMeasure μ := M.probability _
  let : IsProbabilityMeasure (phaseLaw F) := isProbability_phaseLaw F
  have hdn : d ≤ N := (Finset.le_sup (f := id) hdE).trans hN
  have hβ : Measurable[m] β := basePhase_measurable M.toPrefixData a G hdn
  have hZ : Measurable Z := phases_measurable M.toPrefixData F
  have hmcomplete : m ≤ M.toPrefixData.completedSpace :=
    sup_le (CodingBackground.initialInformationLeCompleted M.toPrefixData a)
      (phases_measurable M.toPrefixData G).nullMeasurable.measurable'.comap_le
  have hinfo : m ⊔ MeasurableSpace.comap orig inferInstance ≤ M.toPrefixData.completedSpace :=
    sup_le hmcomplete (le_sup_right.trans (CodingBackground.informationLeCompleted V a hk))
  have hnu (s : Set Ω) (hs : MeasurableSet[M.toPrefixData.completedSpace] s) :
      NullMeasurableSet s μ := by
    obtain ⟨s', hs', hss'⟩ := hs
    exact ⟨s', hs', (CodingModel.prefix_absolutelyContinuous M.toPrefixData _).ae_le hss'⟩
  have hfac (v : ↥F) (i : Fin L) :
      ∃ q : Ω × Msg → ℝ, @Measurable _ _ (m.prod inferInstance) _ q ∧
        ∀ y, f v y i = q (y, orig y) := by
    have he : (m.prod (inferInstance : MeasurableSpace Msg)).comap
        (fun y => (id y, orig y)) = m ⊔ MeasurableSpace.comap orig inferInstance := by
      rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_id]
    have hh := hf v i
    change Measurable[m ⊔ MeasurableSpace.comap orig inferInstance] (fun y => f v y i) at hh
    rw [← he] at hh
    let : MeasurableSpace (Ω × Msg) := m.prod inferInstance
    obtain ⟨q, hq, hEq⟩ := hh.exists_eq_measurable_comp
    exact ⟨q, hq, fun y => congrFun hEq y⟩
  choose q hq hEq using hfac
  let X := Fin d × (J → ↥F → Fin L → ℝ)
  let X₀ (y : Ω) : X := (β y, fun j v i => q v i (y, j.val))
  have hX₀ : Measurable[m] X₀ := by
    let : MeasurableSpace Ω := m
    apply Measurable.prodMk hβ
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro v
    apply Measurable.of_eval
    intro i
    exact (hq v i).comp measurable_prodMk_right
  have hXa : AEMeasurable X₀ μ := NullMeasurable.aemeasurable fun s hs =>
    hnu _ (hmcomplete _ (hX₀ hs))
  have hjoint : μ.map (fun y => (X₀ y, Z y)) = (μ.map X₀).prod (phaseLaw F) :=
    backgroundProduct hZ hXa hX₀ (hcond a A G hG hFG M.toPrefixData T)
  let dec (j : J) (x : X) (v : ↥F) (i : Fin L) :=
    max (-W) (min W (x.2 j v i))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hdec (j : J) (x : X) (v : ↥F) (i : Fin L) : |dec j x v i| ≤ W := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hdecode (y : Ω) (v : ↥F) (i : Fin L) : dec (sel y) (X₀ y) v i = f v y i := by
    have hb := abs_le.mp (hbound v y i)
    change max (-W) (min W (q v i (y, orig y))) = _
    rw [← hEq v i y, min_eq_right hb.2, max_eq_right hb.1]
  let g (j : J) (p : X × Values F) : ℝ :=
    (∑ v : ↥F, phaseDifference p.1.1 (p.2 v) (dec j p.1 v)) / (F.card : ℝ)
  have hg (j : J) : Measurable (g j) :=
    measurable_clippedAverage (J := J) (F := F) (L := L) (d := d) W j
  have htail' (j : J) (x : X) : (phaseLaw F).real {α | δ < |g j (x, α)|} ≤ τ :=
    htail a A d hdE x.1 (dec j x) (hdec j x)
  have hbound' (j : J) (x : X) (α : Values F) : |g j (x, α)| ≤ R := by
    unfold g
    rw [← Fintype.card_coe F]
    apply abs_average_le _ (by dsimp [R]; positivity)
    intro v
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hNp
    have hp : 0 < (P : ℝ) := by dsimp [P, scale]; positivity
    have hv : (v.val.val : ℝ) / (L : ℝ) ≤ 2 * (B : ℝ) := by
      rw [show (L : ℝ) = (N : ℝ) * P by dsimp [L]; push_cast; rfl,
        div_le_iff₀ (by positivity)]
      calc
        _ ≤ 2 * (B : ℝ) * P := by exact_mod_cast (testPrime_bounds hB.2 A v.property).2
        _ ≤ _ := by gcongr; exact le_mul_of_one_le_left hp.le hn
    calc
      _ ≤ (d : ℝ) * W * (2 + (v.val.val : ℝ) / L) :=
        abs_phaseDifference_le hL x.1 (α v) _ hW (hdec j x v)
      _ ≤ (D : ℝ) * W * (2 + 2 * (B : ℝ)) := by
        gcongr
        exact_mod_cast (Finset.le_sup (f := id) hdE)
      _ = R := by dsimp [R, K, W]; ring
  have heq (y : Ω) : g (sel y) (X₀ y, Z y) = discrepancy M.toPrefixData F L d f y := by
    unfold g discrepancy CodingPhaseSingleSpec.discrepancy
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    let : NeZero v.val.val := ⟨v.val.property.ne_zero⟩
    have hv : d.Coprime v.val.val := by
      rw [Nat.coprime_comm, v.val.property.coprime_iff_not_dvd]
      intro hdiv
      have hv := (hsep a).2 (.inr (.inr A)) v.val v.property
      have hv' : N ≤ (2 * N)^3 :=
        (show N ≤ 2 * N by omega).trans (Nat.le_self_pow (by decide) _)
      exact (not_lt_of_ge ((Nat.le_of_dvd hd hdiv).trans (hdn.trans hv'))) hv
    change phaseDifference (phase d (M.z y)) (phase v.val.val (M.z y))
        (dec (sel y) (X₀ y) v) = _
    rw [show dec (sel y) (X₀ y) v = f v y from funext (hdecode y v)]
    exact phaseDifference_actual hv (M.z y) (f v y)
  have hsel : AEMeasurable (fun y => g (sel y) (X₀ y, Z y)) μ := by
    have hfa (v : ↥F) (i : Fin L) : AEMeasurable (fun y => f v y i) μ :=
      NullMeasurable.aemeasurable fun s hs => hnu _ (hinfo _ (hf v i hs))
    have hβa : AEMeasurable β μ :=
      NullMeasurable.aemeasurable fun s hs => hnu _ (hmcomplete _ (hβ hs))
    have hh : ∀ y, g (sel y) (X₀ y, Z y) =
        (∑ v : ↥F, phaseDifference (β y) (Z y v) (f v y)) / (F.card : ℝ) := by
      intro y
      unfold g
      congr 1
      exact Finset.sum_congr rfl fun v _ => congrArg (phaseDifference (β y) (Z y v))
        (funext (hdecode y v))
    simp_rw [hh]
    exact aeMeasurable_phaseAverage β Z f hβa hZ hfa
  change (∫ y, |discrepancy M.toPrefixData F L d f y| ∂μ) ≤ ε
  simp_rw [← heq]
  refine (selectedBound hjoint (hXa.prodMk hZ.aemeasurable) g hg R δ τ
    (by dsimp [R]; positivity) (by dsimp [δ]; positivity) (by dsimp [τ]; positivity)
    hbound' htail' hsel).trans ?_
  obtain ⟨hl, hl', hp⟩ := hscale a
  rw [Fintype.card_coe]
  exact herror (scale a) _ hl hl' hp (hcard a)

end

end OrdinaryV89.CodingPhaseSingle
