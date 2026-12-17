import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseCorrections
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ArithmeticShiftLaws.PhaseCorrections

open PhaseCorrectionsSpec
open ComplexShiftLimits.PowerCorrectionSpec
open ComplexShiftLimits.CorrectionLimitSpec

noncomputable section
open Classical

set_option synthInstance.maxSize 256

private theorem phase_eq_product (v : CoreSpec.Phase) (hv : CoreSpec.IsMultiplicative v)
    {n : ℕ} (hn : 0 < n) :
    v n = ∏ p ∈ n.primeFactors, v (p ^ n.factorization p) := by
  have h := primePowerProduct_unique (M := Circle) ∅ (fun p k => v (p ^ k)) v
    hv.1 (fun m n hm hn _ _ hc => hv.2 m n hm hn hc)
    (fun _ _ _ _ _ => rfl) n hn (by simp [CoreSpec.Avoids])
  simpa [primePowerProduct, PrimePartsSpec.primePowerProduct, CoreSpec.primeExponent] using h

theorem completePart_spec : completePart_specStatement := by
  intro v hv
  let g := ShiftLimits.Phase.ofPrimeValues v
  have hg : CoreSpec.IsCompletelyMultiplicative (completePart v) :=
    ⟨g.one_apply, fun _ _ hm hn => g.map_mul hm hn⟩
  have hJ : IsPowerCorrection ∅ (correctionTable v) :=
    ⟨fun p => by simp [correctionTable, hv.1], fun p => by simp [correctionTable]⟩
  refine ⟨hg, ShiftLimits.Phase.ofPrimeValues_apply_prime v, hJ, fun n => ?_⟩
  have hG : completePart v n = ∏ p ∈ n.val.primeFactors, v p ^ n.val.factorization p := by
    change n.val.factorization.prod (fun p k => v p ^ k) = _
    exact Nat.prod_factorization_eq_prod_primeFactors _
  rw [hG, phase_eq_product v hv n.pos]
  unfold extendPrimePowers
  change Circle.coeHom (∏ p ∈ n.val.primeFactors, v (p ^ n.val.factorization p)) =
    Circle.coeHom (∏ p ∈ n.val.primeFactors, v p ^ n.val.factorization p) * _
  rw [Nat.prod_factorization_eq_prod_primeFactors, map_prod, map_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [dite_eq_left (Nat.prime_of_mem_primeFactors hp)]
  change Circle.coeHom (v (p ^ n.val.factorization p)) =
    Circle.coeHom (v p) ^ n.val.factorization p *
      Circle.coeHom (v (p ^ n.val.factorization p) / v p ^ n.val.factorization p)
  rw [← map_pow, ← map_mul, mul_div_cancel]

theorem divisorRatio_spec : divisorRatio_specStatement := by
  intro v hv d n hn
  have hr (hd : d.val ∣ n) : v (n / d.val) = v n * divisorRatio v d.val n := by
    have hpos : 0 < n / d.val := Nat.div_pos (Nat.le_of_dvd hn hd) d.pos
    have hsub : d.val.primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono hd hn.ne'
    have hfac (p : ℕ) :
        (n / d.val).factorization p = n.factorization p - d.val.factorization p := by
      rw [Nat.factorization_div hd, Finsupp.tsub_apply]
    have hquot : (n / d.val).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hn.ne'
    rw [phase_eq_product v hv hpos, phase_eq_product v hv hn, divisorRatio]
    rw [Finset.prod_subset hquot (fun p _ hp => by
      change p ∉ (n / d.val).factorization.support at hp
      simp [Finsupp.notMem_support_iff.mp hp, hv.1])]
    have hratio : (∏ p ∈ d.val.primeFactors,
        v (p ^ (n.factorization p - d.val.factorization p)) /
          v (p ^ n.factorization p)) =
        ∏ p ∈ n.primeFactors, v (p ^ (n.factorization p - d.val.factorization p)) /
          v (p ^ n.factorization p) := by
      apply Finset.prod_subset hsub
      intro p _ hp
      change p ∉ d.val.factorization.support at hp
      simp [Finsupp.notMem_support_iff.mp hp]
    rw [hratio, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [hfac, mul_div_cancel]
  refine ⟨hr, ?_⟩
  by_cases hd : d.val ∣ n
  · simp [ShiftLawSpec.divisibilityLift, hd, hr hd]
  · simp [ShiftLawSpec.divisibilityLift, hd]

theorem correctionApproximation : correctionApproximationStatement := by
  intro v hv y J h N
  refine (measureReal_mono (μ := (CoreSpec.uniformPrefix N N.pos : Measure ℕ)) ?_).trans
    (ComplexShiftLimits.CorrectionLimit.arithmeticApproximation ∅ (correctionTable v)
      (completePart_spec v hv).2.2.1 (by simp) y J h N)
  intro n hn he
  exact hn (congrArg Prod.fst he)

theorem haarCorrectionApproximation : haarCorrectionApproximationStatement := by
  intro T hT
  refine ⟨ComplexShiftLimits.measurableResidueCorrection T, fun y J h => ?_⟩
  refine (measureReal_mono (μ := ResidueSpecs.haarValue) ?_).trans
    (ComplexShiftLimits.CorrectionLimit.haarApproximation ∅ T hT (by simp) y J h)
  intro z hz he
  exact hz (congrArg Prod.fst he)

theorem extractTables : extractTablesStatement := by
  intro ι κ _ _ v c hc
  choose R hR using hc
  let K (b : κ) := Metric.closedBall (0 : ℂ) (R b)
  let (b : κ) : CompactSpace (K b) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let x (j : ℕ) : (ι → Nat.Primes → ℕ → Circle) × (∀ b, K b) :=
    (fun i p k => v j i (p.val ^ k), fun b => ⟨c j b, by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hR b j⟩)
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq x
  refine ⟨φ, L.1, fun b => (L.2 b : ℂ), hφ, fun i p k => ?_, fun b => ?_⟩
  · have he : Continuous (fun l : (ι → Nat.Primes → ℕ → Circle) × (∀ b, K b) =>
        l.1 i p k) := by fun_prop
    exact he.continuousAt.tendsto.comp hL
  · exact (continuous_subtype_val.comp ((continuous_apply b).comp
      continuous_snd)).continuousAt.tendsto.comp hL

private theorem ae_eq_of_approximants {S : Type} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (ν : ℕ → ProbabilityMeasure ℕ)
    (sample : ℕ → ℕ → S) (μ : ProbabilityMeasure S)
    (hμ : Tendsto (fun j => (ν j).map (sample j)) atTop (𝓝 μ))
    (read R : S → ℂ) (hread : Continuous read)
    (happrox : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ W : S → ℂ, Continuous W ∧
      (μ : Measure S).real {x | W x ≠ R x} < δ ∧
      ∀ᶠ j in atTop, (ν j : Measure ℕ).real
        {n | ε < dist (read (sample j n)) (W (sample j n))} < δ) :
    ∀ᵐ x ∂(μ : Measure S), read x = R x := by
  have hz (ε : ℝ) (hε : 0 < ε) :
      (μ : Measure S) {x | ε < dist (read x) (R x)} = 0 := by
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) measureReal_nonneg
    obtain ⟨W, hW, herr, hrow⟩ := happrox ε hε (δ / 2) (half_pos hδ)
    let G : Set S := {x | ε < dist (read x) (W x)}
    have hG : IsOpen G := isOpen_lt continuous_const (hread.dist hW)
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG
    have hGle : (μ : Measure S).real G ≤ δ / 2 := by
      have hlim : atTop.liminf (fun j => (((ν j).map (sample j)) : Measure S) G)
          ≤ ENNReal.ofReal (δ / 2) := by
        apply Filter.liminf_le_of_frequently_le'
        apply Eventually.frequently
        filter_upwards [hrow] with j hj
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
          (measurable_of_countable _) hG.measurableSet]
        exact (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)).2 hj.le
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity)) (hport.trans hlim)
    have hsub : {x | ε < dist (read x) (R x)} ⊆ G ∪ {x | W x ≠ R x} := by
      intro x hx
      by_cases he : W x = R x
      · exact Or.inl (by simpa [G, he] using hx)
      · exact Or.inr he
    have hu := (measureReal_mono (μ := (μ : Measure S)) hsub).trans
      (measureReal_union_le G {x | W x ≠ R x})
    linarith
  have he (k : ℕ) : ∀ᵐ x ∂(μ : Measure S),
      dist (read x) (R x) ≤ 1 / ((k : ℝ) + 1) := by
    rw [ae_iff]
    simpa only [not_le] using hz (1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact dist_eq_zero.mp (le_antisymm
    (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hx))
    dist_nonneg)

open private correctionTail_tendsto capError_tendsto from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit

private theorem capped_continuous (T : PrimePowerTable) (y J : ℕ) :
    Continuous (cappedCorrection T y J) := by
  obtain ⟨F, hF⟩ := ComplexShiftLimits.CorrectionLimit.cappedCorrectionReading T y J
  let (p : ComplexShiftLimits.ResidueSpec.primesThrough y) :
      NeZero (p.val.val ^ J) := ⟨pow_ne_zero _ p.val.property.ne_zero⟩
  have hr : Continuous (fun z : ResidueSpecs.profiniteIntValue =>
      fun p : ComplexShiftLimits.ResidueSpec.primesThrough y =>
        ResidueSpecs.residueValue (p.val.val ^ J) z) := continuous_pi fun p =>
    OrdinaryV89.ProfiniteInt.continuous_residue _
  exact ((continuous_of_discreteTopology (f := F)).comp hr).congr fun z => hF z

private theorem capped_tendsto_uniformly (T : ℕ → PrimePowerTable) (L : PrimePowerTable)
    (hT : ∀ p k, Tendsto (fun j => T j p k) atTop (𝓝 (L p k)))
    (y J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z, dist (cappedCorrection (T j) y J z)
      (cappedCorrection L y J z) < ε := by
  let P := ComplexShiftLimits.ResidueSpec.primesThrough y
  have hcap (p : Nat.Primes) (z : ResidueSpecs.profiniteIntValue) :
      cappedValuation p J z ≤ J := by
    unfold cappedValuation
    split
    · exact le_rfl
    · rename_i h
      have hz : z p ≠ 0 := by
        intro he
        exact h (by rw [ComplexShiftLimits.extendedValuationAtZero p z he]; exact le_top)
      rw [ComplexShiftLimits.extendedValuationOfNonzero p z hz] at h
      exact (show ResidueSpecs.valuationValue p z < J by exact_mod_cast (not_le.mp h)).le
  have ht (e : P → Fin (J + 1)) :
      Tendsto (fun j => ∏ p ∈ ComplexShiftLimits.ResidueSpec.primesThrough y,
        T j p (if hp : p ∈ ComplexShiftLimits.ResidueSpec.primesThrough y then e ⟨p, hp⟩ else 0))
        atTop (𝓝 (∏ p ∈ ComplexShiftLimits.ResidueSpec.primesThrough y,
          L p (if hp : p ∈ ComplexShiftLimits.ResidueSpec.primesThrough y then e ⟨p, hp⟩ else 0))) :=
    tendsto_finsetProd _ fun p _ => hT p _
  filter_upwards [Filter.eventually_all.mpr fun e =>
    (Metric.tendsto_nhds.mp (ht e)) ε hε] with j hj z
  let e (p : P) : Fin (J + 1) := ⟨cappedValuation p.val J z, Nat.lt_succ_of_le (hcap p.val z)⟩
  have hs (F : PrimePowerTable) :
      (∏ p ∈ ComplexShiftLimits.ResidueSpec.primesThrough y,
        F p (if hp : p ∈ ComplexShiftLimits.ResidueSpec.primesThrough y then e ⟨p, hp⟩ else 0))
      = cappedCorrection F y J z := Finset.prod_congr rfl fun p hp => by simp [hp, e]
  simpa only [hs] using hj e

open ResidueSpecs

private theorem continuous_translate (h : ℤ) : Continuous (translateValue h) :=
  continuous_id.add continuous_const

private theorem translate_nat (h : ℤ) (n : ℕ) (hn : 0 < (n : ℤ) + h) :
    translateValue h (n : profiniteIntValue) = (((n : ℤ) + h).toNat : profiniteIntValue) := by
  change (n : OrdinaryV89.ProfiniteInt) + (h : OrdinaryV89.ProfiniteInt) = _
  rw [← Int.cast_natCast, ← Int.cast_add]
  exact (congrArg (fun t : ℤ => (t : OrdinaryV89.ProfiniteInt))
    (Int.toNat_of_nonneg hn.le).symm).trans (Int.cast_natCast _)

private theorem empty_bad_summable :
    Summable (fun p : (∅ : Set Nat.Primes) => 1 / (p.val.val : ℝ)) := by simp

private theorem limit_table_spec (v : ℕ → CoreSpec.Phase) (V : Nat.Primes → ℕ → Circle)
    (hv : ∀ j, CoreSpec.IsMultiplicative (v j))
    (hV : ∀ p k, Tendsto (fun j => v j (p.val ^ k)) atTop (𝓝 (V p k))) :
    IsPowerCorrection ∅ (limitingCorrection V) ∧
    ∀ p k, Tendsto (fun j => correctionTable (v j) p k) atTop
      (𝓝 (limitingCorrection V p k)) := by
  have hlim (p : Nat.Primes) (k : ℕ) :
      Tendsto (fun j => correctionTable (v j) p k) atTop (𝓝 (limitingCorrection V p k)) := by
    have hp : Tendsto (fun j => v j p.val) atTop (𝓝 (V p 1)) := by simpa using hV p 1
    exact continuous_subtype_val.continuousAt.tendsto.comp
      ((hV p k).div' (hp.pow k))
  refine ⟨⟨fun p => ?_, fun p => ?_⟩, hlim⟩
  · have he (j : ℕ) := (completePart_spec (v j) (hv j)).2.2.1.1 p
    exact tendsto_nhds_unique (hlim p 0) (by simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)))
  · simp [limitingCorrection]

private theorem correction_graph {S : Type} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (N : ℕ → ℕ+)
    (X : ℕ → ℕ → S) (μ : ProbabilityMeasure S)
    (z : S → profiniteIntValue) (read : S → ℂ) (hz : Continuous z) (hr : Continuous read)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hμ : Tendsto (fun j => (CoreSpec.uniformPrefix (N j) (N j).pos).map (X j)) atTop (𝓝 μ))
    (hmarg : (μ : Measure S).map z = haarValue)
    (hzX : ∀ j n, z (X j n) = (n : profiniteIntValue))
    (h : ℤ) (v : ℕ → CoreSpec.Phase) (V : Nat.Primes → ℕ → Circle)
    (hv : ∀ j, CoreSpec.IsMultiplicative (v j))
    (hV : ∀ p k, Tendsto (fun j => v j (p.val ^ k)) atTop (𝓝 (V p k)))
    (hrX : ∀ j n, read (X j n) = shiftedCorrection (correctionTable (v j)) h n) :
    ∀ᵐ x ∂(μ : Measure S), read x = residueCorrection (limitingCorrection V) (translateValue h (z x)) := by
  obtain ⟨hL, hT⟩ := limit_table_spec v V hv hV
  apply ae_eq_of_approximants (fun j => CoreSpec.uniformPrefix (N j) (N j).pos) X μ hμ _ _ hr
  intro ε hε δ hδ
  let η := δ / 3
  have hη : 0 < η := by positivity
  obtain ⟨y, hy⟩ := ((correctionTail_tendsto empty_bad_summable).eventually
    (gt_mem_nhds hη)).exists
  obtain ⟨J, hJ⟩ := ((capError_tendsto y).eventually (gt_mem_nhds hη)).exists
  let W (x : S) := cappedCorrection (limitingCorrection V) y J (translateValue h (z x))
  have hW : Continuous W := (capped_continuous _ _ _).comp ((continuous_translate h).comp hz)
  have hR : Measurable (fun x : profiniteIntValue =>
      residueCorrection (limitingCorrection V) (translateValue h x)) :=
    (ComplexShiftLimits.measurableResidueCorrection _).comp (continuous_translate h).measurable
  refine ⟨W, hW, ?_, ?_⟩
  · let E := {x : profiniteIntValue |
      residueCorrection (limitingCorrection V) (translateValue h x) ≠
        cappedCorrection (limitingCorrection V) y J (translateValue h x)}
    have hE : MeasurableSet E := (measurableSet_eq_fun hR
      ((capped_continuous _ _ _).comp (continuous_translate h)).measurable).compl
    have he := (haarCorrectionApproximation _ hL).2 y J h
    have hp : (μ : Measure S).real {x | W x ≠
        residueCorrection (limitingCorrection V) (translateValue h (z x))} =
        ((μ : Measure S).map z).real E := by
      rw [map_measureReal_apply hz.measurable hE]
      congr 1
      ext x
      exact ne_comm
    rw [hp, hmarg]
    dsimp [E] at *
    change correctionTail ∅ y < η at hy
    change capError y J < η at hJ
    dsimp [η] at hy hJ
    linarith
  · have hshift : Tendsto (fun j => (h.natAbs : ℝ) / (N j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    filter_upwards [capped_tendsto_uniformly _ _ hT y J hε,
      hshift.eventually (gt_mem_nhds hη)] with j hj hb
    have hsub : {n | ε < dist (read (X j n)) (W (X j n))} ⊆
        {n | shiftedCorrection (correctionTable (v j)) h n ≠
          cappedCorrection (correctionTable (v j)) y J (translateValue h (n : profiniteIntValue))} := by
      intro n hn he
      change ε < dist (read (X j n)) (W (X j n)) at hn
      rw [hrX, show W (X j n) = cappedCorrection (limitingCorrection V) y J (translateValue h (z (X j n))) from rfl, hzX, he] at hn
      exact (not_lt_of_ge (hj _).le) hn
    have hle := (measureReal_mono (μ := (CoreSpec.uniformPrefix (N j) (N j).pos : Measure ℕ))
      hsub).trans (correctionApproximation (v j) (hv j) y J h (N j))
    change correctionTail ∅ y < η at hy
    change capError y J < η at hJ
    dsimp [η] at hy hJ hb
    linarith


open OrdinaryV89.ProfiniteInt (primeIndex isClopen_residue_fiber)
open private prefix_initial_tendsto probability_map_comp residue_marginal from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem measurable_divisor_reading (V : Nat.Primes → ℕ → Circle) (d : ℕ+) :
    Measurable (residueDivisorRatio V d) := by
  have hd : MeasurableSet {z | dividesValue d.val z} :=
    (isClopen_residue_fiber d.val 0).1.measurableSet
  refine Measurable.ite hd (Finset.measurable_prod _ fun p _ => ?_) measurable_const
  exact (measurable_of_countable (fun k : ℕ =>
    ((V (primeIndex p) (k - d.val.factorization p.val) / V (primeIndex p) k : Circle) : ℂ))).comp
    (ComplexShiftLimits.measurableValuation (primeIndex p))

private theorem divisor_reading_nat (v : CoreSpec.Phase) (d : ℕ+) (n : ℕ) :
    residueDivisorRatio (fun p k => v (p.val ^ k)) d (n : profiniteIntValue) =
      if d.val ∣ n then (divisorRatio v d.val n : ℂ) else 0 := by
  have he : dividesValue d.val (n : profiniteIntValue) ↔ d.val ∣ n := by
    unfold dividesValue
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
  unfold residueDivisorRatio divisorRatio
  simp only [he]
  change (if d.val ∣ n then (∏ p : d.val.primeFactors,
    let k := ComplexShiftLimits.ResidueSpec.valuation (primeIndex p) (n : profiniteIntValue)
    ((v ((primeIndex p).val ^ (k - d.val.factorization p.val)) /
      v ((primeIndex p).val ^ k) : Circle) : ℂ)) else 0) = _
  split
  · let F (p : ℕ) := v (p ^ (n.factorization p - d.val.factorization p)) /
        v (p ^ n.factorization p)
    calc
      _ = ∏ p : d.val.primeFactors, Circle.coeHom (F p.val) := by
        apply Finset.prod_congr rfl
        intro p _
        have hk : ComplexShiftLimits.ResidueSpec.valuation (primeIndex p)
            (n : profiniteIntValue) = n.factorization p.val :=
          ComplexShiftLimits.ResidueSampling.valuationNatCast (primeIndex p) n
        exact congrArg (fun k : ℕ => Circle.coeHom
          (v (p.val ^ (k - d.val.factorization p.val)) / v (p.val ^ k))) hk
      _ = Circle.coeHom (∏ p ∈ d.val.primeFactors, F p) := by
        rw [map_prod]
        exact Finset.prod_coe_sort d.val.primeFactors (Circle.coeHom ∘ F)

  · rfl

private def valuationCell (d : ℕ+) (e : d.val.primeFactors → ℕ) : Set profiniteIntValue :=
  {z | ∀ p, extendedValuationValue (primeIndex p) z = (e p : WithTop ℤ)}

private theorem valuationCell_open (d : ℕ+) (e : d.val.primeFactors → ℕ) :
    IsOpen (valuationCell d e) := by
  have he : valuationCell d e = ⋂ p : d.val.primeFactors,
      {z | residueValue ((primeIndex p).val ^ (e p)) z = 0} ∩
        {z | residueValue ((primeIndex p).val ^ (e p + 1)) z = 0}ᶜ := by
    ext z
    simp only [valuationCell, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_compl_iff]
    apply forall_congr'
    intro p
    rw [← ComplexShiftLimits.leExtendedValuationIffResidueZero (primeIndex p) z (e p),
      ← ComplexShiftLimits.leExtendedValuationIffResidueZero (primeIndex p) z (e p + 1)]
    change ComplexShiftLimits.ResidueSpec.extendedValuation (primeIndex p) z = _ ↔ _
    generalize ComplexShiftLimits.ResidueSpec.extendedValuation (primeIndex p) z = k
    cases k with
    | top => simp
    | coe k =>
      change ((k : WithTop ℤ) = ((e p : ℤ) : WithTop ℤ)) ↔
        (((e p : ℤ) : WithTop ℤ) ≤ (k : WithTop ℤ)) ∧
         ¬ (((e p : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ (k : WithTop ℤ)
      simp only [WithTop.coe_inj, WithTop.coe_le_coe]
      omega
  rw [he]
  exact isOpen_iInter_of_finite fun p =>
    (isClopen_residue_fiber _ 0).2.inter (isClopen_residue_fiber _ 0).1.isOpen_compl

private theorem valuationCell_value (d : ℕ+) (e : d.val.primeFactors → ℕ)
    {z : profiniteIntValue} (hz : z ∈ valuationCell d e) (p : d.val.primeFactors) :
    valuationValue (primeIndex p) z = e p := by
  have h : ComplexShiftLimits.ResidueSpec.extendedValuation (primeIndex p) z =
      (e p : WithTop ℤ) := hz p
  have hp : z (primeIndex p) ≠ 0 := by
    intro hp
    rw [ComplexShiftLimits.extendedValuationAtZero _ _ hp] at h
    exact WithTop.top_ne_coe h
  rw [ComplexShiftLimits.extendedValuationOfNonzero _ _ hp] at h
  exact_mod_cast h

private def divisorOnCell (V : Nat.Primes → ℕ → Circle) (d : ℕ+)
    (e : d.val.primeFactors → ℕ) (z : profiniteIntValue) : ℂ :=
  if dividesValue d.val z then
    ∏ p : d.val.primeFactors, ((V (primeIndex p) (e p - d.val.factorization p.val) /
      V (primeIndex p) (e p) : Circle) : ℂ)
  else 0

private theorem divisorOnCell_continuous (V : Nat.Primes → ℕ → Circle) (d : ℕ+)
    (e : d.val.primeFactors → ℕ) : Continuous (divisorOnCell V d e) := by
  let F (a : ZMod d.val) : ℂ := if a = 0 then
    ∏ p : d.val.primeFactors, ((V (primeIndex p) (e p - d.val.factorization p.val) /
      V (primeIndex p) (e p) : Circle) : ℂ) else 0
  refine ((continuous_of_discreteTopology (f := F)).comp
    (OrdinaryV89.ProfiniteInt.continuous_residue d.val)).congr ?_
  intro z
  by_cases hz : dividesValue d.val z <;> simp [F, divisorOnCell, dividesValue] at hz ⊢

private theorem divisorOnCell_eq (V : Nat.Primes → ℕ → Circle) (d : ℕ+)
    (e : d.val.primeFactors → ℕ) {z : profiniteIntValue} (hz : z ∈ valuationCell d e) :
    divisorOnCell V d e z = residueDivisorRatio V d z := by
  simp only [divisorOnCell, residueDivisorRatio, valuationCell_value d e hz]

private theorem divisor_graph {S : Type} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (N : ℕ → ℕ+)
    (X : ℕ → ℕ → S) (μ : ProbabilityMeasure S)
    (z : S → profiniteIntValue) (read : S → ℂ) (hz : Continuous z) (hr : Continuous read)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hμ : Tendsto (fun j => (CoreSpec.uniformPrefix (N j) (N j).pos).map (X j)) atTop (𝓝 μ))
    (hmarg : (μ : Measure S).map z = haarValue)
    (d : ℕ+) (h : ℤ) (v : ℕ → CoreSpec.Phase) (V : Nat.Primes → ℕ → Circle)
    (hV : ∀ p k, Tendsto (fun j => v j (p.val ^ k)) atTop (𝓝 (V p k)))
    (hrX : ∀ (j n : ℕ), 0 < (n : ℤ) + h → read (X j n) =
      residueDivisorRatio (fun p k => v j (p.val ^ k)) d (translateValue h (z (X j n)))) :
    ∀ᵐ x ∂(μ : Measure S), read x = residueDivisorRatio V d (translateValue h (z x)) := by
  let t (x : S) := translateValue h (z x)
  have ht : Continuous t := (continuous_translate h).comp hz
  let W (e : d.val.primeFactors → ℕ) := divisorOnCell V d e ∘ t
  have hzero (e : d.val.primeFactors → ℕ) (ε : ℝ) (hε : 0 < ε) :
      (μ : Measure S) {x | t x ∈ valuationCell d e ∧ ε < dist (read x) (W e x)} = 0 := by
    let G := {x | t x ∈ valuationCell d e ∧ ε < dist (read x) (W e x)}
    have hG : IsOpen G := ((valuationCell_open d e).preimage ht).inter
      (isOpen_lt continuous_const (hr.dist ((divisorOnCell_continuous V d e).comp ht)))
    let C (T : Nat.Primes → ℕ → Circle) : ℂ :=
      ∏ p : d.val.primeFactors, ((T (primeIndex p) (e p - d.val.factorization p.val) /
        T (primeIndex p) (e p) : Circle) : ℂ)
    have hC : Tendsto (fun j => C (fun p k => v j (p.val ^ k))) atTop (𝓝 (C V)) :=
      tendsto_finsetProd _ fun p _ => continuous_subtype_val.continuousAt.tendsto.comp
        ((hV (primeIndex p) _).div' (hV (primeIndex p) _))
    have hs : ∀ᶠ j in atTop, (X j) ⁻¹' G ⊆ Iic h.natAbs := by
      filter_upwards [(Metric.tendsto_nhds.mp hC) ε hε] with j hj n hn
      by_contra hn'
      have hnpos : 0 < (n : ℤ) + h := by
        have := Int.le_natAbs (a := -h)
        simp only [Int.natAbs_neg] at this
        have : h.natAbs < n := Nat.lt_of_not_ge hn'
        omega
      obtain ⟨hcell, hfar⟩ := hn
      rw [hrX j n hnpos, ← divisorOnCell_eq _ d e hcell] at hfar
      change ε < dist (divisorOnCell _ d e (t (X j n))) (divisorOnCell V d e (t (X j n))) at hfar
      by_cases hd : dividesValue d.val (t (X j n))
      · exact (not_lt_of_ge hj.le) (by simpa only [divisorOnCell, ite_eq_left hd, C] using hfar)
      · simp only [divisorOnCell, ite_eq_right hd, dist_self, not_lt.mpr hε.le] at hfar
    refine le_antisymm ?_ bot_le
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG).trans ?_
    refine (Filter.liminf_le_liminf ?_).trans (prefix_initial_tendsto N hN h.natAbs).liminf_eq.le
    filter_upwards [hs] with j hj
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hG.measurableSet]
    exact measure_mono hj
  have hcell (e : d.val.primeFactors → ℕ) :
      ∀ᵐ x ∂(μ : Measure S), t x ∈ valuationCell d e → read x = W e x := by
    have he (k : ℕ) : ∀ᵐ x ∂(μ : Measure S), t x ∈ valuationCell d e →
        dist (read x) (W e x) ≤ 1 / ((k : ℝ) + 1) := by
      rw [ae_iff]
      simpa only [not_imp, not_le] using hzero e (1 / ((k : ℝ) + 1)) (by positivity)
    filter_upwards [ae_all_iff.mpr he] with x hx hxe
    exact dist_eq_zero.mp (le_antisymm
      (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun k => hx k hxe)) dist_nonneg)
  have hfinite := ResidueLimits.finiteValuations
  change ∀ᵐ y ∂haarValue, ∀ (p : Nat.Primes) (h : ℤ), extendedValuationValue p (translateValue h y) ≠ ⊤ at hfinite
  rw [← hmarg] at hfinite
  filter_upwards [ae_all_iff.mpr hcell, ae_of_ae_map hz.measurable.aemeasurable hfinite] with x hx hf
  let e (p : d.val.primeFactors) := valuationValue (primeIndex p) (t x)
  have he : t x ∈ valuationCell d e := fun p =>
    ComplexShiftLimits.extendedValuationOfNonzero _ _ fun hp =>
      hf (primeIndex p) h (ComplexShiftLimits.extendedValuationAtZero _ _ hp)
  exact (hx e he).trans (divisorOnCell_eq V d e he)

theorem jointReconstruction : jointReconstructionStatement := by
  intro A ι _ _ _ _ _ N a v V μ hN hv hV hμ
  have : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let S := (A × profiniteIntValue) × PhaseReadings ι
  have : PolishSpace (PhaseReadings ι) := by unfold PhaseReadings; infer_instance
  have : PolishSpace (A × profiniteIntValue) := inferInstance
  have : PolishSpace S := by
    unfold S PhaseReadings
    exact @PolishSpace.mk _ _ inferInstance inferInstance
  have : BorelSpace S := by unfold S; infer_instance
  let z (x : S) := x.1.2
  let X (j n : ℕ) : S := ((a j n, (n : profiniteIntValue)), phaseReadings (v j) n)
  have hz : Continuous z := continuous_fst.snd
  have hzX (j n : ℕ) : z (X j n) = (n : profiniteIntValue) := rfl
  have hmarg : (μ : Measure S).map z = haarValue := by
    have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      hμ (continuous_fst : Continuous (Prod.fst :
        ((A × profiniteIntValue) × PhaseReadings ι) → A × profiniteIntValue))
    simp only [probability_map_comp _ (measurable_of_countable _) measurable_fst,
      Function.comp_def] at hf
    have hm := residue_marginal N a (μ.map Prod.fst) hN hf
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd measurable_fst,
      Function.comp_def, z] using hm
  have hg (i : ι) (h : ℤ) : Continuous (fun x : S => (x.2.1 i h : ℂ)) := by
    unfold S
    fun_prop
  have hf (i : ι) (h : ℤ) : Continuous (fun x : S => (x.2.2.1 i h : ℂ)) := by
    unfold S
    fun_prop
  have hl (i : ι) (d : ℕ+) (h : ℤ) : Continuous (fun x : S => x.2.2.2 i d h) := by
    unfold S
    fun_prop
  have hc (i : ι) (h : ℤ) : ∀ᵐ x ∂(μ : Measure S),
      (x.2.2.1 i h : ℂ) = (x.2.1 i h : ℂ) *
        residueCorrection (limitingCorrection (V i)) (translateValue h (z x)) := by
    let read (x : S) := (x.2.2.1 i h : ℂ) / (x.2.1 i h : ℂ)
    have hr : Continuous read := (hf i h).div (hg i h) fun x => Circle.coe_ne_zero _
    have hrX (j n : ℕ) : read (X j n) = shiftedCorrection (correctionTable (v j i)) h n := by
      let m := (n : ℤ) + h
      change ((CoreSpec.signedExtension 1 (v j i) m : Circle) : ℂ) /
        ((CoreSpec.signedExtension 1 (completePart (v j i)) m : Circle) : ℂ) = _
      by_cases hm : 0 < m
      · have hp : 0 < m.toNat := by omega
        have he := (completePart_spec (v j i) (hv j i)).2.2.2 ⟨m.toNat, hp⟩
        simp only [CoreSpec.signedExtension, ite_eq_left hm]
        change (v j i m.toNat : ℂ) / (completePart (v j i) m.toNat : ℂ) = _
        rw [div_eq_iff (Circle.coe_ne_zero _), mul_comm]
        have hm' : 0 < (n : ℤ) + h := hm
        rw [shiftedCorrection, ComplexShiftLimits.ShiftSpec.extend, dite_eq_left hm']
        exact he
      · have hm' : ¬ 0 < (n : ℤ) + h := hm
        simp [CoreSpec.signedExtension, hm, hm', shiftedCorrection,
          ComplexShiftLimits.ShiftSpec.extend]
    filter_upwards [correction_graph N X μ z read hz hr hN hμ hmarg hzX h
      (fun j => v j i) (V i) (fun j => hv j i) (hV i) hrX] with x hx
    exact (div_eq_iff (Circle.coe_ne_zero (x.2.1 i h))).mp hx |>.trans (mul_comm _ _)
  have hd (i : ι) (d : ℕ+) (h : ℤ) : ∀ᵐ x ∂(μ : Measure S),
      x.2.2.2 i d h = (x.2.2.1 i h : ℂ) *
        residueDivisorRatio (V i) d (translateValue h (z x)) := by
    let read (x : S) := x.2.2.2 i d h / (x.2.2.1 i h : ℂ)
    have hr : Continuous read := (hl i d h).div (hf i h) fun x => Circle.coe_ne_zero _
    have hrX (j n : ℕ) (hn : 0 < (n : ℤ) + h) :
        read (X j n) = residueDivisorRatio (fun p k => v j i (p.val ^ k)) d
          (translateValue h (z (X j n))) := by
      let m := ((n : ℤ) + h).toNat
      have hm : 0 < m := by dsimp [m]; omega
      rw [hzX, translate_nat h n hn, divisor_reading_nat]
      change CoreSpec.signedExtension 0
          (ShiftLawSpec.divisibilityLift d (fun m => (v j i m : ℂ))) ((n : ℤ) + h) /
        ((CoreSpec.signedExtension 1 (v j i) ((n : ℤ) + h) : Circle) : ℂ) =
          if d.val ∣ m then (divisorRatio (v j i) d.val m : ℂ) else 0
      simp only [CoreSpec.signedExtension, ite_eq_left hn]
      change ShiftLawSpec.divisibilityLift d (fun k => (v j i k : ℂ)) m /
        (v j i m : ℂ) = _
      rw [(divisorRatio_spec (v j i) (hv j i) d m hm).2]
      split
      · rw [Circle.coe_mul, mul_comm, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]
      · rw [zero_div]
    filter_upwards [divisor_graph N X μ z read hz hr hN hμ hmarg d h
      (fun j => v j i) (V i) (hV i) hrX] with x hx
    exact (div_eq_iff (Circle.coe_ne_zero (x.2.2.1 i h))).mp hx |>.trans (mul_comm _ _)
  refine ⟨fun i => ComplexShiftLimits.measurableResidueCorrection _,
    fun i d => measurable_divisor_reading (V i) d, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hc i),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun d => ae_all_iff.mpr (hd i d)] with x hx hy
  exact ⟨hx, hy⟩


private theorem compact_extension {P E : Type} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (ν : ℕ → ProbabilityMeasure ℕ)
    (a : ℕ → ℕ → P) (b : ℕ → ℕ → E) (μ : ProbabilityMeasure P)
    (ha : Tendsto (fun j => (ν j).map (a j)) atTop (𝓝 μ))
    {K : Set E} (hK : IsCompact K) (hb : ∀ j n, b j n ∈ K) :
    ∃ (φ : ℕ → ℕ) (η : ProbabilityMeasure (P × E)), StrictMono φ ∧
      Tendsto (fun j => (ν (φ j)).map (fun n => (a (φ j) n, b (φ j) n))) atTop (𝓝 η) ∧
      η.map Prod.fst = μ := by
  let L (j : ℕ) := (ν j).map (fun n => (a j n, b j n))
  have htight : ExtractSpec.TightLaws L := by
    have hta := Extract.weakLimitTight (fun j => (ν j).map (a j)) μ ha
    unfold ExtractSpec.TightLaws at hta ⊢
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hta ⊢
    intro ε hε
    obtain ⟨U, hU, hmass⟩ := hta ε hε
    refine ⟨U ×ˢ K, hU.prod hK, ?_⟩
    rintro _ ⟨j, rfl⟩
    change (L j : Measure (P × E)) (U ×ˢ K)ᶜ ≤ ε
    rw [show (L j : Measure (P × E)) = (ν j : Measure ℕ).map (fun n => (a j n, b j n))
      from ProbabilityMeasure.toMeasure_map _,
      Measure.map_apply (measurable_of_countable _) (hU.prod hK).measurableSet.compl]
    have he : (fun n => (a j n, b j n)) ⁻¹' (U ×ˢ K)ᶜ = a j ⁻¹' Uᶜ := by
      ext n
      simp [hb j n]
    rw [he, ← Measure.map_apply (measurable_of_countable _) hU.measurableSet.compl]
    exact hmass ((ν j).map (a j) : Measure P) ⟨j, rfl⟩
  obtain ⟨φ, η, hφ, hη⟩ := Extract.probabilitySubsequence L htight
  refine ⟨φ, η, hφ, hη, ?_⟩
  apply Extract.preserveMarginal L η μ Prod.fst φ continuous_fst hφ _ hη
  simpa only [L, probability_map_comp _ (measurable_of_countable _) measurable_fst,
    Function.comp_def] using ha

open ProbabilityTheory

set_option backward.isDefEq.respectTransparency false in
theorem commonExtraction : commonExtractionStatement := by
  intro A ι κ _ _ _ _ _ _ N a v c ν hc ha
  have : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  have : PolishSpace (PhaseReadings ι) := by unfold PhaseReadings; infer_instance
  have : BorelSpace ((A × profiniteIntValue) × PhaseReadings ι) :=
    @Prod.borelSpace _ _ _ _ _ _ inferInstance inferInstance inferInstance
  have : BorelSpace (((A × profiniteIntValue) × PhaseReadings ι) × (κ → ℂ)) :=
    @Prod.borelSpace _ _ _ _ _ _ inferInstance inferInstance inferInstance
  let : OpensMeasurableSpace ((A × profiniteIntValue) × PhaseReadings ι) :=
    BorelSpace.opensMeasurable
  let : OpensMeasurableSpace (((A × profiniteIntValue) × PhaseReadings ι) × (κ → ℂ)) :=
    BorelSpace.opensMeasurable
  let K : Set (PhaseReadings ι) := univ ×ˢ univ ×ˢ
    {f | ∀ i : ι, ∀ d : ℕ+, ∀ h : ℤ, f i d h ∈ Metric.closedBall (0 : ℂ) 1}
  have hK : IsCompact K := isCompact_univ.prod (isCompact_univ.prod
    (isCompact_pi_infinite fun _ : ι => isCompact_pi_infinite fun _ : ℕ+ =>
      isCompact_pi_infinite fun _ : ℤ => isCompact_closedBall (0 : ℂ) 1))
  have hmem (j n : ℕ) : phaseReadings (v j) n ∈ K := by
    simp only [K, mem_prod, mem_univ, true_and, phaseReadings, mem_ofPred_eq]
    intro i d h
    simp only [Metric.mem_closedBall, dist_zero_right]
    unfold CoreSpec.signedExtension ShiftLawSpec.divisibilityLift
    dsimp only
    split
    · split <;> simp
    · simp
  obtain ⟨φ, V, C, hφ, hV, hC⟩ := extractTables v c hc
  obtain ⟨ψ, η, hψ, hη, hproj⟩ := compact_extension
    (fun j => CoreSpec.uniformPrefix (N (φ j)) (N (φ j)).pos)
    (fun j n => (a (φ j) n, (n : profiniteIntValue))) (fun j => phaseReadings (v (φ j)))
    ν (ha.comp hφ.tendsto_atTop) hK (fun j => hmem (φ j))
  let θ := φ ∘ ψ
  let μ := η.prod (diracProba C)
  have hcv : Tendsto (fun j => c (θ j)) atTop (𝓝 C) :=
    tendsto_pi_nhds.mpr fun b => (hC b).comp hψ.tendsto_atTop
  refine ⟨θ, V, C, μ, hφ.comp hψ, fun i p k => (hV i p k).comp hψ.tendsto_atTop,
    fun b => (hC b).comp hψ.tendsto_atTop, ?_, ?_, ?_⟩
  · have hlim := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hη.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hcv))
    refine hlim.congr' (Eventually.of_forall fun j => ?_)
    apply Subtype.ext
    symm
    simp only [Function.comp_apply]
    change Measure.map (fun n : ℕ =>
        (((a (θ j) n, (n : profiniteIntValue)), phaseReadings (v (θ j)) n), c (θ j)))
        (CoreSpec.uniformPrefix (N (θ j)) (N (θ j)).pos : Measure ℕ) =
      (Measure.map (fun n : ℕ => ((a (θ j) n, (n : profiniteIntValue)), phaseReadings (v (θ j)) n))
        (CoreSpec.uniformPrefix (N (θ j)) (N (θ j)).pos : Measure ℕ)).prod
        (Measure.dirac (c (θ j)))
    rw [Measure.prod_dirac]
    let f (n : ℕ) := ((a (θ j) n, (n : profiniteIntValue)), phaseReadings (v (θ j)) n)
    let g (x : (A × profiniteIntValue) × PhaseReadings ι) := (x, c (θ j))
    have hg : Measurable g := measurable_id.prodMk measurable_const
    exact (Measure.map_map hg (measurable_of_countable f)).symm
  · have h₁ : μ.map Prod.fst = η := by
      apply Subtype.ext
      change (μ.map Prod.fst).toMeasure = η.toMeasure
      rw [ProbabilityMeasure.toMeasure_map]
      change Measure.map Prod.fst (η.toMeasure.prod (Measure.dirac C)) = η.toMeasure
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← hproj, ← h₁, probability_map_comp _ measurable_fst measurable_fst]
    rfl
  · have h₂ : Measure.map Prod.snd (μ : Measure
        (((A × profiniteIntValue) × PhaseReadings ι) × (κ → ℂ))) = Measure.dirac C := by
      change Measure.map Prod.snd (η.toMeasure.prod (Measure.dirac C)) = _
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hdir : ∀ᵐ y ∂Measure.dirac C, y = C := by simp
    rw [← h₂] at hdir
    exact ae_of_ae_map measurable_snd.aemeasurable hdir

end
end ArithmeticShiftLaws.PhaseCorrections
