import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Compatible
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.MvPolynomial

open scoped ENNReal Topology
open Filter MeasureTheory Set TopologicalSpace

namespace LocalUniformity.Compatible.Results

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem residueCompatible : residueCompatibleStatement p :=
  PadicInt.cast_toZModPow

private def compatibleSubring : Subring ((n : ℕ) → ZMod (p ^ n)) where
  carrier := {r | ∀ m n : ℕ, ∀ h : m ≤ n,
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (r n) = r m}
  zero_mem' := fun _ _ _ => map_zero _
  one_mem' := fun _ _ _ => map_one _
  add_mem' hx hy := fun m n h => by
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (_ + _) = _
    rw [map_add, hx m n h, hy m n h]
    rfl
  mul_mem' hx hy := fun m n h => by
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (_ * _) = _
    rw [map_mul, hx m n h, hy m n h]
    rfl
  neg_mem' hx := fun m n h => by
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (-_) = _
    rw [map_neg, hx m n h]
    rfl

theorem residueExistsUnique : residueExistsUniqueStatement p := by
  intro r hr
  let f (n : ℕ) : compatibleSubring p →+* ZMod (p ^ n) :=
    (Pi.evalRingHom _ n).comp (compatibleSubring p).subtype
  have hf (m n : ℕ) (h : m ≤ n) :
      (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp (f n) = f m :=
    RingHom.ext fun x => x.property m n h
  let s : compatibleSubring p := ⟨r, fun m n h => hr m n h⟩
  refine ⟨PadicInt.lift hf s, fun n => DFunLike.congr_fun (PadicInt.lift_spec hf n) s, ?_⟩
  intro y hy
  exact PadicInt.ext_of_toZModPow.mp fun n =>
    (hy n).trans (DFunLike.congr_fun (PadicInt.lift_spec hf n) s).symm

theorem residueSurjective : residueSurjectiveStatement p := by
  intro a r
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ⟨(r.val : ℤ_[p]), (map_natCast (residue p a) r.val).trans (ZMod.natCast_zmod_val r)⟩

theorem residue_zero_iff (a : ℕ) (x : ℤ_[p]) :
    residue p a x = 0 ↔ x ∈ Ideal.span {(p : ℤ_[p]) ^ a} := by
  change x ∈ RingHom.ker (PadicInt.toZModPow a) ↔ _
  rw [PadicInt.ker_toZModPow]

theorem residue_continuous (a : ℕ) : Continuous (residue p a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, congrFun (nhds_discrete (ZMod (p ^ a))) (residue p a x), tendsto_pure]
  have hr : 0 < (p : ℝ) ^ (-(a : ℤ)) := by
    apply zpow_pos
    exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hnorm : ‖y - x‖ ≤ (p : ℝ) ^ (-(a : ℤ)) :=
    le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hz := (residue_zero_iff p a (y - x)).mpr
    ((PadicInt.norm_le_pow_iff_mem_span_pow (y - x) a).mp hnorm)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

theorem haarProbability : haarProbabilityStatement p := by
  constructor
  simpa only [haar, Compatible.haar, PositiveCompacts.coe_top] using
    (Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts ℤ_[p])))

instance : IsProbabilityMeasure (haar p) := haarProbability p

instance : (haar p).IsAddLeftInvariant :=
  Measure.isAddLeftInvariant_addHaarMeasure _

theorem haarTranslation : haarTranslationStatement p := by
  intro t
  exact map_add_left_eq_self (haar p) t

theorem cylinderMass : cylinderMassStatement p := by
  classical
  intro a r
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let μ := Measure.map (residue p a) (haar p)
  have hm := (residue_continuous p a).measurable
  have hsame (s : ZMod (p ^ a)) : μ {s} = μ {r} := by
    obtain ⟨t, ht⟩ := residueSurjective p a (r - s)
    have heq : (fun x : ℤ_[p] => t + x) ⁻¹' ((residue p a) ⁻¹' {r}) =
        (residue p a) ⁻¹' {s} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, map_add, ht]
      constructor
      · intro h
        calc
          residue p a x = (r - s + residue p a x) - (r - s) := by abel
          _ = s := by rw [h]; abel
      · intro h
        rw [h, sub_add_cancel]
    simp only [μ, Measure.map_apply hm (measurableSet_singleton _)]
    rw [← heq, measure_preimage_add]
  have htotal : μ univ = 1 := by simp [μ, Measure.map_apply hm]
  have hsum : (p : ℝ≥0∞) ^ a * μ {r} = 1 := by
    have h := sum_measure_singleton (μ := μ) (s := Finset.univ)
    rw [Finset.coe_univ, htotal] at h
    simpa [hsame, ZMod.card, Nat.cast_pow] using h
  rw [← Measure.map_apply hm (measurableSet_singleton r)]
  have hp : (p : ℝ≥0∞) ^ a ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hfin : (p : ℝ≥0∞) ^ a ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  calc
    μ {r} = ((p : ℝ≥0∞) ^ a)⁻¹ * ((p : ℝ≥0∞) ^ a * μ {r}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp hfin, one_mul]
    _ = _ := by rw [hsum, mul_one]

theorem cylindersGenerate : cylindersGenerateStatement p := by
  apply IsTopologicalBasis.borel_eq_generateFrom
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨a, r, rfl⟩
    exact (isOpen_discrete {r}).preimage (residue_continuous p a)
  · intro x U hx hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨a, ha⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨(residue p a) ⁻¹' {residue p a x}, ⟨a, residue p a x, rfl⟩, by simp, ?_⟩
    intro y hy
    apply hball
    have heq : residue p a y = residue p a x := hy
    have hz : residue p a (y - x) = 0 := by rw [map_sub, heq, sub_self]
    have hnorm := (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) a).mpr
      ((residue_zero_iff p a (y - x)).mp hz)
    rw [Metric.mem_ball, dist_eq_norm]
    exact hnorm.trans_lt ha

private theorem cylindersPiSystem : IsPiSystem (cylinderSets p) := by
  have intersect (m n : ℕ) (h : m ≤ n) (r : ZMod (p ^ m)) (s : ZMod (p ^ n))
      (hne : (((residue p m) ⁻¹' {r}) ∩ ((residue p n) ⁻¹' {s})).Nonempty) :
      ((residue p m) ⁻¹' {r}) ∩ ((residue p n) ⁻¹' {s}) ∈ cylinderSets p := by
    obtain ⟨x, hx, hy⟩ := hne
    have hx' : residue p m x = r := hx
    have hy' : residue p n x = s := hy
    have hcast : (ZMod.cast s : ZMod (p ^ m)) = r := by
      rw [← hy', residueCompatible p m n h, hx']
    refine ⟨n, s, inter_eq_right.mpr ?_⟩
    intro y hy
    have hy' : residue p n y = s := hy
    change residue p m y = r
    rw [← residueCompatible p m n h, hy', hcast]
  rintro U ⟨m, r, rfl⟩ V ⟨n, s, rfl⟩ hne
  rcases le_total m n with h | h
  · exact intersect m n h r s hne
  · rw [inter_comm] at hne ⊢
    exact intersect n m h s r hne

theorem haarUnique : haarUniqueStatement p := by
  intro μ hμ
  apply Eq.symm
  have hgen : (inferInstance : MeasurableSpace ℤ_[p]) =
      MeasurableSpace.generateFrom (cylinderSets p) := cylindersGenerate p
  refine Measure.ext_of_generateFrom_of_iUnion (μ := haar p) (ν := μ)
    (cylinderSets p) (fun _ => univ)
    hgen (cylindersPiSystem p) (by simp only [Set.iUnion_const]) ?_ (fun _ => measure_ne_top _ _) ?_
  · intro _
    refine ⟨0, 0, ?_⟩
    ext x
    change True ↔ residue p 0 x = 0
    have : Subsingleton (ZMod (p ^ 0)) := by simpa only [pow_zero] using
      (inferInstance : Subsingleton (ZMod 1))
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩
  · rintro _ ⟨a, r, rfl⟩
    exact (cylinderMass p a r).trans (hμ a r).symm

theorem primeCylinders : primeCylindersStatement := by
  classical
  intro S a r
  let μ (q : S) := @haar q.val.val ⟨q.val.property⟩
  have (q : S) : IsProbabilityMeasure (μ q) := @haarProbability q.val.val ⟨q.val.property⟩
  let A (q : S) : Set (@PadicInt q.val.val ⟨q.val.property⟩) :=
    (@residue q.val.val ⟨q.val.property⟩ (a q)) ⁻¹' {r q}
  have hA : {x | ∀ q : S, @residue q.val.val ⟨q.val.property⟩ (a q) (x q) = r q} =
      univ.pi A := by ext x; simp [A, Set.mem_pi]
  rw [hA]
  change Measure.pi μ (univ.pi A) = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun q _ =>
    @cylinderMass q.val.val ⟨q.val.property⟩ (a q) (r q)

theorem singletonNull : singletonNullStatement p := by
  intro x
  have hp : (1 : ℝ≥0∞) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlim : Tendsto (fun a : ℕ => ((p : ℝ≥0∞) ^ a)⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.inv_pow] using
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr hp)
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  exact Eventually.of_forall fun a => by
    change haar p {x} ≤ ((p : ℝ≥0∞) ^ a)⁻¹
    rw [← cylinderMass p a (residue p a x)]
    exact measure_mono (by simp)

instance : NullSingletonClass (haar p) := ⟨singletonNull p⟩

theorem integerEmbedding : integerEmbeddingStatement p :=
  Int.cast_injective

theorem domain : domainStatement p := inferInstanceAs (IsDomain ℤ_[p])

theorem valuationZero : valuationZeroStatement p := by
  change Padic.addValuation (0 : ℚ_[p]) = ⊤
  exact Padic.addValuation.map_zero

theorem valuationMul : valuationMulStatement p := by
  intro x y
  exact Padic.addValuation.map_mul x.val y.val

theorem unitDecomposition : unitDecompositionStatement p := by
  intro x hx
  refine ⟨x.valuation, PadicInt.unitCoeff hx, ?_, ?_⟩
  · have hx' : (x : ℚ_[p]) ≠ 0 := by simpa using hx
    rw [valuation, Padic.addValuation.apply hx', PadicInt.valuation_coe]
  · simpa only [mul_comm] using PadicInt.unitCoeff_spec hx

theorem valuationResidue : valuationResidueStatement p := by
  intro x a
  by_cases hx : x = 0
  · subst x
    simp [show valuation p 0 = ⊤ from valuationZero p]
  have hx' : (x : ℚ_[p]) ≠ 0 := by simpa using hx
  rw [residue_zero_iff, PadicInt.mem_span_pow_iff_le_valuation _ hx,
    valuation, Padic.addValuation.apply hx', PadicInt.valuation_coe]
  exact_mod_cast (Iff.rfl : a ≤ x.valuation ↔ a ≤ x.valuation)

theorem fractionValuation : fractionValuationStatement p := by
  refine ⟨inferInstance, ?_⟩
  intro x y _
  exact Padic.addValuation.map_div

private theorem measurable_polynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℤ) :
    Measurable (fun x : Fin d → ℤ_[p] => P.eval₂ (Int.castRingHom ℤ_[p]) x) := by
  simp only [MvPolynomial.eval₂_eq_eval_map]
  exact (MvPolynomial.continuous_eval _).measurable

instance (d : ℕ) : IsProbabilityMeasure (haarPower p d) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin d => haar p)))

/-- A nonzero polynomial over the p-adic integers has a null zero set. -/
private theorem eval_zero_null (d : ℕ) (P : MvPolynomial (Fin d) ℤ_[p]) (hP : P ≠ 0) :
    haarPower p d {x | MvPolynomial.eval x P = 0} = 0 := by
  induction d with
  | zero =>
    have hC : P = MvPolynomial.C (P.coeff 0) := P.eq_C_of_isEmpty
    have hc : P.coeff 0 ≠ 0 := by
      intro h
      apply hP
      rw [hC, h, map_zero]
    have hE : {x : Fin 0 → ℤ_[p] | MvPolynomial.eval x P = 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      apply hc
      have heval : MvPolynomial.eval x P = 0 := hx
      exact (MvPolynomial.eval_C _).symm.trans
        ((congrArg (MvPolynomial.eval x) hC).symm.trans heval)
    rw [hE, measure_empty]
  | succ d ih =>
    let Q := MvPolynomial.finSuccEquiv ℤ_[p] d P
    have hQ : Q ≠ 0 :=
      (MvPolynomial.finSuccEquiv ℤ_[p] d).injective.ne (by simpa using hP)
    obtain ⟨k, hk⟩ : ∃ k, Q.coeff k ≠ 0 := by
      by_contra! hh
      exact hQ (Polynomial.ext fun n => by simpa using hh n)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℤ_[p]) 0
    have he : MeasurePreserving e.symm ((haar p).prod (haarPower p d))
        (haarPower p (d + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => haar p) 0).symm
    let A : Set (Fin (d + 1) → ℤ_[p]) := {x | MvPolynomial.eval x P = 0}
    have hA : MeasurableSet A := (MvPolynomial.continuous_eval P).measurable
      (measurableSet_singleton 0)
    change haarPower p (d + 1) A = 0
    rw [← he.measure_preimage hA.nullMeasurableSet,
      Measure.prod_apply_symm (hA.preimage e.symm.measurable)]
    apply (lintegral_eq_zero_iff
      (measurable_measure_prodMk_right (hA.preimage e.symm.measurable))).2
    have hb : ∀ᵐ y ∂haarPower p d, MvPolynomial.eval y (Q.coeff k) ≠ 0 := by
      rw [ae_iff]
      simpa using ih (Q.coeff k) hk
    filter_upwards [hb] with y hy
    let R := Polynomial.map (MvPolynomial.eval y) Q
    have hR : R ≠ 0 := by
      intro h
      apply hy
      simpa [R, Polynomial.coeff_map] using congrArg (fun F => Polynomial.coeff F k) h
    change haar p ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' A)) = 0
    have hF : (fun x => (x, y)) ⁻¹' (e.symm ⁻¹' A) =
        {x | R.IsRoot x} := by
      ext x
      change MvPolynomial.eval (e.symm (x, y)) P = 0 ↔ Polynomial.eval x R = 0
      have heq : e.symm (x, y) = Fin.cons x y := by
        simp [e, Fin.consEquiv]
      rw [heq, MvPolynomial.eval_eq_eval_mv_eval']
    rw [hF]
    exact (Polynomial.finite_setOfPred_isRoot hR).measure_zero (haar p)

theorem polynomialNull : polynomialNullStatement p := by
  intro d P hP
  simpa only [polynomialZeros, MvPolynomial.eval₂_eq_eval_map] using
    eval_zero_null p d (MvPolynomial.map (Int.castRingHom ℤ_[p]) P)
      ((MvPolynomial.map_injective _ (integerEmbedding p)).ne (by simpa using hP))

private theorem residue_eval (d : ℕ) (P : MvPolynomial (Fin d) ℤ)
    (a : ℕ) (x : Fin d → ℤ_[p]) :
    residue p a (P.eval₂ (Int.castRingHom ℤ_[p]) x) =
      P.eval₂ (Int.castRingHom (ZMod (p ^ a))) (fun i => residue p a (x i)) := by
  simp only [← MvPolynomial.coe_eval₂Hom, MvPolynomial.map_eval₂Hom]
  congr 2
  ext z
  exact map_intCast (residue p a) z

theorem rootProportionMeasure : rootProportionMeasureStatement p := by
  classical
  intro d P a
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let f (x : Fin d → ℤ_[p]) (i : Fin d) := residue p a (x i)
  have hf : Measurable f :=
    Measurable.of_eval fun i => (residue_continuous p a).measurable.comp (measurable_pi_apply i)
  let μ := Measure.map f (haarPower p d)
  have hm (y : Fin d → ZMod (p ^ a)) :
      μ {y} = ((p : ℝ≥0∞) ^ (a * d))⁻¹ := by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    have hset : f ⁻¹' {y} =
        univ.pi (fun i => (residue p a) ⁻¹' {y i}) := by
      ext x
      simp [f, funext_iff, Set.mem_pi]
    rw [hset, haarPower, Measure.pi_pi]
    have hh (i : Fin d) : haar p ((residue p a) ⁻¹' {y i}) = ((p : ℝ≥0∞) ^ a)⁻¹ :=
      cylinderMass p a (y i)
    simp_rw [hh, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow, pow_mul]
  let s := (Set.toFinite (residueZeros p d P a)).toFinset
  have hs : (↑s : Set (Fin d → ZMod (p ^ a))) = residueZeros p d P a :=
    Set.Finite.coe_toFinset _
  have hcard : Nat.card (residueZeros p d P a) = s.card := by
    rw [← hs, Nat.card_eq_fintype_card]
    exact Fintype.card_coe s
  change haarPower p d (f ⁻¹' residueZeros p d P a) = rootProportion p d P a
  rw [rootProportion, hcard, ← hs, ← Measure.map_apply hf s.measurableSet]
  change μ (↑s) = _
  rw [← sum_measure_singleton]
  simp [hm, div_eq_mul_inv]

theorem rootProportionLimit : rootProportionLimitStatement p := by
  intro d P hP
  let A (a : ℕ) : Set (Fin d → ℤ_[p]) :=
    {x | residue p a (P.eval₂ (Int.castRingHom ℤ_[p]) x) = 0}
  have hA (a : ℕ) : MeasurableSet (A a) :=
    ((residue_continuous p a).measurable.comp (measurable_polynomial_eval p P))
      (measurableSet_singleton 0)
  have hanti : Antitone A := by
    intro m n hmn x hx
    change residue p n _ = 0 at hx
    change residue p m _ = 0
    rw [← residueCompatible p m n hmn, hx, ZMod.cast_zero]
  have hi : (⋂ a, A a) = polynomialZeros p d P := by
    ext x
    simp only [Set.mem_iInter, A, polynomialZeros, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact PadicInt.ext_of_toZModPow.mp (fun a => (h a).trans (map_zero _).symm)
    · intro h a
      rw [h, map_zero]
  have hμ (a : ℕ) : haarPower p d (A a) = rootProportion p d P a := by
    simpa only [A, residue_eval, residueZeros, Set.mem_ofPred_eq] using
      rootProportionMeasure p d P a
  have hlim := tendsto_measure_iInter_atTop (fun a => (hA a).nullMeasurableSet) hanti
    ⟨0, measure_ne_top (haarPower p d) (A 0)⟩
  rw [hi, polynomialNull p d P hP] at hlim
  exact hlim.congr (fun a => hμ a)

theorem rootProportionRealLimit : rootProportionRealLimitStatement p := by
  intro d P hP
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (rootProportionLimit p d P hP)

abbrev cylinderSets : Compatible.cylinderSetsType := Compatible.cylinderSets
abbrev residue : Compatible.residueType := Compatible.residue
abbrev haar : Compatible.haarType := Compatible.haar
abbrev valuation : Compatible.valuationType := Compatible.valuation
abbrev primeLaw : Compatible.primeLawType := Compatible.primeLaw
abbrev haarPower : Compatible.haarPowerType := Compatible.haarPower
abbrev polynomialZeros : Compatible.polynomialZerosType := Compatible.polynomialZeros
abbrev residueZeros : Compatible.residueZerosType := Compatible.residueZeros
abbrev rootProportion : Compatible.rootProportionType := Compatible.rootProportion

end
end LocalUniformity.Compatible.Results
