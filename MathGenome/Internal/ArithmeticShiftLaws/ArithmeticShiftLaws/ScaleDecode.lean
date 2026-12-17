import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleDecode
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTables
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReadings
import Mathlib.MeasureTheory.Measure.Portmanteau
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology Classical
open ArithmeticShiftLaws.ResidueSpecs ArithmeticShiftLaws.ResidueQuotientSpec

namespace ArithmeticShiftLaws.ScaleDecode

open CoreSpec RetainedModuleSpec ScaleTablesSpec ScaleDecodeSpec

noncomputable section

abbrev decode := @ScaleDecodeSpec.decode
abbrev coordinates := @ScaleDecodeSpec.coordinates
abbrev ofCoordinates := @ScaleDecodeSpec.ofCoordinates
abbrev sample := @ScaleDecodeSpec.sample
abbrev empiricalLaw := @ScaleDecodeSpec.empiricalLaw

open private residueNatDvd translateNat unitValue_coe from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTables
open private prefix_initial_tendsto probability_map_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
  (V : ℕ → A) {r : ℕ}

theorem coefficient_mem (Q : Finset ℕ)
    (hV : IsMultiplicative V) (hQ : StableSpanSpec.IsStablePrimeSet V Q)
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q)
    {s : ℕ} (hs : 0 < s) (b : B D G) :
    coefficient D G V s b ∈ M D G V := by
  let x : M D G V := ⟨(e D G : A) * V s, Submodule.mem_map.mpr
    ⟨V s, Submodule.subset_span ⟨s, hs, rfl⟩, rfl⟩⟩
  exact (RetainedModule.action D G V Q hV hQ hW b x).property

/-- The residue coefficient is in the domain of the retained observation. -/
theorem residueCoefficient_mem (Q : Finset Nat.Primes)
    (hV : IsMultiplicative V)
    (hQ : StableSpanSpec.IsStablePrimeSet V (Q.image fun p => p.val))
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image fun p => p.val))
    (z : profiniteIntValue) (b : B D G) :
    coefficient D G V (residuePrimePart Q z) b ∈ M D G V := by
  apply coefficient_mem D G V _ hV hQ hW
  exact Finset.prod_pos fun p _ => pow_pos p.property.pos _

private theorem embed_project_of_discarded_zero (w : W)
    (hw : ∀ j, ¬ Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G) →
      D.project j w = 0) : embed D G (project D G w) = w := by
  apply D.equiv.injective
  rw [embed, AlgEquiv.apply_symm_apply]
  funext j
  by_cases hj : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G)
  · simp [RetainedModuleSpec.extend, hj, project, LocalFactorDecomposition.project]
  · rw [RetainedModuleSpec.extend, dite_eq_right hj]
    exact (hw j hj).symm

private theorem decode_nat (Q : Finset Nat.Primes)
    (hV : IsMultiplicative V) (hG : IsMultiplicative G)
    (hQ : StableSpanSpec.IsStablePrimeSet V (Q.image fun p => p.val))
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image fun p => p.val))
    (hred : ∀ n, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V
      (Q.image fun p => p.val) n)
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (i n : ℕ) (hn : 0 < n) (c d : ℕ+)
    (hbad : ∀ j, ¬ Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G) →
      d.val ∣ n → D.project j (G (c.val * (n / d.val))) = 0) :
    ScaleReadingsSpec.scaleReading c d (observe V (L i)) n =
      decode D G V Q c d (n : profiniteIntValue) (xi D G V L i n) := by
  let : NeZero d.val := ⟨d.ne_zero⟩
  rw [show ScaleReadingsSpec.scaleReading c d (observe V (L i)) n = _ from
    ArithmeticShiftLaws.scaleReading_eq (observe V (L i)) c d n]
  by_cases hd : d.val ∣ n
  · have hz := (residueNatDvd d.val n).mpr hd
    let z : Divisible d.val := ⟨(n : profiniteIntValue), hz⟩
    let k := c.val * (n / d.val)
    have hdlim : d.val ≤ n := Nat.le_of_dvd hn hd
    have hk : 0 < k := Nat.mul_pos c.pos (Nat.div_pos hdlim d.pos)
    have harg : rescale c.val d.val z = (k : profiniteIntValue) :=
      ResidueQuotient.rescaleNat c.val d.val n hd
    have hratio : scaleRatio D G c.val d.val z =
        unitValue D G (H D G k) / unitValue D G (H D G n) :=
      ScaleTables.ratioNat D G hG c.val d.val n c.pos hn hd
    let P := Q.image fun p => p.val
    have hparts := primeParts_spec P k hQ.1 hk
    have hv : V k = V (primePart P k) * (G k : A) := by
      rw [hred k hk]
      change V k = V (primePart P k) * V (PrimePartsSpec.primeFreePart P k)
      rw [← hV.2 _ _ hparts.1 hparts.2.1 hparts.2.2.2.2.1, hparts.2.2.2.2.2]
    have hsplit := RetainedModule.split W D G hG
    have hkill : embed D G (project D G (G k)) = G k :=
      embed_project_of_discarded_zero D G (G k) fun j hj => hbad j hj hd
    have he : (e D G : A) * (G k : A) = (G k : A) := by
      rw [← Subalgebra.coe_mul, ← RetainedModule.embed_project D G]
      exact congrArg (fun w : W => (w : A)) hkill
    have hunit (a : ℕ) : (unitValue D G (H D G a) : B D G) = H D G a :=
      unitValue_coe D G _ (hsplit.2.2.1 a)
    have hprod :
        (R D G k * (scaleRatio D G c.val d.val z : B D G)) * H D G n =
          project D G (G k) := by
      have hcancel : (scaleRatio D G c.val d.val z : B D G) * H D G n = H D G k := by
        calc
          _ = (↑(scaleRatio D G c.val d.val z * unitValue D G (H D G n)) : B D G) := by
            rw [Units.val_mul, hunit]
          _ = H D G k := by rw [hratio, div_mul_cancel, hunit]
      rw [mul_assoc, hcancel, hsplit.2.2.2.1 k hk, mul_comm]
    have hdiv : c.val * n / d.val = k := Nat.mul_div_assoc c.val hd
    rw [ite_eq_left hd, hdiv]
    change L i (V k) = decode D G V Q c d (n : profiniteIntValue) (xi D G V L i n)
    unfold decode ScaleDecodeSpec.decode
    rw [dite_eq_left hz]
    change L i (V k) = evaluate D G V (xi D G V L i n)
      (coefficient D G V (residuePrimePart Q (rescale c.val d.val z))
        (residueRemoved D G (rescale c.val d.val z) * (scaleRatio D G c.val d.val z : B D G)))
    rw [harg, ScaleTables.primePartNat, ScaleTables.removedNat D G hG k hk]
    unfold evaluate
    rw [dite_eq_left (coefficient_mem D G V P hV hQ hW hparts.1 _)]
    change L i (V k) = L i (coefficient D G V (primePart P k)
      (R D G k * (scaleRatio D G c.val d.val z : B D G)) * (embed D G (H D G n) : A))
    congr 1
    rw [coefficient, mul_assoc ((e D G : A) * V (primePart P k)),
      ← Subalgebra.coe_mul, ← RetainedModule.embed_mul, hprod]
    change V k = (e D G : A) * V (primePart P k) * (embed D G (project D G (G k)) : A)
    rw [hkill, hv]
    rw [mul_right_comm, he, mul_comm]
  · have hz := mt (residueNatDvd d.val n).mp hd
    rw [ite_eq_right hd]
    unfold decode ScaleDecodeSpec.decode
    rw [dite_eq_right hz]

variable [FiniteDimensional ℂ A]

theorem ofCoordinates_coordinates (ξ : E D G V r) :
    ofCoordinates D G V (coordinates D G V ξ) = ξ := by
  apply (Module.finBasis ℂ (M D G V)).ext
  intro j
  exact (Module.finBasis ℂ (M D G V)).constr_basis ℂ _ j

private theorem continuous_evaluate (a : A) :
    Continuous (fun x : Coordinates D G V (r := r) =>
      evaluate D G V (ofCoordinates D G V x) a) := by
  by_cases ha : a ∈ M D G V
  · simp only [evaluate, dite_eq_left ha, ofCoordinates, ScaleDecodeSpec.ofCoordinates,
      Module.Basis.constr_apply_fintype]
    refine continuous_finsetSum _ fun j _ => ?_
    have hj : Continuous (fun x : Coordinates D G V (r := r) => x j) := continuous_apply j
    exact (continuous_const : Continuous fun _ : Coordinates D G V (r := r) =>
      ((Module.finBasis ℂ (M D G V)).equivFun ⟨a, ha⟩ j : ℂ)).smul hj
  · simpa only [evaluate, dite_eq_right ha] using
      (continuous_const : Continuous fun _ : Coordinates D G V (r := r) => (0 : Fin r → ℂ))


private theorem residue_marginal
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (xiDefault : E D G V r)
    (default : ℕ+ → ℕ+ → Fin r → ℂ) (N : ℕ → ℕ+)
    (μ : ProbabilityMeasure (JointSpace D G V (r := r)))
    (hlim : ShiftLawSpec.IsPrefixLimitAlong N (empiricalLaw D G V L xiDefault default N) μ) :
    (μ : Measure (JointSpace D G V (r := r))).map Prod.fst = haarValue := by
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hlim.2 continuous_fst
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ResidueLimits.residuePosition N hlim.1) continuous_fst
  simp_rw [empiricalLaw, ScaleDecodeSpec.empiricalLaw, probability_map_comp _
    (measurable_of_countable _) measurable_fst, Function.comp_def] at h1
  simp_rw [probability_map_comp _ (measurable_of_countable _) measurable_fst,
    Function.comp_def] at h2
  calc
    (μ : Measure (JointSpace D G V (r := r))).map Prod.fst =
        ((μ.map Prod.fst) : Measure profiniteIntValue) :=
      (ProbabilityMeasure.toMeasure_map _).symm
    _ = ((residuePositionLawValue.map Prod.fst) : Measure profiniteIntValue) := by
      have he : μ.map Prod.fst = residuePositionLawValue.map Prod.fst :=
        tendsto_nhds_unique h1 h2
      exact congrArg Subtype.val he
    _ = haarValue := by
      rw [ProbabilityMeasure.toMeasure_map]
      change (haarValue.prod positionMeasureValue).map Prod.fst = _
      have : IsProbabilityMeasure positionMeasureValue := positionMeasureProbability
      rw [Measure.map_fst_prod, measure_univ, one_smul]

private def tableReading (h : ℤ) (d : ℕ+) (m : ℕ) [NeZero m]
    (table : ZMod m → (B D G)ˣ × ℕ × B D G)
    (x : JointSpace D G V (r := r)) : Fin r → ℂ :=
  let : NeZero d.val := ⟨d.ne_zero⟩
  let z := translateValue h x.1
  if dividesValue d.val z then
    let (u, s, b) := table (residueValue m z)
    evaluate D G V (ofCoordinates D G V (x.2.1 h)) (coefficient D G V s (b * (u : B D G)))
  else 0

private theorem tableReading_continuous (h : ℤ) (d : ℕ+) (m : ℕ) [NeZero m]
    (table : ZMod m → (B D G)ˣ × ℕ × B D G) :
    Continuous (tableReading D G V (r := r) h d m table) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let : NeZero d.val := ⟨d.ne_zero⟩
  have hres (q : ℕ) [NeZero q] :
      ∀ᶠ y : JointSpace D G V (r := r) in 𝓝 x,
        residueValue q (translateValue h y.1) = residueValue q (translateValue h x.1) := by
    have hc : Continuous (fun y : JointSpace D G V (r := r) =>
        residueValue q (translateValue h y.1)) :=
      (OrdinaryV89.ProfiniteInt.continuous_residue q).comp
        (continuous_fst.add continuous_const)
    have hh : ({residueValue q (translateValue h x.1)} : Set (ZMod q)) ∈
        𝓝 (residueValue q (translateValue h x.1)) :=
      (isOpen_discrete _).mem_nhds (mem_singleton _)
    exact (hc.continuousAt.eventually hh).mono fun _ hy => hy
  let z := translateValue h x.1
  let t := table (residueValue m z)
  by_cases hd : dividesValue d.val z
  · apply ((continuous_evaluate D G V (r := r)
      (coefficient D G V t.2.1 (t.2.2 * (t.1 : B D G)))).comp
        ((continuous_apply h).comp continuous_snd.fst)).continuousAt.congr_of_eventuallyEq
    filter_upwards [hres d.val, hres m] with y hy hy'
    change residueValue d.val (translateValue h y.1) = residueValue d.val z at hy
    have hdy : dividesValue d.val (translateValue h y.1) := hy.trans hd
    simp only [tableReading, ite_eq_left hdy, hy', t, z]
    cases table (residueValue m (translateValue h x.1))
    rfl
  · apply Filter.EventuallyEq.continuousAt (y := (0 : Fin r → ℂ))
    filter_upwards [hres d.val] with y hy
    have hdy : ¬ dividesValue d.val (translateValue h y.1) :=
      fun he => hd (hy.symm.trans he)
    exact ite_eq_right hdy

private theorem tableReading_eq (Q : Finset Nat.Primes) (h : ℤ) (c d : ℕ+)
    (m : ℕ) [NeZero m] [NeZero d.val] (table : ZMod m → (B D G)ˣ × ℕ × B D G)
    (x : JointSpace D G V (r := r))
    (hx : translateValue h x.1 ∉ tableException D G c.val d.val Q m table) :
    tableReading D G V h d m table x =
      decode D G V Q c d (translateValue h x.1) (ofCoordinates D G V (x.2.1 h)) := by
  let z := translateValue h x.1
  by_cases hd : dividesValue d.val z
  · let a : Divisible d.val := ⟨z, hd⟩
    have ht : table (residueValue m z) =
        (scaleRatio D G c.val d.val a, residuePrimePart Q (rescale c.val d.val a),
          residueRemoved D G (rescale c.val d.val a)) :=
      of_not_not fun hne => hx ⟨hd, hne⟩
    unfold tableReading decode ScaleDecodeSpec.decode
    rw [ite_eq_left hd, dite_eq_left hd, show table (residueValue m (translateValue h x.1)) = _ from ht]
  · unfold tableReading decode ScaleDecodeSpec.decode
    rw [ite_eq_right hd, dite_eq_right hd]

omit [FiniteDimensional ℂ A] in
private theorem discarded_sum_tendsto (hG : IsMultiplicative G) (N : ℕ → ℕ+)
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop) (h : ℤ) (c d : ℕ+)
    (bad : Fin D.count → Set ℕ)
    (hb : ∀ j, bad j = if Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G)
      then ∅ else discardedException (D.project j ∘ G) c.val d.val h) :
    Tendsto (fun i => ∑ j : Fin D.count,
      (uniformPrefix (N i).val (N i).pos : Measure ℕ) (bad j)) atTop (𝓝 0) := by
  have hjlim (j : Fin D.count) : Tendsto (fun i =>
      (uniformPrefix (N i).val (N i).pos : Measure ℕ) (bad j)) atTop (𝓝 0) := by
    by_cases hj : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G)
    · simp [hb, hj]
    · simpa only [hb, ite_eq_right hj, show (1 : ℕ+).val = 1 from rfl, one_mul] using
        ScaleTables.discardedVanishes D G hG j hj (fun i => (N i).val) ⟨fun i => (N i).pos, hN⟩
          c d 1 h
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hjlim j)

omit [FiniteDimensional ℂ A] in
/-- With no retained component the common observation and every decoded reading are zero. -/
theorem decode_eq_zero_of_isEmpty (h : IsEmpty (Retained D G)) (ξ : E D G V r)
    (Q : Finset Nat.Primes) (c d : ℕ+) (z : profiniteIntValue) :
    ξ = 0 ∧ decode D G V Q c d z ξ = 0 := by
  have : Subsingleton (E D G V r) := (RetainedModule.empty V W D G r h).2.2.1
  have hξ : ξ = 0 := Subsingleton.elim _ _
  refine ⟨hξ, ?_⟩
  rw [hξ]
  unfold decode ScaleDecodeSpec.decode
  split
  · simp [evaluate]
  · rfl

theorem recovery : recoveryStatement := by
  intro A _ _ _ W D G V Q r hV hG hQ hW hred L xiDefault default N μ hlim
  have hmarg := residue_marginal D G V L xiDefault default N μ hlim
  refine ae_all_iff.mpr fun h => ae_all_iff.mpr fun c =>
    ae_all_iff.mpr fun d => ?_
  rw [ae_iff]
  let P := JointSpace D G V (r := r)
  let μn (i : ℕ) : Measure ℕ := uniformPrefix (N i).val (N i).pos
  let z (x : P) := translateValue h x.1
  let X (x : P) := x.2.2 (h, c, d)
  let F (x : P) := decode D G V Q c d (z x) (ofCoordinates D G V (x.2.1 h))
  change (μ : Measure P) {x | X x ≠ F x} = 0
  apply le_antisymm _ bot_le
  apply le_of_forall_gt_imp_ge_of_dense
  intro η hη
  let ε := η / 2
  have hε : 0 < ε := ENNReal.div_pos_iff.mpr ⟨hη.ne', by simp⟩
  let : NeZero c.val := ⟨c.ne_zero⟩
  let : NeZero d.val := ⟨d.ne_zero⟩
  obtain ⟨m, hm, t, bad, _, hbadMeas, hbad, hbhaar, hbn⟩ :=
    ScaleTables.finiteTables D G hG c.val d.val Q h ε hε
  let := hm
  let T := tableReading D G V (r := r) h d m t
  let U : Set P := {x | X x ≠ T x}
  have hU : IsOpen U := isOpen_ne_fun ((continuous_apply (h, c, d)).comp continuous_snd.snd)
    (tableReading_continuous D G V h d m t)
  let K : Set ℕ := {n | ¬ 0 < (n : ℤ) + h}
  let J : Fin D.count → Set ℕ := fun j =>
    if Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G) then ∅
      else discardedException (D.project j ∘ G) c.val d.val h
  let A₀ : Set ℕ := {n | 0 < (n : ℤ) + h ∧ translateValue h (n : profiniteIntValue) ∈ bad}
  have hK : Tendsto (fun i => μn i K) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze (prefix_initial_tendsto N hlim.1 (-h).toNat)
      (fun _ => bot_le) (fun i => measure_mono ?_)
    intro n hn
    change ¬ 0 < (n : ℤ) + h at hn
    change n ≤ (-h).toNat
    omega
  have hJ := discarded_sum_tendsto D G hG N hlim.1 h c d J (fun _ => rfl)
  have hpre (i : ℕ) : sample D G V L xiDefault default i ⁻¹' U ⊆
      A₀ ∪ (K ∪ ⋃ j, J j) := by
    intro n hn
    by_contra hex
    have hp : 0 < (n : ℤ) + h := by
      by_contra hn'
      exact hex (Or.inr (Or.inl hn'))
    have hgood : translateValue h (n : profiniteIntValue) ∉ bad :=
      fun hnb => hex (Or.inl ⟨hp, hnb⟩)
    let a := ((n : ℤ) + h).toNat
    have ha : 0 < a := by dsimp [a]; omega
    have hk (j) (hj : ¬ Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G))
        (hd : d.val ∣ a) : D.project j (G (c.val * (a / d.val))) = 0 := by
      by_contra he
      apply hex
      refine Or.inr (Or.inr (mem_iUnion.mpr ⟨j, ?_⟩))
      change n ∈ if _ then _ else _
      rw [ite_eq_right hj]
      exact ⟨hp, hd, he⟩
    let x := sample D G V L xiDefault default i n
    have ht : T x = F x :=
      tableReading_eq D G V Q h c d m t x (fun ht => hgood (hbad ht))
    apply hn
    change X x = T x
    rw [ht]
    dsimp only [X, F, z, x, sample, ScaleDecodeSpec.sample,
      ScaleReadingsSpec.signedScaleReading, signedExtension]
    simp only [CoreSpec.signedExtension, ite_eq_left hp]
    rw [ofCoordinates_coordinates, translateNat h hp]
    exact decode_nat D G V Q hV hG hQ hW hred L i a ha c d hk
  have hbound (i : ℕ) : (empiricalLaw D G V L xiDefault default N i : Measure P) U ≤
      ε + (μn i K + ∑ j, μn i (J j)) := by
    rw [empiricalLaw, ScaleDecodeSpec.empiricalLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_of_countable _) hU.measurableSet]
    refine (measure_mono (hpre i)).trans ((measure_union_le _ _).trans ?_)
    exact add_le_add (hbn (N i).val (N i).pos).le
      ((measure_union_le _ _).trans (add_le_add_right (measure_iUnion_fintype_le _ _) _))
  have hsmall : Tendsto (fun i => ε + (μn i K + ∑ j, μn i (J j))) atTop (𝓝 ε) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hK.add hJ)
  have hμU : (μ : Measure P) U ≤ ε := by
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim.2 hU).trans ?_
    rw [← hsmall.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hbound)
  have htrans : (μ : Measure P).map z = haarValue := by
    have hz : Measurable (translateValue h) :=
      (continuous_id.add continuous_const).measurable
    change (μ : Measure P).map (translateValue h ∘ Prod.fst) = _
    rw [← Measure.map_map hz measurable_fst, hmarg]
    exact (ResidueLimits.translationInvariant (diagonalValue h)).map_eq
  have hzMeas : Measurable z := (continuous_fst.add continuous_const).measurable
  have hμbad : (μ : Measure P) (z ⁻¹' bad) = haarValue bad := by
    rw [← Measure.map_apply hzMeas hbadMeas, htrans]
  have hsub : {x | X x ≠ F x} ⊆ U ∪ z ⁻¹' bad := by
    intro x hx
    by_contra he
    have htx := tableReading_eq D G V Q h c d m t x
      (fun ht => he (Or.inr (hbad ht)))
    exact hx ((not_not.mp fun hxu => he (Or.inl hxu)).trans htx)
  calc
    (μ : Measure P) {x | X x ≠ F x} ≤ (μ : Measure P) U + (μ : Measure P) (z ⁻¹' bad) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ε + ε := add_le_add hμU (hμbad.trans_le hbhaar.le)
    _ = η := ENNReal.add_halves η

end
end ArithmeticShiftLaws.ScaleDecode
