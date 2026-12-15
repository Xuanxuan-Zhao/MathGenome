import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineInitial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineFinite
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordCost
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecordError

open Filter MeasureTheory Set
open scoped Topology

namespace OrdinaryV89.AffineInitial

open AffineRecords AffineModelSpec AffineRecordCodeSpec AffineCentreSpec
  AffineGroupsSpec CodingModelSpec CodingSeedSpec

noncomputable section

variable {k : ℕ} {v : Factors k} {A : Model v}

/-- Label the finite reading ranges, with one extra constant row. -/
private theorem exists_approximant (O : Observable A) (B : Cutoff)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (R : ReadingFamily A r) (q : ℕ+) (f : PositiveRecord k → ℝ),
      0 < r ∧ IsApproximant O R B q ε f := by
  classical
  obtain ⟨q, s, g, hg, hbounded, herror⟩ :=
    AffineFinite.finiteReadings A O.V B ε O.measurable_V O.abs_le_one hε
  choose a b W hb hW hfinite heq using fun G : s => G.val.property
  let m := Fintype.card s
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  let (j : Fin m) : Fintype (range (W (e j))) := (hfinite (e j)).fintype
  let labels (j : Fin m) := Fintype.equivFin (range (W (e j)))
  let al : Fin (m + 1) → ℕ := Fin.cases 1 fun j => Fintype.card (range (W (e j)))
  let R : ReadingFamily A (m + 1) :=
    { forms := Fin.cases ⟨1, 1, by decide⟩ fun j => ⟨a (e j), b (e j), hb (e j)⟩
      alphabet := al
      W := Fin.cases (fun _ => (0 : Fin 1)) fun j y =>
        labels j ⟨W (e j) y, mem_range_self y⟩
      measurable_W := by
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact measurable_const
        · exact (measurable_of_finite (labels j)).comp
            ((hW (e j)).subtype_mk) }
  let f := fun y : PositiveRecord k =>
    g (A.prefixModel.u y, y.val.2.2.1, ProfiniteInt.residue q.val (A.prefixModel.z y),
      fun G : s => G.val.val y)
  refine ⟨m + 1, R, q, f, Nat.succ_pos _, hbounded, herror, ?_⟩
  let decode (j : Fin m) (x : Fin (al j.succ)) : ℂ := ((labels j).symm x).val
  let cmap (w : (j : Fin (m + 1)) → Fin (al j)) (G : s) :=
    decode (e.symm G) (w (e.symm G).succ)
  refine ⟨fun x => g (x.1 * B.val, x.2.1, x.2.2.1, cmap x.2.2.2), ?_, ?_⟩
  · apply hg.comp
    refine (measurable_fst.mul_const _).prodMk (measurable_fst.comp measurable_snd |>.prodMk ?_)
    have hmap : Measurable cmap :=
      Measurable.of_eval fun G =>
        (measurable_of_finite (decode (e.symm G))).comp
          (measurable_pi_apply (e.symm G).succ)
    exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (hmap.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · funext y
    have htime : scaledTime A B y * B.val = A.prefixModel.u y :=
      div_mul_cancel₀ _ B.property.ne'
    simp only [Function.comp_apply, approximationInput, htime, f]
    congr 1
    apply congrArg (fun w : s → ℂ =>
      (A.prefixModel.u y, y.val.2.2.1, ProfiniteInt.residue q.val (A.prefixModel.z y), w))
    funext G
    let j := e.symm G
    have h := congrFun (heq (e j)) y
    let x := AffineFieldsSpec.shiftAt A (b (e j)) (A.prefixModel.D (a (e j)) y)
    change G.val.val y = ((labels j).symm (labels j ⟨W (e j) x, mem_range_self x⟩)).val
    simpa only [Equiv.symm_apply_apply, j, Equiv.apply_symm_apply, x] using h

private theorem eventually_readingsBelow {r : ℕ} (forms : Fin r → Reading) :
    ∀ᶠ Y : ℝ in atTop, readingsBelow forms Y := by
  apply Filter.eventually_all.mpr
  intro l
  exact (eventually_gt_atTop ((forms l).slope.val : ℝ)).and
    (eventually_gt_atTop ((forms l).intercept.natAbs : ℝ))

private theorem exists_cover (P : Finset Nat.Primes) (q : ℕ+) :
    ∃ F : ℝ, AffineRecordCodeSpec.Covers P q F := by
  let F := max (q.val : ℝ) (P.sup fun p => p.val : ℕ)
  refine ⟨F, ?_, ?_⟩
  · intro p hp
    exact (show (p.val : ℝ) ≤ (P.sup fun p => p.val : ℕ) by
      exact_mod_cast Finset.le_sup (f := fun p : Nat.Primes => p.val) hp).trans
      (le_max_right _ _)
  · intro p hp
    exact (show (p.val : ℝ) ≤ q.val by exact_mod_cast Nat.le_of_dvd q.property hp).trans
      (le_max_left _ _)

private theorem entropy_congr_measure {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    (hm : m₁ = m₂) (μ₁ : @Measure Ω m₁) (μ₂ : @Measure Ω m₂)
    (h : ∀ s, MeasurableSet[m₁] s → μ₁ s = μ₂ s)
    (G : MeasurableSpace Ω) {d : ℕ} (C : Ω → Fin d) :
    @ApEntropyDefsSpec.conditionalEntropyReal _ Ω m₁ μ₁ G C =
      @ApEntropyDefsSpec.conditionalEntropyReal _ Ω m₂ μ₂ G C := by
  subst m₂
  rw [@Measure.ext Ω m₁ μ₁ μ₂ h]

private theorem rescaled_entropy {Ω : Type*} [MeasurableSpace Ω]
    {P Q : PrefixModel Ω} {B : Cutoff}
    (hQ : CodingScaleSpec.Rescales P Q B.val B.property)
    (T : Cutoff) (F : ℝ) {d : ℕ} (C : Ω → Fin d) :
    messageEntropy Q.toPrefixData T F C =
      messageEntropy P.toPrefixData (scaledCutoff B T) F C := by
  unfold messageEntropy
  rw [hQ.low_prime]
  apply entropy_congr_measure hQ.completed
  intro s hs
  rw [CodingSeed.completedPrefix_apply _ _ hs,
    CodingSeed.completedPrefix_apply _ _ (hQ.completed ▸ hs), hQ.prefix_law]
  rfl

private theorem exists_seed (O : Observable A) (B : Cutoff)
    {Q : PrefixModel (PositiveRecord k)}
    (hQ : CodingScaleSpec.Rescales A.prefixModel Q B.val B.property)
    (O' : CodingObservableSpec.Observable A.prefixModel)
    (hV : O'.V = O.V) (W : CodingObservableSpec.Observable Q)
    (hword : ∀ n, CodingObservableSpec.word W n = CodingObservableSpec.word O' n)
    (η : ℝ) (hη : 0 < η) (hsmall : η < 1 / 10) (bound : ℕ) :
    ∃ s : Seed W η, CodingWeightSpec.primesAbove s.primes bound := by
  classical
  obtain ⟨r, R, q, f, hr, hf⟩ := exists_approximant O B (div_pos hη (by norm_num : 0 < (20 : ℝ)))
  obtain ⟨lam₁, hlam₁, htails⟩ := AffineMass.twoTails η hη hsmall
  obtain ⟨lam₂, _, hent⟩ := AffineRecordCost.eventualEntropy R B q η hη hsmall
  obtain ⟨lam₃, _, hloss⟩ := AffineRecordError.uniformLoss η hη hsmall
  let lam := max lam₁ (max lam₂ lam₃)
  have hlam : 10 < lam := hlam₁.trans_le (le_max_left _ _)
  obtain ⟨C, hC, hmass⟩ := AffineMass.intervalMass lam hlam
  obtain ⟨parts, hparts⟩ := AffinePartition.existsBalancedPartitions lam r hlam hr
  have hTail := htails lam (le_max_left _ _)
  have hEntropy := hent lam ((le_max_left lam₂ lam₃).trans (le_max_right _ _)) C hC
  have hLoss := hloss O R B q f hr hf lam
    ((le_max_right lam₂ lam₃).trans (le_max_right _ _)) C hC parts hparts 1 zero_lt_one
  have hY := hmass.and (hTail.and (hEntropy.and (hLoss.and
    ((eventually_readingsBelow R.forms).and (eventually_ge_atTop (bound : ℝ))))))
  obtain ⟨Y, ⟨Tval, hT, hm, hmassBound⟩, ht, he, hl, _hforms, hb⟩ := hY.exists
  let T : Cutoff := ⟨Tval, zero_lt_one.trans_le hT⟩
  have hinterval : AffineGatesSpec.intervalMassBound C lam Y T.val := ⟨hT, hm, hmassBound⟩
  let P := primeWindow lam Y
  let K := productLength Y
  let b := cutoffCount lam
  let E := divisorSet P K T.val
  let π := divisorLaw E hm
  let w := cutoff P b
  let M := weightCap E K b
  obtain ⟨F, hF⟩ := exists_cover P q
  obtain ⟨n, hn, hentropy⟩ := (he T hinterval F hF).exists
  let code := message R lam Y T n
  let decode := reconstruction O R lam Y B T n F
  let t := scaledCutoff B T
  have hpref : Q.M T = A.prefixModel.M t := hQ.prefix_law T
  have hmsg : Measurable[A.prefixModel.toPrefixData.completedSpace] code :=
    AffineRecordCode.measurable_message R lam Y T n
  obtain ⟨hdecode, hdecodeBound, _⟩ :=
    AffineRecordCode.reconstruction_properties O R lam Y B T n F
  have hweight : centreWeight E P b = CodingWeightSpec.weight π w :=
    funext (AffineCentre.centreWeight_eq_weight E hm P b)
  have hcap : ∀ z, CodingWeightSpec.weight π w z ∈ Icc 0 M := by
    rw [← hweight]
    exact fun z => (AffineMass.centreCap P K b T.val z).2.2
  have hsite (i : Fin n) :
      Q.toPrefixData.expectation T
        (fun y => CodingWeightSpec.weight π w (Q.z y + (i.val : ProfiniteInt)) *
          |CodingObservableSpec.word W n y i - decode y i| ^ 2) ≤ η := by
    have hL := (hl T F hinterval hF n i).2.le
    let loss := fun y =>
      CodingWeightSpec.weight π w (AffineRecordAccessSpec.shiftedResidue A (i.val : ℤ) y) *
        AffineRecordErrorSpec.squareLoss O R lam Y B T n F i y
    have hG : information R lam Y T n F ≤ A.prefixModel.toPrefixData.completedSpace :=
      sup_le (CodingModel.information_le_completed _ F) hmsg.comap_le
    have hz : Measurable (AffineRecordAccessSpec.shiftedResidue A (i.val : ℤ)) :=
      A.prefixModel.measurable_z.add measurable_const
    have hρ := (CodingWeight.measurable_weight π w).comp hz
    have hX : Measurable[A.prefixModel.toPrefixData.completedSpace]
        (O.V ∘ AffineFieldsSpec.shiftAt A (i.val : ℤ)) := by
      rw [← hV]
      exact (O'.measurable_V.comp_quasiMeasurePreserving
        (CodingObservable.shift_preserves A.prefixModel (i.val : ℤ)).2.quasiMeasurePreserving).measurable'
    have hD := ((measurable_pi_apply i).comp hdecode).mono hG le_rfl
    have hsq : Measurable[A.prefixModel.toPrefixData.completedSpace]
        (AffineRecordErrorSpec.squareLoss O R lam Y B T n F i) := by
      change Measurable[A.prefixModel.toPrefixData.completedSpace]
        (fun y => |O.V (AffineFieldsSpec.shiftAt A (i.val : ℤ) y) - decode y i| ^ 2)
      simp only [sq_abs]
      exact Measurable.pow_const (hX.sub hD) (2 : ℕ)
    have hcomp : Measurable[A.prefixModel.toPrefixData.completedSpace] loss :=
      (hρ.mono (fun _ hs => hs.nullMeasurableSet) le_rfl).mul hsq
    have hEq := AffineRecordError.integral_completedPrefix A.prefixModel.toPrefixData t hcomp
    rw [PrefixData.expectation, hpref, hQ.residue, hword]
    change (∫ y, CodingWeightSpec.weight π w (A.prefixModel.z y + (i.val : ProfiniteInt)) *
      |O'.V (AffineFieldsSpec.shiftAt A (i.val : ℤ) y) - decode y i| ^ 2 ∂A.prefixModel.M t) ≤ η
    rw [hV]
    change (∫ y, loss y ∂A.prefixModel.M t) ≤ η
    rw [← hEq]
    simpa only [loss, ← hweight] using hL
  refine ⟨{
    eta_pos := hη
    T₀ := T
    T₀_ge_one := hT
    π₀ := π
    support_range := ?_
    primes := P
    divisor_primes := AffineCentre.divisorLaw_usesPrimes P K T.val hm
    F₀ := F
    primes_le := hF.1
    wIn := w
    cutoff_mass := ht.2
    M₀ := M
    M₀_ge_one := le_max_left _ _
    weight_bounds := hcap
    n := n
    n_pos := hn
    alphabetSize := _
    message := code
    message_readable := ?_
    Y := decode
    decoder_readable := ?_
    word_bound := hdecodeBound
    error_le := ?_
    entropy_le := ?_
  }, ?_⟩
  · intro e he
    rw [AffineCentre.divisorLaw_support E hm] at he
    exact (AffineCentre.mem_divisorSet P K T.val e |>.mp he).1
  · have hc : Measurable[Q.toPrefixData.completedSpace] code := hQ.completed.symm ▸ hmsg
    exact Measurable.eventuallyMeasurable hc
  · have hd : Measurable[decoderInformation Q.toPrefixData F code] decode := by
      unfold decoderInformation
      rw [hQ.low_prime]
      exact hdecode
    exact Measurable.eventuallyMeasurable hd
  · unfold weightedError
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hsite i)
  · rw [rescaled_entropy hQ]
    exact hentropy
  · intro p hp
    exact_mod_cast hb.trans_lt ((AffineCentre.mem_primeWindow lam Y p).mp hp).1

theorem initialWeightedCode : AffineInitialSpec.initialWeightedCodeStatement := by
  intro k v A O B
  let P := A.prefixModel
  have hInv : ∀ a : ℕ+, ∀ᵐ y ∂AffineFieldsSpec.reference A, O.V (P.D a y) = O.V y :=
    fun a => ((AffineReference.measurable_dilationInvariantUnder A Set.univ O.V).mp
      (O.measurable_V.mono (AffineReference.testField_le_dilationInvariant A) le_rfl)).2 a
        (Set.mem_univ a)
  refine ⟨hInv, ?_⟩
  let O' : CodingObservableSpec.Observable P :=
    { V := O.V
      measurable_V := by
        intro s hs
        exact NullMeasurableSet.mono_ac
          (AffineFields.testField_le_completedSpace A _ (O.measurable_V hs))
          (AffineReference.reference_equivalence A).2.2
      finite_range := O.finite_range
      abs_le_one := O.abs_le_one
      χ := fun _ => 1
      sign := fun _ => Or.inr rfl
      dilate := fun a => by
        have h : ∀ᵐ x ∂P.toPrefixData.reference, O.V (P.D a x) = O.V x :=
          (AffineReference.reference_equivalence A).2.2.ae_le (hInv a)
        filter_upwards [h] with x hx
        rw [one_mul]
        exact hx }
  obtain ⟨Q, hQ, _⟩ := CodingScale.rescale P B.val B.property
  obtain ⟨W, hV, hsign, _, hword⟩ := hQ.observable O'
  refine ⟨Q, W, hQ, hV, fun a => congrFun hsign a, ?_⟩
  let η := fun j : ℕ => 1 / ((j : ℝ) + 20)
  have hη (j : ℕ) : 0 < η j := by dsimp [η]; positivity
  have hsmall (j : ℕ) : η j < 1 / 10 := by
    unfold η
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hex (j : ℕ) := exists_seed O B hQ O' rfl W hword (η j) (hη j) (hsmall j) j
  choose s hs using hex
  refine ⟨η, s, ?_, ?_, ?_⟩
  · intro i j hij
    unfold η
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 20)
  · have h := (tendsto_add_atTop_iff_nat 19).2
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    convert h using 1
    funext j
    push_cast
    ring
  · intro bound
    filter_upwards [eventually_ge_atTop bound] with j hj
    exact fun p hp => hj.trans_lt (hs j p hp)

end
end OrdinaryV89.AffineInitial
