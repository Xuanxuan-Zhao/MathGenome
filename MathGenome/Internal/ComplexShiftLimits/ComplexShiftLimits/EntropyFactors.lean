import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Entropy
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EntropyFactors
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy

open MeasureTheory Filter
open scoped ENNReal

namespace ComplexShiftLimits

open EntropyFactorsSpec
open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (letterEntropyBits symbolCoding pathCoding binaryEntropy)
open ShiftLimits.PastRateSpec (window)
open ShiftLimits.CodingErrorSpec (disagreementProbability meanWordError)

open private letterEntropy_comp_le translate measurePreserving_translate
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

theorem entropyRateTendsto : entropyRateTendstoStatement :=
  ShiftLimits.entropyRateTendsto

theorem entropyRateEqPast : entropyRateEqPastStatement :=
  ShiftLimits.entropyRateEqPast

theorem finiteWindowCodingApproximation : finiteWindowCodingApproximationStatement := by
  intro E _ μ b _ P hP ε hε
  obtain ⟨H, m, q, decode, hq, herr⟩ := ShiftLimits.finiteCodingApproximation μ P hP hε
  let a := H.sup Int.natAbs
  let A := H → Fin m → Bool
  obtain ⟨c, encode, hencode, hinj⟩ :=
    ShiftLimits.finiteRangeSymbolCoding (A := A) (s := Set.univ) Set.finite_univ
  have hleft : Function.LeftInverse (Function.invFun encode) encode :=
    Function.leftInverse_invFun (fun _ _ hab => hinj (Set.mem_univ _) (Set.mem_univ _) hab)
  let Q (x : E) := encode (fun i => q i x)
  let slot (i : H) : Fin (2 * a + 1) :=
    ⟨(i.val + (a : ℤ)).toNat, by
      have hi : i.val.natAbs ≤ a := Finset.le_sup (f := Int.natAbs) i.property
      omega⟩
  let D (w : Fin (2 * a + 1) → Fin (c : ℕ)) :=
    decode (fun i => Function.invFun encode (w (slot i)) i)
  refine ⟨a, c, Q, D, hencode.comp (measurable_pi_iff.mpr hq), ?_⟩
  have hslot (i : H) : -(a : ℤ) + ((slot i : ℕ) : ℤ) = i.val := by
    have hi : i.val.natAbs ≤ a := Finset.le_sup (f := Int.natAbs) i.property
    change -(a : ℤ) + (((i.val + (a : ℤ)).toNat : ℕ) : ℤ) = i.val
    omega
  have hdecoder (x : Path E) :
      D (window (-(a : ℤ)) (2 * a + 1) (symbolCoding Q x)) = decode (fun i => q i (x i)) := by
    unfold D
    congr 1
    funext i
    simp only [ShiftLimits.PastRateSpec.window, ShiftLimits.EntropySpec.symbolCoding, hslot, Q]
    exact congrFun (hleft (fun j => q j (x i))) i
  simpa only [hdecoder] using herr

theorem windowCodingEntropyBound : windowCodingEntropyBoundStatement := by
  intro E A B _ _ _ _ _ _ _ μ hμ P Q hP hQ a n D
  let R (x : Path E) := D (window (-(a : ℤ)) (2 * a + 1) (symbolCoding Q x))
  let u := disagreementProbability (μ : Measure (Path E)) P R
  let W := window (A := A) (-(a : ℤ)) (n + 2 * a) ∘ symbolCoding Q
  let X := word n ∘ pathCoding P
  let Y := word n ∘ pathCoding R
  change letterEntropyBits (μ : Measure (Path E)) X ≤
    letterEntropyBits (μ : Measure (Path E)) W + n * (binaryEntropy u + u * Real.logb 2 (Nat.card B))
  have hW : Measurable W := measurable_pi_iff.mpr fun i =>
    hQ.comp (measurable_pi_apply (-(a : ℤ) + (i : ℕ)))
  have hR : Measurable R := (measurable_of_finite D).comp (measurable_pi_iff.mpr fun i =>
    hQ.comp (measurable_pi_apply (-(a : ℤ) + (i : ℕ))))
  have hX : Measurable X := (ShiftLimits.measurable_word n).comp (ShiftLimits.measurable_pathCoding hP)
  have hY : Measurable Y := (ShiftLimits.measurable_word n).comp (ShiftLimits.measurable_pathCoding hR)
  let decode (w : Fin (n + 2 * a) → A) (i : Fin n) :=
    D fun j => w ⟨(i : ℕ) + (j : ℕ), by have := i.isLt; have := j.isLt; omega⟩
  have hdecode : Y = decode ∘ W := by
    funext x i
    change D (fun j => Q (x (-(a : ℤ) + (j : ℕ) + (i : ℕ)))) =
      D (fun j => Q (x (-(a : ℤ) + (((i : ℕ) + (j : ℕ) : ℕ) : ℤ))))
    congr 1
    funext j
    congr 2
    omega
  have hYle : letterEntropyBits (μ : Measure (Path E)) Y ≤
      letterEntropyBits (μ : Measure (Path E)) W := by
    rw [hdecode]
    exact letterEntropy_comp_le _ hW decode
  have hsite (i : Fin n) :
      disagreementProbability (μ : Measure (Path E)) (fun x => X x i) (fun x => Y x i) = u := by
    change ((μ : Measure (Path E))
        ((translate ((i : ℕ) : ℤ)) ⁻¹' {x | P x ≠ R x})).toReal =
      ((μ : Measure (Path E)) {x | P x ≠ R x}).toReal
    have hm : MeasurableSet {x | P x ≠ R x} := (measurableSet_eq_fun hP hR).compl
    rw [(measurePreserving_translate μ hμ ((i : ℕ) : ℤ)).measure_preimage hm.nullMeasurableSet]
  have hbound := (ShiftLimits.wordCodingError (A := B) (μ : Measure (Path E)) hX hY).2
  cases n with
  | zero =>
    have heq : X = Y := by funext x i; exact Fin.elim0 i
    simpa [heq] using hYle
  | succ n =>
    have hmean : meanWordError (μ : Measure (Path E)) X Y = u := by
      simp only [meanWordError, hsite, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [hmean] at hbound
    unfold Real.logb
    linarith [(le_abs_self _).trans hbound]

theorem shiftEntropyEqProcessEntropy : shiftEntropyEqProcessEntropyStatement :=
  ShiftLimits.shiftEntropyEqProcessEntropy

theorem processEntropyFactorLe : processEntropyFactorLeStatement :=
  ShiftLimits.processEntropyFactorLe

theorem processEntropyJoiningZero : processEntropyJoiningZeroStatement :=
  ShiftLimits.processEntropyJoiningZero

theorem processEntropyPairZero.{u, v} : processEntropyPairZeroStatement.{u, v} := by
  intro E F _ _ μ hμ hE hF
  let C : Bool → Type (max u v) := Bool.rec (ULift.{v} E) (ULift.{u} F)
  let mC : ∀ b, MeasurableSpace (C b) := fun b => by cases b <;> exact ULift.instMeasurableSpace
  let : MeasurableSpace (∀ b, C b) := @MeasurableSpace.pi Bool C mC
  let l : E → C false := ULift.up
  let r : F → C true := ULift.up
  let pack (p : E × F) (b : Bool) : C b := Bool.rec (l p.1) (r p.2) b
  let unpack (p : ∀ b, C b) : E × F := (ULift.down (p false), ULift.down (p true))
  have hl : Measurable l := measurable_up
  have hr : Measurable r := measurable_up
  have hpack (b : Bool) : @Measurable _ _ inferInstance (mC b) (fun p => pack p b) := by
    cases b
    · exact hl.comp (measurable_fst (β := F))
    · exact hr.comp (measurable_snd (α := E))
  have hp : Measurable pack := (@measurable_pi_iff _ _ _ _ mC pack).mpr hpack
  have hdownE : @Measurable _ _ (mC false) inferInstance (ULift.down : C false → E) :=
    measurable_down
  have hdownF : @Measurable _ _ (mC true) inferInstance (ULift.down : C true → F) :=
    measurable_down
  have hd : Measurable unpack :=
    (hdownE.comp (@measurable_pi_apply Bool C mC false)).prodMk
      (hdownF.comp (@measurable_pi_apply Bool C mC true))
  let ν := μ.map (symbolCoding pack)
  have hν : Stationary ν := ShiftLimits.stationary_symbolCoding hμ hp
  have hg : ∀ b, @processEntropy (C b) (mC b) (@processMarginal Bool C mC b ν) = 0 := by
    intro b
    cases b
    · have heq : @processMarginal Bool C mC false ν =
          (firstProcessMarginal μ).map (symbolCoding l) := by
        apply Subtype.ext
        exact (Measure.map_map (@ShiftLimits.measurable_componentPath Bool C mC false)
          (ShiftLimits.measurable_symbolCoding hp)).trans
          (Measure.map_map (ShiftLimits.measurable_symbolCoding hl)
            (ShiftLimits.measurable_symbolCoding measurable_fst)).symm
      rw [heq]
      have hstat := ShiftLimits.stationary_symbolCoding hμ (measurable_fst (β := F))
      exact le_antisymm ((processEntropyFactorLe _ hstat _ (ShiftLimits.measurable_symbolCoding hl)
        (Eventually.of_forall fun _ => rfl)).trans_eq hE) zero_le
    · have heq : @processMarginal Bool C mC true ν =
          (secondProcessMarginal μ).map (symbolCoding r) := by
        apply Subtype.ext
        exact (Measure.map_map (@ShiftLimits.measurable_componentPath Bool C mC true)
          (ShiftLimits.measurable_symbolCoding hp)).trans
          (Measure.map_map (ShiftLimits.measurable_symbolCoding hr)
            (ShiftLimits.measurable_symbolCoding measurable_snd)).symm
      rw [heq]
      have hstat := ShiftLimits.stationary_symbolCoding hμ (measurable_snd (α := E))
      exact le_antisymm ((processEntropyFactorLe _ hstat _ (ShiftLimits.measurable_symbolCoding hr)
        (Eventually.of_forall fun _ => rfl)).trans_eq hF) zero_le
  have hzero := @processEntropyJoiningZero Bool C mC ν hν hg
  have heq : ν.map (symbolCoding unpack) = μ := by
    apply Subtype.ext
    change Measure.map (symbolCoding unpack) (Measure.map (symbolCoding pack) (μ : Measure _)) = _
    rw [Measure.map_map (ShiftLimits.measurable_symbolCoding hd)
      (ShiftLimits.measurable_symbolCoding hp)]
    exact Measure.map_id
  rw [← heq]
  exact le_antisymm ((processEntropyFactorLe ν hν _ (ShiftLimits.measurable_symbolCoding hd)
    (Eventually.of_forall fun _ => rfl)).trans_eq hzero) zero_le

end ComplexShiftLimits
