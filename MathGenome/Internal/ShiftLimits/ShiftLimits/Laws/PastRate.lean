import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.BitRules
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.PastRate
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCondLimit

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace ShiftLimits

open PastRateSpec

noncomputable section

abbrev PastRate.pastField := @PastRateSpec.pastField
abbrev window := @PastRateSpec.window

private theorem letterEntropy_map {Ω Ξ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    {μ : Measure Ω} {ν : Measure Ξ} {f : Ω → Ξ}
    (hf : MeasurePreserving f μ ν) {X : Ξ → A} (hX : Measurable X) :
    letterEntropyBits μ (X ∘ f) = letterEntropyBits ν X := by
  have h : OrdinaryV89.letterLaw μ (X ∘ f) = OrdinaryV89.letterLaw ν X := by
    funext a
    exact congrArg ENNReal.toReal (hf.measure_preimage (hX (measurableSet_singleton a)).nullMeasurableSet)
  exact congrArg (fun p => OrdinaryV89.entropyReal p / Real.log 2) h

private theorem letterEntropy_comp_le {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → A} (hX : Measurable X) (f : A → B) :
    letterEntropyBits μ (f ∘ X) ≤ letterEntropyBits μ X := by
  simp only [letterEntropyBits]
  rw [← conditionalEntropyBot μ hX,
    ← conditionalEntropyBot μ ((measurable_of_finite f).comp hX)]
  exact conditionalEntropyDetermined μ bot_le hX
    (((measurable_of_finite f).comp (measurable_iff_comap_le.mpr le_rfl)).mono
      le_sup_right le_rfl)

private theorem letterEntropy_comp_eq {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → A} (hX : Measurable X)
    {f : A → B} (hf : Set.InjOn f (Set.range X)) :
    letterEntropyBits μ (f ∘ X) = letterEntropyBits μ X := by
  simp only [letterEntropyBits]
  rw [← conditionalEntropyBot μ hX,
    ← conditionalEntropyBot μ ((measurable_of_finite f).comp hX)]
  exact conditionalEntropyLossless μ bot_le hX hf

private theorem letterEntropy_pair_le {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → A} {Y : Ω → B}
    (hX : Measurable X) (hY : Measurable Y) :
    letterEntropyBits μ (fun x => (X x, Y x)) ≤ letterEntropyBits μ X + letterEntropyBits μ Y := by
  simpa only [conditionalEntropyBot μ hX, conditionalEntropyBot μ hY,
    conditionalEntropyBot μ (hX.prodMk hY)] using
      conditionalEntropySubadditive μ bot_le hX hY

private theorem letterEntropy_pair_eq {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → A} {Y : Ω → B}
    (hX : Measurable X) (hY : Measurable Y) :
    letterEntropyBits μ (fun x => (X x, Y x)) =
      letterEntropyBits μ X + conditionalEntropyGivenBits μ Y X := by
  simpa only [conditionalEntropyBot μ hX, conditionalEntropyBot μ (hX.prodMk hY),
    conditionalEntropyGivenBits, EntropySpec.conditionalEntropyGivenBits, bot_sup_eq] using conditionalEntropyChainRule μ bot_le hX hY

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

private theorem measurable_window (a : ℤ) (k : ℕ) :
    Measurable (window a k : Path A → Fin k → A) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (a + (i : ℕ))

private def translate (a : ℤ) (x : Path A) : Path A := fun i => x (i + a)

private theorem measurable_translate (a : ℤ) : Measurable (translate a : Path A → Path A) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i + a)

private theorem measurePreserving_translate (μ : ProcessLaw A) (hμ : Stationary μ) (a : ℤ) :
    MeasurePreserving (translate a : Path A → Path A) (μ : Measure (Path A)) μ := by
  have hn (n : ℕ) : MeasurePreserving (translate (n : ℤ) : Path A → Path A)
      (μ : Measure (Path A)) μ := by
    induction n with
    | zero =>
      convert MeasurePreserving.id (μ : Measure (Path A)) using 1
      funext x i
      exact congrArg x (add_zero i)
    | succ n ih =>
      convert ih.comp ((stationary_iff_measurePreserving μ).mp hμ) using 1
      funext x i
      change x (i + (↑(n + 1 : ℕ) : ℤ)) = x (i + (n : ℤ) + 1)
      congr 1
      omega
  cases a with
  | ofNat n => exact hn n
  | negSucc n =>
    let e : Path A ≃ᵐ Path A :=
      { toFun := translate (↑(n + 1 : ℕ) : ℤ)
        invFun := translate (Int.negSucc n)
        left_inv := fun x => by funext i; dsimp [translate]; congr 1; omega
        right_inv := fun x => by funext i; dsimp [translate]; congr 1; omega
        measurable_toFun := measurable_translate _
        measurable_invFun := measurable_translate _ }
    exact (hn (n + 1) : MeasurePreserving e (μ : Measure (Path A)) μ).symm e

variable [MeasurableSingletonClass A] [Finite A]

private def blockEntropy (μ : ProcessLaw A) (n : ℕ) : ℝ :=
  letterEntropyBits (μ : Measure (Path A)) (word n)

private theorem blockEntropy_nonneg (μ : ProcessLaw A) (n : ℕ) : 0 ≤ blockEntropy μ n :=
  (letterEntropyRangeBound (μ : Measure (Path A)) (measurable_word n)).1

private theorem letterEntropy_window (μ : ProcessLaw A) (hμ : Stationary μ) (a : ℤ) (n : ℕ) :
    letterEntropyBits (μ : Measure (Path A)) (window a n) = blockEntropy μ n := by
  have heq : (window a n : Path A → _) = word n ∘ translate a := by
    funext x i
    exact congrArg x (add_comm _ _)
  rw [heq]
  exact letterEntropy_map (measurePreserving_translate μ hμ a) (measurable_word n)

private theorem blockEntropy_subadditive (μ : ProcessLaw A) (hμ : Stationary μ) :
    Subadditive (blockEntropy μ) := by
  intro n m
  let split : (Fin (n + m) → A) → (Fin n → A) × (Fin m → A) :=
    fun w => (fun i => w (Fin.castAdd m i), fun i => w (Fin.natAdd n i))
  have hinj : Function.Injective split := by
    intro v w h
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun (congrArg Prod.fst h) j
    · exact congrFun (congrArg Prod.snd h) j
  have heq : split ∘ (word (n + m) : Path A → _) =
      fun x => (word n x, window (n : ℤ) m x) := by
    funext x
    apply Prod.ext
    · rfl
    · funext i
      exact congrArg x (Nat.cast_add n (i : ℕ))
  rw [blockEntropy, ← letterEntropy_comp_eq _ (measurable_word (n + m)) hinj.injOn, heq]
  exact (letterEntropy_pair_le _ (measurable_word n) (measurable_window _ _)).trans_eq
    (congrArg (blockEntropy μ n + ·) (letterEntropy_window μ hμ _ _))

theorem entropyRateTendsto : entropyRateTendstoStatement := by
  intro A _ _ _ μ hμ
  have h := blockEntropy_subadditive μ hμ
  have hb : BddBelow (Set.range fun n => blockEntropy μ n / (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (blockEntropy_nonneg μ n) (Nat.cast_nonneg _)⟩
  have heq : h.lim = entropyRate μ := by
    rw [Subadditive.lim]
    change _ = sInf (Set.range fun n : ℕ+ => blockEntropy μ (n : ℕ) / ((n : ℕ) : ℝ))
    congr 1
    ext r
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, hn⟩, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, n.pos, rfl⟩
  change Tendsto (fun n => blockEntropy μ n / (n : ℝ)) atTop (𝓝 (entropyRate μ))
  rw [← heq]
  exact h.tendsto_lim hb

omit [MeasurableSingletonClass A] [Finite A] in
private theorem symbolMeasurePreserving (μ : ProcessLaw A) {Q : A → B} (hQ : Measurable Q) :
    MeasurePreserving (symbolCoding Q) (μ : Measure (Path A))
      (μ.map (symbolCoding Q) : Measure (Path B)) :=
  ⟨measurable_symbolCoding hQ, rfl⟩

variable [MeasurableSingletonClass B] [Finite B]

omit [MeasurableSingletonClass A] [Finite A] in
private theorem blockEntropy_symbolCoding (μ : ProcessLaw A) {Q : A → B}
    (hQ : Measurable Q) (n : ℕ) :
    blockEntropy (μ.map (symbolCoding Q)) n =
      letterEntropyBits (μ : Measure (Path A)) ((fun w i => Q (w i)) ∘ word n) :=
  (letterEntropy_map (symbolMeasurePreserving μ hQ) (measurable_word n)).symm

private theorem rateBoundedBelow (μ : ProcessLaw A) :
    BddBelow (Set.range fun n : ℕ+ => blockEntropy μ (n : ℕ) / ((n : ℕ) : ℝ)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (blockEntropy_nonneg μ _) (Nat.cast_nonneg _)⟩

theorem entropyRateSymbolCodingLe : entropyRateSymbolCodingLeStatement := by
  intro A B _ _ _ _ _ _ μ Q hQ
  refine le_ciInf fun n => ?_
  calc
    entropyRate (μ.map (symbolCoding Q)) ≤
        blockEntropy (μ.map (symbolCoding Q)) (n : ℕ) / ((n : ℕ) : ℝ) :=
      ciInf_le (rateBoundedBelow _) n
    _ ≤ blockEntropy μ (n : ℕ) / ((n : ℕ) : ℝ) := by
      rw [blockEntropy_symbolCoding μ hQ]
      exact div_le_div_of_nonneg_right
        (letterEntropy_comp_le _ (measurable_word _) _) (Nat.cast_nonneg _)

private theorem entropyRate_symbolCoding_injective (μ : ProcessLaw A)
    {Q : A → B} (hQ : Function.Injective Q) :
    entropyRate (μ.map (symbolCoding Q)) = entropyRate μ := by
  unfold entropyRate EntropySpec.entropyRate
  congr 1
  funext n
  change blockEntropy (μ.map (symbolCoding Q)) (n : ℕ) / ((n : ℕ) : ℝ) = _
  rw [blockEntropy_symbolCoding μ (measurable_of_finite Q)]
  congr 1
  apply letterEntropy_comp_eq _ (measurable_word _)
  exact (show Function.Injective (fun (w : Fin (n : ℕ) → A) i => Q (w i)) from
    fun _ _ h => funext fun i => hQ (congrFun h i)).injOn

theorem finiteRangeSymbolCoding : finiteRangeSymbolCodingStatement := by
  classical
  intro A _ _ s hs
  let : Fintype s := hs.fintype
  let b : ℕ+ := ⟨Fintype.card s + 1, Nat.succ_pos _⟩
  let e := Fintype.equivFin s
  let Q (a : A) : Fin (Fintype.card s + 1) :=
    if h : a ∈ s then (e ⟨a, h⟩).castSucc else Fin.last (Fintype.card s)
  have hQ : Measurable Q := by
    apply measurable_of_restrict_of_restrict_compl hs.measurableSet
    · exact measurable_of_finite _
    · have heq : sᶜ.domRestrict Q = fun _ => Fin.last (Fintype.card s) := by
        funext a
        exact dite_eq_right a.property
      rw [heq]
      exact measurable_const
  refine ⟨b, Q, hQ, fun a ha c hc h => ?_⟩
  have heq : (e ⟨a, ha⟩).castSucc = (e ⟨c, hc⟩).castSucc := by
    change Q a = Q c at h
    dsimp only [Q] at h
    rw [dite_eq_left ha, dite_eq_left hc] at h
    exact h
  exact congrArg Subtype.val (e.injective (Fin.castSucc_injective _ heq))

theorem processEntropyFinite : processEntropyFiniteStatement := by
  classical
  intro A _ _ _ μ
  apply le_antisymm
  · exact iSup_le fun b => iSup_le fun Q =>
      ENNReal.ofReal_le_ofReal (entropyRateSymbolCodingLe μ Q.val Q.property)
  · let : Fintype A := Fintype.ofFinite A
    let b : ℕ+ := ⟨Fintype.card A + 1, Nat.succ_pos _⟩
    let Q : A → Fin (b : ℕ) := Fin.castSucc ∘ Fintype.equivFin A
    have hQ : Function.Injective Q := (Fin.castSucc_injective _).comp (Fintype.equivFin A).injective
    change ENNReal.ofReal (entropyRate μ) ≤ processEntropy μ
    rw [← entropyRate_symbolCoding_injective μ hQ]
    unfold processEntropy EntropySpec.processEntropy
    exact (le_iSup (fun Q : {Q : A → Fin (b : ℕ) // Measurable Q} =>
      ENNReal.ofReal (entropyRate (μ.map (symbolCoding Q.val)))) ⟨Q, measurable_of_finite Q⟩).trans
      (le_iSup_of_le b le_rfl)

theorem processEntropyFiniteRange : processEntropyFiniteRangeStatement := by
  classical
  intro A B _ _ _ _ μ s Q hQ hinj hs
  have : Nonempty A := by
    obtain ⟨x, _⟩ := hs.exists
    exact ⟨x 0⟩
  let decode := Function.invFunOn Q s
  have hd := hinj.leftInvOn_invFunOn
  rw [← processEntropyFinite (μ.map (symbolCoding Q))]
  unfold EntropySpec.processEntropy
  apply le_antisymm
  · refine iSup_le fun b => iSup_le fun P => ?_
    let R : B → Fin (b : ℕ) := P.val ∘ decode
    have hR : Measurable R := measurable_of_finite _
    have heq : μ.map (symbolCoding P.val) =
        (μ.map (symbolCoding Q)).map (symbolCoding R) := by
      apply Subtype.ext
      change Measure.map (symbolCoding P.val) (μ : Measure (Path A)) =
        Measure.map (symbolCoding R) (Measure.map (symbolCoding Q) (μ : Measure (Path A)))
      rw [Measure.map_map (measurable_symbolCoding hR) (measurable_symbolCoding hQ)]
      apply Measure.map_congr
      filter_upwards [hs] with x hx
      funext i
      change P.val (x i) = P.val (decode (Q (x i)))
      exact (congrArg P.val (hd (hx i))).symm
    rw [heq]
    exact (le_iSup (fun T : {T : B → Fin (b : ℕ) // Measurable T} =>
      ENNReal.ofReal (entropyRate ((μ.map (symbolCoding Q)).map (symbolCoding T.val)))) ⟨R, hR⟩).trans
      (le_iSup_of_le b le_rfl)
  · refine iSup_le fun b => iSup_le fun R => ?_
    let P : A → Fin (b : ℕ) := R.val ∘ Q
    have hP : Measurable P := R.property.comp hQ
    have heq : (μ.map (symbolCoding Q)).map (symbolCoding R.val) = μ.map (symbolCoding P) := by
      apply Subtype.ext
      exact Measure.map_map (measurable_symbolCoding R.property) (measurable_symbolCoding hQ)
    rw [heq]
    exact (le_iSup (fun T : {T : A → Fin (b : ℕ) // Measurable T} =>
      ENNReal.ofReal (entropyRate (μ.map (symbolCoding T.val)))) ⟨P, hP⟩).trans (le_iSup_of_le b le_rfl)

/-- Finite support at time zero suffices for lossless finite recoding of a stationary law. -/
theorem processEntropyFiniteSupport {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : ProcessLaw E) (hμ : Stationary μ) {s : Set E} (hs : s.Finite)
    (h₀ : ∀ᵐ x ∂(μ : Measure (Path E)), x 0 ∈ s) :
    ∃ (b : ℕ+) (Q : E → Fin (b : ℕ)), Measurable Q ∧ Set.InjOn Q s ∧
      processEntropy μ = ENNReal.ofReal (entropyRate (μ.map (symbolCoding Q))) := by
  obtain ⟨b, Q, hQ, hinj⟩ := finiteRangeSymbolCoding hs
  refine ⟨b, Q, hQ, hinj, processEntropyFiniteRange μ s Q hQ hinj ?_⟩
  refine ae_all_iff.mpr fun i => ?_
  have hmp := measurePreserving_translate μ hμ i
  have hset : MeasurableSet {x : Path E | x 0 ∈ s} :=
    (measurable_pi_apply 0) hs.measurableSet
  have hmap : ∀ᵐ x ∂Measure.map (translate i) (μ : Measure (Path E)), x 0 ∈ s := by
    rw [hmp.map_eq]
    exact h₀
  simpa only [translate, zero_add] using (ae_map_iff hmp.measurable.aemeasurable hset).mp hmap

theorem entropyRateWindow : entropyRateWindowStatement := by
  intro A _ _ _ μ hμ a k
  let ν := μ.map (pathCoding (window a (k : ℕ)))
  have hν : Stationary ν := stationary_pathCoding hμ (measurable_window a (k : ℕ))
  have hmap : MeasurePreserving (pathCoding (window a (k : ℕ)))
      (μ : Measure (Path A)) (ν : Measure (Path (Fin (k : ℕ) → A))) :=
    ⟨measurable_pathCoding (measurable_window a (k : ℕ)), rfl⟩
  have hb (n : ℕ) : blockEntropy ν n =
      letterEntropyBits (μ : Measure (Path A))
        (fun x (i : Fin n) (j : Fin (k : ℕ)) => x (a + (i : ℕ) + (j : ℕ))) := by
    change letterEntropyBits _ (word n) = _
    rw [← letterEntropy_map hmap (measurable_word n)]
    congr 1
    funext x i j
    change x ((a + (j : ℕ)) + (i : ℕ)) = x (a + (i : ℕ) + (j : ℕ))
    congr 1
    omega
  have hlo (n : ℕ) : blockEntropy μ n ≤ blockEntropy ν n := by
    let j : Fin (k : ℕ) := ⟨0, k.pos⟩
    let f (w : Fin n → Fin (k : ℕ) → A) (i : Fin n) := w i j
    rw [hb, ← letterEntropy_window μ hμ a n]
    let W (x : Path A) (i : Fin n) (j : Fin (k : ℕ)) := x (a + (i : ℕ) + (j : ℕ))
    have hW : Measurable W := measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j => measurable_pi_apply _
    have hcomp : f ∘ W = window a n := by
      funext x i
      exact congrArg x (add_zero (a + (i : ℕ)))
    simpa only [hcomp] using letterEntropy_comp_le (μ : Measure (Path A)) hW f
  have hhi (n : ℕ) : blockEntropy ν n ≤ blockEntropy μ n + blockEntropy μ (k : ℕ) := by
    let f (w : Fin (n + (k : ℕ)) → A) (i : Fin n) (j : Fin (k : ℕ)) :=
      w ⟨(i : ℕ) + (j : ℕ), Nat.add_lt_add_of_lt_of_le i.isLt j.isLt.le⟩
    have heq : (fun (x : Path A) (i : Fin n) (j : Fin (k : ℕ)) =>
        x (a + (i : ℕ) + (j : ℕ))) = f ∘ window a (n + (k : ℕ)) := by
      funext x i j
      change x (a + (i : ℕ) + (j : ℕ)) = x (a + (↑((i : ℕ) + (j : ℕ)) : ℤ))
      rw [Nat.cast_add, add_assoc]
    rw [hb, heq]
    exact (letterEntropy_comp_le _ (measurable_window a _) f).trans
      ((letterEntropy_window μ hμ a _).trans_le (blockEntropy_subadditive μ hμ n (k : ℕ)))
  have h₁ : Tendsto (fun n => blockEntropy μ n / (n : ℝ)) atTop (𝓝 (entropyRate μ)) :=
    entropyRateTendsto μ hμ
  have h₂ : Tendsto (fun n => blockEntropy ν n / (n : ℝ)) atTop (𝓝 (entropyRate ν)) :=
    entropyRateTendsto ν hν
  have hz : Tendsto (fun n : ℕ => blockEntropy μ (k : ℕ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₃ : Tendsto (fun n => (blockEntropy μ n + blockEntropy μ (k : ℕ)) / (n : ℝ))
      atTop (𝓝 (entropyRate μ)) := by
    simpa only [add_div, add_zero] using h₁.add hz
  exact le_antisymm
    (le_of_tendsto_of_tendsto' h₂ h₃ fun n =>
      div_le_div_of_nonneg_right (hhi n) (Nat.cast_nonneg _))
    (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
      div_le_div_of_nonneg_right (hlo n) (Nat.cast_nonneg _))


open private atom atom_integrable law_eq_condExp from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy

private theorem integral_negMulLog_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hmem : ∀ n, ∀ᵐ x ∂μ, f n x ∈ Set.Icc 0 1)
    (hgmem : ∀ᵐ x ∂μ, g x ∈ Set.Icc 0 1)
    (h : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, Real.negMulLog (f n x) ∂μ) atTop
      (𝓝 (∫ x, Real.negMulLog (g x) ∂μ)) := by
  have hnorm {u : Ω → ℝ} (hu : Measurable u) (hb : ∀ᵐ x ∂μ, u x ∈ Set.Icc 0 1) :
      Integrable u μ :=
    (integrable_const (1 : ℝ)).mono' hu.aestronglyMeasurable
      (hb.mono fun x hx => by simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  have hint (n : ℕ) := (hnorm (hf n) (hmem n)).sub (hnorm hg hgmem)
  have hLp : Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0) := by
    simp_rw [eLpNorm_one_eq_lintegral_enorm (hint _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hint _)]
    simpa only [ENNReal.ofReal_zero, Pi.sub_apply] using ENNReal.tendsto_ofReal h
  have hm := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hLp
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, -, hms⟩ := (hm.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (Real.continuous_negMulLog.measurable.comp (hf _)).aestronglyMeasurable)
    (integrable_const _) (fun n => (hmem (ns (ms n))).mono fun x hx => ?_)
    (hms.mono fun x hx => (Real.continuous_negMulLog.continuousAt.tendsto.comp hx))⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hx.1 hx.2)]
  exact (Real.negMulLog_le_one_sub_self hx.1).trans (sub_le_self _ hx.1)

private theorem conditionalEntropy_tendsto {Ω C : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → C} (hX : Measurable X)
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ n, F n ≤ m) (hmono : Monotone F) :
    Tendsto (fun n => conditionalEntropyBits (m := m) μ (F n) X) atTop
      (𝓝 (conditionalEntropyBits (m := m) μ (⨆ n, F n) X)) := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let L (G : MeasurableSpace Ω) (a : C) (x : Ω) := OrdinaryV89.conditionalLaw (m := m) μ G X x a
  have hmeas {G : MeasurableSpace Ω} (hG : G ≤ m) (a : C) : Measurable[m] (L G a) :=
    (OrdinaryV89.conditionalLaw_measurable (m := m) μ G X a).mono hG le_rfl
  have hprob {G : MeasurableSpace Ω} (hG : G ≤ m) :=
    OrdinaryV89.conditionalLaw_ae_isProbabilityVector (m := m) μ hG hX
  have hmem {G : MeasurableSpace Ω} (hG : G ≤ m) (a : C) :
      ∀ᵐ x ∂μ, L G a x ∈ Set.Icc 0 1 :=
    (hprob hG).mono fun x hx => ⟨hx.1 a, OrdinaryV89.IsProbabilityVector.le_one hx a⟩
  have hlim (a : C) : Tendsto (fun n => ∫ x, Real.negMulLog (L (F n) a x) ∂μ) atTop
      (𝓝 (∫ x, Real.negMulLog (L (⨆ n, F n) a x) ∂μ)) := by
    apply integral_negMulLog_tendsto (μ := μ) (fun n => hmeas (hF n) a)
      (hmeas (iSup_le hF) a) (fun n => hmem (hF n) a) (hmem (iSup_le hF) a)
    refine (OrdinaryV89.ApCondLimit.l1Convergence (mΩ := m) (μ := μ) F hF hmono _ (atom_integrable (μ := μ) hX a)).congr ?_
    intro n
    apply integral_congr_ae
    filter_upwards [law_eq_condExp (m := m) (G := F n) (μ := μ) hX a,
      law_eq_condExp (m := m) (G := ⨆ n, F n) (μ := μ) hX a] with x hx hy
    change ‖_ - _‖ = ‖L (F n) a x - L (⨆ n, F n) a x‖
    rw [← hx, ← hy]
  have hsum {G : MeasurableSpace Ω} (hG : G ≤ m) :
      conditionalEntropyBits (m := m) μ G X =
        (∑ a, ∫ x, Real.negMulLog (L G a x) ∂μ) / Real.log 2 := by
    change OrdinaryV89.conditionalEntropyReal (m := m) μ G X / Real.log 2 = _
    rw [OrdinaryV89.conditionalEntropyReal_eq_integral (m := m) μ hG X
      (OrdinaryV89.conditionalEntropy_ne_top_of_finite (m := m) μ G X)]
    congr 1
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards [hprob hG] with x hx
      change (∑' a, ENNReal.ofReal (Real.negMulLog (L G a x))).toReal = _
      rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_ofReal
        (Real.negMulLog_nonneg (hx.1 a) (OrdinaryV89.IsProbabilityVector.le_one hx a))
    · intro a _
      apply (integrable_const (1 : ℝ)).mono'
        (Real.continuous_negMulLog.measurable.comp (hmeas hG a)).aestronglyMeasurable
      filter_upwards [hmem hG a] with x hx
      change ‖Real.negMulLog (L G a x)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hx.1 hx.2)]
      exact (Real.negMulLog_le_one_sub_self hx.1).trans (sub_le_self _ hx.1)
  simp_rw [hsum (hF _), hsum (iSup_le hF)]
  exact (tendsto_finsetSum _ fun a _ => hlim a).div_const _

private abbrev finitePastField (A : Type*) [MeasurableSpace A] (n : ℕ) :
    MeasurableSpace (Path A) :=
  MeasurableSpace.comap (window (-(n : ℤ)) n) inferInstance

omit [MeasurableSingletonClass A] [Finite A] in
private theorem finitePastField_le (n : ℕ) :
    finitePastField A n ≤ (inferInstance : MeasurableSpace (Path A)) :=
  measurable_iff_comap_le.mp (measurable_window _ _)

omit [MeasurableSingletonClass A] [Finite A] in
private theorem finitePastField_eq (n : ℕ) :
    finitePastField A n =
      ⨆ i : Fin n, MeasurableSpace.comap (fun x : Path A => x (-(n : ℤ) + (i : ℕ)))
        ‹MeasurableSpace A› :=
  MeasurableSpace.comap_process_pi _

omit [MeasurableSingletonClass A] [Finite A] in
private theorem finitePastField_mono : Monotone (finitePastField A) := by
  intro n m hnm
  rw [finitePastField_eq, finitePastField_eq]
  refine iSup_le fun i => ?_
  let j : Fin m := ⟨(i : ℕ) + (m - n), by omega⟩
  refine le_iSup_of_le j ?_
  have heq : -(n : ℤ) + (i : ℕ) = -(m : ℤ) + (j : ℕ) := by dsimp [j]; omega
  rw [heq]

omit [MeasurableSingletonClass A] [Finite A] in
private theorem iSup_finitePastField : (⨆ n, finitePastField A n) = PastRate.pastField := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    rw [finitePastField_eq]
    refine iSup_le fun i => ?_
    exact le_iSup_of_le ⟨-(n : ℤ) + (i : ℕ), by have := i.isLt; omega⟩ le_rfl
  · unfold PastRate.pastField PastRateSpec.pastField
    refine iSup_le fun i => ?_
    let n := (-i.val).toNat
    have hi : (n : ℤ) = -i.val := Int.toNat_of_nonneg (by have := i.property; omega)
    have hn : 0 < n := by have := i.property; omega
    refine le_iSup_of_le n ?_
    rw [finitePastField_eq]
    refine le_iSup_of_le ⟨0, hn⟩ ?_
    have heq : -(n : ℤ) + ((0 : ℕ) : ℤ) = i.val := by omega
    simp only [heq, le_refl]

private theorem blockEntropy_succ (μ : ProcessLaw A) (hμ : Stationary μ) (n : ℕ) :
    blockEntropy μ (n + 1) = blockEntropy μ n +
      conditionalEntropyBits (μ : Measure (Path A)) (finitePastField A n) (fun x => x 0) := by
  let X : Path A → Fin n → A := window (-(n : ℤ)) n
  let Y : Path A → A := fun x => x 0
  let f (w : Fin (n + 1) → A) := (fun i : Fin n => w i.castSucc, w (Fin.last n))
  have hf : Function.Injective f := by
    intro u v h
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg Prod.snd h
    · exact congrFun (congrArg Prod.fst h) j
  have heq : f ∘ (window (-(n : ℤ)) (n + 1) : Path A → _) = fun x => (X x, Y x) := by
    funext x
    apply Prod.ext
    · rfl
    · change x (-(n : ℤ) + (n : ℤ)) = x 0
      rw [neg_add_cancel]
  calc
    blockEntropy μ (n + 1) = letterEntropyBits (μ : Measure (Path A))
        (window (-(n : ℤ)) (n + 1)) := (letterEntropy_window μ hμ _ _).symm
    _ = letterEntropyBits (μ : Measure (Path A)) (fun x => (X x, Y x)) := by
      rw [← heq]; exact (letterEntropy_comp_eq _ (measurable_window _ _) hf.injOn).symm
    _ = _ := by
      rw [letterEntropy_pair_eq _ (measurable_window _ _) (measurable_pi_apply 0)]
      exact congrArg (· + conditionalEntropyGivenBits (μ : Measure (Path A)) Y X)
        (letterEntropy_window μ hμ _ _)

theorem entropyRateEqPast : entropyRateEqPastStatement := by
  intro A _ _ _ μ hμ
  let c n := conditionalEntropyBits (μ : Measure (Path A)) (finitePastField A n)
    (fun x => x 0)
  have hc : Tendsto c atTop (𝓝 (conditionalEntropyBits (μ : Measure (Path A))
      PastRate.pastField (fun x => x 0))) := by
    rw [← iSup_finitePastField]
    exact conditionalEntropy_tendsto (measurable_pi_apply 0) (finitePastField A)
      finitePastField_le finitePastField_mono
  have hsum (n : ℕ) : blockEntropy μ n = blockEntropy μ 0 + ∑ i ∈ Finset.range n, c i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [blockEntropy_succ μ hμ n, Finset.sum_range_succ, ← add_assoc, ← ih]
  have hzero : Tendsto (fun n : ℕ => blockEntropy μ 0 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have h := hzero.add hc.cesaro
  have h' : Tendsto (fun n => blockEntropy μ n / (n : ℝ)) atTop
      (𝓝 (conditionalEntropyBits (μ : Measure (Path A)) PastRate.pastField (fun x => x 0))) := by
    rw [zero_add] at h
    refine h.congr fun n => ?_
    rw [hsum n, add_div, div_eq_inv_mul (∑ i ∈ Finset.range n, c i)]
  exact tendsto_nhds_unique (entropyRateTendsto μ hμ) h'


end

end ShiftLimits
