import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.KernelEntropy
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFacts
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.EntropyEquality
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology
open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec
open ComplexShiftLimits.EntropySpec (completedLaw completedField observedField kernelField
  RecoveryHypotheses)
open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw entropy)

namespace ComplexShiftLimits.KernelEntropy

noncomputable section

open private atom law_eq_condExp from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
open private condExp_comp from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRecenter
open private entropyLawMeasurable from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.BitRules
open private letterEntropy_map translate measurePreserving_translate from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private theorem conditionalEntropy_pullback {Ω S B : Type*}
    [MeasurableSpace Ω] [mS : MeasurableSpace S] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Finite B] {P : Measure Ω} {Q : Measure S}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → S}
    (hf : MeasurePreserving f P Q) {G : MeasurableSpace S} (hG : G ≤ mS)
    {X : S → B} (hX : Measurable[mS] X) :
    ShiftLimits.EntropySpec.conditionalEntropyBits P (G.comap f) (X ∘ f) = ShiftLimits.EntropySpec.conditionalEntropyBits (m := mS) Q G X := by
  let _ : MeasurableSpace S := mS
  have hl : conditionalLaw P (G.comap f) (X ∘ f) =ᵐ[P] conditionalLaw Q G X ∘ f := by
    apply (ae_all_iff.mpr ?_).mono
      (p := fun x => ∀ b : B, conditionalLaw P (G.comap f) (X ∘ f) x b =
        (conditionalLaw Q G X ∘ f) x b)
    · intro x hx
      exact funext hx
    · intro b
      have hatom : atom (X ∘ f) b = atom X b ∘ f := rfl
      have hc := condExp_comp hf hG ((integrable_const (1 : ℝ)).indicator
        (hX (measurableSet_singleton b)))
      change Q[atom X b | G] ∘ f =ᵐ[P] P[atom X b ∘ f | G.comap f] at hc
      rw [← hatom] at hc
      exact (law_eq_condExp (hX.comp hf.measurable) b).trans
        (hc.symm.trans
          (Filter.EventuallyEq.symm (hf.quasiMeasurePreserving.ae
            (law_eq_condExp (μ := Q) (G := G) hX b))))
  change (∫⁻ x, entropy (conditionalLaw P (G.comap f) (X ∘ f) x) ∂P).toReal / Real.log 2 =
    (∫⁻ x, entropy (conditionalLaw Q G X x) ∂Q).toReal / Real.log 2
  rw [lintegral_congr_ae (hl.mono (fun _ hx => congrArg entropy hx))]
  congr 2
  exact hf.lintegral_comp (f := fun x => entropy (conditionalLaw Q G X x)) (entropyLawMeasurable Q X hG)

private theorem given_pullback {Ω S B C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Finite B] [MeasurableSpace C]
    [MeasurableSingletonClass C] [Finite C] {P : Measure Ω} {Q : Measure S}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → S}
    (hf : MeasurePreserving f P Q) {X : S → B} {Y : S → C}
    (hX : Measurable X) (hY : Measurable Y) :
    conditionalEntropyGivenBits P (X ∘ f) (Y ∘ f) = conditionalEntropyGivenBits Q X Y := by
  unfold conditionalEntropyGivenBits
  rw [← MeasurableSpace.comap_comp]
  exact conditionalEntropy_pullback hf hY.comap_le hX

private theorem measurable_block {D : Type*} [MeasurableSpace D] (n : ℕ) :
    Measurable (Specs.block n : Path D → Fin n → D) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply ((i : ℕ) + 1 : ℤ)

private theorem measurable_pairPaths {Ω B D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace D]
    {Y : Ω → Path B} {Z : Ω → Path D} (hY : Measurable Y) (hZ : Measurable Z) :
    Measurable (fun x => pairPaths (Y x) (Z x)) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp hY).prodMk ((measurable_pi_apply i).comp hZ)

private theorem stationary_map {B D : Type*} [MeasurableSpace B] [MeasurableSpace D]
    {Q : ProcessLaw B} (hQ : Stationary Q) {f : Path B → Path D}
    (hf : Measurable f) (he : ∀ᵐ x ∂(Q : Measure _), f (shift x) = shift (f x)) :
    Stationary (Q.map f) := by
  apply Subtype.ext
  have h := (ShiftLimits.stationary_iff_measurePreserving Q).mp hQ
  change Measure.map shift ((Q.map f : ProbabilityMeasure _) : Measure _) = (Q.map f).toMeasure
  simp only [ProbabilityMeasure.toMeasure_map]
  have he' : f ∘ shift =ᵐ[(Q : Measure _)] shift ∘ f := he
  rw [Measure.map_map ShiftLimits.measurable_shift hf,
    Measure.map_congr he'.symm, ← Measure.map_map hf ShiftLimits.measurable_shift, h.map_eq]

private theorem preserving_probMap {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : ProbabilityMeasure Ω) {f : Ω → S} (hf : Measurable f) :
    MeasurePreserving f (P : Measure Ω) (P.map f : Measure S) :=
  ⟨hf, (ProbabilityMeasure.toMeasure_map P).symm⟩

theorem blockComparison : Specs.BlockComparison := by
  intro Ω B C m _ _ _ _ _ _ P Y Z hY hZ hstat n
  let F := fun x => pairPaths (Y x) (Z x)
  let Q := P.map F
  have hF := preserving_probMap P (measurable_pairPaths hY hZ)
  let yi (i : ℤ) (x : Path (B × C)) := (x i).1
  let zi (i : ℤ) (x : Path (B × C)) := (x i).2
  have hy (i : ℤ) : Measurable (yi i) := measurable_fst.comp (measurable_pi_apply i)
  have hz (i : ℤ) : Measurable (zi i) := measurable_snd.comp (measurable_pi_apply i)
  have hinv (i : ℤ) :
      conditionalEntropyGivenBits (P : Measure Ω) (fun x => Y x i) (fun x => Z x i) =
        conditionalEntropyGivenBits (P : Measure Ω) (fun x => Y x 0) (fun x => Z x 0) := by
    rw [show (fun x => Y x i) = yi i ∘ F from rfl,
      show (fun x => Z x i) = zi i ∘ F from rfl, given_pullback hF (hy i) (hz i)]
    have hp := measurePreserving_translate Q hstat i
    simpa [yi, zi, F, Q, translate, Function.comp_def, pairPaths] using
      (given_pullback hp (hy 0) (hz 0)).trans (given_pullback hF (hy 0) (hz 0)).symm
  let U := Specs.block n ∘ Y
  let V := Specs.block n ∘ Z
  have hU : Measurable U := (measurable_block n).comp hY
  have hV : Measurable V := (measurable_block n).comp hZ
  let G : MeasurableSpace Ω := MeasurableSpace.comap V inferInstance
  let _ : MeasurableSpace Ω := m
  have hG : G ≤ (inferInstance : MeasurableSpace Ω) := hV.comap_le
  have hUV : letterEntropyBits (P : Measure Ω) U ≤
      letterEntropyBits (P : Measure Ω) V + ShiftLimits.EntropySpec.conditionalEntropyBits (P : Measure Ω) G U := by
    have hm := EntropyFacts.chainRule (P : Measure Ω) (G := ⊥) bot_le hV hU
    rw [bot_sup_eq, ShiftLimits.conditionalEntropyBot _ (hV.prodMk hU),
      ShiftLimits.conditionalEntropyBot _ hV] at hm
    rw [← hm]
    have hchain := EntropyFacts.chainRule (P : Measure Ω) (G := ⊥) bot_le hU hV
    rw [ShiftLimits.conditionalEntropyBot _ (hU.prodMk hV),
      ShiftLimits.conditionalEntropyBot _ hU] at hchain
    have hswap := ShiftLimits.conditionalEntropyLossless (P : Measure Ω) (G := ⊥)
      bot_le (hU.prodMk hV) Prod.swap_injective.injOn
    rw [ShiftLimits.conditionalEntropyBot _ ((measurable_of_finite Prod.swap).comp (hU.prodMk hV)),
      ShiftLimits.conditionalEntropyBot _ (hU.prodMk hV)] at hswap
    change letterEntropyBits (P : Measure Ω) (fun a => (V a, U a)) = _ at hswap
    rw [hswap, hchain]
    exact le_add_of_nonneg_right (EntropyFacts.conditionalRangeBound
      (P : Measure Ω) (sup_le bot_le hU.comap_le) hV).1
  refine hUV.trans (add_le_add_right ?_ _)
  have ht (i : Fin n) : Measurable (fun x => U x i) := (measurable_pi_apply i).comp hU
  refine (ShiftLimits.conditionalEntropyBlockSubadditive (P : Measure Ω) hG ht).trans ?_
  calc
    _ ≤ ∑ i : Fin n, conditionalEntropyGivenBits (P : Measure Ω)
        (fun x => Y x ((i : ℕ) + 1)) (fun x => Z x ((i : ℕ) + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      exact EntropyFacts.conditioningDecreases (P : Measure Ω)
        (show MeasurableSpace.comap (fun x => V x i) inferInstance ≤ G from by
          rw [show (fun x => V x i) = Function.eval i ∘ V from rfl,
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le)
        hG (ht i)
    _ = _ := by simp_rw [hinv]; simp

private theorem probMap_comp {Ω S D : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace D] (P : ProbabilityMeasure Ω) {f : Ω → S} {g : S → D}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem blockRateOnSample {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Finite B] (P : ProbabilityMeasure Ω)
    {Y : Ω → Path B} (hY : Measurable Y) (hs : Stationary (P.map Y)) :
    Tendsto (fun n : ℕ => letterEntropyBits (P : Measure Ω) (Specs.block n ∘ Y) / (n : ℝ))
      atTop (𝓝 (entropyRate (P.map Y))) := by
  convert EntropyFacts.blockRateLimit (P.map Y) hs using 1
  funext n
  congr 1
  change ShiftLimits.letterEntropyBits (P : Measure Ω) (Specs.block n ∘ Y) = _
  rw [letterEntropy_map (preserving_probMap P hY) (measurable_block n)]
  have he : (Specs.block n : Path B → Fin n → B) = word n ∘ translate 1 := rfl
  rw [he, letterEntropy_map (measurePreserving_translate (P.map Y) hs 1)
    (ShiftLimits.measurable_word n)]

private theorem rateLeFiniteObserver {Ω B C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    (P : ProbabilityMeasure Ω) (Y : Ω → Path B) (Z : Ω → Path C)
    (hY : Measurable Y) (hZ : Measurable Z)
    (hj : Stationary (P.map (fun x => pairPaths (Y x) (Z x))))
    (hz : entropyRate (P.map Z) ≤ 0) :
    entropyRate (P.map Y) ≤ conditionalEntropyGivenBits (P : Measure Ω)
      (fun x => Y x 0) (fun x => Z x 0) := by
  have hf := measurable_pairPaths hY hZ
  have hleft : Measurable (fun (x : Path (B × C)) (i : ℤ) => (x i).1) :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
  have hright : Measurable (fun (x : Path (B × C)) (i : ℤ) => (x i).2) :=
    measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
  have hyS : Stationary (P.map Y) := by
    simpa [probMap_comp P hf hleft, Function.comp_def, pairPaths] using
      stationary_map hj hleft (Eventually.of_forall fun _ => rfl)
  have hzS : Stationary (P.map Z) := by
    simpa [probMap_comp P hf hright, Function.comp_def, pairPaths] using
      stationary_map hj hright (Eventually.of_forall fun _ => rfl)
  have htY := blockRateOnSample P hY hyS
  have htZ := (blockRateOnSample P hZ hzS).add_const
    (conditionalEntropyGivenBits (P : Measure Ω) (fun x => Y x 0) (fun x => Z x 0))
  refine (le_of_tendsto_of_tendsto htY htZ ?_).trans (by linarith)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (div_le_iff₀ hn').2 (by
    rw [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm
      (conditionalEntropyGivenBits (P : Measure Ω) (fun x => Y x 0) (fun x => Z x 0))]
    exact blockComparison P Y Z hY hZ hj n)

private theorem measurable_symbolCoding {D C : Type*} [MeasurableSpace D] [MeasurableSpace C]
    {q : D → C} (hq : Measurable q) : Measurable (symbolCoding q) :=
  measurable_pi_iff.mpr fun i => hq.comp (measurable_pi_apply i)

private theorem finiteObserverBound {Ω B D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B] [MeasurableSpace D]
    (P : ProbabilityMeasure Ω) (Y : Ω → Path B) (Z : Ω → Path D)
    (hY : Measurable Y) (hZ : Measurable Z)
    (hj : Stationary (P.map (fun x => pairPaths (Y x) (Z x))))
    (hz : processEntropy (P.map Z) = 0)
    {k : ℕ+} {q : D → Fin (k : ℕ)} (hq : Measurable q) :
    entropyRate (P.map Y) ≤ conditionalEntropyGivenBits (P : Measure Ω)
      (fun x => Y x 0) (fun x => q (Z x 0)) := by
  let F (x : Path (B × D)) (i : ℤ) := ((x i).1, q (x i).2)
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    (measurable_fst.comp (measurable_pi_apply i)).prodMk
      (hq.comp (measurable_snd.comp (measurable_pi_apply i)))
  have hj' : Stationary (P.map (fun x => pairPaths (Y x) (symbolCoding q (Z x)))) := by
    change Stationary (P.map (fun x i => (Y x i, q (Z x i))))
    simpa [probMap_comp P (measurable_pairPaths hY hZ) hF, Function.comp_def, pairPaths, F, symbolCoding] using
      stationary_map hj hF (Eventually.of_forall fun _ => rfl)
  have hqZ := measurable_symbolCoding hq
  refine rateLeFiniteObserver P Y (symbolCoding q ∘ Z) hY (hqZ.comp hZ) hj' ?_
  rw [← probMap_comp P hZ hqZ]
  have hle : ENNReal.ofReal (entropyRate ((P.map Z).map (symbolCoding q))) ≤ processEntropy (P.map Z) :=
    (le_iSup (fun r : {r : D → Fin (k : ℕ) // Measurable r} =>
      ENNReal.ofReal (entropyRate ((P.map Z).map (symbolCoding r.val)))) ⟨q, hq⟩).trans
      (le_iSup (fun l : ℕ+ => ⨆ r : {r : D → Fin (l : ℕ) // Measurable r},
        ENNReal.ofReal (entropyRate ((P.map Z).map (symbolCoding r.val)))) k)
  exact ENNReal.ofReal_eq_zero.mp (le_antisymm (hle.trans_eq hz) bot_le)

open MeasurableSpace in
theorem rateLeObserver : Specs.RateLeObserver := by
  intro Ω B D m _ _ _ _ _ P Y Z hY hZ hj hz
  classical
  let s := natGeneratingSequence D
  let bit (i : ℕ) (x : D) : Bool := decide (x ∈ s i)
  have hbit (i : ℕ) : Measurable (bit i) := by
    apply measurable_to_bool
    convert measurableSet_natGeneratingSequence (α := D) i using 1
    ext x
    simp [bit, s]
  let q₀ (n : ℕ) (x : D) (i : Fin n) := bit i x
  let k (n : ℕ) : ℕ+ := ⟨Fintype.card (Fin n → Bool), Fintype.card_pos⟩
  let enc (n : ℕ) : (Fin n → Bool) ≃ Fin (k n : ℕ) := Fintype.equivFin _
  let q (n : ℕ) := enc n ∘ q₀ n
  have hq (n : ℕ) : Measurable (q n) :=
    (measurable_of_finite (enc n)).comp (measurable_pi_iff.mpr fun i => hbit i)
  let U (x : Ω) := Z x 0
  have hU : Measurable U := (measurable_pi_apply 0).comp hZ
  let G (n : ℕ) : MeasurableSpace Ω := (inferInstance : MeasurableSpace (Fin (k n : ℕ))).comap (q n ∘ U)
  have hG (n : ℕ) : G n ≤ m := ((hq n).comp hU).comap_le
  have hrepr (n : ℕ) : G n = ⨆ i : Fin n, (inferInstance : MeasurableSpace Bool).comap (bit i ∘ U) := by
    have he : (inferInstance : MeasurableSpace (Fin (k n : ℕ))).comap (enc n) =
        (inferInstance : MeasurableSpace (Fin n → Bool)) :=
      le_antisymm (measurable_of_finite (enc n)).comap_le
        (by
          have h := MeasurableSpace.comap_mono (g := enc n) (measurable_of_finite (enc n).symm).comap_le
          rwa [comap_comp, Equiv.symm_comp_self, MeasurableSpace.comap_id] at h)
    simp only [G, q, ← comap_comp, he, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    congr 1
    funext i
    simp only [MeasurableSpace.comap_comp]
    rfl
  have hGmono : Monotone G := by
    intro i j hij
    rw [hrepr, hrepr]
    exact iSup_le fun a => le_iSup_of_le (Fin.castLE hij a) le_rfl
  have hgen : (⨆ n, G n) = (inferInstance : MeasurableSpace D).comap U := by
    apply le_antisymm
    · exact iSup_le fun n => by
        rw [hrepr]
        exact iSup_le fun i => by rw [← comap_comp]; exact comap_mono (hbit i).comap_le
    · rw [← generateFrom_natGeneratingSequence D, comap_generateFrom]
      apply generateFrom_le
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine (le_iSup_of_le (i + 1) ?_ : G (i + 1) ≤ ⨆ n, G n) _ ?_
      · exact le_rfl
      · rw [hrepr]
        refine (le_iSup (fun a : Fin (i + 1) =>
          (inferInstance : MeasurableSpace Bool).comap (bit a ∘ U)) ⟨i, Nat.lt_succ_self i⟩) _ ?_
        refine ⟨{true}, measurableSet_singleton _, ?_⟩
        ext x
        simp [bit, s]
  have hlim := EntropyFacts.increasingLimit (P : Measure Ω) ((measurable_pi_apply 0).comp hY)
    G hG hGmono
  rw [hgen] at hlim
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n => ?_)
  exact finiteObserverBound P Y Z hY hZ hj hz (hq n)

open private law_ae_eq_of_setLIntegral from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
open private completed_mono completed_idem kernel_le_background observed_le_completion measurable_kernel measurable_probEval
  preserving_completion kernel_equivariant_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem posterior_of_setLIntegral {Ω B : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ m) {X : Ω → B}
    (hX : Measurable[m] X) {p : Ω → B → ℝ≥0∞}
    (hp : ∀ b, Measurable[G] (fun x => p x b))
    (ht : ∀ b s, MeasurableSet[G] s → (∫⁻ x in s, p x b ∂P) = P (s ∩ X ⁻¹' {b})) :
    conditionalLaw (m := m) P G X =ᵐ[P] fun x b => (p x b).toReal := by
  let _ : MeasurableSpace Ω := m
  have he (b : B) := law_ae_eq_of_setLIntegral hG hX b (hp b) (ht b)
  filter_upwards [ae_all_iff.mpr he, OrdinaryV89.conditionalLaw_ae_isProbabilityVector
    (m := m) P hG hX] with x hx hprob
  funext b
  rw [hx b, ENNReal.toReal_ofReal (hprob.1 b)]

section Kernel

variable {A E B : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (b : E → B)

private abbrev Sample := NullMeasurableSpace (Path (A × E)) (μ : Measure _)

private abbrev baseObservation (x : Path (A × E)) (i : ℤ) := (x i).2

private def labels (x : Sample μ) (i : ℤ) : B := b (x i).2

omit [StandardBorelSpace A] [StandardBorelSpace E] [MeasurableSingletonClass B] [Finite B] in
private theorem measurable_labels (hb : Measurable b) : Measurable (labels μ b) :=
  measurable_pi_iff.mpr fun i => fun _ ht =>
    (hb.comp (measurable_snd.comp (measurable_pi_apply i)) ht).nullMeasurableSet

private abbrev sampleSpace : MeasurableSpace (Sample μ) :=
  NullMeasurableSpace.instMeasurableSpace (μ := (μ : Measure (Path (A × E))))

private abbrev sampleMeasure : @Measure (Sample μ) (sampleSpace μ) := completedLaw μ

private abbrev siteField (i : ℤ) : MeasurableSpace (Sample μ) :=
  @completedField (Path (A × E)) MeasurableSpace.pi (μ : Measure (Path (A × E)))
    (MeasurableSpace.comap (fun x => K x i) inferInstance)

private abbrev fullField : MeasurableSpace (Sample μ) :=
  @kernelField (Path (A × E)) E MeasurableSpace.pi _ μ K

private abbrev outsideField (I : Set ℤ) : MeasurableSpace (Sample μ) :=
  @observedField (Path (A × E)) E MeasurableSpace.pi _ μ baseObservation I

omit [StandardBorelSpace A] [StandardBorelSpace E] in
private theorem siteField_le (i : ℤ) : siteField μ K i ≤ fullField μ K := by
  refine (completed_mono ?_).trans (le_of_eq (completed_idem _ _))
  exact ((measurable_pi_apply i).comp
    (measurable_kernel (μ : Measure (Path (A × E))) K)).comap_le

private theorem kernelField_le (h : RecoveryHypotheses μ K) :
    fullField μ K ≤ (inferInstance : MeasurableSpace (Sample μ)) := by
  exact (kernel_le_background μ K h).trans
    (observed_le_completion (measurable_pi_iff.mpr fun i =>
      measurable_fst.comp (measurable_pi_apply i)) univ)

omit [StandardBorelSpace A] [StandardBorelSpace E] in
private theorem outsideField_le (I : Set ℤ) :
    outsideField μ I ≤ (inferInstance : MeasurableSpace (Sample μ)) :=
  observed_le_completion (X := baseObservation) (P := (μ : Measure (Path (A × E))))
    (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)) I

private def kernelMass (x : Sample μ) (i : ℤ) (a : B) :=
  (K x i : Measure E) (b ⁻¹' {a})

omit [StandardBorelSpace A] [StandardBorelSpace E] [Finite B] in
private theorem measurable_mass (hb : Measurable b) (i : ℤ) (a : B) :
    Measurable[siteField μ K i] (fun x => kernelMass μ K b x i a) := by
  refine @measurable_probEval (Sample μ) E (siteField μ K i) _ (fun x => K x i)
    ?_ _ (hb (measurableSet_singleton a))
  refine (measurable_iff_comap_le.mpr le_rfl).mono ?_ le_rfl
  exact fun _ hs => ⟨_, hs, Filter.EventuallyEq.rfl⟩

private theorem sitePosterior (h : RecoveryHypotheses μ K) (hb : Measurable b)
    (i : ℤ) (I : Set ℤ) (hi : i ∉ I)
    {G : MeasurableSpace (Sample μ)} (h₁ : siteField μ K i ≤ G)
    (h₂ : G ≤ fullField μ K ⊔ outsideField μ I) :
    conditionalLaw (m := sampleSpace μ) (sampleMeasure μ) G (fun x => labels μ b x i)
      =ᵐ[sampleMeasure μ] fun x a => (kernelMass μ K b x i a).toReal := by
  let _ : MeasurableSpace (Sample μ) := sampleSpace μ
  let M := sampleMeasure μ
  have hG := h₂.trans (sup_le (kernelField_le μ K h) (outsideField_le μ I))
  have hx : Measurable (fun x => labels μ b x i) :=
    (measurable_pi_apply i).comp (measurable_labels μ b hb)
  refine posterior_of_setLIntegral (P := M) hG hx
    (fun a => (measurable_mass μ K b hb i a).mono h₁ le_rfl) ?_
  intro a s hs
  let J : Finset ℤ := {i}
  let j : J := ⟨i, Finset.mem_singleton_self i⟩
  have hd : Disjoint (↑J : Set ℤ) I := by simpa [J] using hi
  have hl := ConditionOnKernel.conditionalBlockOutside μ K h J I hd
  have he : MeasurableSet ((Function.eval j : (J → E) → E) ⁻¹' (b ⁻¹' {a})) :=
    (measurable_pi_apply j) (hb (measurableSet_singleton a))
  have ht := hl.2 _ he s (h₂ s hs)
  change (∫⁻ x in s, (Measure.pi (fun l : J => (K x l : Measure E)))
    ((Function.eval j : (J → E) → E) ⁻¹' (b ⁻¹' {a})) ∂M) = _ at ht
  have hpi (x : Sample μ) : (Measure.pi (fun l : J => (K x l : Measure E)))
      ((Function.eval j : (J → E) → E) ⁻¹' (b ⁻¹' {a})) = kernelMass μ K b x i a :=
    (measurePreserving_eval (fun l : J => (K x l : Measure E)) j).measure_preimage
      (hb (measurableSet_singleton a)).nullMeasurableSet
  change _ = M (s ∩ (fun x => labels μ b x i) ⁻¹' {a}) at ht
  simpa only [hpi] using ht

private theorem entropy_eq_of_posterior {Ω B : Type*} [m : MeasurableSpace Ω] [Finite B]
    {M : Measure Ω} {F G : MeasurableSpace Ω} {X : Ω → B} {q : Ω → B → ℝ}
    (hF : conditionalLaw (m := m) M F X =ᵐ[M] q) (hG : conditionalLaw (m := m) M G X =ᵐ[M] q) :
    ShiftLimits.EntropySpec.conditionalEntropyBits (m := m) M F X = ShiftLimits.EntropySpec.conditionalEntropyBits (m := m) M G X :=
  @congrArg ℝ≥0∞ ℝ _ _ (fun t : ℝ≥0∞ => t.toReal / Real.log 2)
    (@lintegral_congr_ae Ω m M _ _ ((hF.trans hG.symm).mono fun _ hx => congrArg entropy hx))

private theorem siteEntropy (h : RecoveryHypotheses μ K) (hb : Measurable b) (i : ℤ) :
    ShiftLimits.EntropySpec.conditionalEntropyBits (sampleMeasure μ) (fullField μ K)
        (fun x => labels μ b x i) =
      ShiftLimits.EntropySpec.conditionalEntropyBits (sampleMeasure μ) (siteField μ K 0)
        (fun x => labels μ b x 0) := by
  let M : Measure (Sample μ) := completedLaw μ
  have hL := sitePosterior μ K b h hb i ∅ (notMem_empty i) (siteField_le μ K i) le_sup_left
  have hR := sitePosterior μ K b h hb 0 ∅ (notMem_empty 0) le_rfl
    ((siteField_le μ K 0).trans le_sup_left)
  let e (i : ℤ) (x : Sample μ) := entropy (fun a => (kernelMass μ K b x i a).toReal)
  change (∫⁻ x, entropy (conditionalLaw M (fullField μ K) (fun x => labels μ b x i) x) ∂M).toReal / _ =
    (∫⁻ x, entropy (conditionalLaw M (siteField μ K 0) (fun x => labels μ b x 0) x) ∂M).toReal / _
  rw [lintegral_congr_ae (hL.mono fun _ hx => congrArg entropy hx),
    lintegral_congr_ae (hR.mono fun _ hx => congrArg entropy hx)]
  have he : e i =ᵐ[M] e 0 ∘ translate i := by
    filter_upwards [kernel_equivariant_translate μ K h] with x hx
    have hv : K (translate i x) 0 = K x i := by simpa [translate] using congrFun (hx i) 0
    change entropy (fun a => ((K x i : Measure E) (b ⁻¹' {a})).toReal) =
      entropy (fun a => ((K (translate i x) 0 : Measure E) (b ⁻¹' {a})).toReal)
    rw [hv]
  have hpres := preserving_completion (measurePreserving_translate μ h.1 i)
  have hm : Measurable (e 0) := by
    unfold e entropy
    apply Measurable.tsum
    intro a
    exact (Real.continuous_negMulLog.measurable.comp
      (((measurable_mass μ K b hb 0 a).mono
        ((siteField_le μ K 0).trans (kernelField_le μ K h)) le_rfl).ennreal_toReal)).ennreal_ofReal
  rw [lintegral_congr_ae he]
  exact congrArg (fun t : ℝ≥0∞ => t.toReal / Real.log 2) (hpres.lintegral_comp hm)

private theorem blockPosterior (h : RecoveryHypotheses μ K) (hb : Measurable b) (n : ℕ) :
    conditionalLaw (sampleMeasure μ) (fullField μ K) (Specs.block n ∘ labels μ b)
      =ᵐ[sampleMeasure μ] fun x a =>
        ∏ i : Fin n, (kernelMass μ K b x ((i : ℕ) + 1) (a i)).toReal := by
  classical
  let M := sampleMeasure μ
  let site (i : Fin n) : ℤ := (i : ℕ) + 1
  have hsite : Function.Injective site := by
    intro i j hij
    apply Fin.ext
    change ((i : ℕ) : ℤ) + 1 = ((j : ℕ) : ℤ) + 1 at hij
    omega
  let p (x : Sample μ) (a : Fin n → B) := ∏ i, kernelMass μ K b x (site i) (a i)
  have hp (a : Fin n → B) : Measurable[fullField μ K] (fun x => p x a) :=
    Finset.measurable_fun_prod _ fun i _ =>
      (measurable_mass μ K b hb (site i) (a i)).mono (siteField_le μ K _) le_rfl
  have hpost := posterior_of_setLIntegral (P := M)
    (kernelField_le μ K h) ((measurable_block n).comp (measurable_labels μ b hb)) hp
    (by
      intro a s hs
      let J := Finset.univ.image site
      let t (j : ℤ) : Set E := if hj : ∃ i, site i = j then b ⁻¹' {a hj.choose} else univ
      have ht (j : ℤ) : MeasurableSet (t j) := by
        unfold t
        split
        · exact hb (measurableSet_singleton _)
        · exact MeasurableSet.univ
      have htSite (i : Fin n) : t (site i) = b ⁻¹' {a i} := by
        unfold t
        rw [dite_eq_left (show ∃ l, site l = site i from ⟨i, rfl⟩)]
        rw [hsite (Exists.choose_spec (show ∃ l, site l = site i from ⟨i, rfl⟩))]
      have hsRect : Specs.block n ∘ symbolCoding b ⁻¹' {a} = (↑J : Set ℤ).pi t := by
        ext x
        change ((fun i => b (x (site i))) = a) ↔ ∀ j ∈ J, x j ∈ t j
        constructor
        · intro he j hj
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          rw [htSite]
          exact congrFun he i
        · intro he
          funext i
          simpa only [htSite, mem_preimage, mem_singleton_iff] using
            he (site i) (Finset.mem_image_of_mem site (Finset.mem_univ i))
      have hq (x : Sample μ) :
          (Measure.infinitePi (fun i => (K x i : Measure E))) ((↑J : Set ℤ).pi t) = p x a := by
        rw [Measure.infinitePi_pi _ (fun i _ => ht i), Finset.prod_image hsite.injOn]
        simp only [htSite, p, kernelMass]
      have hd := (ConditionOnKernel.conditionalPath μ K h).2 _ (MeasurableSet.pi
        J.countable_toSet (fun i _ => ht i)) s hs
      change (∫⁻ x in s, (Measure.infinitePi (fun i => (K x i : Measure E))) ((↑J : Set ℤ).pi t) ∂M) =
        M (s ∩ baseObservation ⁻¹' ((↑J : Set ℤ).pi t)) at hd
      calc
        _ = ∫⁻ x in s, (Measure.infinitePi (fun i => (K x i : Measure E))) ((↑J : Set ℤ).pi t) ∂M :=
          lintegral_congr fun x => (hq x).symm
        _ = _ := hd
        _ = _ := by
          rw [← hsRect]
          rfl)
  simpa only [p, site, ENNReal.toReal_prod] using hpost

end Kernel

theorem blockAdditivity : Specs.BlockAdditivity := by
  intro A E B _ _ _ _ _ _ _ μ K h b hb n
  let M := sampleMeasure μ
  let U (i : Fin n) (x : Sample μ) := labels μ b x ((i : ℕ) + 1)
  have hU (i : Fin n) : Measurable (U i) :=
    (measurable_pi_apply _).comp (measurable_labels μ b hb)
  have hS (i : Fin n) := sitePosterior μ K b h hb ((i : ℕ) + 1 : ℤ) ∅ (notMem_empty _)
    (siteField_le μ K _) le_sup_left
  have hp : ShiftLimits.EntropyEqualitySpec.conditionallyIndependentWord M (fullField μ K) U := by
    filter_upwards [blockPosterior μ K b h hb n, ae_all_iff.mpr hS] with x hW hsites a
    change conditionalLaw M (fullField μ K) (Specs.block n ∘ labels μ b) x a = _
    rw [hW]
    apply Finset.prod_congr rfl
    intro i _
    exact (congrFun (hsites i) (a i)).symm
  change ShiftLimits.EntropySpec.conditionalEntropyBits M (fullField μ K) (fun x i => U i x) =
    (n : ℝ) * ShiftLimits.EntropySpec.conditionalEntropyBits M (siteField μ K 0) (fun x => labels μ b x 0)
  rw [ShiftLimits.conditionalEntropyWordAdditive M (kernelField_le μ K h) hU hp]
  calc
    _ = ∑ _i : Fin n, ShiftLimits.EntropySpec.conditionalEntropyBits M
        (siteField μ K 0) (fun x => labels μ b x 0) :=
      Finset.sum_congr rfl fun i _ => siteEntropy μ K b h hb _
    _ = _ := by simp

private theorem zeroEntropy_symbolCoding {D S : Type*} [MeasurableSpace D] [MeasurableSpace S]
    (ν : ProcessLaw D) {q : D → S} (hq : Measurable q) (hν : processEntropy ν = 0) :
    processEntropy (ν.map (symbolCoding q)) = 0 := by
  refine le_antisymm ?_ bot_le
  change ShiftLimits.EntropySpec.processEntropy (ν.map (symbolCoding q)) ≤ 0
  unfold ShiftLimits.EntropySpec.processEntropy
  refine iSup_le fun k => iSup_le fun r => ?_
  rw [probMap_comp ν (measurable_symbolCoding hq) (measurable_symbolCoding r.property)]
  change ENNReal.ofReal (entropyRate (ν.map (symbolCoding (r.val ∘ q)))) ≤ 0
  rw [← hν]
  exact le_trans (le_iSup_of_le (⟨r.val ∘ q, r.property.comp hq⟩ :
      {r : D → Fin (k : ℕ) // Measurable r}) le_rfl)
    (le_iSup (fun j : ℕ+ => ⨆ t : {t : D → Fin (j : ℕ) // Measurable t},
      ENNReal.ofReal (entropyRate (ν.map (symbolCoding t.val)))) k)

private theorem stationary_of_sample {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : ProbabilityMeasure Ω} {T : Ω → Ω}
    (hT : MeasurePreserving T (P : Measure Ω) (P : Measure Ω)) {F : Ω → Path S}
    (hF : Measurable F) (he : F ∘ T =ᵐ[(P : Measure Ω)] shift ∘ F) :
    Stationary (P.map F) := by
  apply Subtype.ext
  change Measure.map shift ((P.map F : ProbabilityMeasure (Path S)) : Measure (Path S)) =
    ((P.map F : ProbabilityMeasure (Path S)) : Measure (Path S))
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map ShiftLimits.measurable_shift hF, Measure.map_congr he.symm,
    ← Measure.map_map hF hT.measurable, hT.map_eq]

theorem finiteEntropyIdentity : Specs.FiniteEntropyIdentity := by
  intro A E B _ _ _ _ _ _ _ μ K h b hb
  let P : Measure (Path (A × E)) := μ
  let M : ProbabilityMeasure (Sample μ) := completedLaw μ
  let Y := labels μ b
  let G : MeasurableSpace (Sample μ) := @observedField (Path (A × E)) B MeasurableSpace.pi _ P Y {i | i < 0}
  let _ : MeasurableSpace (Sample μ) := sampleSpace μ
  let y (x : Sample μ) := Y x 0
  let Past := {i : ℤ | i < 0}
  have hY : Measurable Y := measurable_labels μ b hb
  have hy : Measurable y := (measurable_pi_apply 0).comp hY
  have hGout : G ≤ outsideField μ Past := by
    apply completed_mono
    let R : (Past → E) → (Past → B) := fun z i => b (z i)
    have hR : Measurable R := measurable_pi_iff.mpr fun i => hb.comp (measurable_pi_apply i)
    rw [show (fun (x : Path (A × E)) (i : Past) => Y x i) =
      R ∘ (fun x (i : Past) => baseObservation x i) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hR.comap_le
  have hG : G ≤ sampleSpace μ := hGout.trans (outsideField_le μ Past)
  have hF := kernelField_le μ K h
  have hFG : fullField μ K ⊔ G ≤ sampleSpace μ := sup_le hF hG
  have hsmall := sitePosterior μ K b h hb 0 Past (by simp [Past]) le_rfl
    ((siteField_le μ K 0).trans le_sup_left)
  have hbig := sitePosterior μ K b h hb 0 Past (by simp [Past])
    ((siteField_le μ K 0).trans le_sup_left) (sup_le_sup_left hGout _)
  have hsame := entropy_eq_of_posterior hbig hsmall
  have hT := preserving_completion ((ShiftLimits.stationary_iff_measurePreserving μ).mp h.1)
  have hYS := stationary_of_sample (P := M) hT hY (Eventually.of_forall fun _ => rfl)
  let L : MeasurableSpace (Sample μ) := (ShiftLimits.PastRateSpec.pastField (A := B)).comap Y
  let _ : MeasurableSpace (Sample μ) := sampleSpace μ
  have hLG : L ≤ G := by
    have hraw : L = MeasurableSpace.comap (fun x (i : Past) => Y x i) inferInstance := by
      simp only [L, ShiftLimits.PastRateSpec.pastField, MeasurableSpace.pi,
        MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      rfl
    rw [hraw]
    exact fun _ hs => ⟨_, hs, Filter.EventuallyEq.rfl⟩
  have hrate : entropyRate (M.map Y) = ShiftLimits.EntropySpec.conditionalEntropyBits
      (sampleMeasure μ) L y :=
    (EntropyFacts.rateEqPast (M.map Y) hYS).trans
      (conditionalEntropy_pullback (preserving_probMap M hY) (G := ShiftLimits.PastRateSpec.pastField) (by
        exact iSup_le fun i => (measurable_pi_apply (i : ℤ)).comap_le) (measurable_pi_apply 0)).symm
  let q (κ : ProbabilityMeasure E) (a : B) := ((κ : Measure E) (b ⁻¹' {a})).toReal
  have hq : Measurable q := measurable_pi_iff.mpr fun a =>
    (measurable_probEval measurable_id (hb (measurableSet_singleton a))).ennreal_toReal
  let Kc (x : Sample μ) := K x
  let Z (x : Sample μ) := symbolCoding q (Kc x)
  have hK : Measurable Kc :=
    Measurable.mono (ma := fullField μ K) (ma' := sampleSpace μ)
      (f := Kc) (measurable_kernel P K) hF le_rfl
  have hZ : Measurable Z := (measurable_symbolCoding hq).comp hK
  have hJ : Stationary (M.map (fun x => pairPaths (Y x) (Z x))) := by
    apply stationary_of_sample (P := M) hT (measurable_pairPaths hY hZ)
    have he : ∀ᵐ x ∂sampleMeasure μ, K (shift x) = shift (K x) := h.2.2.2.1
    filter_upwards [he] with x hx
    change pairPaths (Y (shift x)) (symbolCoding q (K (shift x))) =
      shift (pairPaths (Y x) (symbolCoding q (K x)))
    rw [hx]
    rfl
  have hZ0 : processEntropy (M.map Z) = 0 := by
    change processEntropy (M.map (symbolCoding q ∘ Kc)) = 0
    rw [← probMap_comp M hK (measurable_symbolCoding hq)]
    exact zeroEntropy_symbolCoding _ hq (ConditionOnKernel.stationaryZero μ K h).2
  let F₀ : MeasurableSpace (Sample μ) := MeasurableSpace.comap (fun x => Z x 0) inferInstance
  let _ : MeasurableSpace (Sample μ) := sampleSpace μ
  have hF₀ : F₀ ≤ sampleSpace μ := ((measurable_pi_apply 0).comp hZ).comap_le
  have hF₀small : F₀ ≤ siteField μ K 0 := by
    have hk : Measurable[siteField μ K 0] (fun x : Sample μ => K x 0) := by
      refine (measurable_iff_comap_le.mpr le_rfl).mono ?_ le_rfl
      exact fun _ hs => ⟨_, hs, Filter.EventuallyEq.rfl⟩
    exact (hq.comp hk).comap_le
  have hp₀ : conditionalLaw (sampleMeasure μ) F₀ y =ᵐ[sampleMeasure μ]
      fun x a => (kernelMass μ K b x 0 a).toReal := by
    refine posterior_of_setLIntegral hF₀ hy (p := fun x a => kernelMass μ K b x 0 a) ?_ ?_
    · intro a
      have hZ₀ : Measurable[F₀] (fun x => Z x 0) := measurable_iff_comap_le.mpr le_rfl
      have hm : Measurable[F₀] (fun x => (Z x 0) a) := (measurable_pi_apply a).comp hZ₀
      have he : (fun x => kernelMass μ K b x 0 a) = fun x => ENNReal.ofReal ((Z x 0) a) := by
        funext x
        exact (ENNReal.ofReal_toReal (measure_ne_top (K x 0 : Measure E) _)).symm
      rw [he]
      exact hm.ennreal_ofReal
    · intro a s hs
      have hu := sitePosterior μ K b h hb 0 Past (by simp [Past]) le_rfl
        ((siteField_le μ K 0).trans le_sup_left)
      rw [← lintegral_congr_ae (ae_restrict_of_ae (hu.mono fun x hx =>
        show ENNReal.ofReal (conditionalLaw (sampleMeasure μ) (siteField μ K 0) y x a) =
          kernelMass μ K b x 0 a by
          rw [congrFun hx a]
          exact ENNReal.ofReal_toReal (measure_ne_top (K x 0 : Measure E) _)))]
      exact OrdinaryV89.conditionalLaw_setLIntegral (sampleMeasure μ)
        ((siteField_le μ K 0).trans hF) hy a (hF₀small s hs)
  have hupper := rateLeObserver M Y Z hY hZ hJ hZ0
  have hle₁ := EntropyFacts.conditioningDecreases (sampleMeasure μ) hLG hG hy
  have hle₂ := EntropyFacts.conditioningDecreases (sampleMeasure μ)
    (show G ≤ fullField μ K ⊔ G from le_sup_right) hFG hy
  have hlow := hsame.symm.le.trans (hle₂.trans (hle₁.trans_eq hrate.symm))
  have he₀ := le_antisymm (hupper.trans_eq (entropy_eq_of_posterior hp₀ hsmall)) hlow
  exact ⟨le_antisymm ((he₀.trans hsame.symm).le.trans hle₂) (hle₁.trans_eq hrate.symm),
    he₀, he₀.trans hsame.symm⟩

end
end ComplexShiftLimits.KernelEntropy
