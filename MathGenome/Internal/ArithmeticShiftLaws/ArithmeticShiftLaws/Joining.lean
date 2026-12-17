import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Joining
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory MeasurableSpace
open scoped ENNReal Topology

namespace ArithmeticShiftLaws.Joining

open JoiningSpecs
open ShiftLimits.ProcessSpec ShiftLimits.EntropySpec ShiftLimits.PastRateSpec

open private conditionalEntropy_pullback stationary_map preserving_probMap probMap_comp
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private entropyRate_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
open private translate measurePreserving_translate measurable_window
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private completionConditionalEntropy from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates

private abbrev firstPath {B A : Type*} (x : Path (B × A)) : Path B := fun i => (x i).1
private abbrev secondPath {B A : Type*} (x : Path (B × A)) : Path A := fun i => (x i).2

private theorem measurable_firstPath {B A : Type*} [MeasurableSpace B] [MeasurableSpace A] :
    Measurable (firstPath : Path (B × A) → Path B) :=
  ShiftLimits.measurable_symbolCoding measurable_fst

private theorem measurable_secondPath {B A : Type*} [MeasurableSpace B] [MeasurableSpace A] :
    Measurable (secondPath : Path (B × A) → Path A) :=
  ShiftLimits.measurable_symbolCoding measurable_snd

private theorem past_le {B : Type*} [MeasurableSpace B] :
    pastField (A := B) ≤ MeasurableSpace.pi :=
  iSup_le fun i => (measurable_pi_apply i.val).comap_le

private theorem observedPast_le {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    (k : ℤ) : observedPast (B := B) (A := A) k ≤ MeasurableSpace.pi :=
  iSup_le fun i => (measurable_firstPath.eval (a := i.val)).comap_le

private theorem background_le {B A : Type*} [MeasurableSpace B] [MeasurableSpace A] :
    backgroundField (B := B) (A := A) ≤ MeasurableSpace.pi :=
  measurable_secondPath.comap_le

private theorem past_first {B A : Type*} [MeasurableSpace B] :
    (pastField (A := B)).comap (firstPath : Path (B × A) → Path B) = observedPast 0 := by
  simp only [pastField, observedPast, MeasurableSpace.comap_iSup, comap_comp, Function.comp_def]

private theorem rate_pullback {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Finite B] (P : ProbabilityMeasure Ω)
    {f : Ω → Path B} (hf : Measurable f) (hs : Stationary (P.map f)) :
    conditionalEntropyBits (P : Measure Ω) (pastField.comap f) (fun x => f x 0) =
      entropyRate (P.map f) :=
  (conditionalEntropy_pullback (preserving_probMap P hf) past_le (measurable_pi_apply 0)).trans
    (EntropyRates.rateEqPast _ hs).symm

private theorem finite_background_bound {B A C : Type*} [MeasurableSpace B]
    [MeasurableSingletonClass B] [Finite B] [MeasurableSpace A] [MeasurableSpace C]
    [MeasurableSingletonClass C] [Finite C] (μ : ProcessLaw (B × A)) (hs : Stationary μ)
    (hz : processEntropy (secondProcessMarginal μ) = 0)
    {q : Path A → C} (hq : Measurable q) :
    entropyRate (firstProcessMarginal μ) ≤
      conditionalEntropyBits (μ : Measure (Path (B × A))) (observedPast 0 ⊔
        MeasurableSpace.comap (q ∘ secondPath) inferInstance) (fun x => (x 0).1) := by
  let Y : Path (B × A) → Path B := firstPath
  let V : Path (B × A) → Path A := secondPath
  let Z := pathCoding q ∘ V
  let W := fun x => pairPaths (Z x) (Y x)
  have hY : Measurable Y := measurable_firstPath
  have hV : Measurable V := measurable_secondPath
  have hZ : Measurable Z := (ShiftLimits.measurable_pathCoding hq).comp hV
  have hW : Measurable W := measurable_pi_iff.mpr fun i => (hZ.eval (a := i)).prodMk (hY.eval (a := i))
  have hcomm (x : Path A) : pathCoding q (shift x) = shift (pathCoding q x) := by
    funext i
    have he : (fun j => x (j + i + 1)) = (fun j => x (j + (i + 1))) := by
      funext j
      rw [add_assoc]
    exact congrArg q he
  have hVs : Stationary (μ.map V) := stationary_map hs hV (Eventually.of_forall fun _ => rfl)
  have hZs : Stationary (μ.map Z) :=
    stationary_map hs hZ (Eventually.of_forall fun x => hcomm (V x))
  have hWs : Stationary (μ.map W) := stationary_map hs hW (Eventually.of_forall fun x => by
    funext i
    exact Prod.ext (congrFun (hcomm (V x)) i) rfl)
  have hZzero : entropyRate (μ.map Z) = 0 := by
    have hbound := EntropyRates.factorRateLe (μ.map V) hVs (pathCoding q)
      (ShiftLimits.measurable_pathCoding hq) (Eventually.of_forall hcomm)
    change processEntropy ((μ.map V).map (pathCoding q)) ≤ processEntropy (μ.map V) at hbound
    rw [show processEntropy (μ.map V) = 0 from hz, probMap_comp _ hV
      (ShiftLimits.measurable_pathCoding hq), ShiftLimits.processEntropyFinite] at hbound
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hbound bot_le)) (entropyRate_nonneg _)
  let G := pastField.comap W
  let _ : MeasurableSpace (Path (B × A)) := MeasurableSpace.pi
  have hG : G ≤ MeasurableSpace.pi := (MeasurableSpace.comap_mono past_le).trans hW.comap_le
  have hZG : pastField.comap Z ≤ G := by
    dsimp only [G]
    simp only [pastField, MeasurableSpace.comap_iSup, comap_comp]
    refine iSup_le fun i => le_iSup_of_le i ?_
    change MeasurableSpace.comap (Prod.fst ∘ (fun x => W x i)) (inferInstance : MeasurableSpace C) ≤ _
    rw [← comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hYG : observedPast 0 ≤ G := by
    dsimp only [G]
    simp only [observedPast, pastField, MeasurableSpace.comap_iSup, comap_comp]
    refine iSup_le fun i => le_iSup_of_le i ?_
    change MeasurableSpace.comap (Prod.snd ∘ (fun x => W x i)) (inferInstance : MeasurableSpace B) ≤ _
    rw [← comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hZcond : conditionalEntropyBits (μ : Measure (Path (B × A))) G (fun x => Z x 0) = 0 := by
    apply le_antisymm _ (ComplexShiftLimits.EntropyFacts.conditionalRangeBound _ hG
      (hZ.eval (a := 0))).1
    calc
      _ ≤ conditionalEntropyBits (μ : Measure (Path (B × A))) (pastField.comap Z) (fun x => Z x 0) :=
        ShiftLimits.conditionalEntropyDecreases _ hZG hG (hZ.eval (a := 0))
      _ = 0 := (rate_pullback μ hZ hZs).trans hZzero
  have hlabel : (fun x => Z x 0) = q ∘ secondPath := by
    funext x
    change q (fun j => (x (j + 0)).2) = q (fun j => (x j).2)
    simp
  have hchain := ShiftLimits.conditionalEntropyChainRule (μ : Measure (Path (B × A))) hG
    (hZ.eval (a := 0)) (hY.eval (a := 0))
  rw [hZcond, zero_add] at hchain
  have hw := rate_pullback μ hW hWs
  change conditionalEntropyBits (μ : Measure (Path (B × A))) G (fun x => (Z x 0, Y x 0)) =
    entropyRate (μ.map W) at hw
  have hr : entropyRate (firstProcessMarginal μ) ≤ entropyRate (μ.map W) := by
    have h := ShiftLimits.entropyRateSymbolCodingLe (μ.map W) (Q := Prod.snd) measurable_snd
    rw [probMap_comp _ hW (ShiftLimits.measurable_symbolCoding measurable_snd)] at h
    exact h
  rw [← hw, hchain, hlabel] at hr
  exact hr.trans (ShiftLimits.conditionalEntropyDecreases _ (sup_le_sup hYG le_rfl)
    (sup_le hG (hq.comp hV).comap_le) (hY.eval (a := 0)))


private noncomputable def backgroundTest {A : Type*} [MeasurableSpace A]
    [CountablyGenerated A] (n : ℕ) (x : Path A) : Fin n → Bool :=
  fun i =>
    let k := (Encodable.decode (α := ℤ × ℕ) i.val).getD (0, 0)
    mapNatBool A (x k.1) k.2

private theorem measurable_backgroundTest {A : Type*} [MeasurableSpace A]
    [CountablyGenerated A] (n : ℕ) : Measurable (backgroundTest (A := A) n) :=
  measurable_pi_iff.mpr fun _ => ((measurable_mapNatBool (α := A)).eval).comp (measurable_pi_apply _)

private theorem testFields_generate {A : Type*} [m : MeasurableSpace A] [CountablyGenerated A] :
    (⨆ n, MeasurableSpace.comap (backgroundTest (A := A) n) inferInstance) =
      MeasurableSpace.pi := by
  refine le_antisymm (iSup_le fun n => (measurable_backgroundTest n).comap_le) ?_
  change (⨆ i : ℤ, m.comap (fun x : Path A => x i)) ≤ _
  refine iSup_le fun i => ?_
  conv_lhs => rw [← generateFrom_natGeneratingSequence A, comap_generateFrom]
  apply generateFrom_le
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  let t := Encodable.encode (i, k)
  let j : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  have hm : MeasurableSet[MeasurableSpace.comap (backgroundTest (A := A) (t + 1)) inferInstance]
      ((backgroundTest (A := A) (t + 1)) ⁻¹' ((fun b : Fin (t + 1) → Bool => b j) ⁻¹' {true})) :=
    ⟨_, (measurable_pi_apply j) (measurableSet_singleton true), rfl⟩
  have he : (backgroundTest (A := A) (t + 1)) ⁻¹'
      ((fun b : Fin (t + 1) → Bool => b j) ⁻¹' {true}) =
      (fun x : Path A => x i) ⁻¹' natGeneratingSequence A k := by
    ext x
    change (mapNatBool A (x ((Encodable.decode (α := ℤ × ℕ) t).getD (0, 0)).1)
      ((Encodable.decode (α := ℤ × ℕ) t).getD (0, 0)).2 = true) ↔
        x i ∈ natGeneratingSequence A k
    rw [show Encodable.decode (α := ℤ × ℕ) t = some (i, k) from Encodable.encodek (i, k)]
    simp [mapNatBool]
  rw [he] at hm
  exact (le_iSup (fun n => MeasurableSpace.comap (backgroundTest (A := A) n) inferInstance)
    (t + 1)) _ hm

theorem rateGivenBackground : RateGivenBackground := by
  intro B A _ _ _ _ _ μ hs hz
  let P : Measure (Path (B × A)) := μ
  let V : Path (B × A) → Path A := secondPath
  let Y : Path (B × A) → Path B := firstPath
  let X : Path (B × A) → B := fun x => Y x 0
  have hX : Measurable X := measurable_firstPath.eval
  have hV : Measurable V := measurable_secondPath
  let G (n : ℕ) := observedPast 0 ⊔ MeasurableSpace.comap (backgroundTest n ∘ V) inferInstance
  have hG (n : ℕ) : G n ≤ MeasurableSpace.pi :=
    sup_le (observedPast_le 0) ((measurable_backgroundTest n).comp hV).comap_le
  have hmono : Monotone G := by
    intro n r hnr
    apply sup_le_sup_left
    let f (w : Fin r → Bool) (i : Fin n) := w (Fin.castLE hnr i)
    have hf : Measurable f := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    rw [show backgroundTest n ∘ V = f ∘ (backgroundTest r ∘ V) from rfl, ← comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  have hjoin : (⨆ n, G n) = observedPast 0 ⊔ backgroundField := by
    simp only [G, ← comap_comp, ← sup_iSup, ← MeasurableSpace.comap_iSup,
      testFields_generate, backgroundField, V]
  apply le_antisymm
  · have hY : Measurable Y := measurable_firstPath
    have hYr := rate_pullback μ hY (stationary_map hs hY (Eventually.of_forall fun _ => rfl))
    change conditionalEntropyBits P (pastField.comap firstPath) X =
      entropyRate (firstProcessMarginal μ) at hYr
    rw [past_first] at hYr
    exact (ShiftLimits.conditionalEntropyDecreases P le_sup_left
      (sup_le (observedPast_le 0) background_le) hX).trans hYr.le
  · have ht := ComplexShiftLimits.EntropyFacts.increasingLimit P hX G hG hmono
    rw [hjoin] at ht
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    exact Eventually.of_forall fun n => finite_background_bound μ hs hz (measurable_backgroundTest n)


private theorem translate_background {B A : Type*} [MeasurableSpace A] (k : ℤ) :
    backgroundField.comap (translate k : Path (B × A) → Path (B × A)) = backgroundField := by
  simp only [backgroundField, comap_process_pi, MeasurableSpace.comap_iSup, comap_comp,
    Function.comp_def, translate]
  apply le_antisymm
  · exact iSup_le fun i => le_iSup_of_le (i + k) le_rfl
  · refine iSup_le fun i => le_iSup_of_le (i - k) ?_
    rw [sub_add_cancel]

private theorem translate_past {B A : Type*} [MeasurableSpace B] (k : ℤ) :
    (observedPast 0).comap (translate k : Path (B × A) → Path (B × A)) = observedPast k := by
  simp only [observedPast, MeasurableSpace.comap_iSup, comap_comp, Function.comp_def, translate]
  apply le_antisymm
  · refine iSup_le fun i => le_iSup_of_le ⟨i.val + k, ?_⟩ le_rfl
    have := i.property
    omega
  · refine iSup_le fun i => le_iSup_of_le ⟨i.val - k, ?_⟩ ?_
    · have := i.property
      omega
    · simp

private theorem rate_at {B A : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace A] [CountablyGenerated A] (μ : ProcessLaw (B × A)) (hs : Stationary μ)
    (hz : processEntropy (secondProcessMarginal μ) = 0) (k : ℤ) :
    conditionalEntropyBits (μ : Measure (Path (B × A))) (observedPast k ⊔ backgroundField)
      (fun x => (x k).1) = entropyRate (firstProcessMarginal μ) := by
  have he := conditionalEntropy_pullback (measurePreserving_translate μ hs k)
    (sup_le (observedPast_le 0) background_le) (measurable_firstPath (B := B) (A := A)).eval
    (G := observedPast 0 ⊔ backgroundField) (X := fun x => (x 0).1)
  rw [MeasurableSpace.comap_sup, translate_past, translate_background] at he
  simpa only [Function.comp_def, translate, zero_add] using
    he.trans (rateGivenBackground μ hs hz)

theorem blockGivenBackground : BlockGivenBackground := by
  intro B A _ _ _ _ _ μ hs hz l
  let P : Measure (Path (B × A)) := μ
  let W (n : ℕ) := (window 1 n) ∘ (firstPath : Path (B × A) → Path B)
  have hW (n : ℕ) : Measurable (W n) := (measurable_window 1 n).comp measurable_firstPath
  change (l : ℝ) * entropyRate (firstProcessMarginal μ) ≤
    conditionalEntropyBits P backgroundField (W l)
  induction l with
  | zero =>
      simpa using (ComplexShiftLimits.EntropyFacts.conditionalRangeBound P background_le (hW 0)).1
  | succ n ih =>
      let k : ℤ := 1 + (n : ℤ)
      let X : Path (B × A) → B := fun x => (x k).1
      have hX : Measurable X := measurable_firstPath.eval
      let f (w : Fin (n + 1) → B) := (fun i : Fin n => w i.castSucc, w (Fin.last n))
      have hf : Function.Injective f := by
        intro u v h
        funext i
        refine Fin.lastCases (congrArg Prod.snd h) (fun j => congrFun (congrArg Prod.fst h) j) i
      have hsplit : f ∘ W (n + 1) = fun x => (W n x, X x) := rfl
      have hchain := ShiftLimits.conditionalEntropyChainRule P background_le (hW n) hX
      rw [← hsplit, ShiftLimits.conditionalEntropyLossless P background_le (hW (n + 1)) hf.injOn]
        at hchain
      have hfield : MeasurableSpace.comap (W n) inferInstance ≤ observedPast k := by
        simp only [W, Function.comp_def, window, comap_process_pi]
        refine iSup_le fun i => le_iSup_of_le ⟨1 + (i.val : ℤ), ?_⟩ le_rfl
        have := i.isLt
        dsimp [k]
        omega
      have hlower := ShiftLimits.conditionalEntropyDecreases P
        (show backgroundField ⊔ MeasurableSpace.comap (W n) inferInstance ≤
          observedPast k ⊔ backgroundField from sup_le le_sup_right (hfield.trans le_sup_left))
        (sup_le (observedPast_le k) background_le) hX
      rw [rate_at μ hs hz k] at hlower
      rw [hchain, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih hlower

theorem completedJoining : CompletedJoining := by
  intro B A _ _ _ _ _ μ hs hz
  change _ ∧ _
  constructor
  · exact (completionConditionalEntropy (μ : Measure (Path (B × A)))
      (sup_le (observedPast_le 0) background_le) (fun x => (x 0).1)
      (measurable_firstPath.eval (a := 0))).symm.trans (rateGivenBackground μ hs hz)
  · intro l
    exact (blockGivenBackground μ hs hz l).trans_eq
      (completionConditionalEntropy (μ : Measure (Path (B × A))) background_le
        (fun x => window 1 l (firstPath x)) ((measurable_window 1 l).comp measurable_firstPath))

end ArithmeticShiftLaws.Joining
