import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PartitionApprox
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.CodingError
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.ShiftEntropy
import Mathlib.Algebra.Ring.Periodic

import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.CodingError
open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace ShiftLimits

open ShiftEntropySpec

open private letterEntropy_map letterEntropy_comp_le letterEntropy_pair_le translate
  measurePreserving_translate blockEntropy blockEntropy_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private theorem probabilityMap_comp {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem probabilityMap_congr {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (μ : ProbabilityMeasure A) {f g : A → B}
    (h : f =ᵐ[(μ : Measure A)] g) : μ.map f = μ.map g :=
  Subtype.ext (Measure.map_congr h)

private theorem entropyRate_nonneg {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (ν : ProcessLaw A) : 0 ≤ entropyRate ν :=
  le_ciInf fun _ => div_nonneg (blockEntropy_nonneg ν _) (Nat.cast_nonneg _)

private theorem finiteRate_le_processEntropy {E A : Type*}
    [MeasurableSpace E] [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw E) {Q : E → A} (hQ : Measurable Q) :
    ENNReal.ofReal (entropyRate (μ.map (symbolCoding Q))) ≤ processEntropy μ := by
  obtain ⟨b, R, hR, hRi⟩ := finiteRangeSymbolCoding (A := A) (s := Set.univ) Set.finite_univ
  rw [← processEntropyFinite, processEntropyFiniteRange (μ.map (symbolCoding Q))
    Set.univ R hR hRi (Filter.Eventually.of_forall fun _ _ => Set.mem_univ _)]
  rw [probabilityMap_comp μ (measurable_symbolCoding hQ) (measurable_symbolCoding hR)]
  exact le_iSup_of_le b (le_iSup_of_le ⟨R ∘ Q, hR.comp hQ⟩ le_rfl)

private theorem rate_le_of_small_coding_error
    {E : Type*} [MeasurableSpace E] {b : ℕ} (μ : ProcessLaw E) (hμ : Stationary μ)
    (coding : CodingErrorSpec.rateCodingErrorStatement.{0}) (P : Path E → Fin b)
    (hP : Measurable P) (C : ℝ≥0∞)
    (approx : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : Path E → Fin b, Measurable R ∧
      (μ : Measure (Path E)) {x | R x ≠ P x} < ε ∧
      ENNReal.ofReal (entropyRate (μ.map (pathCoding R))) ≤ C) :
    ENNReal.ofReal (entropyRate (μ.map (pathCoding P))) ≤ C := by
  let cost (t : ℝ) := binaryEntropy t + t * (Real.log (Nat.card (Fin b)) / Real.log 2)
  have hc : Continuous cost := by
    unfold cost binaryEntropy EntropySpec.binaryEntropy
    fun_prop
  have hzero : cost 0 = 0 := by simp [cost, binaryEntropy, EntropySpec.binaryEntropy]
  by_cases hC : C = ∞
  · simp [hC]
  suffices h : entropyRate (μ.map (pathCoding P)) ≤ C.toReal by
    simpa [ENNReal.ofReal_toReal hC] using ENNReal.ofReal_le_ofReal h
  by_contra! h
  let d := entropyRate (μ.map (pathCoding P)) - C.toReal
  have hd : 0 < d := sub_pos.mpr h
  have hc' : Tendsto cost (𝓝 0) (𝓝 (0 : ℝ)) := by
    have ht : Tendsto cost (𝓝 0) (𝓝 (cost 0)) := hc.continuousAt
    rwa [hzero] at ht
  obtain ⟨ε, hε, hcost⟩ := Metric.eventually_nhds_iff.mp (hc'.eventually (gt_mem_nhds hd))
  obtain ⟨R, hR, herror, hrate⟩ := approx (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  let Ppair (x : Path E) := (P x, R x)
  let ν := μ.map (pathCoding Ppair)
  have hpair : Measurable Ppair := hP.prodMk hR
  have hν : Stationary ν := stationary_pathCoding hμ hpair
  have hf : firstProcessMarginal ν = μ.map (pathCoding P) :=
    probabilityMap_comp μ (measurable_pathCoding hpair)
      (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i))
  have hs : secondProcessMarginal ν = μ.map (pathCoding R) :=
    probabilityMap_comp μ (measurable_pathCoding hpair)
      (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))
  let err := (μ : Measure (Path E)) {x | R x ≠ P x}
  have herr : err ≠ ∞ := measure_ne_top _ _
  have hdis : CodingErrorSpec.disagreementProbability (ν : Measure (Path (Fin b × Fin b)))
      (fun x => (x 0).1) (fun x => (x 0).2) = err.toReal := by
    unfold CodingErrorSpec.disagreementProbability
    have hm : MeasurableSet {x : Path (Fin b × Fin b) | (x 0).1 ≠ (x 0).2} :=
      (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply (0 : ℤ)))
        (measurable_snd.comp (measurable_pi_apply (0 : ℤ)))).compl
    change ((μ.map (pathCoding Ppair) : Measure (Path (Fin b × Fin b))) {x | (x 0).1 ≠ (x 0).2}).toReal = _
    rw [ProbabilityMeasure.map_apply' μ (measurable_pathCoding hpair).aemeasurable hm]
    have hevent : pathCoding Ppair ⁻¹' {x : Path (Fin b × Fin b) | (x 0).1 ≠ (x 0).2} =
        {x : Path E | R x ≠ P x} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, pathCoding, EntropySpec.pathCoding,
        Ppair, add_zero, ne_comm]
    rw [hevent]
  have hsmall : dist err.toReal 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_lt_toReal herr ENNReal.ofReal_ne_top).2 herror |>.trans_le
      (by rw [ENNReal.toReal_ofReal hε.le])
  have hr := ENNReal.toReal_mono hC hrate
  rw [ENNReal.toReal_ofReal (entropyRate_nonneg _)] at hr
  have hbound := (show CodingErrorSpec.RateBound (A := Fin b) cost from coding) ν hν
  rw [show ProcessSpec.firstProcessMarginal ν = _ from hf,
    show ProcessSpec.secondProcessMarginal ν = _ from hs, hdis] at hbound
  change |entropyRate (μ.map (pathCoding P)) - entropyRate (μ.map (pathCoding R))| ≤ cost err.toReal
    at hbound
  have := hcost hsmall
  dsimp [d] at this
  linarith [le_trans (le_abs_self _) hbound]

private theorem processEntropy_le_shiftEntropy {E : Type*} [MeasurableSpace E]
    (μ : ProcessLaw E) : processEntropy μ ≤ shiftEntropy μ := by
  refine iSup₂_le fun b Q => ?_
  refine le_iSup_of_le b (le_iSup_of_le ⟨fun x => Q.val (x 0),
    Q.property.comp (measurable_pi_apply 0)⟩ ?_)
  change ENNReal.ofReal (entropyRate (μ.map (symbolCoding Q.val))) ≤
    ENNReal.ofReal (entropyRate (μ.map (pathCoding (fun x => Q.val (x 0)))))
  rw [pathCoding_eval_zero]

private theorem pathRate_le_of_window {E A B : Type*}
    [MeasurableSpace E] [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw E) (hμ : Stationary μ) {Q : E → A} (hQ : Measurable Q)
    (a : ℤ) (k : ℕ+) (D : (Fin (k : ℕ) → A) → B) :
    entropyRate (μ.map (pathCoding (fun x => D (window a (k : ℕ) (symbolCoding Q x))))) ≤
      entropyRate (μ.map (symbolCoding Q)) := by
  let ν := μ.map (symbolCoding Q)
  let W := pathCoding (window (A := A) a (k : ℕ))
  have hW : Measurable W := measurable_pathCoding
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (a + (i : ℕ)))
  have heq : (ν.map W).map (symbolCoding D) =
      μ.map (pathCoding (fun x => D (window a (k : ℕ) (symbolCoding Q x)))) := by
    rw [probabilityMap_comp ν hW (measurable_symbolCoding (measurable_of_finite D)),
      probabilityMap_comp μ (measurable_symbolCoding hQ)
        ((measurable_symbolCoding (measurable_of_finite D)).comp hW)]
    rfl
  rw [← heq]
  exact (entropyRateSymbolCodingLe (ν.map W) D (measurable_of_finite D)).trans_eq
    (entropyRateWindow ν (stationary_symbolCoding hμ hQ) a k)

theorem shiftEntropyEqProcessEntropy_conditional.{u}
    (coding : CodingErrorSpec.rateCodingErrorStatement.{0}) : shiftEntropyEqProcessEntropyStatement.{u} := by
  intro E _ μ hμ
  refine le_antisymm (iSup₂_le fun b P => ?_) (processEntropy_le_shiftEntropy μ)
  refine rate_le_of_small_coding_error μ hμ coding P.val P.property _ fun ε hε => ?_
  let _ : NeZero (b : ℕ) := ⟨b.ne_zero⟩
  obtain ⟨H, n, q, decode, hq, herror⟩ := finiteCodingApproximation μ P.val P.property hε
  let N : ℕ := H.sup Int.natAbs
  let k : ℕ+ := ⟨2 * N + 1, by omega⟩
  let slot (i : H) : Fin (k : ℕ) :=
    ⟨(i.val + (N : ℤ)).toNat, by
      have hi : i.val.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) i.property
      change (i.val + (N : ℤ)).toNat < 2 * N + 1
      omega⟩
  let Q (x : E) := fun i : H => q i x
  have hQ : Measurable Q := measurable_pi_iff.mpr hq
  let D (w : Fin (k : ℕ) → H → Fin n → Bool) := decode (fun i => w (slot i) i)
  let R (x : Path E) := D (window (-(N : ℤ)) (k : ℕ) (symbolCoding Q x))
  have hw : Measurable (window (A := H → Fin n → Bool) (-(N : ℤ)) (k : ℕ)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (-(N : ℤ) + (i : ℕ))
  have hR : Measurable R := (measurable_of_finite D).comp (hw.comp (measurable_symbolCoding hQ))
  refine ⟨R, hR, ?_, (ENNReal.ofReal_le_ofReal
    (pathRate_le_of_window μ hμ hQ (-(N : ℤ)) k D)).trans (finiteRate_le_processEntropy μ hQ)⟩
  convert herror using 3
  ext x
  have hslot (i : H) : -(N : ℤ) + ((slot i : ℕ) : ℤ) = i.val := by
    have hi : i.val.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) i.property
    change -(N : ℤ) + ((i.val + (N : ℤ)).toNat : ℤ) = i.val
    omega
  simp only [R, D, window, PastRateSpec.window, hslot]
  rfl

theorem shiftEntropyFinite_conditional.{u}
    (coding : CodingErrorSpec.rateCodingErrorStatement.{0}) : shiftEntropyFiniteStatement.{u} := by
  intro E _ _ _ μ hμ
  exact (shiftEntropyEqProcessEntropy_conditional coding μ hμ).trans (processEntropyFinite μ)

theorem processEntropyFinePartitionsZero_conditional.{u}
    (coding : CodingErrorSpec.rateCodingErrorStatement.{0}) : processEntropyFinePartitionsZeroStatement.{u} := by
  intro K _ _ _ _ μ hμ hfine
  refine le_antisymm (iSup₂_le fun b Q => ?_) zero_le
  change ENNReal.ofReal (entropyRate (μ.map (symbolCoding Q.val))) ≤ 0
  rw [← pathCoding_eval_zero]
  refine rate_le_of_small_coding_error μ hμ coding (fun x => Q.val (x 0))
    (Q.property.comp (measurable_pi_apply 0)) 0 fun ε hε => ?_
  let _ : NeZero (b : ℕ) := ⟨b.ne_zero⟩
  obtain ⟨δ, hδ, hrel⟩ := relabelFinePartition (marginal 0 μ) Q.val Q.property hε
  obtain ⟨n, q, hq, _, hmesh, hrate⟩ := hfine δ hδ
  obtain ⟨r, hr⟩ := hrel q hq hmesh
  have hrmeas : Measurable r := measurable_of_finite _
  refine ⟨fun x => r (q (x 0)), (hrmeas.comp hq).comp (measurable_pi_apply 0), ?_, ?_⟩
  · rwa [show (μ : Measure (Path K)) {x | r (q (x 0)) ≠ Q.val (x 0)} =
        (marginal 0 μ : Measure K) {x | r (q x) ≠ Q.val x} from
        (ProbabilityMeasure.map_apply' μ (measurable_pi_apply 0).aemeasurable
          (measurableSet_eq_fun (hrmeas.comp hq) Q.property).compl).symm]
  · rw [pathCoding_eval_zero (fun x => r (q x)), show symbolCoding (fun x => r (q x)) =
      symbolCoding r ∘ symbolCoding q from rfl,
      ← probabilityMap_comp μ (measurable_symbolCoding hq) (measurable_symbolCoding hrmeas)]
    have := (entropyRateSymbolCodingLe (μ.map (symbolCoding q)) r hrmeas).trans_eq hrate
    simpa using ENNReal.ofReal_le_ofReal this

theorem processEntropyFactorLe_conditional.{u, v}
    (coding : CodingErrorSpec.rateCodingErrorStatement.{0}) : processEntropyFactorLeStatement.{u, v} := by
  intro E F _ _ μ hμ f hf hequiv
  have he : ∀ᵐ x ∂(μ : Measure (Path E)), ∀ j : ℤ,
      f (translate (j + 1) x) = shift (f (translate j x)) := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [(measurePreserving_translate μ hμ j).quasiMeasurePreserving.ae hequiv]
      with x hx
    have hj : shift (translate j x) = translate (j + 1) x := by
      funext i
      change x (i + 1 + j) = x (i + (j + 1))
      rw [add_assoc, add_comm (1 : ℤ) j]
    simpa only [hj] using hx
  have ht : ∀ᵐ x ∂(μ : Measure (Path E)), ∀ i : ℤ, f (translate i x) = translate i (f x) := by
    filter_upwards [he] with x hx i
    have step (j : ℤ) : shift (translate j (f x)) = translate (j + 1) (f x) := by
      funext a
      change f x (a + 1 + j) = f x (a + (j + 1))
      rw [add_assoc, add_comm (1 : ℤ) j]
    induction i using Int.inductionOn' (b := 0) with
    | zero =>
      change f (fun i => x (i + 0)) = fun i => f x (i + 0)
      simp only [add_zero]
    | succ j _ ih => rw [hx, ih, step]
    | pred j _ ih =>
        have h := hx (j - 1)
        rw [sub_add_cancel, ih] at h
        have hj := step (j - 1)
        rw [sub_add_cancel] at hj
        rw [← hj] at h
        funext a
        exact congrFun h.symm (a - 1) |> fun e => by
          simpa only [ProcessSpec.shift, sub_add_cancel] using e
  refine iSup₂_le fun b Q => ?_
  let P (x : Path E) := Q.val (f x 0)
  have hP : Measurable P := Q.property.comp ((measurable_pi_apply 0).comp hf)
  change ENNReal.ofReal (entropyRate ((μ.map f).map (symbolCoding Q.val))) ≤ processEntropy μ
  rw [probabilityMap_comp μ hf (measurable_symbolCoding Q.property),
    probabilityMap_congr μ (g := pathCoding P) ?_,
    show processEntropy μ = shiftEntropy μ from
      (shiftEntropyEqProcessEntropy_conditional coding μ hμ).symm]
  · exact le_iSup_of_le b (le_iSup_of_le ⟨P, hP⟩ le_rfl)
  · filter_upwards [ht] with x hx
    funext i
    change Q.val (f x i) = Q.val (f (translate i x) 0)
    rw [hx i]
    simp [translate]

private theorem letterEntropy_ae_eq {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] {μ : Measure Ω} {X Y : Ω → A}
    (h : X =ᵐ[μ] Y) (hX : Measurable X) (hY : Measurable Y) :
    letterEntropyBits μ X = letterEntropyBits μ Y := by
  have hlaw : OrdinaryV89.ApEntropyDefsSpec.letterLaw μ X =
      OrdinaryV89.ApEntropyDefsSpec.letterLaw μ Y := by
    funext a
    unfold OrdinaryV89.ApEntropyDefsSpec.letterLaw
    rw [← Measure.map_apply hX (measurableSet_singleton a),
      ← Measure.map_apply hY (measurableSet_singleton a), Measure.map_congr h]
  exact congrArg (fun p => OrdinaryV89.ApEntropyDefsSpec.entropyReal p / Real.log 2) hlaw

theorem processEntropyPeriodic_conditional.{u} : processEntropyPeriodicStatement.{u} := by
  intro E _ μ hμ p hper
  refine le_antisymm (iSup₂_le fun b Q => ?_) zero_le
  let ν := μ.map (symbolCoding Q.val)
  have hν : Stationary ν := stationary_symbolCoding hμ Q.property
  have hp : ∀ᵐ x ∂(ν : Measure (Path (Fin (b : ℕ)))), Function.Periodic x ((p : ℕ) : ℤ) := by
    refine (ae_map_iff (measurable_symbolCoding Q.property).aemeasurable ?_).2 ?_
    · rw [show {x : Path (Fin (b : ℕ)) | Function.Periodic x ((p : ℕ) : ℤ)} =
          ⋂ i : ℤ, {x : Path (Fin (b : ℕ)) | x (i + (p : ℕ)) = x i} by
          ext x
          simp [Function.Periodic]]
      exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun (measurable_pi_apply (i + (p : ℕ))) (measurable_pi_apply i)
    · filter_upwards [hper] with x hx i
      exact congrArg Q.val (hx i)
  change ENNReal.ofReal (entropyRate ν) ≤ 0
  suffices h : entropyRate ν ≤ 0 by simpa using ENNReal.ofReal_le_ofReal h
  let H (n : ℕ) := letterEntropyBits (ν : Measure (Path (Fin (b : ℕ)))) (word n)
  refine le_of_tendsto_of_tendsto (entropyRateTendsto ν hν)
    (tendsto_const_div_atTop_nhds_zero_nat (H (p : ℕ))) (Eventually.of_forall fun n => ?_)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  let D (w : Fin (p : ℕ) → Fin (b : ℕ)) (i : Fin n) :=
    w ⟨(i : ℕ) % (p : ℕ), Nat.mod_lt _ p.pos⟩
  have hD : Measurable (D ∘ word (p : ℕ)) :=
    (measurable_of_finite D).comp (measurable_word _)
  have hword : (word n : Path (Fin (b : ℕ)) → _) =ᵐ[(ν : Measure _)] D ∘ word (p : ℕ) := by
    filter_upwards [hp] with x hx
    funext i
    change x (i : ℕ) = x (((i : ℕ) % (p : ℕ) : ℕ) : ℤ)
    rw [Int.natCast_mod]
    let a : ℤ := i.val
    let t : ℤ := (p : ℕ)
    change x a = x (a % t)
    have hi := hx.sub_zsmul_eq (x := a) (a / t)
    change x (a - (a / t) • t) = x a at hi
    rw [zsmul_eq_mul] at hi
    have hm : a % t = a - a / t * t := eq_sub_of_add_eq (Int.emod_add_ediv_mul a t)
    rw [hm]
    exact hi.symm
  exact (letterEntropy_ae_eq hword (measurable_word n) hD).trans_le
    (letterEntropy_comp_le _ (measurable_word _) D)

private theorem letterEntropy_finset_le {Ω ι B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProbabilityMeasure Ω) (X : ι → Ω → B) (hX : ∀ i, Measurable (X i))
    (H : Finset ι) :
    letterEntropyBits (μ : Measure Ω) (fun x (i : H) => X i x) ≤
      ∑ i ∈ H, letterEntropyBits (μ : Measure Ω) (X i) := by
  classical
  induction H using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      have hm : Measurable (fun x (i : (∅ : Finset ι)) => X i x) :=
        measurable_pi_iff.mpr fun i => hX i
      have h := (letterEntropyRangeBound (μ : Measure Ω) hm).2
      have hcard : (Set.range (fun x (i : (∅ : Finset ι)) => X i x)).ncard ≤ 1 :=
        Set.ncard_le_one_of_subsingleton _
      have hz : Real.log (((Set.range (fun x (i : (∅ : Finset ι)) => X i x)).ncard : ℕ) : ℝ) = 0 := by
        have : (Set.range (fun x (i : (∅ : Finset ι)) => X i x)).ncard = 0 ∨
            (Set.range (fun x (i : (∅ : Finset ι)) => X i x)).ncard = 1 := by omega
        rcases this with h0 | h1
        · simp [h0]
        · simp [h1]
      rwa [hz, zero_div] at h
  | @insert a H ha ih =>
      let Y (x : Ω) := fun i : H => X i x
      have hY : Measurable Y := measurable_pi_iff.mpr fun i => hX i
      let unpack (v : B × (H → B)) (i : (insert a H : Finset ι)) :=
        if hi : i.val = a then v.1 else v.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hi⟩
      have he : (fun x (i : (insert a H : Finset ι)) => X i x) =
          unpack ∘ (fun x => (X a x, Y x)) := by
        funext x i
        by_cases hi : i.val = a <;> simp [unpack, Y, hi]
      rw [he, Finset.sum_insert ha]
      exact (letterEntropy_comp_le _ ((hX a).prodMk hY) unpack).trans
        ((letterEntropy_pair_le _ (hX a) hY).trans (add_le_add_right ih _))

private theorem stationary_component {ι : Type*} {E : ι → Type*} [∀ a, MeasurableSpace (E a)]
    (μ : JointLaw E) (hμ : Stationary μ) (i : ι) : Stationary (processMarginal (E := E) i μ) := by
  let f := componentPath (E := E) i
  have hm : Measurable f := measurable_componentPath i
  change (μ.map f).map shift = μ.map f
  rw [probabilityMap_comp μ hm measurable_shift]
  have h := congrArg (fun ν : JointLaw E => ν.map f) hμ
  rw [probabilityMap_comp μ measurable_shift hm] at h
  exact h

private theorem rate_joint_coding_le {ι A : Type*} {E : ι → Type*} [∀ a, MeasurableSpace (E a)]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : JointLaw E) (hμ : Stationary μ) (H : Finset ι)
    (q : ∀ i : H, E i → A) (hq : ∀ i, Measurable (q i)) :
    entropyRate (μ.map (symbolCoding (fun x (i : H) => q i (x i)))) ≤
      ∑ i : H, entropyRate ((processMarginal (E := E) i.val μ).map (symbolCoding (q i))) := by
  let Q (x : ∀ i, E i) := fun i : H => q i (x i)
  have hQ : Measurable Q := measurable_pi_iff.mpr fun i => (hq i).comp (measurable_pi_apply i.val)
  let ν := μ.map (symbolCoding Q)
  let νi (i : H) := (processMarginal (E := E) i.val μ).map (symbolCoding (q i))
  have hνi (i : H) : Stationary (νi i) := stationary_symbolCoding (stationary_component μ hμ i.val) (hq i)
  change entropyRate ν ≤ ∑ i : H, entropyRate (νi i)
  refine le_of_tendsto_of_tendsto (entropyRateTendsto ν (stationary_symbolCoding hμ hQ))
    (tendsto_finsetSum Finset.univ (fun i _ => entropyRateTendsto (νi i) (hνi i)))
    (Eventually.of_forall fun n => ?_)
  change blockEntropy ν n / n ≤ ∑ i : H, blockEntropy (νi i) n / n
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let X (i : H) (x : JointPath E) := fun j : Fin n => q i (x (j : ℕ) i)
  have hX (i : H) : Measurable (X i) := measurable_pi_iff.mpr fun j =>
    (hq i).comp ((measurable_pi_apply i.val).comp (measurable_pi_apply ((j : ℕ) : ℤ)))
  let W (x : JointPath E) := fun i : H => X i x
  have hW : Measurable W := measurable_pi_iff.mpr hX
  let D (w : H → Fin n → A) (j : Fin n) (i : H) := w i j
  have hνMap : MeasurePreserving (symbolCoding Q) (μ : Measure (JointPath E)) (ν : Measure _) :=
    ⟨measurable_symbolCoding hQ, rfl⟩
  have hblock : blockEntropy ν n = letterEntropyBits (μ : Measure (JointPath E)) (D ∘ W) :=
    (letterEntropy_map hνMap (measurable_word n)).symm
  have hi (i : H) : letterEntropyBits (μ : Measure (JointPath E)) (X i) = blockEntropy (νi i) n := by
    have hf : Measurable (componentPath (E := E) i.val) := measurable_componentPath i.val
    have hqf := measurable_symbolCoding (hq i)
    have hm : MeasurePreserving (symbolCoding (q i) ∘ componentPath (E := E) i.val)
        (μ : Measure (JointPath E)) (νi i : Measure _) :=
      ⟨hqf.comp hf, (Measure.map_map hqf hf).symm⟩
    change letterEntropyBits (μ : Measure (JointPath E))
      ((word n : Path A → Fin n → A) ∘ (symbolCoding (q i) ∘ componentPath (E := E) i.val)) =
      letterEntropyBits (νi i : Measure (Path A)) (word n)
    exact letterEntropy_map hm (measurable_word (E := A) n)
  rw [hblock]
  refine (letterEntropy_comp_le _ hW D).trans ?_
  have hsum := letterEntropy_finset_le μ (fun i : H => X i) hX Finset.univ
  have hw : letterEntropyBits (μ : Measure (JointPath E)) W ≤
      letterEntropyBits (μ : Measure (JointPath E)) (fun x (i : (Finset.univ : Finset H)) => X i x) := by
    let G (w : ↥(Finset.univ : Finset H) → Fin n → A) (i : H) := w ⟨i, Finset.mem_univ i⟩
    let W' (x : JointPath E) (i : ↥(Finset.univ : Finset H)) := X i.val x
    have hW' : Measurable W' := measurable_pi_iff.mpr fun i => hX i.val
    change letterEntropyBits (μ : Measure (JointPath E)) (G ∘ W') ≤
      letterEntropyBits (μ : Measure (JointPath E)) W'
    exact letterEntropy_comp_le (μ : Measure (JointPath E)) hW' G
  simpa only [hi] using hw.trans hsum

private theorem processEntropy_joining_bound {ι : Type*} {E : ι → Type*}
    [∀ a, MeasurableSpace (E a)] (μ : JointLaw E) (hμ : Stationary μ)
    (coding : CodingErrorSpec.rateCodingErrorStatement.{0}) (C : ℝ≥0∞)
    (hC : ∀ H : Finset ι, ∑ i : H, processEntropy (processMarginal (E := E) i.val μ) ≤ C) :
    processEntropy μ ≤ C := by
  refine iSup₂_le fun b Q => ?_
  change ENNReal.ofReal (entropyRate (μ.map (symbolCoding Q.val))) ≤ C
  rw [← pathCoding_eval_zero]
  refine rate_le_of_small_coding_error μ hμ coding (fun x => Q.val (x 0))
    (Q.property.comp (measurable_pi_apply 0)) C fun ε hε => ?_
  let _ : NeZero (b : ℕ) := ⟨b.ne_zero⟩
  obtain ⟨H, n, q, D, hq, he⟩ := finiteCodingApproximation (marginal 0 μ) Q.val Q.property hε
  let R (x : ∀ a, E a) := fun i : H => q i (x i)
  have hR : Measurable R := measurable_pi_iff.mpr fun i => (hq i).comp (measurable_pi_apply i.val)
  have hD : Measurable D := measurable_of_finite D
  refine ⟨fun x => D (R (x 0)), (hD.comp hR).comp (measurable_pi_apply 0), ?_, ?_⟩
  · rwa [show (μ : Measure (JointPath E)) {x | D (R (x 0)) ≠ Q.val (x 0)} =
        (marginal 0 μ : Measure (∀ i, E i)) {x | D (R x) ≠ Q.val x} from
        (ProbabilityMeasure.map_apply' μ (measurable_pi_apply 0).aemeasurable
          (measurableSet_eq_fun (hD.comp hR) Q.property).compl).symm]
  · rw [pathCoding_eval_zero (fun x => D (R x)), show symbolCoding (fun x => D (R x)) =
      symbolCoding D ∘ symbolCoding R from rfl,
      ← probabilityMap_comp μ (measurable_symbolCoding hR) (measurable_symbolCoding hD)]
    refine (ENNReal.ofReal_le_ofReal ((entropyRateSymbolCodingLe _ D hD).trans
      (rate_joint_coding_le μ hμ H q hq))).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => entropyRate_nonneg _]
    exact (Finset.sum_le_sum fun i _ => finiteRate_le_processEntropy _ (hq i)).trans (hC H)

theorem processEntropyJoiningLe_conditional.{u, v}
    (coding : CodingErrorSpec.rateCodingErrorStatement.{0}) : processEntropyJoiningLeStatement.{u, v} := by
  intro ι E _ _ μ hμ
  refine processEntropy_joining_bound μ hμ coding _ fun H => ?_
  classical
  let e (i : ι) : ℝ≥0∞ := processEntropy (processMarginal (E := E) i μ)
  change ∑ i ∈ H.attach, e i.val ≤ ∑ i : ι, e i
  rw [Finset.sum_attach H e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun _ _ _ => zero_le

theorem processEntropyJoiningZero_conditional.{u, v}
    (coding : CodingErrorSpec.rateCodingErrorStatement.{0}) : processEntropyJoiningZeroStatement.{u, v} := by
  intro ι E _ μ hμ hzero
  exact le_antisymm (processEntropy_joining_bound μ hμ coding _ fun H => by simp [hzero]) zero_le

end ShiftLimits

universe v8_closure_49beb692ac90deef_u0 v8_closure_49beb692ac90deef_u1
theorem _root_.«ShiftLimits».«processEntropyFactorLe» : _root_.«ShiftLimits».«ShiftEntropySpec».«processEntropyFactorLeStatement».{v8_closure_49beb692ac90deef_u0, v8_closure_49beb692ac90deef_u1} :=
  @_root_.«ShiftLimits».«processEntropyFactorLe_conditional».{v8_closure_49beb692ac90deef_u0, v8_closure_49beb692ac90deef_u1} (@_root_.«ShiftLimits».«rateCodingError».{0})
theorem _root_.«ShiftLimits».«processEntropyFinePartitionsZero» : _root_.«ShiftLimits».«ShiftEntropySpec».«processEntropyFinePartitionsZeroStatement».{v8_closure_49beb692ac90deef_u0} :=
  @_root_.«ShiftLimits».«processEntropyFinePartitionsZero_conditional».{v8_closure_49beb692ac90deef_u0} (@_root_.«ShiftLimits».«rateCodingError».{0})
theorem _root_.«ShiftLimits».«processEntropyJoiningLe» : _root_.«ShiftLimits».«ShiftEntropySpec».«processEntropyJoiningLeStatement».{v8_closure_49beb692ac90deef_u0, v8_closure_49beb692ac90deef_u1} :=
  @_root_.«ShiftLimits».«processEntropyJoiningLe_conditional».{v8_closure_49beb692ac90deef_u0, v8_closure_49beb692ac90deef_u1} (@_root_.«ShiftLimits».«rateCodingError».{0})
theorem _root_.«ShiftLimits».«processEntropyJoiningZero» : _root_.«ShiftLimits».«ShiftEntropySpec».«processEntropyJoiningZeroStatement».{v8_closure_49beb692ac90deef_u0, v8_closure_49beb692ac90deef_u1} :=
  @_root_.«ShiftLimits».«processEntropyJoiningZero_conditional».{v8_closure_49beb692ac90deef_u0, v8_closure_49beb692ac90deef_u1} (@_root_.«ShiftLimits».«rateCodingError».{0})
theorem _root_.«ShiftLimits».«processEntropyPeriodic» : _root_.«ShiftLimits».«ShiftEntropySpec».«processEntropyPeriodicStatement».{v8_closure_49beb692ac90deef_u0} :=
  @_root_.«ShiftLimits».«processEntropyPeriodic_conditional».{v8_closure_49beb692ac90deef_u0}
theorem _root_.«ShiftLimits».«shiftEntropyEqProcessEntropy» : _root_.«ShiftLimits».«ShiftEntropySpec».«shiftEntropyEqProcessEntropyStatement».{v8_closure_49beb692ac90deef_u0} :=
  @_root_.«ShiftLimits».«shiftEntropyEqProcessEntropy_conditional».{v8_closure_49beb692ac90deef_u0} (@_root_.«ShiftLimits».«rateCodingError».{0})
theorem _root_.«ShiftLimits».«shiftEntropyFinite» : _root_.«ShiftLimits».«ShiftEntropySpec».«shiftEntropyFiniteStatement».{v8_closure_49beb692ac90deef_u0} :=
  @_root_.«ShiftLimits».«shiftEntropyFinite_conditional».{v8_closure_49beb692ac90deef_u0} (@_root_.«ShiftLimits».«rateCodingError».{0})
