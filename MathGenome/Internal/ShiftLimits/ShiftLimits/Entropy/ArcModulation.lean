import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcModulation
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcCoupling
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.CodingError
import Mathlib.Probability.ConditionalProbability

import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcCoupling
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace ShiftLimits
set_option maxHeartbeats 1000000

noncomputable section

open ArcSpec ArcCouplingSpec ArcModulationSpec
open private entropy_map arcbits_measurable wordHaar_probability wordIntegrand_integrable
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
open private mem_translatedArc_iff from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
open private letterEntropy_map from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

private abbrev CircleWord (m : ℕ) := Fin m → Circle

private theorem rotate_word_entropy {m : ℕ} {α : ℝ} (hα : IsArcLength α)
    (c : CircleWord m) (ν : ProbabilityMeasure (CircleWord m)) :
    ArcSpec.arcWordEntropy α (ν.map (fun w => c * w)) = ArcSpec.arcWordEntropy α ν := by
  classical
  let e : CircleWord m ≃ᵐ CircleWord m := MeasurableEquiv.mulLeft c⁻¹
  have hp : MeasurePreserving e (ArcSpec.arcWordHaar m) (ArcSpec.arcWordHaar m) := by
    exact measurePreserving_pi _ _ fun i =>
      measurePreserving_mul_left (ProcessSpec.circleHaar : Measure Circle) (c i)⁻¹
  have hmul : Measurable (fun w : CircleWord m => c * w) := measurable_const.mul measurable_id
  have hb (u : CircleWord m) : ArcSpec.arcWordBits α u ∘ (fun w => c * w) = ArcSpec.arcWordBits α (e u) := by
    funext w i
    change decide (c i * w i ∈ translatedArc α (u i)) =
      decide (w i ∈ translatedArc α ((c i)⁻¹ * u i))
    simp only [mem_translatedArc_iff, mul_inv_rev, inv_inv, mul_assoc]
  unfold ArcSpec.arcWordEntropy
  simp_rw [ProbabilityMeasure.toMeasure_map, entropy_map _ hmul
    (arcbits_measurable hα _), hb]
  let g (u : CircleWord m) := EntropySpec.letterEntropyBits (ν : Measure _) (ArcSpec.arcWordBits α u)
  change (∫ u, g (e u) ∂ArcSpec.arcWordHaar m) = ∫ u, g u ∂ArcSpec.arcWordHaar m
  calc
    _ = ∫ u, g u ∂(ArcSpec.arcWordHaar m).map e := (integral_map_equiv e g).symm
    _ = _ := by rw [hp.map_eq]

private def fibreEntropy {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [Finite B] {m : ℕ}
    (P : ProbabilityMeasure Ω) (C : Ω → B) (X : Ω → CircleWord m) (b : B)
    (α : ℝ) (u : CircleWord m) : ℝ :=
  (P : Measure Ω).real (C ⁻¹' {b}) *
    EntropySpec.letterEntropyBits ((P : Measure Ω)[|C ⁻¹' {b}]) (ArcSpec.arcWordBits α u ∘ X)

private theorem conditional_arc_entropy {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [Fintype B] [MeasurableSingletonClass B] {m : ℕ}
    (P : ProbabilityMeasure Ω) {C : Ω → B} (hC : Measurable C)
    {X : Ω → CircleWord m} (hX : Measurable X)
    {α : ℝ} (hα : IsArcLength α) (u : CircleWord m) :
    EntropySpec.conditionalEntropyGivenBits (P : Measure Ω) (ArcSpec.arcWordBits α u ∘ X) C =
      ∑ b, fibreEntropy P C X b α u := by
  have hA := (arcbits_measurable hα u).comp hX
  rw [conditionalEntropyGivenFibres _ hA hC]
  apply Finset.sum_congr rfl
  intro b _
  unfold fibreEntropy
  congr 1
  change EntropySpec.entropyBits _ = EntropySpec.entropyBits (OrdinaryV89.ApEntropyDefsSpec.letterLaw _ _)
  congr 1
  funext a
  rw [OrdinaryV89.ApEntropyDefsSpec.letterLaw, cond_apply' (hA (measurableSet_singleton _)),
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

private theorem fibreEntropy_integrable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [Finite B] {m : ℕ} (P : ProbabilityMeasure Ω) (C : Ω → B)
    {X : Ω → CircleWord m} (hX : Measurable X)
    {α : ℝ} (hα : IsArcLength α) (b : B) :
    Integrable (fibreEntropy P C X b α) (ArcSpec.arcWordHaar m) := by
  by_cases hb : (P : Measure Ω) (C ⁻¹' {b}) = 0
  · have he : fibreEntropy P C X b α = fun _ => 0 := by
      funext u
      simp [fibreEntropy, measureReal_def, hb]
    rw [he]
    exact integrable_const _
  let ν : ProbabilityMeasure Ω := ⟨_, cond_isProbabilityMeasure hb⟩
  have he (u : CircleWord m) :
      fibreEntropy P C X b α u = (P : Measure Ω).real (C ⁻¹' {b}) *
        EntropySpec.letterEntropyBits (ν.map X : Measure _) (ArcSpec.arcWordBits α u) := by
    unfold fibreEntropy
    rw [ProbabilityMeasure.toMeasure_map,
      entropy_map _ hX (arcbits_measurable hα u)]
    rfl
  rw [funext he]
  exact (wordIntegrand_integrable hα (ν.map X)).const_mul _

private theorem integral_fibreEntropy_mul {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [Finite B] [MeasurableSingletonClass B] {m : ℕ}
    (P : ProbabilityMeasure Ω) {C : Ω → B} (hC : Measurable C)
    {X : Ω → CircleWord m} (hX : Measurable X) (r : B → CircleWord m)
    (hZ : Measurable (fun x => r (C x) * X x)) {α : ℝ} (hα : IsArcLength α) (b : B) :
    (∫ u, fibreEntropy P C (fun x => r (C x) * X x) b α u ∂ArcSpec.arcWordHaar m) =
      ∫ u, fibreEntropy P C X b α u ∂ArcSpec.arcWordHaar m := by
  let S := C ⁻¹' {b}
  let μ := (P : Measure Ω)
  change (∫ u, μ.real S * _ ∂ArcSpec.arcWordHaar m) = ∫ u, μ.real S * _ ∂ArcSpec.arcWordHaar m
  by_cases hb : μ S = 0
  · simp [measureReal_def, hb]
  have hS : MeasurableSet S := hC (measurableSet_singleton _)
  have hcb : ∀ᵐ x ∂μ[|S], C x = b := by
    change ∀ᵐ x ∂μ[|S], x ∈ S
    change ∀ᵐ x ∂(μ S)⁻¹ • μ.restrict S, x ∈ S
    exact Measure.ae_smul_measure (ae_restrict_mem hS) _
  let ν : ProbabilityMeasure Ω := ⟨μ[|S], cond_isProbabilityMeasure hb⟩
  let f := fun x => r (C x) * X x
  let g := fun w : CircleWord m => r b * w
  have hg : Measurable g := measurable_const.mul measurable_id
  have hmap : ν.map f = (ν.map X).map g := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hg hX]
    exact Measure.map_congr (hcb.mono fun x hx => by simp [f, g, hx])
  have hform {Y : Ω → CircleWord m} (hY : Measurable Y) :
      (fun u => μ.real S * EntropySpec.letterEntropyBits (ν : Measure Ω) (ArcSpec.arcWordBits α u ∘ Y)) =
        fun u => μ.real S * EntropySpec.letterEntropyBits (ν.map Y : Measure _) (ArcSpec.arcWordBits α u) := by
    funext u
    rw [ProbabilityMeasure.toMeasure_map, entropy_map _ hY (arcbits_measurable hα u)]
  change (∫ u, μ.real S * EntropySpec.letterEntropyBits (ν : Measure Ω)
      (ArcSpec.arcWordBits α u ∘ f) ∂ArcSpec.arcWordHaar m) =
    ∫ u, μ.real S * EntropySpec.letterEntropyBits (ν : Measure Ω)
      (ArcSpec.arcWordBits α u ∘ X) ∂ArcSpec.arcWordHaar m
  rw [hform hZ, hform hX, integral_const_mul, integral_const_mul]
  change μ.real S * ArcSpec.arcWordEntropy α (ν.map f) = μ.real S * ArcSpec.arcWordEntropy α (ν.map X)
  rw [hmap, rotate_word_entropy hα]

private theorem arc_word_modulation_mul {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [Finite B] [MeasurableSingletonClass B] {m : ℕ}
    (P : ProbabilityMeasure Ω) {C : Ω → B} (hC : Measurable C)
    {X : Ω → CircleWord m} (hX : Measurable X) (r : B → CircleWord m)
    {α : ℝ} (hα : IsArcLength α) :
    |ArcSpec.arcWordEntropy α (P.map (fun x => r (C x) * X x)) - ArcSpec.arcWordEntropy α (P.map X)| ≤
      EntropySpec.letterEntropyBits (P : Measure Ω) C := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let Z := fun x => r (C x) * X x
  have hZ : Measurable Z := ((measurable_of_finite r).comp hC).mul hX
  let μ := (P : Measure Ω)
  let H (Y : Ω → CircleWord m) (u : CircleWord m) := EntropySpec.letterEntropyBits μ (ArcSpec.arcWordBits α u ∘ Y)
  let K (Y : Ω → CircleWord m) (u : CircleWord m) :=
    EntropySpec.conditionalEntropyGivenBits μ (ArcSpec.arcWordBits α u ∘ Y) C
  have hiH {Y : Ω → CircleWord m} (hY : Measurable Y) : Integrable (H Y) (ArcSpec.arcWordHaar m) := by
    simpa only [H, ProbabilityMeasure.toMeasure_map,
      entropy_map _ hY (arcbits_measurable hα _)] using wordIntegrand_integrable hα (P.map Y)
  have hK {Y : Ω → CircleWord m} (hY : Measurable Y) :
      K Y = fun u => ∑ b, fibreEntropy P C Y b α u := by
    funext u
    exact conditional_arc_entropy P hC hY hα u
  have hiK {Y : Ω → CircleWord m} (hY : Measurable Y) : Integrable (K Y) (ArcSpec.arcWordHaar m) := by
    rw [hK hY]
    exact integrable_finsetSum _ fun b _ => fibreEntropy_integrable P C hY hα b
  have hEq : (∫ u, K Z u ∂ArcSpec.arcWordHaar m) = ∫ u, K X u ∂ArcSpec.arcWordHaar m := by
    rw [hK hZ, hK hX]
    rw [integral_finsetSum _ (fun b _ => fibreEntropy_integrable P C hZ hα b),
      integral_finsetSum _ (fun b _ => fibreEntropy_integrable P C hX hα b)]
    exact Finset.sum_congr rfl fun b _ => integral_fibreEntropy_mul P hC hX r hZ hα b
  have hb {Y : Ω → CircleWord m} (hY : Measurable Y) :
      0 ≤ ArcSpec.arcWordEntropy α (P.map Y) - (∫ u, K Y u ∂ArcSpec.arcWordHaar m) ∧
      ArcSpec.arcWordEntropy α (P.map Y) - (∫ u, K Y u ∂ArcSpec.arcWordHaar m) ≤ EntropySpec.letterEntropyBits μ C := by
    have hpt (u : CircleWord m) : 0 ≤ H Y u - K Y u ∧
        H Y u - K Y u ≤ EntropySpec.letterEntropyBits μ C := by
      have hu := (arcbits_measurable hα u).comp hY
      have hb := conditionalMutualInformationBounds μ (G := ⊥) bot_le hu hC
      simpa only [EntropySpec.conditionalMutualInformationBits, bot_sup_eq, conditionalEntropyBot _ hu,
        conditionalEntropyBot _ hC, H, K, EntropySpec.conditionalEntropyGivenBits] using hb
    have he : ArcSpec.arcWordEntropy α (P.map Y) = ∫ u, H Y u ∂ArcSpec.arcWordHaar m := by
      simp only [ArcSpec.arcWordEntropy, H, ProbabilityMeasure.toMeasure_map,
        entropy_map _ hY (arcbits_measurable hα _), μ]
    rw [he, ← integral_sub (hiH hY) (hiK hY)]
    exact ⟨integral_nonneg fun u => (hpt u).1, by
      simpa using integral_mono ((hiH hY).sub (hiK hY)) (integrable_const _) (fun u => (hpt u).2)⟩
  have hx := hb hX
  have hz := hb hZ
  rw [hEq] at hz
  exact abs_le.mpr ⟨by linarith [hx.2, hz.1], by linarith [hx.1, hz.2]⟩

theorem arcWordEntropyModulationMul_conditional : arcWordEntropyModulationMulStatement := by
  intro α hα m C _ P
  have he : (fun (w : CircleWord m × C) i => w.1 i * w.2.val i) =
      (fun w => w.2.val * w.1) := by funext w i; exact mul_comm _ _
  rw [he]
  exact arc_word_modulation_mul P measurable_snd measurable_fst (fun c : C => c.val) hα

theorem arcWordEntropyModulationDiv_conditional : arcWordEntropyModulationDivStatement := by
  intro α hα m C _ P
  have he : (fun (w : CircleWord m × C) i => w.1 i / w.2.val i) =
      (fun w => w.2.val⁻¹ * w.1) := by funext w i; exact div_eq_inv_mul _ _
  rw [he]
  exact arc_word_modulation_mul P measurable_snd measurable_fst (fun c : C => c.val⁻¹) hα

open private continuous_binaryEntropy from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity

private theorem exists_phase_quantization {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : ℕ+) (Q : Circle → Fin (b : ℕ)) (r : Fin (b : ℕ) → Circle),
      Measurable Q ∧ ∀ z, ArcSpec.angularDistance z (r (Q z)) < δ := by
  classical
  let f (z : Circle) := |Complex.arg (z : ℂ)| / (2 * Real.pi)
  have hf : ContinuousAt f 1 := by
    have hc : ContinuousAt (fun z : Circle => (z : ℂ)) 1 := continuous_subtype_val.continuousAt
    have ha : ContinuousAt Complex.arg (((1 : Circle) : ℂ)) := by
      rw [Circle.coe_one]
      exact Complex.continuousAt_arg Complex.one_mem_slitPlane
    exact (ha.comp hc).abs.div_const _
  have hf1 : f 1 = 0 := by simp [f]
  have hn : {z | f z < δ} ∈ 𝓝 (1 : Circle) :=
    hf.eventually (gt_mem_nhds (hf1 ▸ hδ))
  obtain ⟨U, hU, hUo, h1⟩ := mem_nhds_iff.mp hn
  let V (z : Circle) := (fun w => w / z) ⁻¹' U
  have hVo (z : Circle) : IsOpen (V z) := hUo.preimage (continuous_id.div' continuous_const)
  have hVz (z : Circle) : z ∈ V z := by simpa [V] using h1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun z _ => mem_iUnion.mpr ⟨z, hVz z⟩)
  have hs' (z : Circle) : ∃ c : s, z ∈ V c := by
    simpa only [mem_iUnion, exists_prop, Subtype.exists] using hs (mem_univ z)
  let e := Fintype.equivFin (↥s)
  have hp : 0 < Fintype.card (↥s) := by
    have : Nonempty (↥s) := ⟨(hs' 1).choose⟩
    exact Fintype.card_pos
  let b : ℕ+ := ⟨Fintype.card (↥s), hp⟩
  let r (i : Fin (b : ℕ)) : Circle := (e.symm i).val
  let get (n : ℕ) : Circle := if h : n < (b : ℕ) then r ⟨n, h⟩ else 1
  let p (z : Circle) (n : ℕ) := z ∈ V (get n)
  have hex (z : Circle) : ∃ n, p z n ∧ n < (b : ℕ) := by
    obtain ⟨c, hc⟩ := hs' z
    refine ⟨(e c).val, ?_, (e c).isLt⟩
    change z ∈ V (get (e c).val)
    have hlt : (e c).val < (b : ℕ) := (e c).isLt
    rw [show get (e c).val = c.val by
      unfold get
      rw [dite_eq_left hlt]
      exact congrArg Subtype.val (e.symm_apply_apply c)]
    exact hc
  have hfind (z : Circle) : ∃ n, p z n := (hex z).imp fun _ h => h.1
  have hb (z : Circle) : Nat.find (hfind z) < (b : ℕ) := by
    obtain ⟨n, hn, hn'⟩ := hex z
    exact (Nat.find_min' (hfind z) hn).trans_lt hn'
  let Q (z : Circle) : Fin (b : ℕ) := ⟨Nat.find (hfind z), hb z⟩
  have hm : Measurable (fun z => Nat.find (hfind z)) :=
    measurable_find hfind fun n => (hVo (get n)).measurableSet
  refine ⟨b, Q, r, ?_, fun z => ?_⟩
  · apply measurable_to_countable'
    intro i
    have hi : Q ⁻¹' {i} = (fun z => Nat.find (hfind z)) ⁻¹' {i.val} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff]
      exact Fin.ext_iff
    rw [hi]
    exact hm (measurableSet_singleton _)
  · apply hU
    simpa [p, get, Q, hb z, V] using Nat.find_spec (hfind z)

private theorem probability_map_comp {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (P : ProbabilityMeasure Ω) {f : Ω → A} {g : A → B}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

private theorem nonneg_mean_angularDistance_le {m : ℕ} (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {U V : Ω → CircleWord m} (hU : Measurable U) (hV : Measurable V)
    {δ : ℝ} (hδ : ∀ x i, ArcSpec.angularDistance (U x i) (V x i) ≤ δ) :
    let Q := P.map (fun x => (U x, V x))
    0 ≤ meanAngularDistance Q ∧ meanAngularDistance Q ≤ δ := by
  intro Q
  have hin (i : Fin m) :
      ∫ w, ArcSpec.angularDistance (w.1 i) (w.2 i) ∂(Q : Measure (CircleWord m × CircleWord m)) =
      ∫ x, ArcSpec.angularDistance (U x i) (V x i) ∂(P : Measure Ω) := by
    let k (w : CircleWord m × CircleWord m) := ArcSpec.angularDistance (w.1 i) (w.2 i)
    have h1 : Measurable (fun w : CircleWord m × CircleWord m => w.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have h2 : Measurable (fun w : CircleWord m × CircleWord m => w.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have ha : Measurable (fun w : CircleWord m × CircleWord m =>
        Complex.arg (↑(w.1 i / w.2 i) : ℂ)) :=
      Complex.measurable_arg.comp (measurable_subtype_coe.comp (h1.div h2))
    have hk : Measurable k := by
      simpa only [k, ArcSpec.angularDistance, Real.norm_eq_abs] using ha.norm.div_const (2 * Real.pi)
    exact integral_map (hU.prodMk hV).aemeasurable hk.aestronglyMeasurable
  have hnon (z w : Circle) : 0 ≤ ArcSpec.angularDistance z w := by
    unfold ArcSpec.angularDistance
    positivity
  unfold meanAngularDistance
  simp_rw [hin]
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun x => hnon _ _) hmp.le,
    (div_le_iff₀ hmp).2 ?_⟩
  calc
    _ ≤ ∑ _i : Fin m, δ := Finset.sum_le_sum fun i _ => by
      simpa using integral_mono_of_nonneg (μ := (P : Measure Ω)) (.of_forall fun x => hnon (U x i) (V x i))
        (integrable_const δ) (.of_forall fun x => hδ x i)
    _ = δ * m := by simp [mul_comm]

private theorem arc_modulation_block_bound (couple : arcWordEntropyCouplingStatement)
    (α : ℝ) (hα : IsArcLength α) (P : ProcessLaw (Circle × Circle))
    {f : Circle → Circle} (hf : Measurable f)
    {b : ℕ+} {q : Circle → Fin (b : ℕ)} (hq : Measurable q) (r : Fin (b : ℕ) → Circle)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hclose : ∀ z, ArcSpec.angularDistance (f z) (r (q z)) < δ)
    {m : ℕ} (hm : 0 < m) :
    let X := firstProcessMarginal P
    let Z := P.map (EntropySpec.symbolCoding (fun z : Circle × Circle => f z.2 * z.1))
    let L := P.map (EntropySpec.symbolCoding (q ∘ Prod.snd))
    |ArcSpec.arcBlockEntropy α Z m / (m : ℝ) - ArcSpec.arcBlockEntropy α X m / (m : ℝ)| ≤
      EntropySpec.binaryEntropy (2 * δ) +
        EntropySpec.letterEntropyBits (L : Measure (Path (Fin (b : ℕ)))) (word m) / (m : ℝ) := by
  intro X Z L
  have hmul : Measurable (fun z : Circle × Circle => f z.2 * z.1) :=
    (hf.comp measurable_snd).mul measurable_fst
  let A (x : Path (Circle × Circle)) : CircleWord m := word m (EntropySpec.symbolCoding Prod.fst x)
  let B (x : Path (Circle × Circle)) : CircleWord m :=
    word m (EntropySpec.symbolCoding (fun z => f z.2 * z.1) x)
  let C (x : Path (Circle × Circle)) := word m (EntropySpec.symbolCoding (q ∘ Prod.snd) x)
  let S (x : Path (Circle × Circle)) : CircleWord m := fun i => r (C x i) * A x i
  have hA : Measurable A := (measurable_word _).comp (measurable_symbolCoding measurable_fst)
  have hB : Measurable B := (measurable_word _).comp (measurable_symbolCoding hmul)
  have hC : Measurable C := (measurable_word _).comp (measurable_symbolCoding (hq.comp measurable_snd))
  have hS : Measurable S := ((measurable_of_finite (fun c : Fin m → Fin (b : ℕ) => r ∘ c)).comp hC).mul hA
  have hcost := arc_word_modulation_mul P hC hA (fun c i => r (c i)) hα
  change |ArcSpec.arcWordEntropy α (P.map S) - ArcSpec.arcWordEntropy α (P.map A)| ≤
    EntropySpec.letterEntropyBits (P : Measure _) C at hcost
  have hdist (x : Path (Circle × Circle)) (i : Fin m) :
      ArcSpec.angularDistance (B x i) (S x i) ≤ δ := by
    have hratio : B x i / S x i = f (x (i : ℕ)).2 / r (q (x (i : ℕ)).2) := by
      change _ * (x (i : ℕ)).1 / (_ * (x (i : ℕ)).1) = _
      rw [mul_div_mul_right_eq_div]
      rfl
    unfold ArcSpec.angularDistance
    rw [hratio]
    exact (hclose _).le
  let W := P.map (fun x => (B x, S x))
  obtain ⟨h0, hδW⟩ := nonneg_mean_angularDistance_le hm P hB hS hdist
  change 0 ≤ meanAngularDistance W at h0
  change meanAngularDistance W ≤ δ at hδW
  have hc := couple α hα W (hδW.trans_lt hδ')
  rw [show W.map Prod.fst = P.map B from probability_map_comp P (hB.prodMk hS) measurable_fst,
    show W.map Prod.snd = P.map S from probability_map_comp P (hB.prodMk hS) measurable_snd] at hc
  have hmono : EntropySpec.binaryEntropy (2 * meanAngularDistance W) ≤ EntropySpec.binaryEntropy (2 * δ) := by
    have hh := (codingCostMonotone (c := 0) le_rfl)
      (show 2 * meanAngularDistance W ∈ Icc (0 : ℝ) (1 / 2) from ⟨by linarith, by linarith⟩)
      (show 2 * δ ∈ Icc (0 : ℝ) (1 / 2) from ⟨by linarith, by linarith⟩)
      (show 2 * meanAngularDistance W ≤ 2 * δ by linarith)
    simpa [mul_zero, add_zero] using hh
  have hsum := (abs_sub_le (ArcSpec.arcWordEntropy α (P.map B))
    (ArcSpec.arcWordEntropy α (P.map S)) (ArcSpec.arcWordEntropy α (P.map A))).trans
    (add_le_add (hc.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _))) hcost)
  have hmapZ : wordLaw m Z = P.map B :=
    probability_map_comp P (measurable_symbolCoding hmul) (measurable_word _)
  have hmapX : wordLaw m X = P.map A :=
    probability_map_comp P (measurable_symbolCoding measurable_fst) (measurable_word _)
  have hCmap : MeasurePreserving (EntropySpec.symbolCoding (q ∘ Prod.snd))
      (P : Measure (Path (Circle × Circle))) (L : Measure (Path (Fin (b : ℕ)))) := by
    exact ⟨measurable_symbolCoding (hq.comp measurable_snd), rfl⟩
  have hletter :
      EntropySpec.letterEntropyBits (P : Measure _) C =
        EntropySpec.letterEntropyBits (L : Measure (Path (Fin (b : ℕ)))) (word m) :=
    letterEntropy_map (X := ProcessSpec.word (E := Fin (b : ℕ)) m) hCmap (measurable_word m)
  rw [hletter, ← hmapZ, ← hmapX] at hsum
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  change |ArcSpec.arcBlockEntropy α Z m / (m : ℝ) - ArcSpec.arcBlockEntropy α X m / (m : ℝ)| ≤
    EntropySpec.binaryEntropy (2 * δ) + EntropySpec.letterEntropyBits (L : Measure (Path (Fin (b : ℕ)))) (word m) / (m : ℝ)
  rw [← sub_div, abs_div, abs_of_pos hmp, div_le_iff₀ hmp, add_mul,
    div_mul_cancel₀ _ hmp.ne']
  simpa only [ArcSpec.arcBlockEntropy, wordLaw, mul_comm (EntropySpec.binaryEntropy (2 * δ)) (m : ℝ)] using hsum

private theorem arc_rate_modulation (couple : arcWordEntropyCouplingStatement)
    (α : ℝ) (hα : IsArcLength α) (P : ProcessLaw (Circle × Circle))
    (hP : Stationary P) (hzero : EntropySpec.processEntropy (secondProcessMarginal P) = 0)
    {f : Circle → Circle} (hf : Measurable f) :
    ArcSpec.arcEntropyRate α (P.map (EntropySpec.symbolCoding (fun z : Circle × Circle => f z.2 * z.1))) =
      ArcSpec.arcEntropyRate α (firstProcessMarginal P) := by
  let X := firstProcessMarginal P
  let Z := P.map (EntropySpec.symbolCoding (fun z : Circle × Circle => f z.2 * z.1))
  have hX : Stationary X := stationary_symbolCoding hP measurable_fst
  have hmul : Measurable (fun z : Circle × Circle => f z.2 * z.1) :=
    (hf.comp measurable_snd).mul measurable_fst
  have hZ : Stationary Z := stationary_symbolCoding hP hmul
  have hr (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
      |ArcSpec.arcEntropyRate α Z - ArcSpec.arcEntropyRate α X| ≤ EntropySpec.binaryEntropy (2 * δ) := by
    obtain ⟨b, Q, r, hQ, hclose⟩ := exists_phase_quantization hδ
    let q := Q ∘ f
    have hq : Measurable q := hQ.comp hf
    let Y := secondProcessMarginal P
    have hY : Stationary Y := stationary_symbolCoding hP measurable_snd
    let L := Y.map (EntropySpec.symbolCoding q)
    have hL : Stationary L := stationary_symbolCoding hY hq
    have hzeroL : EntropySpec.entropyRate L = 0 := by
      have hle : ENNReal.ofReal (EntropySpec.entropyRate L) ≤ EntropySpec.processEntropy Y := by
        unfold EntropySpec.processEntropy
        exact le_iSup_of_le b (le_iSup_of_le ⟨q, hq⟩ le_rfl)
      have hnon : 0 ≤ EntropySpec.entropyRate L := by
        unfold EntropySpec.entropyRate
        refine le_ciInf fun n => ?_
        have hn : 0 ≤ EntropySpec.letterEntropyBits (L : Measure (Path (Fin (b : ℕ)))) (word (n : ℕ)) :=
          (letterEntropyRangeBound (L : Measure (Path (Fin (b : ℕ)))) (measurable_word (n : ℕ))).1
        exact div_nonneg hn (Nat.cast_nonneg _)
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp (by simpa [Y, hzero] using hle)) hnon
    have limL := entropyRateTendsto L hL
    rw [hzeroL] at limL
    have limX := arcBlockEntropy_limit α hα X hX
    have limZ := arcBlockEntropy_limit α hα Z hZ
    have hlim := (limZ.sub limX).abs
    have limR := limL.const_add (EntropySpec.binaryEntropy (2 * δ))
    rw [add_zero] at limR
    apply le_of_tendsto_of_tendsto hlim limR
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hmapL : L = P.map (EntropySpec.symbolCoding (q ∘ Prod.snd)) :=
      probability_map_comp P (measurable_symbolCoding measurable_snd) (measurable_symbolCoding hq)
    have hbnd := arc_modulation_block_bound couple α hα P hf hq r hδ hδ'
      (fun z => hclose (f z)) hm
    change |ArcSpec.arcBlockEntropy α Z m / (m : ℝ) - ArcSpec.arcBlockEntropy α X m / (m : ℝ)| ≤
      EntropySpec.binaryEntropy (2 * δ) +
        EntropySpec.letterEntropyBits (L : Measure (Path (Fin (b : ℕ)))) (word m) / (m : ℝ)
    rw [hmapL]
    exact hbnd
  have hbin0 : EntropySpec.binaryEntropy 0 = 0 := by simp [EntropySpec.binaryEntropy, Real.negMulLog]
  have hh : |ArcSpec.arcEntropyRate α Z - ArcSpec.arcEntropyRate α X| ≤ 0 := by
    by_contra! hpos
    obtain ⟨ε, hε, hε'⟩ := Metric.continuousAt_iff.mp continuous_binaryEntropy.continuousAt _ hpos
    let δ := min (ε / 4) (1 / 8)
    have hd : 0 < δ := lt_min (by positivity) (by norm_num)
    have hd' : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    have hdd : dist (2 * δ) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < 2 * δ)]
      have := min_le_left (ε / 4) (1 / 8)
      linarith
    have hbnd := hε' hdd
    change dist (EntropySpec.binaryEntropy (2 * δ)) (EntropySpec.binaryEntropy 0) < _ at hbnd
    rw [hbin0, Real.dist_eq, sub_zero] at hbnd
    linarith [hr δ hd hd', le_abs_self (EntropySpec.binaryEntropy (2 * δ))]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))

theorem arcEntropyRateModulationMul_conditional (couple : arcWordEntropyCouplingStatement) :
    arcEntropyRateModulationMulStatement := by
  intro α hα P hP hzero
  have he : (fun z : Circle × Circle => z.1 * z.2) = (fun z => id z.2 * z.1) := by
    funext z
    exact mul_comm _ _
  rw [he]
  exact arc_rate_modulation couple α hα P hP hzero measurable_id

theorem arcEntropyRateModulationDiv_conditional (couple : arcWordEntropyCouplingStatement) :
    arcEntropyRateModulationDivStatement := by
  intro α hα P hP hzero
  have he : (fun z : Circle × Circle => z.1 / z.2) = (fun z => z.2⁻¹ * z.1) := by
    funext z
    exact div_eq_inv_mul _ _
  rw [he]
  exact arc_rate_modulation couple α hα P hP hzero measurable_inv

end

end ShiftLimits

theorem _root_.«ShiftLimits».«arcEntropyRateModulationDiv» : _root_.«ShiftLimits».«ArcModulationSpec».«arcEntropyRateModulationDivStatement» :=
  @_root_.«ShiftLimits».«arcEntropyRateModulationDiv_conditional» (@_root_.«ShiftLimits».«arcWordEntropyCoupling»)
theorem _root_.«ShiftLimits».«arcEntropyRateModulationMul» : _root_.«ShiftLimits».«ArcModulationSpec».«arcEntropyRateModulationMulStatement» :=
  @_root_.«ShiftLimits».«arcEntropyRateModulationMul_conditional» (@_root_.«ShiftLimits».«arcWordEntropyCoupling»)
theorem _root_.«ShiftLimits».«arcWordEntropyModulationDiv» : _root_.«ShiftLimits».«ArcModulationSpec».«arcWordEntropyModulationDivStatement» :=
  @_root_.«ShiftLimits».«arcWordEntropyModulationDiv_conditional»
theorem _root_.«ShiftLimits».«arcWordEntropyModulationMul» : _root_.«ShiftLimits».«ArcModulationSpec».«arcWordEntropyModulationMulStatement» :=
  @_root_.«ShiftLimits».«arcWordEntropyModulationMul_conditional»
