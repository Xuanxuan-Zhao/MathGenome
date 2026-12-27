import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CubeVector
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open P102.Specs.U3 (Euclidean)
open Specs.JointAnalysis.AN11.Diagonal
open Specs.JointAnalysis.AN11.CubeVector (seqNorm)
open Specs.JointAnalysis.AN11.WeightedAverages
namespace JointAnalysis.AN11.WeightedAverages
open private box_law sides_prob from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D02_01

variable {d : ℕ} {p : ℝ} {u : ℝ≥0∞} {ι : Type} [Countable ι]
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

private lemma densityMP {μ : Measure X} {ν : Measure Y} {e : X ≃ᵐ Y}
    (he : MeasurePreserving e μ ν) (f : Y → ℝ≥0∞) :
    MeasurePreserving e (μ.withDensity (f ∘ e)) (ν.withDensity f) := by
  refine ⟨e.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  exact (he.restrict_preimage_emb e.measurableEmbedding s).lintegral_comp_emb e.measurableEmbedding f

private def line : Euclidean 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique _ _)

private lemma lineVol : MeasurePreserving line volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)

private lemma lineBox (x : Euclidean 1) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving line (cond volume (box 1 x r)) (cond volume (interval (line x) r)) := by
  have := sides_prob 1 x hr
  have h := (measurePreserving_funUnique (cond volume (interval (line x) r)) (Fin 1))
  have eq : (fun i => cond volume (sides 1 x r i)) =
      (fun _ : Fin 1 => cond volume (interval (line x) r)) := by
    funext i
    rw [Subsingleton.elim i default]
    simp only [sides, Pi.one_apply, Real.rpow_one]
    rfl
  have b := box_law 1 x hr
  change MeasurePreserving WithLp.ofLp _ (Measure.pi (fun i => cond volume (sides 1 x r i))) at b
  rw [eq] at b
  exact h.comp b

private def splitE (d : ℕ) : Euclidean (d+1) ≃ᵐ ℝ × Euclidean d :=
  (MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ))))

private lemma splitVol : MeasurePreserving (splitE d) volume volume := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin d))
  exact h.comp ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (d+1))).comp
    (PiLp.volume_preserving_ofLp _))

private def tail {Z : Type} (v : Fin (d+1) → Z) := fun i : Fin d => v ((0 : Fin (d+1)).succAbove i)

private lemma splitBox (a : Axis (d+1)) (x : Euclidean (d+1)) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (splitE d) (cond volume (box a x r))
      ((cond volume (sides a x r 0)).prod
        (cond volume (box (tail a) (splitE d x).2 r))) := by
  have := sides_prob a x hr
  have h := (measurePreserving_piFinSuccAbove (fun i => cond volume (sides a x r i)) 0).comp
    (box_law a x hr)
  have k := MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    (box_law (tail a) (splitE d x).2 hr)
  exact ((MeasurePreserving.id (cond volume (sides a x r 0))).prod k).comp h

private lemma splitW {v : Fin (d+1) → ℝ → ℝ} (hv : ∀ i, LineAh p (v i)) :
    MeasurePreserving (splitE d) (weighted (productWeight v))
      ((weighted (v 0)).prod (weighted (productWeight (tail v)))) := by
  have ht := (Diagonal.product (1 : Axis d) (v := tail v) (hv 0).1
    (fun i => hv _)).2.1
  unfold weighted
  rw [prod_withDensity₀ (hv 0).2.1.1.ennreal_ofReal ht.1.ennreal_ofReal]
  have eq : (fun x => ENNReal.ofReal (productWeight v x)) =ᵐ[volume]
      (fun z : ℝ × Euclidean d => ENNReal.ofReal (v 0 z.1) *
        ENNReal.ofReal (productWeight (tail v) z.2)) ∘ splitE d := by
    have h : ∀ᵐ x : Euclidean (d+1), 0 < v 0 (x 0) :=
      (Measure.quasiMeasurePreserving_fst.comp splitVol.quasiMeasurePreserving).ae (hv 0).2.1.2
    filter_upwards [h] with x hx
    unfold productWeight
    rw [Fin.prod_univ_succAbove _ 0, ENNReal.ofReal_mul hx.le]
    rfl
  rw [withDensity_congr_ae eq]
  exact densityMP splitVol _

private def maximalE (a : Axis d) (f : Euclidean d → ℝ≥0∞) (x : Euclidean d) :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, ∫⁻ y, f y ∂cond volume (box a x r)

/-- A slightly larger rational box contains the original box and has arbitrarily
close volume. This argument also works when the integral is infinite. -/
private lemma rational (a : Axis d) (ha : Valid a) (f : Euclidean d → ℝ≥0∞)
    (x : Euclidean d) :
    maximalE a f x = ⨆ q : ℚ, ⨆ _ : 0 < (q : ℝ), ∫⁻ y, f y ∂cond volume (box a x q) := by
  unfold maximalE
  refine le_antisymm (iSup₂_le fun r hr => ?_) (iSup₂_le fun q hq => le_iSup₂_of_le (q : ℝ) hq le_rfl)
  by_contra! hb
  generalize h : (⨆ q : ℚ, ⨆ _ : 0 < (q : ℝ), ∫⁻ y, f y ∂cond volume (box a x q)) = b at hb
  let V := fun t : ℝ => ENNReal.ofReal (2 ^ d * t ^ Q a)
  have hn (t) (ht : 0 < t) : V t ≠ 0 := by unfold V; positivity
  have ht (t) : V t ≠ ∞ := ENNReal.ofReal_ne_top
  have av (t) (ht : 0 < t) : (∫⁻ y, f y ∂cond volume (box a x t)) =
      (∫⁻ y in box a x t, f y) / V t := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, Diagonal.volumeBox a x ht,
      ENNReal.div_eq_inv_mul]
  rw [av r hr, ENNReal.lt_div_iff_mul_lt (.inl (hn r hr)) (.inl (ht r))] at hb
  have hc : Tendsto V (𝓝 r) (𝓝 (V r)) := by
    have hc0 : ContinuousAt (fun t : ℝ => (2 : ℝ) ^ d * t ^ Q a) r := continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hr.ne'))
    exact (ENNReal.continuous_ofReal.tendsto _).comp hc0
  have he := (ENNReal.Tendsto.const_mul (a := b) hc (.inl (hn r hr))).eventually (gt_mem_nhds hb)
  obtain ⟨s,hrs,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_nhdsWithin_of_mem_nhds he)
  obtain ⟨q,hq,hqs⟩ := exists_rat_btwn (show r < s from hrs)
  have hp := hr.trans hq
  apply (not_lt_of_ge (h ▸ le_iSup₂ (f := fun q : ℚ => fun _ : 0 < (q : ℝ) =>
    ∫⁻ y, f y ∂cond volume (box a x q)) q hp : (∫⁻ y, f y ∂cond volume (box a x q)) ≤ b))
  rw [av q hp, ENNReal.lt_div_iff_mul_lt (.inl (hn q hp)) (.inl (ht q))]
  refine lt_of_lt_of_le (hs ⟨hq,hqs⟩) (lintegral_mono_set ?_)
  intro y hy i
  have hle := Real.rpow_le_rpow hr.le hq.le (zero_le_one.trans (ha i))
  exact Set.Ioo_subset_Ioo (sub_le_sub_left hle _) (add_le_add_right hle _) (hy i)

private lemma measMax {a : Axis d} (ha : Valid a) {c : X → Euclidean d} (hc : Measurable c)
    {f : X → Euclidean d → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z => maximalE a (f z) (c z)) := by
  simp_rw [rational a ha]
  refine Measurable.iSup fun q => Measurable.iSup fun hq => ?_
  simp_rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, Diagonal.volumeBox a _ hq]
  apply measurable_const.mul
  let S := {z : X × Euclidean d | z.2 ∈ box a (c z.1) q}
  have hs : MeasurableSet S := by
    change MeasurableSet {z : X × Euclidean d | ∀ i, z.2 i ∈ sides a (c z.1) q i}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have H := (measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp (Fin d)).measurable
    have A : Measurable (fun z : X × Euclidean d => c z.1 i) := H.comp (hc.comp measurable_fst)
    have B : Measurable (fun z : X × Euclidean d => z.2 i) := H.comp measurable_snd
    exact (measurableSet_lt (A.sub measurable_const) B).inter (measurableSet_lt B (A.add measurable_const))
  have hm := (hf.indicator hs)
  have H : Measurable (fun z => ∫⁻ y, S.indicator (Function.uncurry f) (z,y)) :=
    Measurable.lintegral_prod_right (f := fun z y => S.indicator (Function.uncurry f) (z,y)) hm
  convert H using 1
  funext z
  have hsz := hs.preimage (measurable_const (a := z) |>.prodMk measurable_id)
  exact (lintegral_indicator hsz (f z)).symm

private lemma seqM {v : ι → X → ℝ≥0∞} (hv : ∀ i, Measurable (v i)) :
    Measurable (fun x => seqNorm u (fun i => v i x)) := by
  by_cases h : u = ∞
  · simp only [seqNorm, h, ↓reduceIte]
    exact Measurable.iSup hv
  simp only [seqNorm, h, ↓reduceIte]
  exact (Measurable.tsum (fun i => (hv i).pow_const u.toReal)).pow_const _

omit [Countable ι] in
private lemma seqMono {v w : ι → ℝ≥0∞} (h : ∀ i, v i ≤ w i) : seqNorm u v ≤ seqNorm u w := by
  unfold seqNorm
  split
  · exact iSup_mono h
  exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun i =>
    ENNReal.rpow_le_rpow (h i) ENNReal.toReal_nonneg) (by positivity)

private def power (p : ℝ) (u : ℝ≥0∞) (f : ι → X → ℝ≥0∞) (x : X) :=
  seqNorm u (fun i => f i x) ^ p

private lemma powerM {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (power p u f) := (seqM hf).pow_const _

/-- Work with moments so that fiber estimates integrate directly. A nonzero
constant makes the comparison automatic on fibers with infinite input moment. -/
private def Estimate (p : ℝ) (u : ℝ≥0∞) (μ : Measure X)
    (M : (X → ℝ≥0∞) → X → ℝ≥0∞) :=
  ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ {ι : Type} [Countable ι] (f : ι → X → ℝ≥0∞),
    (∀ i, Measurable (f i)) →
    (∫⁻ x, power p u (fun i => M (f i)) x ∂μ) ≤ C * ∫⁻ x, power p u f x ∂μ

private lemma normPower {μ : Measure X} {f : X → ℝ≥0∞} (hp : 0 < p)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (.ofReal p) μ ^ p = ∫⁻ x, f x ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf]
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']

omit [Countable ι] in
private lemma scalarLe (hu : 1 < u) (v : ι → ℝ≥0∞) (i : ι) : v i ≤ seqNorm u v := by
  unfold seqNorm
  split
  · exact le_iSup _ i
  next ht =>
    have hp := ENNReal.toReal_pos (zero_lt_one.trans hu).ne' ht
    rw [one_div, ← ENNReal.rpow_le_rpow_iff hp, ENNReal.rpow_inv_rpow hp.ne']
    exact ENNReal.le_tsum (f := fun j => v j ^ u.toReal) i

private lemma cubes [NeZero d] {w : Euclidean d → ℝ} (hw : Ah 1 p w) (hu : 1 < u) :
    Estimate p u (weighted w) (maximalE 1) := by
  obtain ⟨C,hC⟩ := CubeVector.vector hw hu
  have hp := zero_lt_one.trans hw.1
  let B : ℝ≥0∞ := (C : ℝ≥0∞) ^ p + 1
  have hn : B ≠ 0 := by unfold B; positivity
  refine ⟨B, hn, ENNReal.add_ne_top.mpr ⟨(ENNReal.rpow_lt_top_of_nonneg hp.le
    ENNReal.coe_ne_top).ne, ENNReal.one_ne_top⟩, ?_⟩
  intro ι hι f hf
  by_cases ht : (∫⁻ x, power p u f x ∂weighted w) = ∞
  · rw [ht, ENNReal.mul_top hn]; exact le_top
  have hac : volume ≪ weighted w := withDensity_absolutelyContinuous'
    hw.2.1.1.ennreal_ofReal (hw.2.1.2.mono fun x hx => (ENNReal.ofReal_pos.mpr hx).ne')
  have he := hac.ae_le (ae_lt_top' (powerM hf).aemeasurable ht)
  let g := fun i x => ((f i x).toReal : ℂ)
  have hg (i) : Measurable (g i) := Complex.continuous_ofReal.measurable.comp (hf i).ennreal_toReal
  have eq : ∀ᵐ x ∂volume, ∀ i, ‖g i x‖ₑ = f i x := by
    filter_upwards [he] with x hx i
    have hfi := (scalarLe hu (fun j => f j x) i).trans_lt ((ENNReal.rpow_lt_top_iff_of_pos hp).mp hx)
    rw [← ofReal_norm, show ‖g i x‖ = ‖(f i x).toReal‖ from Complex.norm_real _,
      Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfi.ne]
  have eqM (i) : maximalE 1 (f i) = maximal 1 (g i) := by
    funext x
    refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
    exact cond_absolutelyContinuous.ae_le (eq.mono fun y hy => (hy i).symm)
  let G := fun x => seqNorm u (fun i => ‖g i x‖ₑ)
  have hG : Measurable G := seqM (v := fun i x => ‖g i x‖ₑ) fun i => (hg i).enorm
  have ep : eLpNorm G (.ofReal p) (weighted w) ^ p = ∫⁻ x, power p u f x ∂weighted w := by
    rw [normPower hp hG.aestronglyMeasurable]
    apply lintegral_congr_ae
    filter_upwards [(show weighted w ≪ volume from withDensity_absolutelyContinuous _ _).ae_le eq] with x hx
    unfold G power
    simp only [hx]
  have hm : MemLp G (.ofReal p) (weighted w) :=
    (ENNReal.rpow_lt_top_iff_of_pos hp).mp (ep.trans_lt (lt_top_iff_ne_top.mpr ht))
  obtain ⟨hF,hb⟩ := hC g (fun i => (hg i).aestronglyMeasurable) hm
  have h := ENNReal.rpow_le_rpow hb hp.le
  rw [normPower hp hF.aestronglyMeasurable, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ep] at h
  simp_rw [eqM]
  exact h.trans (mul_le_mul_left (le_add_of_nonneg_right zero_le_one) _)

private def LM (f : ℝ → ℝ≥0∞) (x : ℝ) := maximalE 1 (f ∘ line) (line.symm x)

private lemma lineEst {w : ℝ → ℝ} (hw : LineAh p w) (hu : 1 < u) :
    Estimate p u (weighted w) LM := by
  have hh : Ah 1 p (w ∘ line) := by
    have h := Diagonal.product (1 : Axis 1) (v := fun _ => w) hw.1 (fun _ => hw)
    have he : productWeight (d := 1) (fun _ => w) = w ∘ line := by
      funext x
      simp only [productWeight, Fin.prod_univ_one]
      rfl
    rwa [he] at h
  have mp : MeasurePreserving line (weighted (w ∘ line)) (weighted w) :=
    densityMP lineVol (fun x => ENNReal.ofReal (w x))
  obtain ⟨C,hn,ht,hC⟩ := cubes hh hu
  refine ⟨C,hn,ht,?_⟩
  intro ι hι f hf
  rw [← mp.lintegral_comp_emb line.measurableEmbedding, ← mp.lintegral_comp_emb line.measurableEmbedding]
  simp only [power, LM, MeasurableEquiv.symm_apply_apply]
  exact hC (fun i => f i ∘ line) fun i => (hf i).comp line.measurable

private lemma lineDom (f : ℝ → ℝ≥0∞) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ y, f y ∂cond volume (interval x r)) ≤ LM f x := by
  have mp := lineBox (line.symm x) hr
  rw [MeasurableEquiv.apply_symm_apply] at mp
  rw [← mp.lintegral_comp_emb line.measurableEmbedding]
  unfold LM maximalE
  exact le_iSup₂_of_le r hr le_rfl

private def first (f : ℝ × X → ℝ≥0∞) (z : ℝ × X) :=
  LM (fun t => f (t,z.2)) z.1

private lemma firstM {f : ℝ × X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (first f) :=
  measMax (a := (1 : Axis 1)) (fun _ => le_rfl)
    (c := fun z : ℝ × X => line.symm z.1) (line.symm.measurable.comp measurable_fst)
    (f := fun z y => f (line y,z.2))
    (hf.comp ((line.measurable.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))

private lemma maxM {a : Axis d} (ha : Valid a) {f : Euclidean d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (maximalE a f) :=
  measMax ha measurable_id (f := fun _ => f) (hf.comp measurable_snd)

private lemma probBox (a : Axis d) (x : Euclidean d) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (cond volume (box a x r)) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Diagonal.volumeBox a x hr]; positivity
  · rw [Diagonal.volumeBox a x hr]; exact ENNReal.ofReal_ne_top

/-- Average first along the head coordinate, then take the maximal average
over the remaining box. The head radius can be chosen independently. -/
private lemma splitDom {a : Axis (d+1)} {f : Euclidean (d+1) → ℝ≥0∞} (hf : Measurable f)
    (z : ℝ × Euclidean d) :
    maximalE a f ((splitE d).symm z) ≤
      maximalE (tail a) (fun y => first (f ∘ (splitE d).symm) (z.1,y)) z.2 := by
  let e := splitE d
  let g := f ∘ e.symm
  have hg := hf.comp e.symm.measurable
  unfold maximalE
  refine iSup₂_le fun r hr => le_iSup₂_of_le r hr ?_
  have mp := splitBox a (e.symm z) hr
  change MeasurePreserving e _ ((cond volume (interval (e (e.symm z)).1 (r ^ a 0))).prod
    (cond volume (box (tail a) (e (e.symm z)).2 r))) at mp
  rw [MeasurableEquiv.apply_symm_apply] at mp
  have h1 : IsProbabilityMeasure (cond volume (interval z.1 (r ^ a 0))) := by
    have h := sides_prob a (e.symm z) hr 0
    change IsProbabilityMeasure (cond volume (interval (e (e.symm z)).1 (r ^ a 0))) at h
    rwa [MeasurableEquiv.apply_symm_apply] at h
  have h2 := probBox (tail a) z.2 hr
  rw [← (MeasurePreserving.symm e mp).lintegral_comp_emb e.symm.measurableEmbedding f,
    lintegral_prod_symm (fun z => f (e.symm z)) hg.aemeasurable]
  exact lintegral_mono fun y => lineDom (fun t => g (t,y)) z.1 (Real.rpow_pos_of_pos hr _)

private lemma zeroEst (a : Axis 0) (μ : Measure (Euclidean 0)) (hp : 0 < p) :
    Estimate p u μ (maximalE a) := by
  refine ⟨1,one_ne_zero,ENNReal.one_ne_top,?_⟩
  intro ι hι f hf
  rw [one_mul]
  refine lintegral_mono fun x => ENNReal.rpow_le_rpow (seqMono fun i => ?_) hp.le
  unfold maximalE
  refine iSup₂_le fun r hr => ?_
  have := probBox a x hr
  have eq : f i = fun _ => f i x := funext fun y => congrArg _ (Subsingleton.elim y x)
  conv => lhs; rw [eq]
  simp

/-- Apply the tail estimate with the head fixed, exchange integration order,
then apply the line estimate with the tail fixed. -/
private lemma productEst {a : Axis d} (ha : Valid a) {v : Fin d → ℝ → ℝ}
    (hp : 1 < p) (hv : ∀ i, LineAh p (v i)) (hu : 1 < u) :
    Estimate p u (weighted (productWeight v)) (maximalE a) := by
  induction d with
  | zero => exact zeroEst _ _ (zero_lt_one.trans hp)
  | succ d ih =>
    obtain ⟨A,hA,hAt,ba⟩ := lineEst (hv 0) hu
    obtain ⟨B,hB,hBt,bb⟩ := ih (a := tail a) (v := tail v) (fun i => ha _) (fun i => hv _)
    refine ⟨B*A, mul_ne_zero hB hA, ENNReal.mul_ne_top hBt hAt, ?_⟩
    intro ι hι f hf
    let μ := weighted (v 0)
    let ν := weighted (productWeight (tail v))
    have : SigmaFinite μ := by unfold μ weighted; infer_instance
    have : SigmaFinite ν := by unfold ν weighted; infer_instance
    let e := (splitE d).symm
    have mp : MeasurePreserving e (μ.prod ν) (weighted (productWeight v)) :=
      MeasurePreserving.symm (splitE d) (splitW hv)
    let g := fun i => f i ∘ e
    let k := fun i => first (g i)
    let l := fun i => maximalE a (f i) ∘ e
    have hg (i) : Measurable (g i) := (hf i).comp e.measurable
    have hk (i) : Measurable (k i) := firstM (hg i)
    have hl (i) : Measurable (l i) := (maxM ha (hf i)).comp e.measurable
    rw [← mp.lintegral_comp_emb e.measurableEmbedding, ← mp.lintegral_comp_emb e.measurableEmbedding]
    change (∫⁻ z, power p u l z ∂μ.prod ν) ≤ B * A * ∫⁻ z, power p u g z ∂μ.prod ν
    rw [mul_assoc]
    refine le_trans (b := B * ∫⁻ z, power p u k z ∂μ.prod ν) ?_ (mul_le_mul_right ?_ _)
    · rw [lintegral_prod _ (powerM hl).aemeasurable, lintegral_prod _ (powerM hk).aemeasurable,
        ← lintegral_const_mul' _ _ hBt]
      refine lintegral_mono fun x => le_trans ?_ (bb (fun i y => k i (x,y))
        (fun i => (hk i).comp (measurable_const.prodMk measurable_id)))
      exact lintegral_mono fun y => ENNReal.rpow_le_rpow (seqMono fun i =>
        splitDom (a := a) (hf i) (x,y)) (zero_le_one.trans hp.le)
    · rw [lintegral_prod_symm _ (powerM hk).aemeasurable,
        lintegral_prod_symm _ (powerM hg).aemeasurable, ← lintegral_const_mul' _ _ hAt]
      exact lintegral_mono fun y => ba (fun i x => g i (x,y))
        (fun i => (hg i).comp (measurable_id.prodMk measurable_const))

theorem vector : vectorType := by
  intro d hd p w a H u hu
  obtain ⟨ha,hp,hw⟩ := H
  rcases hw with ⟨rfl,hw⟩ | ⟨v,rfl,hv⟩
  · exact CubeVector.vector hw hu
  obtain ⟨C,-,ht,hC⟩ := productEst ha hp hv hu
  have hp' := zero_lt_one.trans hp
  let B := (C ^ p⁻¹).toNNReal
  have hB : (B : ℝ≥0∞) ^ p = C := by
    unfold B
    rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) ht),
      ENNReal.rpow_inv_rpow hp'.ne']
  refine ⟨B, ?_⟩
  intro ι hι f hf G F hG
  let μ := weighted (productWeight v)
  let g := fun i => (hf i).enorm.mk (fun x => ‖f i x‖ₑ)
  have hg (i) : Measurable (g i) := (hf i).enorm.measurable_mk
  have eq : ∀ᵐ x ∂volume, ∀ i, ‖f i x‖ₑ = g i x :=
    ae_all_iff.mpr fun i => (hf i).enorm.ae_eq_mk
  have eqM (i) : maximal a (f i) = maximalE a (g i) := by
    funext x
    refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
    exact cond_absolutelyContinuous.ae_le (eq.mono fun y hy => hy i)
  have hm : Measurable F := by
    unfold F
    simp_rw [eqM]
    exact seqM (v := fun i => maximalE a (g i)) fun i => maxM ha (hg i)
  have ep : (∫⁻ x, G x ^ p ∂μ) = ∫⁻ x, power p u g x ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [(show μ ≪ volume from withDensity_absolutelyContinuous _ _).ae_le eq] with x hx
    simp only [G, power, hx]
  have hb : eLpNorm F (.ofReal p) μ ≤ B * eLpNorm G (.ofReal p) μ := by
    rw [← ENNReal.rpow_le_rpow_iff hp', ENNReal.mul_rpow_of_nonneg _ _ hp'.le, hB,
      normPower hp' hm.aestronglyMeasurable, normPower hp' hG.aestronglyMeasurable, ep]
    unfold F
    simp_rw [eqM]
    exact hC g hg
  exact ⟨hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hG.eLpNorm_lt_top), hb⟩

theorem scalar : scalarType := by
  intro d hd p w a H
  have hw : Weight w := by
    rcases H.2.2 with ⟨_,h⟩ | ⟨v,rfl,h⟩
    · exact h.2.1
    · exact (Diagonal.product a H.2.1 h).2.1
  have hac : volume ≪ weighted w := withDensity_absolutelyContinuous'
    hw.1.ennreal_ofReal (hw.2.mono fun x hx => (ENNReal.ofReal_pos.mpr hx).ne')
  obtain ⟨C,hC⟩ := vector H (u := ∞) ENNReal.one_lt_top
  refine ⟨C,fun f hf => ?_⟩
  have h := hC (fun _ : Unit => f) (fun _ => hf.aestronglyMeasurable.mono_ac hac)
  simp only [seqNorm, ↓reduceIte, iSup_const] at h
  rw [eLpNorm_enorm f hf.aestronglyMeasurable] at h
  exact h ((eLpNorm_enorm f hf.aestronglyMeasurable).trans_lt hf.eLpNorm_lt_top)

end JointAnalysis.AN11.WeightedAverages
