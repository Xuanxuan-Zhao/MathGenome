import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BesovCharts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Differences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BandBounds
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference (EuclideanLp difference dyadicSample dyadicRadius)
open Specs.JointAnalysis.AN11.BesovCharts
namespace JointAnalysis.AN11.BesovCharts
set_option backward.isDefEq.respectTransparency false
open private AN06.FunctionSpaces.dyadicWeight dyadicWeight_pos summable_dyadicWeight
  scaleOffset shiftRight offset_sum_le sequenceNorm_weighted_shifts_le translationDifference
  from MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference
open private FourierAN06.Scales.regular_reconstruction besovNorm_eq weighted_scale_le
  difference_eq_clm from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BesovToHigherDifferences

local notation "weight" => AN06.FunctionSpaces.dyadicWeight
variable {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

-- Adapted from MathGenome BesovToHigherDifferences, with a separate input size u.
private theorem sample_bound {s : ℝ} {C : ℝ≥0∞} (m : ℕ)
    (g : ℕ → EuclideanLp d p) (hgs : Summable g) (a : ℕ → ℝ≥0∞)
    (u : ℕ → ℝ≥0∞) (ha : ∀ j, a j = ENNReal.ofReal (weight s j) * u j)
    (hg : ∀ (j : ℕ) (h : Euclidean d), ‖difference m h (g j)‖ₑ ≤
      C * ENNReal.ofReal (min 1 (((2 : ℝ) ^ j * ‖h‖) ^ m)) * u j) (k : ℕ) :
    dyadicSample m s (∑' j, g j) k ≤
      C * ∑' n, ENNReal.ofReal (weight (max (s - m) (-s)) n) *
        (shiftRight a n k + a (k + n)) := by
  let w (n : ℕ) := ENNReal.ofReal (weight (max (s - m) (-s)) n)
  change ENNReal.ofReal (weight s k) * (⨆ h : Euclidean d, ⨆ _ : ‖h‖ ≤ dyadicRadius k,
    ‖difference m h (∑' j, g j)‖ₑ) ≤ _
  simp only [ENNReal.mul_iSup]
  apply iSup_le
  intro h
  apply iSup_le
  intro hh
  have hcomm : difference m h (∑' j, g j) = ∑' j, difference m h (g j) := by
    simp only [difference_eq_clm, (translationDifference h ^ m).map_tsum hgs]
  rw [hcomm]
  have hsum := tsum_of_enorm_bounded (f := fun j => difference m h (g j))
    (g := fun j => ‖difference m h (g j)‖ₑ) ENNReal.summable.hasSum (fun _ => le_rfl)
  refine (mul_le_mul_right hsum _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' j, C * (w (scaleOffset j k) * a j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply (mul_le_mul_right (hg j h) _).trans
      rw [ha j]
      have hr : 0 ≤ (2 : ℝ) ^ j * ‖h‖ := by positivity
      have hle := (mul_le_mul_of_nonneg_left
        (min_le_min le_rfl (pow_le_pow_left₀ hr (mul_le_mul_of_nonneg_left hh (by positivity)) m))
        (dyadicWeight_pos s k).le).trans (weighted_scale_le m s j k)
      calc
        _ = C * (ENNReal.ofReal (weight s k * min 1 (((2 : ℝ) ^ j * ‖h‖) ^ m)) * u j) := by
          rw [ENNReal.ofReal_mul (dyadicWeight_pos _ _).le]
          ac_rfl
        _ ≤ C * (ENNReal.ofReal
            (weight (max (s - m) (-s)) (scaleOffset j k) * weight s j) * u j) :=
          mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _) _
        _ = _ := by
          rw [ENNReal.ofReal_mul (dyadicWeight_pos _ _).le, mul_assoc]
    _ = C * ∑' j, w (scaleOffset j k) * a j := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (offset_sum_le a w k) _

private theorem sequence_bound {s : ℝ} {C : ℝ≥0∞} (m : ℕ) (hq : 1 ≤ q)
    (g : ℕ → EuclideanLp d p) (hgs : Summable g) (a : ℕ → ℝ≥0∞)
    (u : ℕ → ℝ≥0∞) (ha : ∀ j, a j = ENNReal.ofReal (weight s j) * u j)
    (hg : ∀ (j : ℕ) (h : Euclidean d), ‖difference m h (g j)‖ₑ ≤
      C * ENNReal.ofReal (min 1 (((2 : ℝ) ^ j * ‖h‖) ^ m)) * u j) :
    eLpNorm (dyadicSample m s (∑' j, g j)) q Measure.count ≤
      (C * (∑' n, ENNReal.ofReal (weight (max (s - m) (-s)) n)) * 2) *
        eLpNorm a q Measure.count := by
  let w (n : ℕ) := ENNReal.ofReal (weight (max (s - m) (-s)) n)
  let b (k : ℕ) := ∑' n, w n * (shiftRight a n k + a (k + n))
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  calc
    _ ≤ eLpNorm (fun k => C * b k) q Measure.count :=
      eLpNorm_mono_enorm StronglyMeasurable.of_discrete.aestronglyMeasurable
        (fun k => by simpa only [enorm_eq_self] using sample_bound m g hgs a u ha hg k)
    _ = C * eLpNorm b q Measure.count :=
      eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable
    _ ≤ C * ((∑' n, w n) * (2 * eLpNorm a q Measure.count)) :=
      mul_le_mul_right (sequenceNorm_weighted_shifts_le hq a w) _
    _ = _ := by simp only [mul_assoc, w]

theorem bounded_of_blocks (blocks : blockEstimateType) : boundedType := by
  intro d hd r s p hp hpfin hs a
  obtain ⟨m, hsm⟩ := exists_nat_gt s
  have hm : 0 < m := by exact_mod_cast (hs.trans hsm)
  obtain ⟨L, hL, C, hC, hblock⟩ := blocks hd r s p hpfin m hs hsm a
  obtain ⟨⟨A, B, _, hA, _, _, bounds⟩, _⟩ :=
    Differences.diagonalDifferences hd r s p hpfin m hs hsm
  obtain ⟨D, _, hD, comp⟩ :=
    FourierAN06.Scales.HigherDifference.norm_comparison m s p hm hs hsm hp.out
  let W := ∑' n, ENNReal.ofReal (weight (max (s - m) (-s)) n)
  have hW : W < ∞ :=
    (summable_dyadicWeight (max_lt (sub_neg.mpr hsm) (neg_neg_of_pos hs))).tsum_ofReal_lt_top
  let K := ENNReal.ofReal (∑' j, weight (-s) j)
  let E := ‖L‖ₑ * K + C * W * 2
  have hE : E < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top,
     ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hW) (by simp)⟩
  refine ⟨L, hL, 1 + A * (D * E), ENNReal.add_lt_top.mpr
    ⟨by simp, ENNReal.mul_lt_top hA (ENNReal.mul_lt_top hD hE)⟩, fun f => ?_⟩
  rw [add_mul, one_mul]
  by_cases hfin : normB r s f < ∞
  · obtain ⟨g, _, hgs, hg, hseq, hf, hLp⟩ :=
      FourierAN06.Scales.regular_reconstruction r hs hp.out (Tempered.regularLp f) hfin
    have heq : ∑' j, g j = f := AN06.Fourier.Tempered.regularLp_injective hf
    rw [heq] at hLp
    have hcount : eLpNorm (dyadicSample m s (L f)) p Measure.count ≤
        C * W * 2 * normB r s f := by
      have ht := hgs.of_norm.hasSum.mapL L
      rw [heq] at ht
      rw [← ht.tsum_eq]
      refine le_trans ?_ (le_of_eq (congrArg (C * W * 2 * ·) (besovNorm_eq (p := p) (q := p) r s (Tempered.regularLp f)).symm))
      exact sequence_bound m hp.out (fun j => L (g j)) ht.summable _ (fun j => ‖g j‖ₑ)
        hseq (fun j => hblock j _ (g j) (hg j))
    have hop : ‖L f‖ₑ ≤ ‖L‖ₑ * ‖f‖ₑ := by
      simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (L.le_opNorm f)
    refine le_add_left ((bounds (L f)).1.trans ?_)
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_right
    refine (comp (L f)).1.trans ?_
    apply mul_le_mul_right
    unfold E
    rw [add_mul, mul_assoc ‖L‖ₑ]
    exact add_le_add (hop.trans (mul_le_mul_right hLp _)) hcount
  · rw [eq_top_iff.mpr (not_lt.mp hfin), top_add]
    exact le_top

private theorem norm_sum_bound {ι : Type} [Fintype ι] (r : InhomogeneousResolution d)
    (s : ℝ) (f : ι → EuclideanLp d p) :
    normB r s (∑ i, f i) ≤ ∑ i, normB r s (f i) := by
  classical
  by_cases h : ∀ i, normB r s (f i) ≠ ∞
  · obtain ⟨S, hS, core, _⟩ :=
      (C06_01.inhomogeneousBesovBanach r s p p Fact.out Fact.out).1
    let : Norm S := ⟨fun x => (inhomogeneousBesovNorm r s p p x.1).toReal⟩
    let : NormedAddCommGroup S := NormedAddCommGroup.ofCore core
    let g : ι → S := fun i => ⟨Tempered.regularLp (f i), by
      change _ ∈ (S : Set (Tempered.Distribution d))
      rw [hS]
      exact lt_top_iff_ne_top.mpr (h i)⟩
    have he : (∑ i, g i).val = Tempered.regularLp (∑ i, f i) := by
      rw [Submodule.coe_sum, map_sum]
    have hf := (∑ i, g i).property
    change _ ∈ (S : Set (Tempered.Distribution d)) at hf
    rw [hS, he] at hf
    apply (ENNReal.toReal_le_toReal (ne_of_lt hf) (ENNReal.sum_ne_top.mpr (fun i _ => h i))).mp
    rw [ENNReal.toReal_sum (fun i _ => h i)]
    unfold normB
    rw [← he]
    exact norm_sum_le Finset.univ g
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact le_trans (hi ▸ le_top : normB r s (∑ i, f i) ≤ normB r s (f i))
      (Finset.single_le_sum (f := fun i => normB r s (f i)) (fun _ _ => zero_le) (Finset.mem_univ i))

private theorem atlas_one_way (hb : boundedType) (hd : 0 < d)
    (r : InhomogeneousResolution d) (s : ℝ) (hp : p < ∞) (hs : 0 < s)
    {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ι → Transition d) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (f : ι → EuclideanLp d p) (g : κ → EuclideanLp d p),
      Recharts a f g → (∑ k, normB r s (g k)) ≤ C * ∑ i, normB r s (f i) := by
  classical
  choose L acts C fin bound using fun k i => hb hd r s p hp hs (a k i)
  refine ⟨∑ k, ∑ i, C k i, ENNReal.sum_lt_top.mpr (fun k _ =>
    ENNReal.sum_lt_top.mpr (fun i _ => fin k i)), fun f g hg => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have h : g k = ∑ i, L k i (f i) := by
    apply Lp.ext
    refine (hg k).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum _ _).symm)
    filter_upwards [ae_all_iff.mpr (fun i => (acts k i (f i)).symm)] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  rw [h, Finset.sum_mul]
  refine (norm_sum_bound r s _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (bound k i (f i)).trans (mul_le_mul_right
    (Finset.single_le_sum (f := fun i => normB r s (f i)) (fun _ _ => zero_le)
      (Finset.mem_univ i)) _)

theorem atlas_of_bounded (hb : boundedType) : atlasType := by
  intro d hd r s p hp hpfin hs ι κ _ _ a b
  obtain ⟨C, hc, ha⟩ := atlas_one_way hb hd r s hpfin hs a
  obtain ⟨D, hd', hb'⟩ := atlas_one_way hb hd r s hpfin hs b
  exact ⟨C + D, ENNReal.add_lt_top.mpr ⟨hc, hd'⟩, fun f g h k =>
    ⟨(ha f g h).trans (mul_le_mul_left le_self_add _),
     (hb' g f k).trans (mul_le_mul_left le_add_self _)⟩⟩
open scoped NNReal
open MeasureTheory.Measure in
private theorem volume_image_le {A : Set (Euclidean d)} {f : Euclidean d → Euclidean d}
    {K : ℝ≥0} (hf : LipschitzOnWith K f A) :
    volume (f '' A) ≤ (K : ℝ≥0∞) ^ d * volume A := by
  let μ : Measure (Euclidean d) := hausdorffMeasure (Module.finrank ℝ (Euclidean d))
  have hv := isAddLeftInvariant_eq_smul (volume : Measure (Euclidean d)) μ
  have hi := hf.hausdorffMeasure_image_le
    (show (0 : ℝ) ≤ Module.finrank ℝ (Euclidean d) from Nat.cast_nonneg _)
  have hi' : μ (f '' A) ≤ (K : ℝ≥0∞) ^ d * μ A := by
    simpa [μ, Euclidean, ENNReal.rpow_natCast] using hi
  have hvA := congrArg (fun ν : Measure (Euclidean d) => ν A) hv
  have hvI := congrArg (fun ν : Measure (Euclidean d) => ν (f '' A)) hv
  rw [hvA, hvI]
  change (addHaarScalarFactor (volume : Measure (Euclidean d)) μ : ℝ≥0∞) * μ (f '' A) ≤
    (K : ℝ≥0∞) ^ d * ((addHaarScalarFactor (volume : Measure (Euclidean d)) μ : ℝ≥0∞) * μ A)
  calc
    _ ≤ (addHaarScalarFactor (volume : Measure (Euclidean d)) μ : ℝ≥0∞) *
        ((K : ℝ≥0∞) ^ d * μ A) := by gcongr
    _ = _ := by ac_rfl


theorem distortion (a : Transition d) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      (volume.restrict (tsupport a.cutoff)).map a.change ≤ c • volume := by
  let S := tsupport a.cutoff
  have hc : IsCompact (a.change '' S) :=
    a.compact.image_of_continuousOn (a.change.continuousOn.mono a.interior)
  have hl : LocallyLipschitzOn (a.change '' S) a.change.symm := by
    rintro _ ⟨x, hx, rfl⟩
    have h := a.change.map_source (a.interior hx)
    obtain ⟨K, t, ht, hK⟩ := ((a.inverseSmooth.contDiffAt
      (a.change.open_target.mem_nhds h)).of_le (show (1 : WithTop ℕ∞) ≤ _ by simp)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact hc
  refine ⟨(K : ℝ≥0∞)^d, by finiteness, ?_⟩
  have hs : MeasurableSet S := (isClosed_tsupport _).measurableSet
  have hm : AEMeasurable a.change (volume.restrict S) :=
    (a.change.continuousOn.mono a.interior).aemeasurable hs
  apply Measure.le_iff.mpr
  intro t ht
  rw [Measure.map_apply_of_aemeasurable hm ht, Measure.restrict_apply' hs,
    Measure.smul_apply, smul_eq_mul]
  have hi : a.change ⁻¹' t ∩ S ⊆ a.change.symm '' (t ∩ a.change '' S) := by
    intro x hx
    exact ⟨a.change x, ⟨hx.1, x, hx.2, rfl⟩, a.change.left_inv (a.interior hx.2)⟩
  exact (measure_mono hi).trans ((volume_image_le (hK.mono inter_subset_right)).trans
    (mul_le_mul_right (measure_mono inter_subset_left) _))

theorem localize_eq (a : Transition d) (f : Euclidean d → ℂ) :
    a.localize f = (tsupport a.cutoff).indicator (fun x => a.cutoff x * f (a.change x)) := by
  ext x
  by_cases hx : x ∈ tsupport a.cutoff
  · simp [Transition.localize, hx, a.interior hx]
  · simp [Transition.localize, hx, image_eq_zero_of_notMem_tsupport hx, Set.indicator]

theorem localize_congr (a : Transition d) {f g : Euclidean d → ℂ} (h : f =ᵐ[volume] g) :
    a.localize f =ᵐ[volume] a.localize g := by
  obtain ⟨c, _, hc⟩ := distortion a
  have hs := (isClosed_tsupport a.cutoff).measurableSet
  have hm : AEMeasurable a.change (volume.restrict (tsupport a.cutoff)) :=
    (a.change.continuousOn.mono a.interior).aemeasurable hs
  have he := ae_of_ae_map hm (ae_mono hc (Measure.ae_smul_measure h c))
  rw [localize_eq, localize_eq]
  filter_upwards [ae_restrict_iff' hs |>.mp he] with x hx
  by_cases hx' : x ∈ tsupport a.cutoff
  · simp only [indicator_of_mem hx', hx hx']
  · simp [hx']

theorem localize_bound (a : Transition d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ f : EuclideanLp d p,
      MeasureTheory.MemLp (a.localize f) p volume ∧ eLpNorm (a.localize f) p volume ≤ B * ‖f‖ₑ := by
  obtain ⟨c, hc, hmap⟩ := distortion a
  obtain ⟨M, hM⟩ := a.compact.exists_bound_of_continuous a.regular.continuous
  refine ⟨ENNReal.ofReal M * c ^ (1 / p).toReal, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hc).ne, fun f => ?_⟩
  have hs := (isClosed_tsupport a.cutoff).measurableSet
  let μ := (volume : Measure (Euclidean d)).restrict (tsupport a.cutoff)
  have hm : AEMeasurable a.change μ :=
    (a.change.continuousOn.mono a.interior).aemeasurable hs
  have hm' : AEStronglyMeasurable (fun x => a.cutoff x * f (a.change x)) μ :=
    a.regular.continuous.aestronglyMeasurable.mul
      (((Lp.stronglyMeasurable f).measurable.comp_aemeasurable hm).aestronglyMeasurable)
  have hb : eLpNorm (a.localize f) p volume ≤
      ENNReal.ofReal M * c ^ (1 / p).toReal * ‖f‖ₑ := by
    rw [localize_eq, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, mul_assoc]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := f ∘ a.change) (c := M) hm'
      (Eventually.of_forall fun x => ?_) p).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
    · rw [← eLpNorm_map_measure (Lp.stronglyMeasurable f).aestronglyMeasurable hm, Lp.enorm_def]
      exact mul_le_mul_right (eLpNorm_le_of_measure_le_smul hmap) _
  refine ⟨hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hc)) (by simp)), hb⟩

theorem exists_operator (a : Transition d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ L : EuclideanLp d p →L[ℂ] EuclideanLp d p, Acts a L := by
  obtain ⟨B, hB, hb⟩ := localize_bound a p
  let F (f : EuclideanLp d p) := (hb f).1.toLp _
  have hF (f : EuclideanLp d p) : (F f : Euclidean d → ℂ) =ᵐ[volume] a.localize f :=
    (hb f).1.coeFn_toLp
  let A : EuclideanLp d p →ₗ[ℂ] EuclideanLp d p :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        refine ((hF _).trans (localize_congr a (Lp.coeFn_add f g))).trans ?_
        filter_upwards [hF f, hF g, Lp.coeFn_add (F f) (F g)] with x hx hy hz
        rw [hz, Pi.add_apply, hx, hy]
        by_cases h : x ∈ a.change.source <;> simp [Transition.localize, h, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        refine ((hF _).trans (localize_congr a (Lp.coeFn_smul c f))).trans ?_
        filter_upwards [hF f, Lp.coeFn_smul c (F f)] with x hx hz
        rw [RingHom.id_apply, hz, Pi.smul_apply, hx]
        by_cases h : x ∈ a.change.source <;>
          simp [Transition.localize, h, smul_eq_mul, mul_left_comm] }
  have hA (f : EuclideanLp d p) : ‖A f‖ ≤ B.toReal * ‖f‖ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hB (by simp))
      ((Lp.enorm_toLp (hb f).1).trans_le (hb f).2)
    rw [ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at h
    exact h
  exact ⟨A.mkContinuous _ hA, hF⟩

omit [Fact (1 ≤ p)] in
private theorem moment {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hp : p ≠ 0) (ht : p ≠ ∞) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hf, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ (ENNReal.toReal_pos hp ht).ne', ENNReal.rpow_one]

private theorem segment_bound (hp : p < ∞) (h : Euclidean d) {F G : Euclidean d → ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ x (t : ℝ), HasDerivAt (fun u : ℝ => F (x + u • h)) (G (x + t • h)) t) :
    eLpNorm (fun x => F (x + h) - F x) p volume ≤ eLpNorm G p volume := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hp1 : 1 ≤ p := Fact.out
  have hp0 := (zero_lt_one.trans_le hp1).ne'
  have hr := ENNReal.toReal_pos hp0 hp.ne
  have aux (x : Euclidean d) : ‖F (x + h) - F x‖ₑ ^ p.toReal ≤
      ∫⁻ t, ‖G (x + t • h)‖ₑ ^ p.toReal ∂μ := by
    have hc : Continuous (fun t : ℝ => G (x + t • h)) := by fun_prop
    have eq : (∫ t, G (x + t • h) ∂μ) = F (x + h) - F x := by
      simpa [intervalIntegral.integral_of_le zero_le_one, μ] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
          (fun t _ => hd x t) (hc.intervalIntegrable 0 1))
    rw [← eq, ← moment (μ := μ) hc.aestronglyMeasurable hp0 hp.ne,
      ENNReal.rpow_le_rpow_iff hr]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hc.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le hp1
  rw [← ENNReal.rpow_le_rpow_iff hr, moment (by fun_prop) hp0 hp.ne,
    moment hG.aestronglyMeasurable hp0 hp.ne]
  refine (lintegral_mono aux).trans_eq ?_
  rw [lintegral_lintegral_swap]
  · have he (t : ℝ) := (measurePreserving_add_right volume (t • h)).lintegral_comp
      (hG.measurable.enorm.pow_const p.toReal)
    simp only [he, lintegral_const, measure_univ, mul_one]
  · unfold Function.uncurry
    fun_prop

open Specs.FourierAN06.Scales.HigherDifference (translate)

omit [Fact (1 ≤ p)] in
private theorem step_ae {f : EuclideanLp d p} {F : Euclidean d → ℂ}
    (hf : ⇑f =ᵐ[volume] F) (h : Euclidean d) :
    ⇑(translate h f - f) =ᵐ[volume] fun x => F (x + h) - F x := by
  filter_upwards [Lp.coeFn_sub (translate h f) f,
    FourierAN06.Scales.HigherDifference.translate_ae h f, hf,
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hf] with x h₁ h₂ h₃ h₄
  exact h₁.trans (congrArg₂ (· - ·) (h₂.trans h₄) h₃)

private theorem difference_derivative (hp : p < ∞) (m : ℕ) (h : Euclidean d)
    {f g : EuclideanLp d p} {F G : Euclidean d → ℂ}
    (hf : ⇑f =ᵐ[volume] F) (hg : ⇑g =ᵐ[volume] G)
    (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ x (t : ℝ), HasDerivAt (fun u : ℝ => F (x + u • h)) (G (x + t • h)) t) :
    ‖difference (m+1) h f‖ₑ ≤ ‖difference m h g‖ₑ := by
  induction m generalizing f g F G with
  | zero =>
    change ‖difference 1 h f‖ₑ ≤ ‖difference 0 h g‖ₑ
    simp [difference]
    rw [Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae (step_ae hf h), eLpNorm_congr_ae hg]
    exact segment_bound hp h hF hG hd
  | succ m ih =>
    have he (n : ℕ) (v : EuclideanLp d p) :
        difference (n+1) h v = difference n h (translate h v - v) := by
      simp [difference, pow_succ, Module.End.mul_apply]
    rw [he (m+1), he m]
    refine ih (step_ae hf h) (step_ae hg h) (by fun_prop) (by fun_prop) ?_
    intro x t
    simpa only [add_right_comm x h] using! (hd (x + h) t).sub (hd x t)


private theorem ae_block (r : InhomogeneousResolution d) (j : ℕ)
    (T : Tempered.Distribution d) (f : EuclideanLp d p)
    (hf : Tempered.regularLp f = inhomogeneousBlock r j T) :
    ⇑f =ᵐ[volume] inhomogeneousBlockFun r j T := by
  let b := InhomogeneousResolution.symbol r j
  have ht := FourierAN06.Scales.blockFun_temperate b T
  change Tempered.regularLp f = block b T at hf
  rw [← FourierAN06.Scales.regularFunction_blockFun b T ht] at hf
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp f).locallyIntegrable Fact.out)
    ht.1.continuous.locallyIntegrable
  intro φ hφ hc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have h₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ φ) := by fun_prop
  have eq := DFunLike.congr_fun hf (h₁.toSchwartzMap h₂)
  rw [AN06.Fourier.Tempered.regularLp_apply, AN06.Fourier.Tempered.regularFunction_apply] at eq
  simpa [Complex.real_smul] using! eq

private theorem ae_derivative (v : Euclidean d) {f g : EuclideanLp d p}
    {F : Euclidean d → ℂ} (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F)
    (hf : ⇑f =ᵐ[volume] F)
    (hg : Tempered.regularLp g = LineDeriv.lineDerivOp v (Tempered.regularLp f)) :
    ⇑g =ᵐ[volume] fun x => fderiv ℝ F x v := by
  have hD : Continuous (fun x => fderiv ℝ F x v) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable Fact.out)
    hD.locallyIntegrable
  intro φ hφ hc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have h₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := h₁.toSchwartzMap h₂
  have hψ : HasCompactSupport ⇑ψ := h₁
  have eq := DFunLike.congr_fun hg ψ
  rw [TemperedDistribution.lineDerivOp_apply_apply, AN06.Fourier.Tempered.regularLp_apply,
    AN06.Fourier.Tempered.regularLp_apply] at eq
  have hdψ : Continuous (fun x => fderiv ℝ (⇑ψ) x v) :=
    (h₂.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := ⇑ψ) (g := F) (v := v)
    ((hdψ.mul hF.continuous).integrable_of_hasCompactSupport (hψ.fderiv_apply ℝ v).mul_right)
    ((ψ.continuous.mul hD).integrable_of_hasCompactSupport hψ.mul_right)
    ((ψ.continuous.mul hF.continuous).integrable_of_hasCompactSupport hψ.mul_right)
    (fun x _ => h₂.differentiable (by simp) x) (fun x _ => hF.differentiable (by simp) x)
  have he : (∫ x, ψ x * g x) = ∫ x, ψ x * fderiv ℝ F x v := by
    rw [eq, hi]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, hx]
  simpa [ψ, Complex.real_smul] using! he

private abbrev basisVec (i : Fin d) : Euclidean d := EuclideanSpace.single i 1
private theorem expand (x : Euclidean d) :
    x = ∑ i, x i • basisVec i := by
  ext k
  simp [basisVec, Pi.single_apply]

open private FourierAN06.Scales.resolution_symbol_bound
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BesovToHigherDifferences

open Specs.JointAnalysis.AN11.BandBounds (partialD)

private theorem block_derivatives (r : InhomogeneousResolution d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (j : ℕ) (T : Tempered.Distribution d) (f : EuclideanLp d p),
    Tempered.regularLp f = inhomogeneousBlock r j T → ∀ i : Fin d,
    ∃ g : EuclideanLp d p,
      Tempered.regularLp g = inhomogeneousBlock r j (partialD (fun _ : Fin 1 => i) T) ∧
      (⇑g =ᵐ[volume] fun x => fderiv ℝ (inhomogeneousBlockFun r j T) x (basisVec i)) ∧
      ‖g‖ₑ ≤ C * ENNReal.ofReal ((2:ℝ)^j) * ‖f‖ₑ := by
  obtain ⟨n, hn⟩ := FourierAN06.Scales.resolution_symbol_bound r
  obtain ⟨C, hc, h⟩ := @BandBounds.bernstein d 1 ((2:ℝ)^n) (by positivity)
  refine ⟨C, lt_top_iff_ne_top.mpr hc, fun j T f hf i => ?_⟩
  let b := InhomogeneousResolution.symbol r j
  let w := fun _ : Fin 1 => i
  have hs : tsupport b.toFun ⊆ {ξ | ‖ξ‖ ≤ (2:ℝ)^n * 2^j} := by
    apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
    intro ξ hξ
    simpa [pow_add, mul_comm] using hn j ξ hξ
  obtain ⟨g, hg, hg'⟩ := h j w p f (by
    rw [hf]
    exact fun φ hφ => FourierAN06.Scales.block_frequencySupported b T φ (hφ.mono_right hs))
  refine ⟨g, hg.trans ?_, ae_derivative (basisVec i)
    (FourierAN06.Scales.blockFun_temperate b T).1 (ae_block r j T f hf) ?_, ?_⟩
  · rw [hf]
    exact BandBounds.partial_block w b T
  · rw [hg, BandBounds.partial_succ, BandBounds.partial_zero]
  · simpa only [pow_one, Lp.enorm_def] using hg'

local notation "smoothOrder" => (↑(⊤ : ℕ∞) : WithTop ℕ∞)

private theorem mul_smooth (a : Transition d) (u : Euclidean d → ℂ)
    (hu : ContDiffOn ℝ smoothOrder u a.change.source) :
    ContDiff ℝ smoothOrder (fun x => a.cutoff x * u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport a.cutoff
  · exact a.regular.contDiffAt.mul
      (hu.contDiffAt (a.change.open_source.mem_nhds (a.interior hx)))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport a.cutoff).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private def cutD (a : Transition d) (i : Fin d) : Transition d :=
  { a with
    cutoff := fun x => fderiv ℝ a.cutoff x (basisVec i)
    regular := (a.regular.fderiv_right (by simp)).clm_apply contDiff_const
    compact := a.compact.fderiv_apply ℝ _
    interior := (tsupport_fderiv_apply_subset ℝ _).trans a.interior }

private def jac (a : Transition d) (i k : Fin d) (x : Euclidean d) : ℂ :=
  (fderiv ℝ a.change x (basisVec i)) k

private def cutJ (a : Transition d) (i k : Fin d) : Transition d :=
  { a with
    cutoff := fun x => a.cutoff x * jac a i k x
    regular := mul_smooth a _ (by
      have h := (a.smooth.fderiv_of_isOpen (m := smoothOrder) a.change.open_source (by simp)).clm_apply
        (contDiffOn_const (c := basisVec i))
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn h))
    compact := a.compact.mul_right
    interior := tsupport_mul_subset_left.trans a.interior }

private theorem localize_prod (a : Transition d) (F : Euclidean d → ℂ) :
    a.localize F = a.cutoff * (F ∘ a.change) := by
  funext x
  rw [localize_eq]
  by_cases hx : x ∈ tsupport a.cutoff
  · exact indicator_of_mem hx _
  · simp [hx, image_eq_zero_of_notMem_tsupport hx]

private theorem localize_diff (a : Transition d) {F : Euclidean d → ℂ}
    (hF : ContDiff ℝ smoothOrder F) :
    ContDiff ℝ smoothOrder (a.localize F) := by
  rw [localize_prod]
  exact mul_smooth a _ (hF.comp_contDiffOn a.smooth)

private theorem chain (a : Transition d) {F : Euclidean d → ℂ}
    (hF : ContDiff ℝ smoothOrder F) (i : Fin d) (x : Euclidean d) :
    fderiv ℝ (a.localize F) x (basisVec i) =
      (cutD a i).localize F x +
      ∑ k, (cutJ a i k).localize (fun y => fderiv ℝ F y (basisVec k)) x := by
  simp only [localize_prod, Pi.mul_apply, Function.comp_apply]
  by_cases hx : x ∈ tsupport a.cutoff
  · have hc := (a.smooth.contDiffAt (a.change.open_source.mem_nhds (a.interior hx))).differentiableAt
      (by simp)
    have hf := hF.differentiable (by simp) (a.change x)
    rw [fderiv_mul (a.regular.differentiable (by simp) x) (hf.comp x hc),
      fderiv_comp x hf hc]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, Function.comp_apply, cutD, cutJ, jac]
    have he := congrArg (fderiv ℝ F (a.change x)) (expand (fderiv ℝ a.change x (basisVec i)))
    rw [he]
    simp only [map_sum, map_smul, Complex.real_smul, Finset.mul_sum, mul_assoc]
    rw [add_comm, mul_comm (F _)]
  · have he : x ∉ tsupport (a.cutoff * (F ∘ a.change)) :=
      fun h => hx (tsupport_mul_subset_left h)
    simp [cutD, cutJ, fderiv_of_notMem_tsupport ℝ he, fderiv_of_notMem_tsupport ℝ hx,
      image_eq_zero_of_notMem_tsupport hx]

private theorem gradient_step (hp : p < ∞) (m : ℕ) (h : Euclidean d)
    {f : EuclideanLp d p} {F : Euclidean d → ℂ} (hf : ⇑f =ᵐ[volume] F)
    (hF : ContDiff ℝ smoothOrder F) (g : Fin d → EuclideanLp d p)
    (hg : ∀ i, ⇑(g i) =ᵐ[volume] fun x => fderiv ℝ F x (basisVec i)) :
    ‖difference (m+1) h f‖ₑ ≤ ∑ i, ‖h‖ₑ * ‖difference m h (g i)‖ₑ := by
  let u := fun i => (h i : ℂ) • g i
  have hu : ⇑(∑ i, u i) =ᵐ[volume] fun x => fderiv ℝ F x h := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr hg, ae_all_iff.mpr (fun i =>
      Lp.coeFn_smul (h i : ℂ) (g i))] with x hx hy
    have he := congrArg (fderiv ℝ F x) (expand h)
    rw [he, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [u, hy i, Pi.smul_apply, hx i, map_smul, Complex.real_smul, smul_eq_mul]
  have hd (x : Euclidean d) (t : ℝ) :
      HasDerivAt (fun u : ℝ => F (x + u • h)) (fderiv ℝ F (x + t • h) h) t := by
    have ht : HasDerivAt (fun u : ℝ => x + u • h) h t := by
      simpa using! (((hasDerivAt_id' t).smul_const h).const_add x)
    exact ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht)
  refine (difference_derivative hp m h hf hu hF.continuous
    ((hF.continuous_fderiv (by simp)).clm_apply continuous_const) hd).trans ?_
  rw [map_sum]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [show u i = (h i : ℂ) • g i from rfl, map_smul, enorm_smul]
  apply mul_le_mul_left
  simp only [← ofReal_norm, Complex.norm_real]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le h i)

private def op (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Transition d) :=
  (exists_operator a p).choose

private theorem op_ae (a : Transition d) {f : EuclideanLp d p} {F : Euclidean d → ℂ}
    (hf : ⇑f =ᵐ[volume] F) : ⇑(op p a f) =ᵐ[volume] a.localize F :=
  ((exists_operator a p).choose_spec f).trans (localize_congr a hf)

private theorem gradient_ae (a : Transition d) {f : EuclideanLp d p} {F : Euclidean d → ℂ}
    (hf : ⇑f =ᵐ[volume] F) (hF : ContDiff ℝ smoothOrder F)
    (g : Fin d → EuclideanLp d p)
    (hg : ∀ k, ⇑(g k) =ᵐ[volume] fun x => fderiv ℝ F x (basisVec k)) (i : Fin d) :
    ⇑(op p (cutD a i) f + ∑ k, op p (cutJ a i k) (g k)) =ᵐ[volume]
      fun x => fderiv ℝ (a.localize F) x (basisVec i) := by
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [op_ae (cutD a i) hf, Lp.coeFn_fun_finsetSum Finset.univ
    (fun k => op p (cutJ a i k) (g k)),
    ae_all_iff.mpr (fun k => op_ae (cutJ a i k) (hg k))] with x hx hy hz
  rw [Pi.add_apply, hx, hy, chain a hF]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => hz k)

private theorem op_bound (a : Transition d) (f : EuclideanLp d p) :
    ‖op p a f‖ₑ ≤ ‖op p a‖ₑ * ‖f‖ₑ := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((op p a).le_opNorm f)

set_option maxHeartbeats 800000 in
private theorem small_step (r : InhomogeneousResolution d) (hp : p < ∞) (m : ℕ) :
    ∀ a : Transition d, ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (j : ℕ) (T : Tempered.Distribution d) (f : EuclideanLp d p),
    Tempered.regularLp f = inhomogeneousBlock r j T → ∀ h : Euclidean d,
    ‖difference m h (op p a f)‖ₑ ≤
      C * (ENNReal.ofReal ((2:ℝ)^j) * ‖h‖ₑ)^m * ‖f‖ₑ := by
  induction m with
  | zero =>
    intro a
    refine ⟨‖op p a‖ₑ, by simp, fun j T f _ h => ?_⟩
    simpa [difference] using op_bound a f
  | succ m ih =>
    intro a
    obtain ⟨B, hB, bern⟩ := block_derivatives r p
    choose C fin bound using ih
    let K (i : Fin d) := C (cutD a i) + ∑ k, C (cutJ a i k) * B
    have hK (i : Fin d) : K i < ∞ := ENNReal.add_lt_top.mpr
      ⟨fin _, ENNReal.sum_lt_top.mpr fun k _ => ENNReal.mul_lt_top (fin _) hB⟩
    refine ⟨∑ i, K i, ENNReal.sum_lt_top.mpr (fun i _ => hK i), fun j T f hf h => ?_⟩
    choose g hg hge hgn using bern j T f hf
    have hF : ContDiff ℝ smoothOrder (inhomogeneousBlockFun r j T) :=
      (FourierAN06.Scales.blockFun_temperate (InhomogeneousResolution.symbol r j) T).1
    have hae := ae_block r j T f hf
    let D (i : Fin d) := op p (cutD a i) f + ∑ k, op p (cutJ a i k) (g k)
    refine (gradient_step hp m h (op_ae a hae) (localize_diff a hF) D
      (gradient_ae a hae hF g hge)).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    let R := ENNReal.ofReal ((2:ℝ)^j)
    let V := (R * ‖h‖ₑ)^m
    have hR : 1 ≤ R := by
      simpa [R] using ENNReal.ofReal_le_ofReal
        (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j))
    have hD : ‖difference m h (D i)‖ₑ ≤ K i * V * (R * ‖f‖ₑ) := by
      unfold D
      rw [map_add, map_sum]
      refine (enorm_add_le _ _).trans ?_
      unfold K
      rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      apply add_le_add
      · exact (bound _ j T f hf h).trans
          (mul_le_mul_right (le_mul_of_one_le_left' hR) _)
      · refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (bound _ j _ _ (hg k) h).trans ((mul_le_mul_right (hgn k) _).trans_eq ?_)
        dsimp [V, R]
        ac_rfl
    refine (mul_le_mul_right hD ‖h‖ₑ).trans_eq ?_
    rw [pow_succ]
    dsimp [V, R]
    ac_rfl

theorem blockEstimate : blockEstimateType := by
  intro d _ r s p hp hpfin m _ _ a
  obtain ⟨C, hC, hsmall⟩ := small_step r hpfin m a
  refine ⟨op p a, (exists_operator a p).choose_spec, 2^m * ‖op p a‖ₑ + C,
    ENNReal.add_lt_top.mpr ⟨by finiteness, hC⟩, fun j T f hf h => ?_⟩
  rcases le_total 1 (((2:ℝ)^j * ‖h‖)^m) with hl | hl
  · rw [min_eq_left hl, ENNReal.ofReal_one, mul_one]
    refine (FourierAN06.Scales.HigherDifference.enorm_difference_le m h (op p a f)).trans ?_
    refine (mul_le_mul_right (op_bound a f) _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_self_add _
  · rw [min_eq_right hl, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul (by positivity), ofReal_norm]
    exact (hsmall j T f hf h).trans (mul_le_mul_left (mul_le_mul_left le_add_self _) _)

theorem bounded : boundedType := bounded_of_blocks blockEstimate

theorem atlas : atlasType := atlas_of_bounded bounded


/-- A boundary chart with one subordinate partition function. Smoothness is
expressed in its own coordinates, with the coordinate function extended by zero. -/
structure Patch (X : Type*) [TopologicalSpace X] (d : ℕ) where
  chart : OpenPartialHomeomorph X (Euclidean d)
  cutoff : X → ℂ
  compact : HasCompactSupport cutoff
  interior : tsupport cutoff ⊆ chart.source
  smooth : ContDiff ℝ smoothOrder (chart.target.indicator (cutoff ∘ chart.symm))

namespace Patch
variable {X : Type*} [TopologicalSpace X]

def piece (a : Patch X d) (u : X → ℂ) :=
  a.chart.target.indicator (fun x => a.cutoff (a.chart.symm x) * u (a.chart.symm x))

def Compatible (a b : Patch X d) : Prop :=
  ContDiffOn ℝ smoothOrder (a.chart.symm.trans b.chart)
    (a.chart.symm.trans b.chart).source

private theorem piece_eq (a : Patch X d) (u : X → ℂ) {x : Euclidean d}
    (hx : x ∈ a.chart.target) : a.piece u x = a.cutoff (a.chart.symm x) * u (a.chart.symm x) :=
  indicator_of_mem hx _

private theorem overlap (a b : Patch X d) (hab : a.Compatible b) (hba : b.Compatible a) :
    ∃ A : Transition d, ∀ u : X → ℂ,
      A.localize (b.piece u) = a.piece (fun y => b.cutoff y * u y) := by
  let e := a.chart.symm.trans b.chart
  let S := tsupport a.cutoff ∩ tsupport b.cutoff
  have ha : S ⊆ a.chart.source := inter_subset_left.trans a.interior
  have hs : IsCompact S := a.compact.inter_right (isClosed_tsupport _)
  have hk := hs.image_of_continuousOn (a.chart.continuousOn.mono ha)
  have hi : a.chart '' S ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    change a.chart y ∈ a.chart.target ∩ a.chart.symm ⁻¹' b.chart.source
    exact ⟨a.chart.map_source (ha hy), by
      rw [mem_preimage, a.chart.left_inv (ha hy)]
      exact b.interior hy.2⟩
  obtain ⟨V, hv, hkv, hve⟩ := hk.exists_isOpen_closure_subset
    (e.open_source.mem_nhdsSet.mpr hi)
  obtain ⟨ψ, hψ, _, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv hk.isClosed hkv
  let w := a.chart.target.indicator (a.cutoff ∘ a.chart.symm)
  have hw : HasCompactSupport w := by
    apply HasCompactSupport.of_support_subset_isCompact
      (a.compact.image_of_continuousOn (a.chart.continuousOn.mono a.interior))
    intro x hx
    by_cases h : x ∈ a.chart.target
    · refine ⟨a.chart.symm x, subset_tsupport _ ?_, a.chart.right_inv h⟩
      simpa [w, h, Function.mem_support] using hx
    · simp [w, h, Function.mem_support] at hx
  let z := Complex.ofRealCLM ∘ ψ
  have hz : tsupport z ⊆ e.source := by
    apply Subset.trans (closure_mono (show Function.support z ⊆ V from ?_)) hve
    rw [← hsupp]
    intro x hx
    simpa [z, Function.mem_support] using hx
  let A : Transition d := ⟨e, hab, hba, w * z, a.smooth.mul
    (Complex.ofRealCLM.contDiff.comp hψ), hw.mul_right, tsupport_mul_subset_right.trans hz⟩
  refine ⟨A, fun u => ?_⟩
  funext x
  let y := a.chart.symm x
  by_cases hx : x ∈ a.chart.target
  · rw [piece_eq a _ hx]
    have hy : y ∈ a.chart.source := a.chart.map_target hx
    by_cases hb : y ∈ b.chart.source
    · have he : x ∈ e.source := ⟨hx, hb⟩
      have eq : b.piece u (e x) = b.cutoff y * u y := by
        change b.piece u (b.chart y) = _
        rw [piece_eq b _ (b.chart.map_source hb), b.chart.left_inv hb]
      change e.source.indicator (fun x => w x * z x * b.piece u (e x)) x =
        a.cutoff y * (b.cutoff y * u y)
      rw [indicator_of_mem he, eq, show w x = a.cutoff y from indicator_of_mem hx _]
      by_cases h : y ∈ S
      · have hz1 := (hone x).mp ⟨y, h, a.chart.right_inv hx⟩
        simp [z, hz1]
      · by_cases h' : y ∈ tsupport a.cutoff
        · simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport b.cutoff from
            fun hh => h ⟨h', hh⟩)]
        · simp [image_eq_zero_of_notMem_tsupport h']
    · have he : x ∉ A.change.source := fun h => hb h.2
      have hz' : b.cutoff y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hb (b.interior h))
      rw [Transition.localize, indicator_of_notMem he]
      change 0 = a.cutoff y * (b.cutoff y * u y)
      simp [hz']
  · have he : x ∉ A.change.source := fun h => hx h.1
    rw [Transition.localize, indicator_of_notMem he, piece, indicator_of_notMem hx]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem rechart (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : ι → Patch X d) (b : κ → Patch X d)
    (ha : ∀ y, ∑ i, (a i).cutoff y = 1)
    (hab : ∀ i k, (a i).Compatible (b k)) (hba : ∀ k i, (b k).Compatible (a i)) :
    ∃ A : κ → ι → Transition d, ∀ (u : X → ℂ)
      (f : ι → EuclideanLp d p) (g : κ → EuclideanLp d p),
      (∀ i, ⇑(f i) =ᵐ[volume] (a i).piece u) →
      (∀ k, ⇑(g k) =ᵐ[volume] (b k).piece u) → Recharts A f g := by
  choose A hA using fun k i => overlap (b k) (a i) (hba k i) (hab i k)
  refine ⟨A, fun u f g hf hg k => (hg k).trans ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => localize_congr (A k i) (hf i))] with x hx
  simp_rw [hx, hA]
  by_cases h : x ∈ (b k).chart.target
  · simp only [piece_eq _ _ h, ← Finset.mul_sum, ← Finset.sum_mul, ha, one_mul]
  · simp [piece, h]

/-- Two partitions of unity, with arbitrary mutually smooth changes of
coordinates on overlaps. The constant is independent of the boundary data. -/
theorem compare_partitions (hd : 0 < d) (r : InhomogeneousResolution d)
    (hp : p < ∞) {s : ℝ} (hs : 0 < s)
    (a : ι → Patch X d) (b : κ → Patch X d)
    (ha : ∀ y, ∑ i, (a i).cutoff y = 1) (hb : ∀ y, ∑ k, (b k).cutoff y = 1)
    (hab : ∀ i k, (a i).Compatible (b k)) (hba : ∀ k i, (b k).Compatible (a i)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (u : X → ℂ)
      (f : ι → EuclideanLp d p) (g : κ → EuclideanLp d p),
      (∀ i, ⇑(f i) =ᵐ[volume] (a i).piece u) →
      (∀ k, ⇑(g k) =ᵐ[volume] (b k).piece u) →
      (∑ k, normB r s (g k)) ≤ C * ∑ i, normB r s (f i) ∧
      (∑ i, normB r s (f i)) ≤ C * ∑ k, normB r s (g k) := by
  obtain ⟨A, hA⟩ := rechart p a b ha hab hba
  obtain ⟨B, hB⟩ := rechart p b a hb hba hab
  obtain ⟨C, hc, h⟩ := atlas hd r s p hp hs A B
  exact ⟨C, hc, fun u f g hf hg => h f g (hA u f g hf hg) (hB u g f hg hf)⟩

end Patch
end JointAnalysis.AN11.BesovCharts
