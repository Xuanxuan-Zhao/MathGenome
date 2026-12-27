import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ExteriorEstimate
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.InteriorBoxes
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BoxPolynomials

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 ExpandedFA.PartIV.HardyWhitney Filter
open ExpandedFA.Distributions (Domain)
open scoped ENNReal ContDiff Topology
namespace JointAnalysis.AN11.Exterior
open BoxPoly

def extend : Expected.ExtensionType := @extension

variable {n j : ℕ} {𝕜 : Type} [RCLike 𝕜] (W : Cover n)
  (v : Jet (n+1) j 𝕜) (Q : W.S)

lemma self_adjacent : Q ∈ adjacent W Q := by
  rw [adjacent, Set.Finite.mem_toFinset]
  exact ⟨_, Q.val.center_mem_star, Q.val.center_mem_star⟩

lemma raised_subset : starBox W Q ⊆ rectangle W Q :=
  interior_mono (preimage_mono (W.contains Q Q
    ⟨_, Q.val.center_mem_star, Q.val.center_mem_star⟩))

lemma rectangle_subset : rectangle W Q ⊆ W.G :=
  fun x hx => by
    have h := @interior_subset _ _ (coords _ ⁻¹' Icc (W.lo Q) (W.hi Q)) x hx
    simpa using W.inside Q (coords _ x) h

lemma on_star {x : Space (n+1)} (hx : coords _ x ∈ Q.val.star) (b : W.S → 𝕜) :
    ∑ᶠ T, W.φ T (coords _ x) • b T =
      ∑ T ∈ adjacent W Q, W.φ T (coords _ x) • b T := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro T h
  rw [Finset.mem_coe, adjacent, Set.Finite.mem_toFinset]
  refine ⟨_, hx, W.supp T (subset_tsupport _ ?_)⟩
  intro he
  exact h (by simp [he])

def P (T : W.S) := polynomial (project (starBox W T) v)
def weight (T : W.S) := W.φ T ∘ coords (n+1)

lemma near_cube {x : Space (n+1)} (hx : x ∈ cube W Q) :
    extension W v =ᶠ[𝓝 x] fun y =>
      P W v Q y + ∑ T ∈ adjacent W Q, weight W T y • (P W v T y - P W v Q y) := by
  classical
  have h : coords _ x ∈ Metric.ball Q.val.center ((9 / 8) * Q.val.side / 2) := by
    change dist (coords _ x) Q.val.center ≤ 1 * Q.val.side / 2 at hx
    apply Metric.mem_ball.mpr
    linarith [Q.val.side_pos]
  filter_upwards [(coords _).continuous.continuousAt (Metric.isOpen_ball.mem_nhds h)] with y hy
  have hs : coords _ y ∈ Q.val.star := Metric.ball_subset_closedBall hy
  have hu : ∑ T ∈ adjacent W Q, W.φ T (coords _ y) = 1 := by
    rw [← W.unity _ ((W.geom.2.2.1 Q).2 hs)]
    symm
    apply finsum_eq_sum_of_support_subset
    intro T ht
    rw [Finset.mem_coe, adjacent, Set.Finite.mem_toFinset]
    exact ⟨_, hs, W.supp T (subset_tsupport _ ht)⟩
  change (∑ᶠ T, W.φ T (coords _ y) • P W v T y) = _
  rw [on_star W Q hs (fun T => P W v T y)]
  simp only [weight, Function.comp_apply, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hu, one_smul, add_sub_cancel]

lemma smooth_extension :
    ContDiffOn ℝ ∞ (extension W v) (coords _ ⁻¹' (W.U : Set _)) := by
  intro x hx
  change coords _ x ∈ (W.U : Set _) at hx
  rw [← W.geom.1] at hx
  obtain ⟨T,hT⟩ := mem_iUnion.mp hx
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq
    (ContDiff.contDiffAt ?_) (near_cube W v T hT))
  exact (polySmooth _).add (ContDiff.sum fun R _ =>
    ((W.smooth R).comp (coords _).contDiff).smul ((polySmooth _).sub (polySmooth _)))

section Sum
variable {ι X : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma count_norm (μ : ι → Measure X) (f : X → 𝕜) :
    eLpNorm f p (Measure.sum μ) =
      eLpNorm (fun i => eLpNorm f p (μ i)) p Measure.count := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hm := (measurable_of_countable (fun i => eLpNorm f p (μ i))).aestronglyMeasurable (μ := Measure.count)
  by_cases h : ∀ i, AEStronglyMeasurable f (μ i)
  · have h' := AEStronglyMeasurable.sum_measure h
    by_cases ht : p = ⊤
    · subst p
      rw [eLpNorm_exponent_top h', eLpNorm_exponent_top hm, eLpNormEssSup_count]
      apply le_antisymm
      · refine essSup_le_of_ae_le _ ?_
        apply Measure.ae_sum_iff.mpr
        intro i
        filter_upwards [ae_le_essSup (μ := μ i) (f := fun x => ‖f x‖ₑ)] with x hx
        exact hx.trans (by
          rw [← eLpNormEssSup_eq_essSup_enorm, ← eLpNorm_exponent_top (h i)]
          exact le_iSup (fun i => eLpNorm f ⊤ (μ i)) i)
      · apply iSup_le
        intro i
        rw [← eLpNorm_exponent_top h']
        exact eLpNorm_mono_measure f (Measure.le_sum μ i)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht h',
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hm, lintegral_sum_measure, lintegral_count]
    congr 1
    apply tsum_congr
    intro i
    change _ = (eLpNorm f p (μ i)) ^ p.toReal
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht (h i), one_div,
      ENNReal.rpow_inv_rpow (ENNReal.toReal_pos hp ht).ne']
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he : eLpNorm f p (μ i) = ⊤ := eLpNorm_of_not_aestronglyMeasurable hi
  apply le_antisymm
  · exact le_top.trans (he ▸ (show eLpNorm f p (μ i) ≤ _ from
      enorm_le_eLpNorm_count (fun i => eLpNorm f p (μ i)) i hp))
  · exact le_top.trans (he ▸ eLpNorm_mono_measure (p := p) f (Measure.le_sum μ i))

end Sum

lemma rect_sum : ∃ N : ℕ, (Measure.sum fun Q : W.S =>
    (volume : Measure (Space (n+1))).restrict (rectangle W Q)) ≤
    (N : ℝ≥0∞) • volume.restrict (W.G : Set _) := by
  obtain ⟨N,hN⟩ := W.overlap
  refine ⟨N, (Measure.sum_restrict_le (M := N) (s := rectangle W)
    (fun Q => isOpen_interior.measurableSet) ?_).trans ?_⟩
  · intro x
    obtain ⟨hf,hc⟩ := hN (coords _ x)
    rw [← Nat.cast_le (α := ℕ∞)] at hc
    rw [hf.cast_ncard_eq] at hc
    apply le_trans _ hc
    apply encard_mono
    intro T ht
    exact @interior_subset _ _ (coords _ ⁻¹' Icc (W.lo T) (W.hi T)) x ht
  · apply Measure.le_iff.mpr
    intro s _
    rw [Measure.smul_apply, Measure.smul_apply, nsmul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_mono_set volume (iUnion_subset
      (rectangle_subset W)) s) _

lemma bounded_sides {K : Set (Space (n+1))} (hK : IsCompact K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ T : W.S, (K ∩ cube W T).Nonempty → T.val.side ≤ R := by
  obtain ⟨z,hz⟩ := W.outside
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn
    (((coords _).continuous.dist (continuous_const (y := z))).continuousOn)
  refine ⟨max 1 R, le_max_left _ _, ?_⟩
  rintro T ⟨x,hx,ht⟩
  have he := (W.geom.2.2.2.2.2.2 T.val T.property _ (T.val.carrier_subset_star ht)).1
  have hb := hR x hx
  rw [Real.norm_of_nonneg dist_nonneg] at hb
  exact le_trans (by linarith [he.trans (Metric.infDist_le_dist_of_mem hz), T.val.side_pos] :
    T.val.side ≤ R) (le_max_right _ _)
open scoped NNReal in
lemma sum_local {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set (Space (n+1))}
    {B : ℝ≥0} {N : ℕ}
    (hN : (Measure.sum fun Q : W.S => (volume : Measure (Space (n+1))).restrict
      (rectangle W Q)) ≤ (N : ℝ≥0∞) • volume.restrict (W.G : Set _))
    (f : Space (n+1) → 𝕜)
    (h : ∀ Q : W.S, lp p (K ∩ cube W Q) f ≤
      (B : ℝ≥0∞) * ∑ β, lp p (rectangle W Q) (v β)) :
    lp p (K ∩ coords _ ⁻¹' (W.U : Set _)) f ≤
      (B : ℝ≥0∞) * (N : ℝ≥0∞) ^ (1 / p).toReal * ∑ β, lp p W.G (v β) := by
  let : MeasurableSpace W.S := ⊤
  let : MeasurableSingletonClass W.S := ⟨fun _ => trivial⟩
  let g := fun β (T : W.S) => lp p (rectangle W T) (v β)
  have he : K ∩ coords _ ⁻¹' (W.U : Set _) = ⋃ T : W.S, K ∩ cube W T := by
    rw [← W.geom.1, preimage_iUnion, inter_iUnion]
    rfl
  unfold lp
  rw [he]
  refine (eLpNorm_mono_measure f Measure.restrict_iUnion_le).trans ?_
  rw [count_norm]
  refine (eLpNorm_mono_enorm (g := B • ∑ β, g β)
    (measurable_of_countable _).aestronglyMeasurable ?_).trans ?_
  · intro T
    rw [Pi.smul_apply, Finset.sum_apply]
    exact h T
  rw [eLpNorm_const_smul_nnreal, mul_assoc]
  apply mul_le_mul_right
  refine (eLpNorm_sum_le Fact.out).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro β _
  unfold g lp
  rw [← count_norm]
  exact (eLpNorm_mono_measure _ hN).trans (eLpNorm_smul_measure_le _ _ _ _)

set_option maxHeartbeats 800000 in
open scoped NNReal in
theorem compact_of_local (hl : Expected.Local) : Expected.CompactEstimate := by
  intro n j 𝕜 _ W p _ K hK
  obtain ⟨C,hC,h⟩ := hl (j := j) (𝕜 := 𝕜) W p
  obtain ⟨N,hN⟩ := rect_sum W
  obtain ⟨R,hR,hside⟩ := bounded_sides W hK
  have hr : 0 < R := zero_lt_one.trans_le hR
  let B : ℝ≥0 := ⟨C * (1 + R ^ (j+1) * ((30 ^ (n+1) : ℕ) : ℝ)), by positivity⟩
  let D := (B : ℝ≥0∞) * (N : ℝ≥0∞) ^ (1 / p).toReal
  have hd : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (by simp)).ne
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro v hv α
  refine le_trans (sum_local W v (K := K) (B := B) hN _ ?_) (mul_le_mul_left ?_ _)
  swap
  · change D ≤ _
    exact (ENNReal.ofReal_toReal hd).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  intro Q
  by_cases hq : (K ∩ cube W Q).Nonempty
  · let S := ∑ β, lp p (rectangle W Q) (v β)
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume inter_subset_right)).trans
      (((h v hv).2 Q α).trans ?_)
    rw [ENNReal.coe_nnreal_eq]
    change _ ≤ ENNReal.ofReal (C * (1 + R ^ (j+1) * ((30 ^ (n+1) : ℕ) : ℝ))) * S
    rw [ENNReal.ofReal_mul hC.le, mul_assoc, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one, add_mul, one_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, mul_assoc, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_right
    apply add_le_add
    · split
      · exact zero_le
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (raised_subset W Q))).trans
        (Finset.single_le_sum (f := fun β => lp p (rectangle W Q) (v β)) (fun _ _ => zero_le)
          (Finset.mem_univ α))
    · apply mul_le_mul'
      · apply ENNReal.ofReal_le_ofReal
        exact (pow_le_pow_left₀ Q.val.side_nonneg (hside Q hq) _).trans
          (pow_le_pow_right₀ hR (Nat.sub_le _ _))
      · apply mul_le_mul'
        · apply Nat.cast_le.mpr
          rw [adjacent, ← Set.ncard_eq_toFinset_card _ (W.neighbors Q).1]
          exact (W.neighbors Q).2
        · apply Finset.sum_le_sum
          intro β _
          split <;> simp
  · simp [Set.not_nonempty_iff_eq_empty.mp hq, lp]
section Boxes
variable {d : ℕ} {V G : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "Ω" => (V : Set (Space d))
local notation "ν" => volume.restrict (V : Set (Space d))

lemma project_means (hb : Bornology.IsBounded Ω) (hne : (Ω).Nonempty)
    (w : Jet d j 𝕜) : means V (project Ω w) = moments Ω w := by
  obtain ⟨L,hL⟩ := interpolation (n := j) (𝕜 := 𝕜) V hb hne
  have he : (⟨interior Ω, isOpen_interior⟩ : Opens _) = V :=
    SetLike.coe_injective V.isOpen.interior_eq
  unfold project
  dsimp only
  rw [he]
  have h : ∃ c, means V c = moments Ω w :=
    ⟨L.symm (moments Ω w), by rw [← hL, L.apply_symm_apply]⟩
  rw [dite_eq_left h]
  exact h.choose_spec

lemma restrict_jet (h : V ≤ G) (u : Sobolev 𝕜 G (j+1) p) :
    ∃ t : Sobolev 𝕜 V (j+1) p, ∀ α,
      (sobolevDerivative t α : Space d → 𝕜) =ᵐ[ν] sobolevDerivative u α := by
  let b := fun α => ((Lp.memLp (sobolevDerivative u α)).mono_measure
    (Measure.restrict_mono_set volume (show Ω ⊆ (G : Set _) from h))).toLp _
  let a : SobolevTuple 𝕜 V (j+1) p := WithLp.toLp 1 b
  have hb (α) : (a α : Space d → 𝕜) =ᵐ[ν] sobolevDerivative u α :=
    MemLp.coeFn_toLp ((Lp.memLp (sobolevDerivative u α)).mono_measure (Measure.restrict_mono_set volume (show Ω ⊆ (G : Set _) from h)))
  have ht (α) (φ : TestSpace 𝕜 V) :
      (∫ x in V, a α x * φ x) = ∫ x in G, u.val α x * φ x := by
    have hz (x) (hx : x ∉ Ω) : φ x = 0 :=
      not_not.mp (fun he => hx (φ.tsupport_subset (subset_tsupport _ he)))
    calc
      _ = ∫ x in V, u.val α x * φ x := integral_congr_ae
        ((hb α).mono fun x hx => congrArg (· * φ x) hx)
      _ = _ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx, mul_zero]),
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun x hx => by rw [hz x (fun hx' => hx (h hx')), mul_zero])]
  have ha : a ∈ Set.range (fun t : Sobolev 𝕜 V (j+1) p => t.val) := by
    rw [sobolev_tuple_image]
    intro α φ
    have hu := (show u.val ∈ Set.range (fun t : Sobolev 𝕜 G (j+1) p => t.val) from ⟨u,rfl⟩)
    rw [sobolev_tuple_image] at hu
    have he := hu α (zeroExtension 𝕜 h φ)
    simp only [zeroExtension, TestFunction.monoCLM_apply, le_rfl, h, and_self, ↓reduceIte] at he
    rw [ht, he, multiPartial, ← testPartialWord_coe V, ht]
  obtain ⟨t,ht'⟩ := ha
  change t.val = a at ht'
  exact ⟨t, fun α => by unfold sobolevDerivative; rw [ht']; exact hb α⟩

lemma sup_on_open {f : Space d → 𝕜} (hf : Continuous f) {x : Space d} (hx : x ∈ V) :
    ‖f x‖ₑ ≤ lp ⊤ Ω f := by
  unfold lp
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_enorm]
  let B := essSup (fun y => ‖f y‖ₑ) ν
  by_contra! he
  have ha : ∀ᵐ y ∂ν, ‖f y‖ₑ ≤ B := ae_le_essSup
  have hz : (ν) {y | B < ‖f y‖ₑ} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (ha.mono fun _ h => not_lt.mpr h)
  have ho : IsOpen {y | B < ‖f y‖ₑ} := isOpen_lt continuous_const hf.enorm
  rw [Measure.restrict_apply ho.measurableSet] at hz
  exact (ho.inter V.isOpen |>.measure_pos volume ⟨x,he,hx⟩).ne' hz
end Boxes

lemma box_error (j : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : ℝ} (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Opens (Space (n+1))) (z : Space (n+1)) (r : ℝ),
    0 < r → AtScale V z r A → V ≤ W.G →
    ∀ w : Jet (n+1) j 𝕜, admissible W p w → ∀ α : SobolevIndex (n+1) (j+1),
      lp p V (w α - multiPartial (polynomial (project V w)) α.val) ≤
        ENNReal.ofReal C * ENNReal.ofReal (r ^ (j+1-α.val.card)) * highest p V w := by
  have hc : ∃ C : ℝ, 0 < C ∧
      (∀ (V : Opens (Space (n+1))) (z : Space (n+1)) (r : ℝ), 0 < r → AtScale V z r A →
      ∀ (t : Sobolev 𝕜 V (j+1) p) (c : Coeff (n+1) j 𝕜), means V c = data t →
      ∀ α : SobolevIndex (n+1) (j+1), p ≠ ⊤ →
      (lp p V ((sobolevDerivative t α : Space (n+1) → 𝕜) - multiPartial (polynomial c) α.val)).toReal ≤
        C * r ^ (j+1-α.val.card) *
        ∑ β : SobolevIndex (n+1) (j+1), if β.val.card = j+1 then ‖sobolevDerivative t β‖ else 0) := by
    by_cases hp : p = ⊤
    · exact ⟨1,one_pos,fun _ _ _ _ _ _ _ _ _ h => (h hp).elim⟩
    obtain ⟨C,hC,h⟩ := estimate (d := n+1) (n := j) (𝕜 := 𝕜) p hp A ha
    exact ⟨C,hC,fun V z r hr hs t c he α _ => h V z r hr hs t c he α⟩
  obtain ⟨C,hC,h⟩ := hc
  obtain ⟨D,hD,h'⟩ := supEstimate (d := n+1) (n := j) (𝕜 := 𝕜) A ha
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  intro V z r hr hs hi w hw α
  have hb := Metric.isBounded_ball.subset hs.2.2
  have hn := (Metric.nonempty_ball.mpr (div_pos hr (zero_lt_one.trans_le ha))).mono hs.2.1
  have he := project_means hb hn w
  rcases hw with ⟨hp,u,hu⟩ | ⟨hp,f,hf,hv⟩
  · obtain ⟨t,ht⟩ := restrict_jet hi u
    have ht' (β) : (sobolevDerivative t β : Space (n+1) → 𝕜) =ᵐ[volume.restrict (V : Set _)] w β :=
      (ht β).trans (Eventually.of_forall fun x => (hu β x).symm)
    have hm : means V (project V w) = data t :=
      he.trans (funext fun β => average_congr (ht' (lowerIndex β)).symm)
    have hl := ENNReal.ofReal_le_ofReal (h V z r hr hs t _ hm α hp)
    have hfin := ((Lp.memLp (sobolevDerivative t α)).sub
      (memBounded hb (partialWord_contDiff (polySmooth (project V w))
        (α.val.sort (· ≤ ·))).continuous p)).eLpNorm_lt_top.ne
    unfold lp multiPartial at hl
    rw [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_sum_of_nonneg (by intros; split <;> positivity)] at hl
    unfold lp multiPartial
    rw [← eLpNorm_congr_ae ((ht' α).sub (EventuallyEq.refl _ _))]
    refine hl.trans (mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) ?_)
    apply Finset.sum_le_sum
    intro β _
    split
    · rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne,
        eLpNorm_congr_ae (ht' β)]
      exact le_rfl
    simp
  · subst p
    let B := highest ⊤ V w
    have hm : means V (project V w) = smoothData V f := he.trans (funext fun β => by
      unfold moments smoothData; rw [hv]; rfl)
    have hd (β : MultiIndex (n+1)) : Continuous (multiPartial f β) :=
      (partialWord_contDiff hf _).continuous
    have hB : B ≠ ⊤ := by
      apply ENNReal.sum_ne_top.mpr
      intro β _
      rw [hv]
      split
      · exact (memBounded hb (hd _) ⊤).eLpNorm_lt_top.ne
      simp
    have ht (β : MultiIndex (n+1)) (hβ : β.card = j+1) (x) (hx : x ∈ V) :
        ‖multiPartial f β x‖ ≤ B.toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal hB).mp
      rw [ofReal_norm]
      refine (sup_on_open (hd β) hx).trans ?_
      let b : SobolevIndex (n+1) (j+1) := ⟨β,hβ.le⟩
      unfold B highest
      apply le_trans _ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b))
      rw [ite_eq_left hβ, hv]
    rw [hv]
    unfold lp
    have hcont : Continuous (multiPartial (polynomial (project V w)) α.val) :=
      (partialWord_contDiff (polySmooth _) _).continuous
    rw [eLpNorm_exponent_top ((hd α.val).sub hcont).aestronglyMeasurable]
    have hc' := h' V z r hr hs f hf _ hm B.toReal ENNReal.toReal_nonneg ht α.val α.property
    refine (eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem V.isOpen.measurableSet).mono hc')).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hD.le, ENNReal.ofReal_toReal hB]
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) _

namespace Geometry
open Interior
def shift (T : W.S) : Domain (n+1) :=
  fun i => if i = Fin.last n then W.A * T.val.side else 0
def center (T : W.S) := T.val.center + shift W T
def raised (T : W.S) : Opens (Space (n+1)) := ⟨starBox W T, isOpen_interior⟩
def rect : Opens (Space (n+1)) := ⟨rectangle W Q, isOpen_interior⟩
def factor (n : ℕ) := 1 + ‖(eu n).toContinuousLinearMap‖
def scale (W : Cover n) := 6 + factor n * (W.C + W.A + 1)
def outer : Opens (Space (n+1)) :=
  ⟨Metric.ball (eu n Q.val.center) (factor n * Q.val.side), Metric.isOpen_ball⟩

lemma factor_ge (n : ℕ) : 1 ≤ factor n := le_add_of_nonneg_right (norm_nonneg _)
lemma lower_scale : 6 ≤ scale W := by
  have := factor_ge n
  have := W.size
  unfold scale
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith [W.size.1,W.size.2]))

lemma expand (x y : Domain (n+1)) :
    dist (eu n x) (eu n y) ≤ factor n * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((eu n).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

lemma centered (T : W.S) :
    raisedCube W.A T.val = Metric.closedBall (center W T) (T.val.side / 2) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change dist (y + shift W T) (T.val.center + shift W T) ≤ _
    rw [dist_add_right]
    simpa [DyadicCube.carrier] using hy
  · intro hx
    refine ⟨x - shift W T, ?_, sub_add_cancel x (shift W T)⟩
    change dist (x - shift W T) T.val.center ≤ 1 * T.val.side / 2
    rw [one_mul, ← dist_add_right _ _ (shift W T), sub_add_cancel]
    exact hx

lemma mem_center (T : W.S) (ht : T ∈ adjacent W Q) :
    center W T ∈ Icc (W.lo Q) (W.hi Q) := by
  rw [adjacent, Set.Finite.mem_toFinset] at ht
  apply W.contains Q T ht
  rw [centered]
  exact Metric.mem_closedBall_self (div_nonneg T.val.side_nonneg (by norm_num))

lemma box_dist {x y : Domain (n+1)} (hx : x ∈ Icc (W.lo Q) (W.hi Q))
    (hy : y ∈ Icc (W.lo Q) (W.hi Q)) : dist x y ≤ W.C * Q.val.side := by
  apply (dist_pi_le_iff (mul_nonneg (W.size.1.trans W.size.2 |>.trans' zero_le_one)
    Q.val.side_nonneg)).mpr
  intro i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [(W.lengths Q i).2,hx.1 i,hx.2 i,hy.1 i,hy.2 i]

lemma small_ball (T : W.S) (ht : T ∈ adjacent W Q) :
    Metric.ball (eu n (center W T)) (Q.val.side / scale W) ⊆ raised W T := by
  apply interior_maximal _ Metric.isOpen_ball
  intro x hx
  rw [mem_preimage, centered, Metric.mem_closedBall]
  have hs := lower_scale W
  rw [adjacent, Set.Finite.mem_toFinset] at ht
  have h := (W.geom.2.2.2.2.2.1 Q T ht).1
  apply (contract (coords _ x) (center W T)).trans
  apply (Metric.mem_ball.mp hx).le.trans
  rw [div_le_iff₀ (by linarith : 0 < scale W)]
  nlinarith [T.val.side_pos]

lemma upper_ball {x y : Domain (n+1)} (hx : x ∈ Icc (W.lo Q) (W.hi Q))
    (hy : y ∈ Icc (W.lo Q) (W.hi Q)) :
    dist (eu n x) (eu n y) < scale W * Q.val.side := by
  refine (expand x y).trans_lt ((mul_le_mul_of_nonneg_left (box_dist W Q hx hy)
    (by linarith [factor_ge n] : 0 ≤ factor n)).trans_lt ?_)
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ Q.val.side_pos
  unfold scale
  nlinarith [factor_ge n,W.size.1]

lemma raised_scale (T : W.S) (ht : T ∈ adjacent W Q) :
    AtScale (raised W T) (eu n (center W T)) Q.val.side (scale W) := by
  refine ⟨?_, small_ball W Q T ht, ?_⟩
  · change Convex ℝ (interior (coords _ ⁻¹' raisedCube W.A T.val))
    rw [centered]
    exact ((convex_closedBall _ _).linear_preimage (coords _).toLinearMap).interior
  intro x hx
  have hx' := @interior_subset _ _ (coords _ ⁻¹' raisedCube W.A T.val) x hx
  have hm := mem_center W Q T ht
  rw [adjacent, Set.Finite.mem_toFinset] at ht
  exact upper_ball W Q (x := coords _ x) (W.contains Q T ht hx') hm

lemma rect_scale :
    AtScale (rect W Q) (eu n (center W Q)) Q.val.side (scale W) := by
  refine ⟨((convex_Icc (W.lo Q) (W.hi Q)).linear_preimage
    (coords _).toLinearMap).interior, (small_ball W Q Q (self_adjacent W Q)).trans
      (raised_subset W Q), ?_⟩
  intro x hx
  exact upper_ball W Q (x := coords _ x)
    (@interior_subset _ _ (coords _ ⁻¹' Icc (W.lo Q) (W.hi Q)) x hx)
    (mem_center W Q Q (self_adjacent W Q))

lemma scale_one : 1 ≤ scale W := by linarith [lower_scale W]

lemma cube_outer : cube W Q ⊆ outer W Q := by
  intro x hx
  change dist (coords _ x) Q.val.center ≤ 1 * Q.val.side / 2 at hx
  exact (expand (coords _ x) Q.val.center).trans_lt (mul_lt_mul_of_pos_left
    (by linarith [Q.val.side_pos]) (by linarith [factor_ge n]))

lemma outer_scale : AtScale (outer W Q) (eu n Q.val.center) Q.val.side (scale W) := by
  have hs := scale_one W
  refine ⟨convex_ball _ _, Metric.ball_subset_ball ?_, Metric.ball_subset_ball ?_⟩
  · exact (div_le_self Q.val.side_nonneg hs).trans
      (le_mul_of_one_le_left Q.val.side_nonneg (factor_ge _))
  apply mul_le_mul_of_nonneg_right _ Q.val.side_nonneg
  unfold scale
  nlinarith [W.size.1,W.size.2,factor_ge n]

lemma nearby (T : W.S) (ht : T ∈ adjacent W Q) :
    dist (eu n (center W T)) (eu n Q.val.center) ≤ scale W * Q.val.side := by
  have hd := box_dist W Q (mem_center W Q T ht) (mem_center W Q Q (self_adjacent W Q))
  have ha : 0 ≤ W.A * Q.val.side :=
    mul_nonneg (zero_le_one.trans W.size.1) Q.val.side_nonneg
  have hh : dist (center W Q) Q.val.center ≤ W.A * Q.val.side := by
    rw [center, dist_eq_norm, add_sub_cancel_left]
    apply (pi_norm_le_iff_of_nonneg ha).mpr
    intro i
    simp only [shift]
    split <;> simp [Real.norm_of_nonneg ha,ha]
  refine (expand _ _).trans ((mul_le_mul_of_nonneg_left ((dist_triangle _ (center W Q)
    _).trans (add_le_add hd hh)) (zero_le_one.trans (factor_ge _))).trans ?_)
  rw [← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ Q.val.side_nonneg
  unfold scale
  linarith [factor_ge n]

end Geometry
open Geometry

lemma poly_sub {d : ℕ} (a b : Coeff d j 𝕜) (α : MultiIndex d) :
    multiPartial (polynomial (a-b)) α =
      multiPartial (polynomial a) α - multiPartial (polynomial b) α := by
  funext x
  simp only [Pi.sub_apply, polyPartial, smul_sub, Finset.sum_sub_distrib]

lemma transfer (j : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ Q T : W.S, T ∈ adjacent W Q →
      ∀ (a : Coeff (n+1) j 𝕜) (α : MultiIndex (n+1)),
      lp p (cube W Q) (multiPartial (polynomial a) α) ≤
        ENNReal.ofReal C * lp p (starBox W T) (multiPartial (polynomial a) α) := by
  obtain ⟨C,hC,H⟩ := comparison (d := n+1) (n := j) (𝕜 := 𝕜) p _ (scale_one W)
  refine ⟨C,hC,fun Q T ht a α => ?_⟩
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (cube_outer W Q))).trans
    (H _ _ _ _ _ Q.val.side_pos (raised_scale W Q T ht) (outer_scale W Q)
      (nearby W Q T ht) a α)

set_option maxHeartbeats 1200000
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def errorSize (p : ℝ≥0∞) (k : ℕ) :=
  ENNReal.ofReal (Q.val.side ^ (j+1-k)) * highest p (rectangle W Q) v

omit [Fact (1 ≤ p)] in
lemma highest_mono {d : ℕ} {s t : Set (Space d)} (h : s ⊆ t) (w : Jet d j 𝕜) :
    highest p s w ≤ highest p t w := by
  apply Finset.sum_le_sum
  intro β _
  split
  · exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ h)
  exact le_rfl

lemma adjacent_subset (T : W.S) (ht : T ∈ adjacent W Q) : starBox W T ⊆ rectangle W Q := by
  rw [adjacent, Set.Finite.mem_toFinset] at ht
  exact interior_mono (preimage_mono (W.contains Q T ht))

lemma polynomial_bounds (j : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Jet (n+1) j 𝕜), admissible W p w →
    ∀ (Q : W.S) (α : SobolevIndex (n+1) (j+1)),
      lp p (cube W Q) (multiPartial (P W w Q) α.val) ≤
        ENNReal.ofReal C * ((if α.val.card = j+1 then 0 else lp p (starBox W Q) (w α)) +
          errorSize W w Q p α.val.card) ∧
      ∀ T ∈ adjacent W Q,
      lp p (cube W Q) (multiPartial (P W w T - P W w Q) α.val) ≤
        ENNReal.ofReal C * errorSize W w Q p α.val.card := by
  obtain ⟨B,hB,H⟩ := transfer W j 𝕜 p
  obtain ⟨D,hD,E⟩ := box_error W j 𝕜 p (scale_one W)
  refine ⟨B * (1 + 4 * D), by positivity, ?_⟩
  intro w hw Q α
  let X := errorSize W w Q p α.val.card
  let R := polynomial (project (rectangle W Q) w)
  let F := fun T => multiPartial (P W w T) α.val
  let G := multiPartial R α.val
  have ea (T : W.S) (ht : T ∈ adjacent W Q) :
      lp p (starBox W T) (w α - F T) ≤ ENNReal.ofReal D * X := by
    have hs := adjacent_subset W Q T ht
    refine (E _ _ _ Q.val.side_pos (raised_scale W Q T ht)
      (hs.trans (rectangle_subset W Q)) w hw α).trans ?_
    unfold X errorSize
    rw [mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (highest_mono hs w) _) _
  have er : lp p (rectangle W Q) (w α - G) ≤ ENNReal.ofReal D * X := by
    unfold X errorSize
    rw [← mul_assoc]
    exact E _ _ _ Q.val.side_pos (rect_scale W Q) (rectangle_subset W Q) w hw α
  have diff (T : W.S) (ht : T ∈ adjacent W Q) :
      lp p (cube W Q) (F T - G) ≤ ENNReal.ofReal B *
        (ENNReal.ofReal D * X + ENNReal.ofReal D * X) := by
    have hh := H Q T ht (project (starBox W T) w - project (rectangle W Q) w) α.val
    rw [poly_sub] at hh
    refine hh.trans (mul_le_mul_right ?_ _)
    change lp p (starBox W T) (F T - G) ≤ _
    rw [show F T - G = (w α - G) - (w α - F T) by abel]
    exact (eLpNorm_sub_le Fact.out).trans (add_le_add
      ((eLpNorm_mono_measure _ (Measure.restrict_mono_set volume
        (adjacent_subset W Q T ht))).trans er) (ea T ht))
  rw [ENNReal.ofReal_mul hB.le, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_one,
      show ENNReal.ofReal 4 = 4 by norm_num]
  constructor
  · split
    · next h =>
      have hz : multiPartial (P W w Q) α.val = 0 := funext fun x => polyTop _ (by omega) x
      simp [hz,lp]
    refine (H Q Q (self_adjacent W Q) _ α.val).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_right
    change lp p (starBox W Q) (F Q) ≤ _
    rw [show F Q = w α - (w α - F Q) by abel]
    refine (eLpNorm_sub_le Fact.out).trans ((add_le_add le_rfl (ea Q (self_adjacent W Q))).trans ?_)
    rw [mul_add]
    apply add_le_add
    · exact le_mul_of_one_le_left' (le_add_right le_rfl)
    · exact mul_le_mul_left (le_add_left (le_mul_of_one_le_left' (by norm_num))) _
  intro T ht
  have he : P W w T - P W w Q =
      polynomial (project (starBox W T) w - project (starBox W Q) w) := by
    funext x
    simp only [P, polynomial, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [he, poly_sub]
  change lp p (cube W Q) (F T - F Q) ≤ _ * X
  rw [show F T - F Q = (F T - G) - (F Q - G) by abel]
  refine (eLpNorm_sub_le Fact.out).trans ((add_le_add (diff T ht)
    (diff Q (self_adjacent W Q))).trans ?_)
  calc
    _ = ENNReal.ofReal B * (4 * ENNReal.ofReal D) * X := by ring
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right (le_add_left le_rfl) _) _

lemma weight_smooth (T : W.S) : ContDiff ℝ ∞ (weight W T) :=
  (W.smooth T).comp (coords _).contDiff

lemma weight_bound (m : ℕ) : ∃ B : ℝ, 0 < B ∧
    ∀ Q T : W.S, T ∈ adjacent W Q → ∀ l : List (Fin (n+1)), l.length ≤ m →
    ∀ x, ‖partialWord (weight W T) l x‖ ≤ B / Q.val.side ^ l.length := by
  choose b hb H using W.bounds
  let c := fun k => b k * 3 ^ k
  have hc (k) : 0 < c k := mul_pos (hb k) (by positivity)
  refine ⟨∑ k ∈ Finset.range (m+1), c k, Finset.sum_pos (fun k _ => hc k)
    (Finset.nonempty_range_iff.mpr (by omega)), ?_⟩
  intro Q T ht l hl x
  rw [adjacent, Set.Finite.mem_toFinset] at ht
  have hs := (W.geom.2.2.2.2.2.1 Q T ht).1
  let L := (coords (n+1)).toContinuousLinearMap
  have hv (i : Fin (n+1)) : ‖L (coordinateVector (n+1) i)‖ ≤ 1 := by
    have he := Interior.contract (L (coordinateVector (n+1) i)) 0
    rw [map_zero, dist_zero_right, dist_zero_right] at he
    exact he.trans (show ‖coordinateVector (n+1) i‖ ≤ 1 from
      (EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.1 i |>.le)
  have he := partialWord_ofFn (weight_smooth W T) l.get x
  rw [List.ofFn_get] at he
  rw [he]
  change ‖iteratedFDeriv ℝ l.length (W.φ T ∘ L) x _‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (W.smooth T) x (by simp)]
  let u := fun i => L (coordinateVector (n+1) (l.get i))
  have hu : ∏ i, ‖u i‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hv _)
  refine ((iteratedFDeriv ℝ l.length (W.φ T) (L x)).le_opNorm u).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) hu).trans ((H _ _ _).trans ?_)
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos Q.val.side_pos _)).mpr
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => (hc k).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  calc
    _ ≤ b l.length / T.val.side ^ l.length * (3 * T.val.side) ^ l.length :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Q.val.side_nonneg hs _)
        (div_nonneg (hb _).le (pow_nonneg T.val.side_nonneg _))
    _ = c l.length := by
      have := T.val.side_pos
      unfold c
      rw [mul_pow]
      field_simp

section Words
variable {d : ℕ} {f g : Space d → 𝕜}

lemma word_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List (Fin d)) :
    partialWord (f+g) l = partialWord f l + partialWord g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [partialWord, ih, Pi.add_apply]
    rw [fderiv_add ((partialWord_contDiff hf l).differentiable (by simp) x)
      ((partialWord_contDiff hg l).differentiable (by simp) x)]
    rfl

lemma word_sum {ι : Type} (s : Finset ι) (a : ι → Space d → 𝕜)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (l : List (Fin d)) :
    partialWord (∑ i ∈ s, a i) l = ∑ i ∈ s, partialWord (a i) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction l with
    | nil => rfl
    | cons i l ih => funext x; simp [partialWord, ih]
  | @insert i s hi ih =>
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, a j) := by
      rw [show (∑ j ∈ s, a j) = fun x => ∑ j ∈ s, a j x by ext; simp]
      exact ContDiff.sum fun j _ => ha j
    rw [Finset.sum_insert hi, Finset.sum_insert hi, word_add (ha i)
      hs, ih]

lemma word_congr {x : Space d} (h : f =ᶠ[𝓝 x] g) (l : List (Fin d)) :
    partialWord f l =ᶠ[𝓝 x] partialWord g l := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [partialWord,hy]

lemma word_smul {a : Space d → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (i : Fin d) :
    partialWord (a • f) [i] =
      a • partialWord f [i] + partialWord a [i] • f := by
  funext x
  simp only [partialWord, Pi.add_apply]
  rw [fderiv_smul (ha.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  rfl

lemma leibniz_bound {a : Space d → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (s : Set (Space d)) (l : List (Fin d)) (M : ℝ≥0∞)
    (h : ∀ u v : List (Fin d), u.length + v.length = l.length →
      lp p s (partialWord a u • partialWord f v) ≤ M) :
    lp p s (partialWord (a • f) l) ≤ 2 ^ l.length * M := by
  suffices H : ∀ k u v : List (Fin d), u.length + v.length + k.length = l.length →
      lp p s (partialWord (partialWord a u • partialWord f v) k) ≤ 2 ^ k.length * M by
    exact H l [] [] (by simp)
  intro k
  induction k using List.reverseRecOn with
  | nil =>
    intro u v e
    simpa only [partialWord, List.length_nil, pow_zero, one_mul] using h u v e
  | append_singleton k i ih =>
    intro u v e
    simp only [List.length_append, List.length_singleton] at e ⊢
    have hu := partialWord_contDiff ha u
    have hv := partialWord_contDiff hf v
    rw [partialWord_append, word_smul hu hv, word_add
      (hu.smul (partialWord_contDiff hv [i])) ((partialWord_contDiff hu [i]).smul hv)]
    refine (eLpNorm_add_le Fact.out).trans ?_
    change lp p s (partialWord (partialWord a u • partialWord f (i :: v)) k) +
      lp p s (partialWord (partialWord a (i :: u) • partialWord f v) k) ≤ _
    refine (add_le_add (ih u (i :: v) (by simp; omega))
      (ih (i :: u) v (by simp; omega))).trans ?_
    exact le_of_eq (by ring)

lemma as_multi (hf : ContDiff ℝ ∞ f) (l : List (Fin d)) :
    partialWord f l = multiPartial f (l : Multiset (Fin d)) :=
  partialWord_perm hf (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).symm

end Words

lemma smooth_P (T : W.S) : ContDiff ℝ ∞ (P W v T) := polySmooth _

def correction (T : W.S) := weight W T • (P W v T - P W v Q)

lemma smooth_correction (T : W.S) : ContDiff ℝ ∞ (correction W v Q T) :=
  (weight_smooth W T).smul ((smooth_P W v T).sub (smooth_P W v Q))

lemma cube_norm (α : MultiIndex (n+1)) :
    lp p (cube W Q) (multiPartial (extension W v) α) ≤
    lp p (cube W Q) (multiPartial (P W v Q) α) +
      ∑ T ∈ adjacent W Q, lp p (cube W Q) (multiPartial (correction W v Q T) α) := by
  let s := adjacent W Q
  let F := correction W v Q
  have hs : MeasurableSet (cube W Q) :=
    (Q.val.isCompact_dilate 1).measurableSet.preimage (coords _).continuous.measurable
  have H : multiPartial (extension W v) α =ᵐ[volume.restrict (cube W Q)]
      multiPartial (P W v Q + ∑ T ∈ s, F T) α := by
    filter_upwards [ae_restrict_mem hs] with x hx
    apply (word_congr _ _).eq_of_nhds
    filter_upwards [near_cube W v Q hx] with y hy
    rw [hy,Pi.add_apply,Finset.sum_apply]
    rfl
  have hf : ContDiff ℝ ∞ (∑ T ∈ s, F T) := by
    rw [show (∑ T ∈ s, F T) = fun x => ∑ T ∈ s, F T x by ext; simp]
    exact ContDiff.sum fun T _ => smooth_correction W v Q T
  unfold lp
  rw [eLpNorm_congr_ae H]
  unfold multiPartial
  rw [word_add (smooth_P W v Q) hf, word_sum s F (smooth_correction W v Q)]
  exact (eLpNorm_add_le Fact.out).trans (add_le_add le_rfl (eLpNorm_sum_le Fact.out))

lemma cancel_scale {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    {k l m : ℕ} (h : k+l ≤ m) (X : ℝ≥0∞) :
    ENNReal.ofReal (a / r^k) * (ENNReal.ofReal b * (ENNReal.ofReal (r^(m-l)) * X)) =
    ENNReal.ofReal (a*b) * (ENNReal.ofReal (r^(m-(k+l))) * X) := by
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show m-l = k+(m-(k+l)) by omega, pow_add]
  field_simp
lemma correction_bound {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (T : W.S)
    (hφ : ∀ l : List (Fin (n+1)), l.length ≤ j+1 →
      ∀ x, ‖partialWord (weight W T) l x‖ ≤ A / Q.val.side ^ l.length)
    (hd : ∀ β : SobolevIndex (n+1) (j+1),
      lp p (cube W Q) (multiPartial (P W v T - P W v Q) β.val) ≤
        ENNReal.ofReal B * errorSize W v Q p β.val.card)
    (α : SobolevIndex (n+1) (j+1)) :
    lp p (cube W Q) (multiPartial (correction W v Q T) α.val) ≤
      ENNReal.ofReal (2 ^ (j+1) * (A*B)) * errorSize W v Q p α.val.card := by
  let l := α.val.sort (· ≤ ·)
  have hl : l.length = α.val.card := Multiset.length_sort _
  have hm := α.property
  have hf : ContDiff ℝ ∞ (P W v T - P W v Q) := (smooth_P W v T).sub (smooth_P W v Q)
  refine (leibniz_bound (weight_smooth W T) hf (cube W Q) l
    (ENNReal.ofReal (A*B) * errorSize W v Q p α.val.card) ?_).trans ?_
  · intro u t he
    have hh : u.length + t.length ≤ j+1 := by omega
    let β : SobolevIndex (n+1) (j+1) := ⟨(t : Multiset (Fin (n+1))), by
      rw [Multiset.coe_card]; omega⟩
    have ht := hd β
    change lp p (cube W Q) (multiPartial _ (t : Multiset (Fin (n+1)))) ≤
      ENNReal.ofReal B * errorSize W v Q p t.length at ht
    rw [← as_multi hf t] at ht
    have hc := ((partialWord_contDiff (weight_smooth W T) u).smul
      (partialWord_contDiff hf t)).continuous
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := partialWord (P W v T - P W v Q) t)
      (c := A / Q.val.side ^ u.length) hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) p).trans ((mul_le_mul_right ht _).trans ?_)
    · change ‖partialWord (weight W T) u x • partialWord (P W v T - P W v Q) t x‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hφ u (by omega) x) (norm_nonneg _)
    unfold errorSize
    rw [cancel_scale ha hb Q.val.side_pos hh, he, hl]
  · rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (j+1)), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      show ENNReal.ofReal 2 = 2 by norm_num, mul_assoc]
    exact mul_le_mul_left (pow_le_pow_right₀ (by norm_num) (hl.le.trans hm)) _

theorem localEstimate : Expected.Local := by
  intro n j 𝕜 _ W p _
  obtain ⟨A,hA,H⟩ := weight_bound W (j+1)
  obtain ⟨B,hB,D⟩ := polynomial_bounds W j 𝕜 p
  let C := 2 ^ (j+1) * (A*B)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨B+C, by positivity, fun v hv => ⟨smooth_extension W v, ?_⟩⟩
  intro Q α
  let X := errorSize W v Q p α.val.card
  let Y := if α.val.card = j+1 then 0 else lp p (starBox W Q) (v α)
  let Z := ∑ _T ∈ adjacent W Q, X
  have hx : X ≤ Z :=
    Finset.single_le_sum (f := fun _ => X) (fun _ _ => zero_le) (self_adjacent W Q)
  have hz : ENNReal.ofReal (Q.val.side ^ (j+1-α.val.card)) *
      ∑ _T ∈ adjacent W Q, highest p (rectangle W Q) v = Z := by
    rw [Finset.mul_sum]
    rfl
  rw [hz, ENNReal.ofReal_add hB.le hC.le, add_mul]
  refine (cube_norm W v Q α.val).trans (add_le_add
    (((D v hv Q α).1).trans (mul_le_mul_right (add_le_add le_rfl hx) _)) ?_)
  refine le_trans (b := ENNReal.ofReal C * Z) ?_ (mul_le_mul_right le_add_self _)
  unfold Z
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T ht
  exact correction_bound W v Q hA hB T (H Q T ht)
    (fun β => (D v hv Q β).2 T ht) α

theorem compactEstimate : Expected.CompactEstimate := compact_of_local localEstimate


open scoped NNReal in
/-- The cover hypotheses are available for every Lipschitz epigraph. -/
theorem epigraph_cover {L : ℝ≥0} {a : Domain n → ℝ} (ha : LipschitzWith L a) :
    ∃ W : Cover n,
    (W.G : Set (Space (n+1))) = {x | a (fun i => x i.castSucc) < x (Fin.last n)} ∧
    (W.U : Set (Domain (n+1))) = {x | x (Fin.last n) < a (fun i => x i.castSucc)} := by
  obtain ⟨_,B,_,hB,H⟩ := exteriorCubes n
  obtain ⟨U,S,φ,hu,hg,hn,_,hφ,hs,hd⟩ := H a ha.continuous
  obtain ⟨A,C,N,hA,hC,F⟩ := interiorBoxes n L
  obtain ⟨lo,hi,hbox,ho,_⟩ := F a ha U S hu hg
  let t : Space (n+1) → ℝ := fun x => x (Fin.last n)
  let b : Space (n+1) → ℝ := fun x => a (fun i => x i.castSucc)
  have ht : Continuous t := (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous
  have hb : Continuous b := ha.continuous.comp (continuous_pi fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous)
  have hne : (U : Set (Domain (n+1)))ᶜ.Nonempty := by
    rw [hu]
    refine ⟨Fin.snoc (α := fun _ : Fin (n+1) => ℝ) (0 : Domain n) (a 0), ?_⟩
    simp; exact le_rfl
  refine ⟨{
    G := ⟨_, isOpen_lt hb ht⟩
    U := U
    outside := hne
    S := S
    geom := hg
    neighbors := hn
    φ := φ
    smooth := fun Q => (hφ Q).1
    supp := fun Q => (hφ Q).2.1
    unity := hs
    bounds := fun k => ⟨B k,hB k,fun Q => hd Q k⟩
    A := A
    C := C
    size := ⟨hA,hC⟩
    lo := lo
    hi := hi
    lengths := fun Q => (hbox Q).1
    contains := fun Q => (hbox Q).2.2.1
    inside := fun Q x hx => ((hbox Q).2.2.2 x hx).1
    overlap := ⟨N,ho⟩
  },rfl,hu⟩

end JointAnalysis.AN11.Exterior
