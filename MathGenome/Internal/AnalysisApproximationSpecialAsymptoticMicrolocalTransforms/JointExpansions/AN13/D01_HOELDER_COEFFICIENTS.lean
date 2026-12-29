import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_HOELDER_COEFFICIENTS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_HAAR_BASIS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_TENSOR_CELLS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.StrongTail
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace JointExpansions.AN13.Grid
open private onChild signs scale entry from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.HaarCube
open private grid_mem from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_HAAR_BASIS
open private boundedDomain from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_TENSOR_CELLS

variable {d : ℕ}

lemma haarBefore_card (J : ℕ) (t : Finset (HaarIndex d))
    (ht : ∀ i, i ∈ t ↔ haarBefore J i) : t.card = 2 ^ (J*d) := by
  classical
  induction J generalizing t with
  | zero =>
    have : t = {none} := by
      ext (_|⟨q,e⟩) <;> simp [ht, haarBefore]
    simp [this]
  | succ J ih =>
    let u := t.filter (haarBefore J)
    have hu : ∀ i, i ∈ u ↔ haarBefore J i := by
      rintro (_|⟨q,e⟩) <;> simp [u,ht,haarBefore] <;> omega
    let v := ((fullGrid d J) ×ˢ (Finset.univ : Finset {e : Bits d // e ≠ 0})).image some
    have hv (q : Cube d) (e : {e : Bits d // e ≠ 0}) :
        some (q,e) ∈ v ↔ q.level = J := by simp [v, grid_mem]
    have he : t = u ∪ v := by
      ext i
      rcases i with _|⟨q,e⟩
      · simp [ht,hu,haarBefore]
      simp only [ht,Finset.mem_union,hu,hv,haarBefore]
      omega
    have hdis : Disjoint u v := by
      apply Finset.disjoint_left.mpr
      rintro (_|⟨q,e⟩)
      · simp [v]
      simp only [hu,hv,haarBefore]
      omega
    have hc : Fintype.card {e : Bits d // e ≠ 0} + 1 = 2^d := by
      rw [Fintype.card_subtype_compl (fun e : Bits d => e = 0)]
      simp [Bits, Nat.sub_add_cancel (show 1 ≤ 2^d from Nat.one_le_pow _ _ (by decide))]
    rw [he, Finset.card_union_of_disjoint hdis, ih u hu]
    unfold v
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_product,
      Finset.card_univ, (gridPartition d J).1, Nat.succ_mul, pow_add]
    conv => rhs; rw [← hc]
    ring

variable {𝕜 : Type} [RCLike 𝕜]

lemma haarWeighted (hd : 0 < d) (s τ : ℝ) (ht : 0 < τ)
    (he : 1/τ = 1/2 + s/d) (q : Cube d) (e : {e : Bits d // e ≠ 0}) (c : 𝕜) :
    (2 : ℝ) ^ ((q.level : ℝ)*s*τ) *
      (∫ x, ‖c * haarValue 𝕜 (some (q,e)) x‖ ^ τ ∂domainMeasure d) = ‖c‖ ^ τ := by
  have hfun : (fun x => ‖c * haarValue 𝕜 (some (q,e)) x‖ ^ τ) =
      (box q).indicator (fun _ => (‖c‖ * Real.sqrt (2 ^ (q.level*d))) ^ τ) := by
    funext x
    by_cases hx : x ∈ box q
    · obtain ⟨b,hb⟩ := ((childrenPartition q).2.1 x).mp hx
      have hsign : |signs e.val b| = 1 := by
        unfold signs
        rw [Finset.abs_prod]
        apply Finset.prod_eq_one
        intro i _
        unfold entry
        split <;> norm_num
      rw [Set.indicator_of_mem hx, haarValue, norm_mul, RCLike.norm_ofReal,
        onChild q e.val b x hb, abs_mul, hsign, mul_one,
        abs_of_nonneg (show 0 ≤ scale q from Real.sqrt_nonneg _)]
      rfl
    simp [Set.indicator_of_notMem hx, haarValue, (haarLocal q e.val).1 x hx,
      Real.zero_rpow ht.ne']
  have hx : (q.level : ℝ)*s*τ + (q.level*d : ℕ)*(1/2 : ℝ)*τ = (q.level*d : ℕ) := by
    push_cast
    have hd' : (d : ℝ) ≠ 0 := by positivity
    field_simp at he
    linear_combination - (q.level : ℝ) / 2 * he
  rw [hfun, integral_indicator (boxGeometry q).1, domainMeasure, Measure.restrict_restrict_of_subset
    (box_subset_omega q), setIntegral_const, smul_eq_mul, Measure.real, (boxGeometry q).2.1,
    ENNReal.toReal_ofReal (by positivity), Real.mul_rpow (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hh := congrArg (fun a : ℝ => (2 : ℝ)^a) hx
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast] at hh
  rw [show ((q.level*d : ℕ) : ℝ)*(1/2)*τ = τ * ((q.level*d : ℕ) : ℝ) / 2 by ring] at hh
  field_simp
  linear_combination ‖c‖ ^ τ * hh

private lemma includeConstant {α : Type} (g : Option α → ℝ)
    (h : Summable (fun a => g (some a))) : Summable g := by
  have hr : Set.range (@some α) = ({none} : Set (Option α))ᶜ := by
    ext (_|a) <;> simp
  apply (Set.finite_singleton (none : Option α)).summable_compl_iff.mp
  rw [← hr]
  exact (Equiv.ofInjective some (Option.some_injective α)).summable_iff.mp h

private lemma holderLp (f : Point d → 𝕜) (s L : ℝ) (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ x ∈ omega d, ∀ y ∈ omega d, ‖f x - f y‖ ≤ L * dist x y ^ s) :
    MemLp f 2 (domainMeasure d) := by
  have hc : ContinuousOn f (omega d) := by
    intro x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h : Continuous (fun y : Point d => L * dist y x ^ s) :=
      continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
        (fun _ => Or.inr hs.le))
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun y => L * dist y x ^ s)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [dist_eq_norm]
      exact hf y hy x hx
    · simpa [ContinuousWithinAt, Real.zero_rpow hs.ne'] using
        h.continuousWithinAt (x := x) (s := omega d)
  have hr : box (root d) = omega d := by ext; simp [box, root, omega]
  have hm : MeasurableSet (omega d) := hr ▸ (boxGeometry (root d)).1
  let _ : IsFiniteMeasure (volume.restrict (omega d)) := ⟨by
    rw [Measure.restrict_apply_univ, ← hr, (boxGeometry _).2.1]
    exact ENNReal.ofReal_lt_top⟩
  apply MemLp.of_bound (hc.aestronglyMeasurable hm)
    (L * Metric.diam (omega d) ^ s + ‖f 0‖)
  filter_upwards [ae_restrict_mem (μ := volume) hm] with x hx
  have hz : (0 : Point d) ∈ omega d := by intro i; simp
  have hd := Metric.dist_le_diam_of_mem (boundedDomain d) hx hz
  exact (norm_le_norm_sub_add (f x) (f 0)).trans (add_le_add_left
    ((hf x hx _ hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hd hs.le) hL)) _)

theorem hoelderCoefficients : Expected.hoelderCoefficients := by
  classical
  intro d hd 𝕜 inst
  obtain ⟨B,hB,hcut⟩ := haarBasis d 𝕜
  refine ⟨B,hB,?_⟩
  intro s hs hs'
  constructor
  · intro f L hL hf
    have hm := holderLp f s L hs hL hf
    let F := hm.toLp f
    have hF : ⇑F =ᵐ[domainMeasure d] f := hm.coeFn_toLp
    refine ⟨F,hF,?_⟩
    intro n hn
    obtain ⟨J,hJ,herr⟩ := (tensorCells hd f s L hs hs' hf).2 n hn
    obtain ⟨t,ht,hp⟩ := hcut J
    let p := ∑ i ∈ t, ⟪B i, F⟫_𝕜 • B i
    have hmem : p ∈ Specs.JointExpansions.AN13.termSet B n := by
      refine ⟨t, ?_, ?_⟩
      · rw [haarBefore_card J t ht, ← (gridPartition d J).1]
        exact hJ
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    apply (Metric.infDist_le_dist_of_mem hmem (x := F)).trans
    have hav : gridAverage J (⇑F) = gridAverage J f := by
      funext x
      apply Finset.sum_congr rfl
      intro q _
      have hq : ⇑F =ᵐ[volume.restrict (box q)] f :=
        hF.filter_mono (ae_mono (Measure.restrict_mono_set volume (box_subset_omega q)))
      unfold cubeAverage
      rw [integral_congr_ae hq]
    have hp' : ⇑p =ᵐ[domainMeasure d] gridAverage J f := hav ▸ (hp F).1
    have he : ⇑(F - p) =ᵐ[domainMeasure d] f - gridAverage J f :=
      (Lp.coeFn_sub F p).trans (hF.sub hp')
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae he]
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (herr 2 (by norm_num))).trans
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact le_of_eq (by ring)
  · intro τ ht he F hsum
    let _ : Countable (Cube d) := Function.Injective.countable
      (f := fun q : Cube d => (⟨q.level,q.index⟩ : Σ j, Index d j)) (by
        rintro ⟨j,k⟩ ⟨l,m⟩ h
        simpa using h)
    have hc : Summable (fun i => coeffModulus B F i ^ τ) := by
      apply includeConstant
      apply hsum.congr
      rintro ⟨q,e⟩
      exact haarWeighted hd s τ ht he q e _
    let A := (∑' i, coeffModulus B F i ^ τ) ^ (1 / τ)
    have ha : 0 ≤ A := Real.rpow_nonneg (tsum_nonneg fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _
    have hb : 0 ≤ 2 / τ - 1 := by
      have : 0 < s / d := by positivity
      rw [show 2 / τ = 2 * (1 / τ) by ring, he]
      linarith
    refine ⟨(2 / τ - 1) ^ (-(1 / 2 : ℝ)) * A, by positivity, ?_⟩
    intro n hn
    apply (strongTail B F (s/d) τ (by positivity) ht he hc n hn).trans
    rw [neg_div]
    exact le_of_eq (mul_right_comm _ _ _)

end JointExpansions.AN13.Grid
