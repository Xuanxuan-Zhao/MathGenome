import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_01
import MathGenome.Internal.LinearPDE.P201.Elliptic.Caccioppoli
import MathGenome.Internal.LinearPDE.P201.Elliptic.Neumann
import Mathlib.MeasureTheory.Function.Holder

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace FourVolumes.EQ01.C05_01
open Spatial.Spec
open P201 (hGradient hZeroUnderlying hUnderlying)
open P201.Caccioppoli
open P201Specs.Caccioppoli (IsLocalH1)
variable {n : ℕ} {Ω : Domain n}

theorem cutoffThm : Cutoff := by
  intro d U V h
  obtain ⟨χ, _, W, hw, _, hχ⟩ := P102.U4.cutoff d V ⟨_, h.1⟩ h.2
  exact ⟨χ, W, hw, hχ⟩

theorem supportThm : Support := by
  intro d V χ A u g v h
  apply closure_mono
  intro x hx
  exact fun hz => hx (by simp [error, show gradient χ x = 0 from hz])

private lemma local_of_global (v : H ℝ Ω 1) :
    IsLocalH1 Ω (hUnderlying Ω 1 v) (hGradient v) := by
  intro U _ hs
  have h : U ≤ Ω := subset_closure.trans hs
  obtain ⟨w, hw⟩ := P201.Neumann.exists_restriction Ω U h v
  exact ⟨w, hw.1.symm, (P201.Neumann.restrictsTo_gradient Ω U h v w hw).symm⟩

private lemma flux_int {μ : Measure (Space n)} {A : Field n} {f g : Space n → Space n}
    (ha : MemLp A ∞ μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (A x (f x)) (g x)) μ := by
  have h : MemLp (fun x => A x (f x)) 2 μ :=
    (ContinuousLinearMap.id ℝ (Space n →L[ℝ] Space n)).memLp_of_bilin 2 ha hf
  exact memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 h hg)

private lemma lift_integrable {U : Domain n} {f : Space n → ℝ}
    (hf : Integrable f (domainMeasure U))
    (hz : ∀ᵐ x ∂domainMeasure Ω, x ∉ U → f x = 0) :
    Integrable f (domainMeasure Ω) := by
  have h : Integrable ((U : Set (Space n)).indicator f) volume :=
    (integrable_indicator_iff U.isOpen.measurableSet).mpr hf
  apply h.integrableOn.congr
  filter_upwards [hz] with x hx
  by_cases hxU : x ∈ U
  · exact indicator_of_mem hxU _
  · rw [indicator_of_notMem hxU, hx hxU]

private lemma outside (χ : Test ℝ Ω) {x : Space n} (hx : x ∉ tsupport χ) :
    χ x = 0 ∧ gradient χ x = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hx, PiLp.ext fun j => ?_⟩
  simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]

theorem localizationThm : Localization := by
  intro d V u g hu χ
  obtain ⟨w, hw, dw⟩ := local_test_product V u g hu χ
  refine ⟨w, ⟨hw, dw⟩, ?_⟩
  intro A hA v
  obtain ⟨z, hz, dz⟩ := local_test_product V _ _ (local_of_global v.val) χ
  refine ⟨z, ⟨hz, dz⟩, ?_⟩
  obtain ⟨U, hs, hc, hsub⟩ := exists_cutoff_neighborhood V V χ χ.tsupport_subset
  have hUV : closure (U : Set (Space d)) ⊆ V := hsub.trans inter_subset_left
  have hm : domainMeasure U ≤ domainMeasure V :=
    Measure.restrict_mono (subset_closure.trans hUV) le_rfl
  have ha := hA U ⟨hc, hUV⟩
  obtain ⟨t, _, ht⟩ := hu U hc hUV
  have hg : MemLp g 2 (domainMeasure U) := (MeasureTheory.Lp.memLp _).ae_eq ht
  have grad (y : H10 ℝ V) := (MeasureTheory.Lp.memLp (hGradient y.val)).mono_measure hm
  have hl := flux_int ha (grad w) (grad v)
  have hr := flux_int ha hg (grad z)
  have hl' := lift_integrable (Ω := V) hl (by
    filter_upwards [dw] with x hx hxU
    obtain ⟨h1,h2⟩ := outside χ (fun h => hxU (hs h))
    simp [hx, h1, h2])
  have hr' := lift_integrable (Ω := V) hr (by
    filter_upwards [dz] with x hx hxU
    obtain ⟨h1,h2⟩ := outside χ (fun h => hxU (hs h))
    simp [hx, h1, h2])
  apply sub_eq_iff_eq_add'.mp
  rw [← integral_sub hl' hr']
  apply integral_congr_ae
  filter_upwards [dw, dz] with x hx hy
  simp only [hx, hy, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, error]
  change _ = u x * _ - hUnderlying V 1 v.val x * _
  ring

private lemma ibp (w : H ℝ Ω 1) (φ : Test ℝ Ω) (j : Fin n) :
    (∫ x in Ω, hUnderlying Ω 1 w x * gradient φ x j) =
      -(∫ x in Ω, hGradient w x j * φ x) := by
  have hw := (P102.U4.mem_sobolevSubmodule_iff Ω 1 2 _).mp w.property ⟨{j}, by simp⟩ φ
  simp only [P102.U4.lpTestPairing_eq_integral, Multiset.card_singleton, pow_one,
    neg_one_mul, Multiset.sort_singleton, P102.U4.testPartialWord_coe] at hw
  change (∫ x in Ω, P201.hFirstDerivative w j x * φ x) =
    -(∫ x in Ω, hUnderlying Ω 1 w x * gradient φ x j) at hw
  rw [← neg_eq_iff_eq_neg.mpr hw]
  congr 1
  apply integral_congr_ae
  filter_upwards [hGradient_ae w] with x hx
  rw [hx]

private def part (χ : Test ℝ Ω) (j : Fin n) : Test ℝ Ω :=
  P102.U4.testPartialWord Ω [j] χ

private lemma part_eq (χ : Test ℝ Ω) (j : Fin n) :
    (part χ j : Space n → ℝ) = fun x => gradient χ x j :=
  P102.U4.testPartialWord_coe Ω [j] χ

private lemma lap_eq (χ : Test ℝ Ω) (x : Space n) :
    laplacian χ x = ∑ j, gradient (part χ j) x j := by
  apply Finset.sum_congr rfl
  intro j _
  change P102.U4.partialWord χ ((j ::ₘ {j}).sort (· ≤ ·)) x = _
  rw [Multiset.sort_cons j {j} (· ≤ ·) (by simp), Multiset.sort_singleton, part_eq]
  rfl

private lemma dot_eq (a b : Space n) : inner ℝ a b = ∑ j, a j * b j := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma common_int {u : Space n → ℝ} {g : Space n → Space n}
    (hu : IsLocalH1 Ω u g) (χ φ : Test ℝ Ω) :
    Integrable (fun x => φ x * inner ℝ (g x) (gradient χ x)) (domainMeasure Ω) := by
  obtain ⟨U, hs, hc, hsub⟩ := exists_cutoff_neighborhood Ω Ω χ χ.tsupport_subset
  obtain ⟨w, _, hw⟩ := hu U hc (hsub.trans inter_subset_left)
  have hg : MemLp g 2 (domainMeasure U) := (MeasureTheory.Lp.memLp _).ae_eq hw
  have hp : MemLp φ ∞ (domainMeasure U) :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  apply lift_integrable (U := U)
  · have h : MemLp (fun x => φ x • g x) 2 (domainMeasure U) := hp.smul hg
    simp_rw [← real_inner_smul_left]
    exact
      (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 h
        (test_gradient_memLp χ _ 2)))
  · filter_upwards with x hx
    simp [(outside χ (fun h => hx (hs h))).2]

theorem identityThm : Identity := by
  intro d V u g hu χ φ
  choose w hw dw using fun j => local_test_product V u g hu (part χ j)
  let F (j : Fin d) (x : Space d) := hUnderlying V 1 (w j).val x * gradient φ x j
  let G (j : Fin d) (x : Space d) := hGradient (w j).val x j * φ x
  let B (x : Space d) := φ x * inner ℝ (g x) (gradient χ x)
  have hf (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (F j) (domainMeasure V) :=
    (MeasureTheory.Lp.memLp (hUnderlying V 1 (w j).val)).integrable_mul
      ((test_gradient_memLp φ _ 2).eval_piLp j)
  have hg (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (G j) (domainMeasure V) :=
    ((MeasureTheory.Lp.memLp (hGradient (w j).val)).eval_piLp j).integrable_mul
      (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)
  have hb : Integrable B (domainMeasure V) := common_int hu χ φ
  calc
    _ = ∫ x in V, (∑ j, F j x) - B x := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hw] with x hx
      change u x * inner ℝ (gradient χ x) (gradient φ x) - B x = _
      rw [dot_eq, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      change _ = hZeroUnderlying V (w j) x * _
      rw [hx j, part_eq]
      ring
    _ = ∫ x in V, -(∑ j, G j x) - B x := by
      rw [integral_sub (integrable_finsetSum _ hf) hb,
        integral_sub (f := fun x => -(∑ j, G j x)) (integrable_finsetSum _ hg).neg hb, integral_neg,
        integral_finsetSum _ hf, integral_finsetSum _ hg, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => ibp (w j).val φ j
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr dw] with x hx
      have e : (∑ j, G j x) =
          (inner ℝ (gradient χ x) (g x) + u x * laplacian χ x) * φ x := by
        rw [dot_eq, lap_eq, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        unfold G
        rw [hx j, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        have hj := congrFun (part_eq χ j) x
        rw [hj]
        rfl
      unfold B
      rw [e, real_inner_comm (g x)]
      ring

private lemma agree_gradient {U V : Domain n} {u : Space n → ℝ}
    (w : H ℝ U 1) (v : H ℝ V 1)
    (hw : u =ᵐ[domainMeasure U] hUnderlying U 1 w)
    (hv : u =ᵐ[domainMeasure V] hUnderlying V 1 v) :
    (hGradient w : Space n → Space n) =ᵐ[domainMeasure (U ⊓ V)] hGradient v := by
  let W := U ⊓ V
  have hU : W ≤ U := inf_le_left
  have hV : W ≤ V := inf_le_right
  obtain ⟨a, ha⟩ := P201.Neumann.exists_restriction U W hU w
  obtain ⟨b, hb⟩ := P201.Neumann.exists_restriction V W hV v
  have ea := P201.Neumann.restrictsTo_gradient U W hU w a ha
  have eb := P201.Neumann.restrictsTo_gradient V W hV v b hb
  have e : a = b := by
    apply (P201.hToW ℝ W 1).injective
    apply P102.U4.sobolevUnderlying_injective W 1 2
    apply MeasureTheory.Lp.ext
    have ew : u =ᵐ[domainMeasure W] hUnderlying U 1 w := ae_restrict_of_ae_restrict_of_subset hU hw
    have ev : u =ᵐ[domainMeasure W] hUnderlying V 1 v := ae_restrict_of_ae_restrict_of_subset hV hv
    exact (ew.trans ha.1).symm.trans (ev.trans hb.1)
  rw [e] at ea
  exact ea.trans eb.symm

/-- Every scalar local Sobolev representative admits the gradient used above.
A countable cover makes the union of exceptional sets null. -/
theorem exists_local_gradient {u : Space n → ℝ} (hu : MemHLoc Ω 1 u) :
    ∃ g, IsLocalH1 Ω u g := by
  classical
  let I := {U : Domain n // CompactlyContained U Ω}
  let s (i : I) := (i.val : Set (Space n))
  obtain ⟨T, hT, he⟩ := TopologicalSpace.isOpen_iUnion_countable s (fun i => i.val.isOpen)
  have : Countable T := hT.to_subtype
  choose w hw using fun i : I => hu i.val i.property
  have cover (x : (Ω : Set (Space n))) : ∃ i : T, x.val ∈ s i.val := by
    obtain ⟨U, ho, hx, hs, hc⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := x.val)) Ω.isOpen (singleton_subset_iff.mpr x.property)
    have h : x.val ∈ ⋃ i, s i :=
      mem_iUnion.mpr ⟨⟨⟨U, ho⟩, hc, hs⟩, hx (mem_singleton _)⟩
    rw [← he] at h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
    exact ⟨⟨i, hi⟩, hxi⟩
  choose idx hidx using cover
  refine ⟨fun x => if hx : x ∈ Ω then hGradient (w (idx ⟨x,hx⟩).val) x else 0, ?_⟩
  intro V hc hs
  let k : I := ⟨V, hc, hs⟩
  refine ⟨w k, (hw k).symm, ?_⟩
  have e (i : T) : ∀ᵐ x ∂volume, x ∈ V → x ∈ s i.val →
      hGradient (w k) x = hGradient (w i.val) x := by
    have h := agree_gradient (w k) (w i.val) (hw k) (hw i.val)
    have h' := (ae_restrict_iff' (V.isOpen.inter i.val.val.isOpen).measurableSet).mp h
    filter_upwards [h'] with x hx hv hi
    exact hx ⟨hv, hi⟩
  apply (ae_restrict_iff' V.isOpen.measurableSet).mpr
  filter_upwards [ae_all_iff.mpr e] with x hx hv
  have ho : x ∈ Ω := hs (subset_closure hv)
  rw [dite_eq_left ho]
  exact hx _ hv (hidx ⟨x, ho⟩)

end FourVolumes.EQ01.C05_01
