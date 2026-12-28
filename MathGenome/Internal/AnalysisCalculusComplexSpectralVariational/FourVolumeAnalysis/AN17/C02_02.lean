import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C02_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.IntervalPrimitive
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LineVariation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace
namespace FourVolumeAnalysis.AN17
open private integrateLine affinePathDeriv from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LineVariation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a b : ℝ} {L : Jet V → ℝ} {u φ : ℝ → V} {B : Submodule ℝ (V × V)}

private lemma partialContinuous (hab : a < b) (hL : ContDiffOn ℝ 1 L (jetDomain V a b))
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (i : V →L[ℝ] Jet V) :
    ContinuousOn (jetPartial a b L u i) (Icc a b) := by
  have hd := hL.continuousOn_fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) le_rfl
  have hv := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hu).2
  have h := hd.comp (continuousOn_id.prodMk (hu.continuousOn.prodMk hv))
    (fun _ ht => ⟨ht, mem_univ _⟩)
  exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp_continuousOn
    (h.clm_comp (continuousOn_const (c := i)))

private lemma firstVariationZero (hab : a < b) (hL : ContDiffOn ℝ 1 L (jetDomain V a b))
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hs : EndpointStationary a b L u B)
    (hφ : ContDiff ℝ ∞ φ) (hB : (φ a, φ b) ∈ B) :
    (∫ t in Ioo a b, (⟪jetPartial a b L u (velocityAxis V) t, deriv φ t⟫_ℝ +
      ⟪jetPartial a b L u (valueAxis V) t, φ t⟫_ℝ)) = 0 := by
  let z := variedJet a b u φ
  let w : ℝ → Jet V := fun t => (0, φ t, deriv φ t)
  let D := fderivWithin ℝ L (jetDomain V a b)
  let f := fun s t => L (z s t)
  let g := fun s t => D (z s t) (w t)
  have hd := hL.continuousOn_fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) le_rfl
  have hv := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hu).2
  have hφ' := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hw : Continuous w := continuous_const.prodMk (hφ.continuous.prodMk hφ')
  have hz (s : ℝ) : ContinuousOn (z s) (Icc a b) :=
    continuousOn_id.prodMk ((hu.continuousOn.add (continuous_const.smul hφ.continuous).continuousOn).prodMk
      (hv.add (continuous_const.smul hφ').continuousOn))
  have hf (s : ℝ) : ContinuousOn (f s) (Icc a b) :=
    hL.continuousOn.comp (hz s) (fun _ ht => ⟨ht, mem_univ _⟩)
  have hder (t : ℝ) (ht : t ∈ Icc a b) (s : ℝ) :
      HasDerivAt (fun r => f r t) (g s t) s := by
    have hpath : HasDerivAt (fun r => z r t) (w t) s :=
      (hasDerivAt_const s t).prodMk ((affinePathDeriv (u t) (φ t) s).prodMk
        (affinePathDeriv _ (deriv φ t) s))
    have hm : ∀ r, z r t ∈ jetDomain V a b := fun _ => ⟨ht, mem_univ _⟩
    exact ((hL.differentiableOn one_ne_zero) _ (hm s)).hasFDerivWithinAt.comp_hasDerivAt s hpath
      (Eventually.of_forall hm)
  let K := Icc (-1 : ℝ) 1 ×ˢ Icc a b
  have ht : MapsTo Prod.snd K (Icc a b) := fun _ hx => hx.2
  have hk : ContinuousOn (fun x : ℝ × ℝ => z x.1 x.2) K :=
    continuousOn_snd.prodMk (((hu.continuousOn.comp continuousOn_snd ht).add
      (continuous_fst.smul (hφ.continuous.comp continuous_snd)).continuousOn).prodMk
      ((hv.comp continuousOn_snd ht).add (continuous_fst.smul (hφ'.comp continuous_snd)).continuousOn))
  have hg : ContinuousOn (fun x : ℝ × ℝ => |g x.1 x.2|) K :=
    ((hd.comp hk (fun _ hx => ⟨hx.2, mem_univ _⟩)).clm_apply
      (hw.comp continuous_snd).continuousOn).abs
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hg
  have hi : IntegrableOn (fun _ : ℝ => M) (Ioo a b) volume :=
    (continuousOn_const.integrableOn_Icc (a := a) (b := b)).mono_set Ioo_subset_Icc_self
  have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))
  have H := integrateLine (f := f) (g := g 0)
    (fun s => ((hf s).mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
    ((hf 0).integrableOn_Icc.mono_set Ioo_subset_Icc_self) hi zero_lt_one
    (ha.mono fun t h => ⟨hder t (Ioo_subset_Icc_self h) 0,
      fun s => (hder t (Ioo_subset_Icc_self h) s).differentiableAt⟩)
    (ha.mono fun t h s h' => by
      rw [(hder t (Ioo_subset_Icc_self h) s).deriv]
      exact hM ⟨(s,t), ⟨Ioo_subset_Icc_self h', Ioo_subset_Icc_self h⟩, rfl⟩)
  refine Eq.trans ?_ (H.2.2.unique (hs φ hφ hB))
  apply integral_congr_ae
  filter_upwards with t
  simp only [jetPartial, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ← map_add]
  simp [g, z, w, D, variedJet, velocityAxis, valueAxis]

theorem endpointFlux :
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} {L : Jet E → ℝ} {u : ℝ → E} {B : Submodule ℝ (E × E)},
    a < b → ContDiffOn ℝ 1 L (jetDomain E a b) → ContDiffOn ℝ 1 u (Icc a b) →
    EndpointStationary a b L u B →
    let p := jetPartial a b L u (velocityAxis E)
    let q := jetPartial a b L u (valueAxis E)
    (ContDiffOn ℝ 1 p (Icc a b)) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt p (q t) (Icc a b) t) ∧
    (∀ x y, (x, y) ∈ B → ⟪-p a, x⟫_ℝ + ⟪p b, y⟫_ℝ = 0) ∧
    ((∀ x, (x, 0) ∈ B) → p a = 0) ∧
    ((∀ y, (0, y) ∈ B) → p b = 0) := by
  intro E _ _ _ l r F v A hl hF hv hs p q
  have hp : ContinuousOn p (Icc l r) := partialContinuous hl hF hv _
  have hq : ContinuousOn q (Icc l r) := partialContinuous hl hF hv _
  have weak : WeakIntervalDerivative l r p q := by
    intro ψ hψ _ ht
    apply firstVariationZero hl hF hv hs hψ
    have ha : l ∉ tsupport ψ := fun h => lt_irrefl _ (ht h).1
    have hb : r ∉ tsupport ψ := fun h => lt_irrefl _ (ht h).2
    rw [image_eq_zero_of_notMem_tsupport ha, image_eq_zero_of_notMem_tsupport hb]
    exact A.zero_mem
  obtain ⟨hc,hd⟩ := (intervalPrimitive hl
    ((hp.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    ((hq.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    weak).2.2 hp hq
  have boundary (ψ : ℝ → E) (hψ : ContDiff ℝ ∞ ψ) (hm : (ψ l, ψ r) ∈ A) :
      ⟪p r, ψ r⟫_ℝ - ⟪p l, ψ l⟫_ℝ = 0 := by
    have hψ' := contDiff_infty_iff_deriv.mp hψ
    have hi : ContinuousOn (fun t => ⟪p t, deriv ψ t⟫_ℝ + ⟪q t, ψ t⟫_ℝ) (Icc l r) :=
      (hp.inner hψ'.2.continuous.continuousOn).add (hq.inner hψ.continuous.continuousOn)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le
      (hp.inner (𝕜 := ℝ) hψ.continuous.continuousOn)
      (fun t ht => (((hd t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).inner ℝ (hψ'.1 t).hasDerivAt))
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hl.le]; exact hi))
    rw [← he, intervalIntegral.integral_of_le hl.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact firstVariationZero hl hF hv hs hψ hm
  have ann : ∀ x y, (x, y) ∈ A → ⟪-p l, x⟫_ℝ + ⟪p r, y⟫_ℝ = 0 := by
    intro x y hxy
    let ψ := fun t : ℝ => x + ((t - l) / (r - l)) • (y - x)
    have hψ : ContDiff ℝ ∞ ψ :=
      contDiff_const.add (((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const)
    have hx : ψ l = x := by simp [ψ]
    have hy : ψ r = y := by simp [ψ, div_self (sub_ne_zero.mpr hl.ne')]
    have h := boundary ψ hψ (by rw [hx, hy]; exact hxy)
    rw [hx, hy] at h
    rw [inner_neg_left, add_comm, ← sub_eq_add_neg]
    exact h
  refine ⟨hc, hd, ann, fun h => ?_, fun h => ?_⟩
  · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simpa using ann (p l) 0 (h _)
  · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simpa using ann 0 (p r) (h _)

end FourVolumeAnalysis.AN17
