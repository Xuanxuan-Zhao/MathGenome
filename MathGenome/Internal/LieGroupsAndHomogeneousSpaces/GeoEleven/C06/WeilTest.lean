import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilTest
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.CosetTopology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Function Filter MeasureTheory
open scoped Pointwise Manifold ContDiff CompactlySupported Topology

namespace GeoEleven.C06.WeilTest

open Specs.GeoEleven.C06.WeilTest

theorem uniformFiberSupport : uniformFiberSupportType := by
  intro G X 𝕜 _ _ _ _ _ _ H f s K hH hK hs
  dsimp only
  have hcompact := (hK.image_of_continuousOn hs).inv.mul f.hasCompactSupport'
  have hcompactH := hH.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hcompact
  refine ⟨hcompactH, ?_⟩
  intro x hx
  refine closure_minimal ?_ hcompactH.isClosed
  intro h hh
  have hmem : s x * (h : G) ∈ tsupport (f : G → 𝕜) := subset_closure hh
  change (h : G) ∈ (s '' K)⁻¹ * tsupport (f : G → 𝕜)
  rw [← inv_mul_cancel_left (s x) (h : G)]
  exact mul_mem_mul (mem_inv.mpr (by simpa only [inv_inv] using mem_image_of_mem s hx)) hmem

section Averaging

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [RCLike 𝕜] {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [μ.IsHaarMeasure]

private theorem fiberIntegrable (hH : IsClosed (H : Set G)) (f : C_c(G, 𝕜)) (g : G) :
    Integrable (fun h : H => f (g * (h : G))) μ := by
  have hcontinuous : Continuous (fun h : H => f (g * (h : G))) :=
    f.continuous.comp (continuous_const.mul continuous_subtype_val)
  have hK := uniformFiberSupport H f id ({g} : Set G) hH isCompact_singleton
    continuous_id.continuousOn
  exact hcontinuous.integrable_of_hasCompactSupport
    (hK.1.of_isClosed_subset isClosed_closure (hK.2 g (mem_singleton g)))

omit [T2Space G] in
private theorem fiberIntegral_eq (f : C_c(G, 𝕜)) {g g' : G}
    (h : (g : G ⧸ H) = g') :
    (∫ k : H, f (g * (k : G)) ∂μ) = ∫ k : H, f (g' * (k : G)) ∂μ := by
  let a : H := ⟨g⁻¹ * g', QuotientGroup.eq.mp h⟩
  have ha : g * (a : G) = g' := mul_inv_cancel_left g g'
  calc
    (∫ k : H, f (g * (k : G)) ∂μ) =
        ∫ k : H, f (g * (↑(a * k) : G)) ∂μ :=
      (integral_mul_left_eq_self (μ := μ) (fun k : H => f (g * (k : G))) a).symm
    _ = ∫ k : H, f (g' * (k : G)) ∂μ := by
      simp only [Subgroup.coe_mul, ← mul_assoc, ha]

/-- Fiber integration, descended to the space of left cosets. -/
noncomputable def fiberAverage (f : C_c(G, 𝕜)) : G ⧸ H → 𝕜 :=
  Quotient.lift (fun g : G => ∫ h : H, f (g * (h : G)) ∂μ)
    (fun _ _ h => fiberIntegral_eq μ f (Quotient.sound h))

omit [T2Space G] in
@[simp] theorem fiberAverage_mk (f : C_c(G, 𝕜)) (g : G) :
    fiberAverage μ f (g : G ⧸ H) = ∫ h : H, f (g * (h : G)) ∂μ := rfl

theorem tsupport_fiberAverage_subset (hH : IsClosed (H : Set G)) (f : C_c(G, 𝕜)) :
    tsupport (fiberAverage μ f) ⊆ QuotientGroup.mk '' tsupport (f : G → 𝕜) := by
  let : T2Space (G ⧸ H) := GeoEleven.C03.t2Space_coset H hH
  refine closure_minimal ?_ (f.hasCompactSupport'.image QuotientGroup.continuous_mk).isClosed
  intro x hx
  induction x using QuotientGroup.induction_on with
  | _ g =>
    by_contra h
    have hz (k : H) : f (g * (k : G)) = 0 := by
      by_contra hn
      exact h ⟨g * (k : G), subset_closure hn, QuotientGroup.mk_mul_of_mem g k.property⟩
    exact hx (by rw [fiberAverage_mk]; simp only [hz, integral_zero])

variable [LocallyCompactSpace G] [SecondCountableTopology G]

theorem continuous_fiberAverage (hH : IsClosed (H : Set G)) (f : C_c(G, 𝕜)) :
    Continuous (fiberAverage μ f) := by
  apply (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
  change Continuous (fun g : G => ∫ h : H, f (g * (h : G)) ∂μ)
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨K, hK, hKg⟩ := exists_compact_mem_nhds g
  let L : Set H := Subtype.val ⁻¹' ((id '' K)⁻¹ * tsupport (f : G → 𝕜))
  have hL : IsCompact L ∧ ∀ x ∈ K, tsupport (fun h : H => f (x * (h : G))) ⊆ L := by
    exact uniformFiberSupport H f id K hH hK continuous_id.continuousOn
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  have hcontinuous : Continuous (fun p : G × H => f (p.1 * (p.2 : G))) :=
    f.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  have hparam : Continuous (fun x : G => ∫ h in L, f (x * (h : G)) ∂μ) :=
    continuous_parametric_integral_of_continuous hcontinuous hL.1
  apply hparam.continuousAt.congr
  filter_upwards [hKg] with x hx
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun k hk => notMem_support.mp fun hn => hk (hL.2 x hx (subset_closure hn)))

/-- The fiber average as a linear operator, over either ℝ or ℂ. -/
noncomputable def weilTest (hH : IsClosed (H : Set G)) :
    C_c(G, 𝕜) →ₗ[𝕜] C_c(G ⧸ H, 𝕜) where
  toFun f := ⟨⟨fiberAverage μ f, continuous_fiberAverage μ hH f⟩, by
    let : T2Space (G ⧸ H) := GeoEleven.C03.t2Space_coset H hH
    exact (f.hasCompactSupport'.image QuotientGroup.continuous_mk).of_isClosed_subset
      isClosed_closure (tsupport_fiberAverage_subset μ hH f)⟩
  map_add' f f' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change (∫ h : H, (f + f') (g * (h : G)) ∂μ) =
        (∫ h : H, f (g * (h : G)) ∂μ) + (∫ h : H, f' (g * (h : G)) ∂μ)
      exact integral_add (fiberIntegrable μ hH f g) (fiberIntegrable μ hH f' g)
  map_smul' c f := by
    ext x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change (∫ h : H, (c • f) (g * (h : G)) ∂μ) =
        c • (∫ h : H, f (g * (h : G)) ∂μ)
      exact integral_smul c _

@[simp] theorem weilTest_mk (hH : IsClosed (H : Set G)) (f : C_c(G, 𝕜)) (g : G) :
    weilTest μ hH f (g : G ⧸ H) = ∫ h : H, f (g * (h : G)) ∂μ := rfl

theorem isFiberAverage_weilTest (hH : IsClosed (H : Set G)) :
    IsFiberAverage μ (weilTest μ hH : C_c(G, 𝕜) →ₗ[𝕜] C_c(G ⧸ H, 𝕜)) := by
  refine ⟨weilTest_mk μ hH, tsupport_fiberAverage_subset μ hH, ?_⟩
  intro a f f' ha x
  induction x using QuotientGroup.induction_on with
  | _ g =>
    change (∫ h : H, f' (g * (h : G)) ∂μ) = ∫ h : H, f ((a⁻¹ * g) * (h : G)) ∂μ
    simp only [ha, mul_assoc]

/-- Averaging intertwines the inverse pullbacks by a left translation. -/
theorem weilTest_translate (hH : IsClosed (H : Set G)) (a : G) (f : C_c(G, 𝕜)) :
    weilTest μ hH (f.comp (Homeomorph.mulLeft a⁻¹).toCocompactMap) =
      (weilTest μ hH f).comp (Homeomorph.smul a⁻¹).toCocompactMap := by
  ext x
  exact (isFiberAverage_weilTest μ hH).2.2 a f _ (fun _ => rfl) x

end Averaging

theorem existsWeilTest : existsWeilTestType := by
  intro G _ _ _ _ _ _ H _ _ μ _ hH
  refine ⟨weilTest μ hH, weilTest μ hH, isFiberAverage_weilTest μ hH,
    isFiberAverage_weilTest μ hH, ?_, ?_⟩
  · intro f hf
    apply CompactlySupportedContinuousMap.le_def.mpr
    intro x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      rw [CompactlySupportedContinuousMap.zero_apply, weilTest_mk]
      exact integral_nonneg fun h => CompactlySupportedContinuousMap.le_def.mp hf _
  · intro f x
    induction x using QuotientGroup.induction_on with
    | _ g =>
      simp only [weilTest_mk, CompactlySupportedContinuousMap.compLeft_apply
        (g := (⟨Complex.re, Complex.continuous_re⟩ : C(ℂ, ℝ))) Complex.zero_re,
        CompactlySupportedContinuousMap.compLeft_apply
        (g := (⟨Complex.im, Complex.continuous_im⟩ : C(ℂ, ℝ))) Complex.zero_im]
      exact ⟨(integral_re (fiberIntegrable μ hH f g)).symm,
        (integral_im (fiberIntegrable μ hH f g)).symm⟩

theorem existsWeilTestLie : existsWeilTestLieType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H μ hH hμ
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : SecondCountableTopology H :=
    hH.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : μ.IsHaarMeasure := (HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μ).mp hμ
  exact existsWeilTest H μ hH

end GeoEleven.C06.WeilTest
