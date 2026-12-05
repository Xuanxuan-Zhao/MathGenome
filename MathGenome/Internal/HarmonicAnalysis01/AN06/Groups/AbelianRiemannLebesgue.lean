import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.AbelianTransform
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The Riemann–Lebesgue theorem for the abelian Haar Fourier transform. -/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace AN06.Groups.AbelianRiemannLebesgue

universe u

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

private theorem fourier_sub (μ : @Measure G (borel G)) (f g : G →₁[μ] ℂ)
    (χ : CharacterGroup G) : fourier μ (f - g) χ = fourier μ f χ - fourier μ g χ := by
  rw [fourier_eq_of_ae_eq _ (Lp.coeFn_sub f g)]
  simp only [fourierIntegral, fourier_apply, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_fourierL1Integrand f χ) (integrable_fourierL1Integrand g χ)

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

private noncomputable def leftTranslate (μ : @Measure G (borel G))
    (hμ : D11.Ch21.isLeftHaarMeasure μ) (f : G →₁[μ] ℂ) (y : G) : G →₁[μ] ℂ :=
  Lp.compMeasurePreserving (fun x => y⁻¹ * x)
    (Haar.haar_measurePreserving_mul_left μ hμ y⁻¹) f

private theorem leftTranslate_one (μ : @Measure G (borel G))
    (hμ : D11.Ch21.isLeftHaarMeasure μ) (f : G →₁[μ] ℂ) :
    leftTranslate μ hμ f 1 = f := by
  have h : (fun x : G => (1 : G)⁻¹ * x) = id := by ext x; simp
  unfold leftTranslate
  simp only [h, Lp.compMeasurePreserving_id_apply]

private theorem continuous_leftTranslate (μ : @Measure G (borel G))
    (hμ : D11.Ch21.isLeftHaarMeasure μ) (f : G →₁[μ] ℂ) :
    Continuous (leftTranslate μ hμ f) := by
  -- Regularity gives both local finiteness and compact inner regularity on finite sets.
  let : μ.Regular := (D11.Ch18.isRadon_iff_regular μ).1 hμ.2.1
  let shifts (y : G) : C(G, G) := ⟨fun x => y⁻¹ * x, continuous_const.mul continuous_id⟩
  have hshifts : Continuous shifts := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.inv.mul continuous_snd)
  exact continuous_const.compMeasurePreservingLp hshifts
    (fun y => Haar.haar_measurePreserving_mul_left μ hμ y⁻¹) ENNReal.one_ne_top

private theorem dist_mul_norm_fourier_le (μ : @Measure G (borel G))
    (hμ : D11.Ch21.isLeftHaarMeasure μ) (f : G →₁[μ] ℂ) (χ : CharacterGroup G) (y : G) :
    dist (1 : Circle) (χ y) * ‖fourier μ f χ‖ ≤ ‖leftTranslate μ hμ f y - f‖ := by
  have htranslate : fourier μ (leftTranslate μ hμ f y) χ =
      conj (χ y : ℂ) * fourier μ f χ := by
    have hae : (leftTranslate μ hμ f y : G → ℂ) =ᵐ[μ] fun x => f (y⁻¹ * x) :=
      Lp.coeFn_compMeasurePreserving f (Haar.haar_measurePreserving_mul_left μ hμ y⁻¹)
    exact (congrFun (fourier_eq_of_ae_eq _ hae) χ).trans
      (AbelianTransform.fourierIntegral_translate_left μ hμ f y χ)
  calc
    dist (1 : Circle) (χ y) * ‖fourier μ f χ‖ =
        ‖(conj (χ y : ℂ) - 1) * fourier μ f χ‖ := by
      rw [norm_mul]
      congr 1
      change dist (1 : ℂ) (χ y : ℂ) = _
      rw [dist_comm, dist_eq_norm]
      simpa only [map_sub, map_one] using (Complex.norm_conj ((χ y : ℂ) - 1)).symm
    _ = ‖fourier μ (leftTranslate μ hμ f y - f) χ‖ := by
      rw [fourier_sub, htranslate, sub_mul, one_mul]
    _ ≤ ‖leftTranslate μ hμ f y - f‖ := AbelianTransform.norm_fourier_apply_le μ _ χ

variable [SecondCountableTopology G]

/-- Positive superlevel sets of the Haar Fourier transform are compact in the character group. -/
theorem isCompact_fourier_superlevel (μ : @Measure G (borel G))
    (hμ : D11.Ch21.isLeftHaarMeasure μ) (f : G →₁[μ] ℂ) (ε : ℝ) (hε : 0 < ε) :
    IsCompact {χ : CharacterGroup G | ε ≤ ‖fourier μ f χ‖} := by
  let S : Set (CharacterGroup G) := {χ | ε ≤ ‖fourier μ f χ‖}
  have hclosed : IsClosed S :=
    isClosed_le continuous_const (AbelianTransform.continuous_fourier μ f).norm
  have hequicont : Equicontinuous (fun χ : S => (χ.1 : G → Circle)) := by
    apply equicontinuous_of_equicontinuousAt_one (fun χ : S => χ.1)
    change @EquicontinuousAt S G Circle _ PseudoMetricSpace.toUniformSpace
      (fun χ x => χ.1 x) 1
    rw [Metric.equicontinuousAt_iff_right]
    intro δ hδ
    have hn : Continuous (fun y => ‖leftTranslate μ hμ f y - f‖) :=
      ((continuous_leftTranslate μ hμ f).sub continuous_const).norm
    have ht : Tendsto (fun y => ‖leftTranslate μ hμ f y - f‖) (𝓝 (1 : G)) (𝓝 0) := by
      simpa only [leftTranslate_one, sub_self, norm_zero] using hn.tendsto (1 : G)
    filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hδ hε))] with y hy χ
    rw [map_one]
    have hle : dist (1 : Circle) (χ.1 y) * ε ≤ ‖leftTranslate μ hμ f y - f‖ :=
      (mul_le_mul_of_nonneg_left χ.2 dist_nonneg).trans
        (dist_mul_norm_fourier_le μ hμ f χ.1 y)
    exact lt_of_mul_lt_mul_right (hle.trans_lt hy) hε.le
  -- Embed the closed family in the space of all maps with uniform convergence on compacts.
  let : T2Space (UniformOnFun G Circle {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hmap : IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact ∘
        (ContinuousMonoidHom.toContinuousMap : CharacterGroup G → C(G, Circle))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding.comp
      (ContinuousMonoidHom.isClosedEmbedding_toContinuousMap G Circle)
  rw [isCompact_iff_compactSpace]
  exact ArzelaAscoli.compactSpace_of_isClosedEmbedding
    (fun _ hK => hK) (hmap.comp hclosed.isClosedEmbedding_subtypeVal)
    (fun K _ => hequicont.equicontinuousOn K)
    (fun _ _ _ _ => ⟨univ, isCompact_univ, fun _ => mem_univ _⟩)

/-- The Haar Fourier transform tends to zero along the cocompact filter of the dual. -/
theorem fourier_vanishesAtInfinity (μ : @Measure G (borel G))
    (hμ : D11.Ch21.isLeftHaarMeasure μ) (f : G →₁[μ] ℂ) :
    Tendsto (fourier μ f) (cocompact (CharacterGroup G)) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(isCompact_fourier_superlevel μ hμ f ε hε).compl_mem_cocompact] with χ hχ
  rw [dist_zero_right]
  exact not_le.mp hχ

/-- The compact-open character group is locally compact. -/
theorem locallyCompact_characterGroup (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] :
    LocallyCompactSpace (CharacterGroup G) :=
  inferInstanceAs (LocallyCompactSpace (PontryaginDual G))

end AN06.Groups.AbelianRiemannLebesgue
