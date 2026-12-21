import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.StageIsometry
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.StageInclusions
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Prod

namespace GeoEleven.D03

open AN06.Groups (UnitaryRepresentation)
open AN06.Groups.Haar (compactHaar compactHaar_measurePreserving_mul_right)
open MeasureTheory BochnerTranslations
open Specs.GeoEleven.D03.StageIsometry (stageSlice)
open scoped InnerProductSpace

noncomputable section

section ContinuousTranslation

variable {L E : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [T2Space L] [CompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : Subgroup L} (τ : UnitaryRepresentation J E)

private def continuousLeftShift (a : L) (f : C(L, E)) : C(L, E) :=
  f.comp ⟨fun x => a⁻¹ * x, continuous_const.mul continuous_id⟩

private def continuousInducedLeftShift (a : L) (f : continuousInducedSubspace J τ) :
    continuousInducedSubspace J τ :=
  ⟨continuousLeftShift a f, fun j x => by
    change (f : C(L, E)) (a⁻¹ * (x * (j : L))) = τ j⁻¹ ((f : C(L, E)) (a⁻¹ * x))
    rw [← mul_assoc]
    exact f.property j (a⁻¹ * x)⟩

private theorem inducedLeft_continuousInducedToL2 (a : L) (f : continuousInducedSubspace J τ) :
    inducedLeft τ a (continuousInducedToL2 τ f) =
      continuousInducedToL2 τ (continuousInducedLeftShift τ a f) := by
  apply Subtype.ext
  exact leftRegular_continuousToL2 a (f : C(L, E))

private theorem continuousToL2_norm_sq (f : C(L, E)) :
    ‖continuousToL2 L E f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂compactHaar L := by
  let v := continuousToL2 L E f
  change ‖v‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner v v)]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (compactHaar L) f] with x hx
  change v x = f x at hx
  rw [hx, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

end ContinuousTranslation

section Stages

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {H K : Subgroup G} [CompactSpace K] [SecondCountableTopology K]
  (hHK : H ≤ K) (σ : UnitaryRepresentation H V)

local notation "τ" => transportToSubgroupOf hHK σ
local notation "W" => inducedSubspace (H.subgroupOf K) τ
local notation "ρ" => inducedLeft τ

omit [CompleteSpace V] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K] [SecondCountableTopology K] in
private theorem stageSlice_mem (f : continuousInducedSubspace H σ) (g : G) :
    stageSlice (K := K) (f : C(G, V)) g ∈ continuousInducedSubspace (H.subgroupOf K) τ := by
  intro j u
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hHK
  change (f : C(G, V)) (g * ((u : G) * (j : K))) =
    σ (e j⁻¹) ((f : C(G, V)) (g * (u : G)))
  rw [← mul_assoc, map_inv]
  exact f.property (e j) (g * (u : G))

private def stageContinuousFamily (f : continuousInducedSubspace H σ) : C(G, W) where
  toFun g := ⟨continuousToL2 K V (stageSlice (f : C(G, V)) g),
    (continuousToL2_mem_inducedSubspace τ _).2 (stageSlice_mem hHK σ f g)⟩
  continuous_toFun := by
    have hs : Continuous (stageSlice (K := K) (f : C(G, V))) :=
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        f.val.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
    exact ((continuousToL2 K V).continuous.comp hs).subtype_mk _

/-- The continuous covariant family of normalized square-integrable slices. -/
def stageContinuous (f : continuousInducedSubspace H σ) : continuousInducedSubspace K ρ :=
  ⟨stageContinuousFamily hHK σ f, fun k g => by
    apply Subtype.ext
    change continuousToL2 K V (stageSlice (f : C(G, V)) (g * (k : G))) =
      leftRegular k⁻¹ (continuousToL2 K V (stageSlice (f : C(G, V)) g))
    rw [leftRegular_continuousToL2]
    congr 1
    ext u
    change (f : C(G, V)) ((g * (k : G)) * (u : G)) =
      (f : C(G, V)) (g * (((k⁻¹)⁻¹ * u : K) : G))
    rw [inv_inv, Subgroup.coe_mul, mul_assoc]⟩

omit [CompactSpace G] [SecondCountableTopology G] [CompleteSpace V] in
theorem stageContinuous_apply (f : continuousInducedSubspace H σ) (g : G) :
    (((stageContinuous hHK σ f : C(G, W)) g) : HaarL2 K V) =
      continuousToL2 K V (stageSlice (f : C(G, V)) g) := rfl

omit [CompactSpace G] [SecondCountableTopology G] [CompleteSpace V] in
private theorem stageContinuous_shift (a : G) (f : continuousInducedSubspace H σ) :
    stageContinuous hHK σ (continuousInducedLeftShift σ a f) =
      continuousInducedLeftShift ρ a (stageContinuous hHK σ f) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  apply Subtype.ext
  change continuousToL2 K V (stageSlice (continuousLeftShift a (f : C(G, V))) g) =
    continuousToL2 K V (stageSlice (f : C(G, V)) (a⁻¹ * g))
  congr 1
  ext u
  exact congrArg (f : C(G, V)) (mul_assoc a⁻¹ g (u : G)).symm

private def stageContinuousLinear :
    continuousInducedSubspace H σ →ₗ[ℂ] continuousInducedSubspace K ρ where
  toFun := stageContinuous hHK σ
  map_add' f b := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    apply Subtype.ext
    change continuousToL2 K V (stageSlice ((f : C(G, V)) + (b : C(G, V))) g) =
      continuousToL2 K V (stageSlice (f : C(G, V)) g) +
        continuousToL2 K V (stageSlice (b : C(G, V)) g)
    rw [← map_add]
    rfl
  map_smul' c f := by
    change stageContinuous hHK σ (c • f) = c • stageContinuous hHK σ f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    apply Subtype.ext
    change continuousToL2 K V (stageSlice (c • (f : C(G, V))) g) =
      c • continuousToL2 K V (stageSlice (f : C(G, V)) g)
    rw [← map_smul]
    rfl

private def stageOnContinuous :
    continuousInducedSubspace H σ →ₗ[ℂ] inducedSubspace K ρ :=
  (continuousInducedToL2 ρ).toLinearMap.comp (stageContinuousLinear hHK σ)

omit [CompleteSpace V] in
private theorem stageOnContinuous_norm (f : continuousInducedSubspace H σ) :
    ‖stageOnContinuous hHK σ f‖ = ‖continuousInducedToL2 σ f‖ := by
  let F : C(G, W) := stageContinuous hHK σ f
  let q : G → ℝ := fun x => ‖(f : C(G, V)) x‖ ^ 2
  have hq : Continuous (Function.uncurry fun (g : G) (u : K) => q (g * (u : G))) :=
    (f.val.continuous.norm.pow 2).comp
      (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  have hsq : ‖continuousToL2 G W F‖ ^ 2 = ‖continuousToL2 G V (f : C(G, V))‖ ^ 2 := by
    rw [continuousToL2_norm_sq, continuousToL2_norm_sq]
    calc
      (∫ g, ‖F g‖ ^ 2 ∂compactHaar G) =
          ∫ g : G, ∫ u : K, q (g * (u : G)) ∂compactHaar K ∂compactHaar G := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        change ‖continuousToL2 K V (stageSlice (f : C(G, V)) g)‖ ^ 2 = _
        exact continuousToL2_norm_sq _
      _ = ∫ u : K, ∫ g : G, q (g * (u : G)) ∂compactHaar G ∂compactHaar K :=
        integral_integral_swap (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      _ = ∫ g, q g ∂compactHaar G := by
        have hr (u : K) : (∫ g : G, q (g * (u : G)) ∂compactHaar G) =
            ∫ g, q g ∂compactHaar G :=
          (compactHaar_measurePreserving_mul_right G (u : G)).integral_comp
            (Homeomorph.mulRight (u : G)).toMeasurableEquiv.measurableEmbedding q
        simp only [hr, integral_const, probReal_univ, one_smul]
  change ‖continuousToL2 G W F‖ = ‖continuousToL2 G V (f : C(G, V))‖
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Extend the continuous slice map to the induced Hilbert spaces. -/
def stageLinearIsometry (hH : IsClosed (H : Set G)) :
    inducedSubspace H σ →ₗᵢ[ℂ] inducedSubspace K ρ :=
  (stageOnContinuous hHK σ).extendOfIsometry
    (e := (continuousInducedToL2 σ).toLinearMap)
    (continuousInducedToL2_denseRange σ hH) (stageOnContinuous_norm hHK σ)

theorem stageLinearIsometry_apply (hH : IsClosed (H : Set G)) (f : continuousInducedSubspace H σ) :
    stageLinearIsometry hHK σ hH (continuousInducedToL2 σ f) =
      continuousInducedToL2 ρ (stageContinuous hHK σ f) :=
  LinearMap.extendOfIsometry_eq _ (continuousInducedToL2_denseRange σ hH)
    (stageOnContinuous_norm hHK σ) f

set_option maxHeartbeats 800000 in
theorem stageLinearIsometry_equivariant (hH : IsClosed (H : Set G)) (a : G)
    (v : inducedSubspace H σ) :
    stageLinearIsometry hHK σ hH (inducedLeft σ a v) =
      inducedLeft ρ a (stageLinearIsometry hHK σ hH v) := by
  refine (continuousInducedToL2_denseRange σ hH).induction ?_
    (isClosed_eq ((stageLinearIsometry hHK σ hH).continuous.comp (inducedLeft σ a).continuous)
      ((inducedLeft ρ a).continuous.comp (stageLinearIsometry hHK σ hH).continuous)) v
  rintro _ ⟨f, rfl⟩
  calc
    _ = stageLinearIsometry hHK σ hH (continuousInducedToL2 σ
          (continuousInducedLeftShift σ a f)) :=
      congrArg (stageLinearIsometry hHK σ hH) (inducedLeft_continuousInducedToL2 σ a f)
    _ = continuousInducedToL2 ρ
          (stageContinuous hHK σ (continuousInducedLeftShift σ a f)) :=
      stageLinearIsometry_apply hHK σ hH _
    _ = continuousInducedToL2 ρ
          (continuousInducedLeftShift ρ a (stageContinuous hHK σ f)) :=
      congrArg (continuousInducedToL2 ρ) (stageContinuous_shift hHK σ a f)
    _ = inducedLeft ρ a (continuousInducedToL2 ρ (stageContinuous hHK σ f)) :=
      (inducedLeft_continuousInducedToL2 ρ a _).symm
    _ = _ := congrArg (inducedLeft ρ a) (stageLinearIsometry_apply hHK σ hH f).symm

end Stages

set_option maxHeartbeats 800000 in
/-- The unique equivariant isometric extension of the continuous slice formula. -/
theorem stageIsometry : Specs.GeoEleven.D03.StageIsometry.stageIsometryType := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ H K hHK hH hK σ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let τ := transportToSubgroupOf hHK σ
  let ρ := inducedLeft τ
  let T := stageLinearIsometry hHK σ hH
  refine ⟨ρ, inducedLeft σ, inducedLeft ρ, inducedLeft_ae τ, inducedLeft_ae σ,
    inducedLeft_ae ρ, T, ⟨?_, stageLinearIsometry_equivariant hHK σ hH⟩, ?_⟩
  · intro f
    exact ⟨continuousInducedToL2 σ f, stageContinuous hHK σ f, rfl,
      stageContinuous_apply hHK σ f, congrArg Subtype.val (stageLinearIsometry_apply hHK σ hH f)⟩
  · intro S hS
    apply LinearIsometry.ext
    refine fun v => (continuousInducedToL2_denseRange σ hH).induction ?_
      (isClosed_eq S.continuous T.continuous) v
    rintro _ ⟨f, rfl⟩
    obtain ⟨v, F, hv, hF, hS⟩ := hS.1 f
    have hv' : v = continuousInducedToL2 σ f := Subtype.ext hv
    have hF' : F = stageContinuous hHK σ f := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro g
      exact Subtype.ext (hF g)
    subst v
    subst F
    exact (Subtype.ext hS).trans (stageLinearIsometry_apply hHK σ hH f).symm

end

end GeoEleven.D03
