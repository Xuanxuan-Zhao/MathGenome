import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InductionAverage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.TwistedRightAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.FixedProjection

namespace GeoEleven.D03

open AN06.Groups (UnitaryRepresentation)
open AN06.Groups.Haar (compactHaar)
open MeasureTheory BochnerTranslations

noncomputable section

variable {L : Type*} {E : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [T2Space L] [CompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Subgroup L}
  (τ : UnitaryRepresentation J E)

/-- Full support makes the continuous representative of a fixed class covariant
at every point. -/
theorem continuousToL2_mem_inducedSubspace (f : C(L, E)) :
    continuousToL2 L E f ∈ inducedSubspace J τ ↔ f ∈ continuousInducedSubspace J τ := by
  rw [mem_inducedSubspace_iff_fixed]
  have cancel (j : J) (v : E) : τ j (τ j⁻¹ v) = v := by
    change (τ.toMonoidHom j * τ.toMonoidHom j⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  constructor
  · intro hf j x
    have hj : twistedRightContinuous τ f j = f :=
      continuousToL2_injective L E
        ((twistedRightAction_continuousToL2 τ f j).symm.trans (hf j))
    have hx : τ j (f (x * (j : L))) = f x :=
      congrArg (fun g : C(L, E) => g x) hj
    change f (x * (j : L)) = τ j⁻¹ (f x)
    exact (τ j).injective (hx.trans (cancel j (f x)).symm)
  · intro hf j
    rw [twistedRightAction_continuousToL2]
    congr 1
    ext x
    change τ j (f (x * (j : L))) = f x
    rw [show f (x * (j : L)) = τ j⁻¹ (f x) from hf j x, cancel]

variable [CompleteSpace E]

/-- Orthogonal projection onto the induced subspace is averaging the twisted
right orbit in Bochner L². -/
theorem inducedProjection_eq_integral [CompactSpace J] (a : HaarL2 L E) :
    (inducedSubspace J τ).starProjection a =
      ∫ j : J, twistedRightAction τ j a ∂compactHaar J := by
  have hfixed : inducedSubspace J τ = (fixedSubmodule (twistedRightAction τ)).toSubmodule :=
    Submodule.ext fun v => mem_inducedSubspace_iff_fixed τ v
  calc
    _ = fixedProjection (twistedRightAction τ) a := by
      unfold fixedProjection
      congr
    _ = _ := fixedProjection_apply _ _

section ContinuousAverage

variable [CompactSpace J]

/-- The average of the continuous twisted orbit, integrated in the uniform norm. -/
def continuousInductionAverage (f : C(L, E)) : C(L, E) :=
  ∫ j : J, twistedRightContinuous τ f j ∂compactHaar J

omit [SecondCountableTopology L] [CompleteSpace E] in
private theorem integrable_twistedRightContinuous (f : C(L, E)) :
    Integrable (twistedRightContinuous τ f) (compactHaar J) :=
  (continuous_twistedRightContinuous τ f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem continuousInductionAverage_apply (f : C(L, E)) (x : L) :
    continuousInductionAverage τ f x = ∫ j : J, τ j (f (x * (j : L))) ∂compactHaar J :=
  ((ContinuousMap.evalCLM ℂ x).integral_comp_comm
    (integrable_twistedRightContinuous τ f)).symm

theorem continuousToL2_continuousInductionAverage (f : C(L, E)) :
    continuousToL2 L E (continuousInductionAverage τ f) =
      (inducedSubspace J τ).starProjection (continuousToL2 L E f) := by
  rw [inducedProjection_eq_integral]
  calc
    _ = ∫ j : J, continuousToL2 L E (twistedRightContinuous τ f j) ∂compactHaar J :=
      ((continuousToL2 L E).integral_comp_comm (integrable_twistedRightContinuous τ f)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun j =>
      (twistedRightAction_continuousToL2 τ f j).symm)

end ContinuousAverage

theorem inducedProjection_continuousToL2 (hJ : IsClosed (J : Set L)) (f : C(L, E)) :
    Specs.GeoEleven.D03.InductionAverage.inducedProjection_continuousToL2 τ hJ f := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  exact ⟨inferInstance, continuousInductionAverage τ f, continuousInductionAverage_apply τ f,
    continuousToL2_continuousInductionAverage τ f⟩

/-- Send a continuous covariant function to its class in the induced space. -/
def continuousInducedToL2 : continuousInducedSubspace J τ →L[ℂ] inducedSubspace J τ :=
  ((continuousToL2 L E).comp (continuousInducedSubspace J τ).subtypeL).codRestrict
    (inducedSubspace J τ) fun f => (continuousToL2_mem_inducedSubspace τ f).2 f.property

omit [CompleteSpace E] in
@[simp]
theorem continuousInducedToL2_coe (f : continuousInducedSubspace J τ) :
    (continuousInducedToL2 τ f : HaarL2 L E) = continuousToL2 L E (f : C(L, E)) := rfl

omit [CompleteSpace E] in
theorem continuousInducedToL2_injective : Function.Injective (continuousInducedToL2 τ) := by
  intro f g h
  apply Subtype.ext
  exact continuousToL2_injective L E (congrArg Subtype.val h)

theorem continuousInducedToL2_denseRange (hJ : IsClosed (J : Set L)) :
    DenseRange (continuousInducedToL2 τ) := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  let K := inducedSubspace J τ
  let P := K.orthogonalProjectionOnto
  have hP : Function.Surjective P :=
    fun v => ⟨v, K.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
  have hd : DenseRange (P ∘ continuousToL2 L E) :=
    hP.denseRange.comp (continuousToL2_denseRange L E) P.continuous
  apply hd.mono
  rintro _ ⟨f, rfl⟩
  let b := continuousInductionAverage τ f
  have hb : continuousToL2 L E b = (P (continuousToL2 L E f) : HaarL2 L E) :=
    continuousToL2_continuousInductionAverage τ f
  have hcov : b ∈ continuousInducedSubspace J τ :=
    (continuousToL2_mem_inducedSubspace τ b).1 (hb ▸ (P (continuousToL2 L E f)).property)
  exact ⟨⟨b, hcov⟩, Subtype.ext hb⟩

theorem continuousInducedToL2_properties (hJ : IsClosed (J : Set L)) :
    Specs.GeoEleven.D03.InductionAverage.continuousInducedToL2_properties τ hJ :=
  ⟨continuousInducedToL2 τ, continuousInducedToL2_coe τ,
    continuousInducedToL2_injective τ, continuousInducedToL2_denseRange τ hJ⟩

end

end GeoEleven.D03
