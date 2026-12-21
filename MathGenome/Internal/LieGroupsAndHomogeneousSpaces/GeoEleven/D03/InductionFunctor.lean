import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InductionFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.TwistedRightAction

namespace GeoEleven.D03

open AN06.Groups AN06.Groups.Haar MeasureTheory BochnerTranslations

noncomputable section

/-- The induced bounded map on covariant Bochner L² classes. -/
abbrev inductionMap : Specs.GeoEleven.D03.InductionFunctor.inductionMapType :=
  @Specs.GeoEleven.D03.InductionFunctor.inductionMap

theorem inductionMap_ae : Specs.GeoEleven.D03.InductionFunctor.inductionMap_ae := by
  intro G E F _ _ _ _ _ _ _ _ _ _ _ _ H σ τ b a f hf
  change ((b.toLinearMap.toContinuousLinearMap.compLpL 2 (compactHaar G) a.val) : G → F) =ᵐ[compactHaar G] _
  exact (b.toLinearMap.toContinuousLinearMap.coeFn_compLpL a.val).trans
    (hf.mono fun _ hx => congrArg b hx)

theorem inductionMap_continuous :
    Specs.GeoEleven.D03.InductionFunctor.inductionMap_continuous := by
  intro G E F _ _ _ _ _ _ _ _ _ _ _ _ _ H σ τ b a f hf
  let bf := (⟨b, b.toLinearMap.toContinuousLinearMap.continuous⟩ : C(E, F)).comp f
  change continuousToL2 G F bf = (inductionMap b a).val
  have hrep : (a.val : G → E) =ᵐ[compactHaar G] f := by
    rw [← hf]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (compactHaar G) f
  exact Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (compactHaar G) bf).trans
    (inductionMap_ae (σ := σ) (τ := τ) b a hrep).symm)

theorem inductionMap_continuous_covariance :
    Specs.GeoEleven.D03.InductionFunctor.inductionMap_continuous_covariance := by
  intro G E F _ _ _ _ _ _ _ H σ τ b f j x
  change b (f.val (x * (j : G))) = τ j⁻¹ (b (f.val x))
  rw [show f.val (x * (j : G)) = σ j⁻¹ (f.val x) from f.property j x]
  exact Representation.IntertwiningMap.isIntertwining _ _ b j⁻¹ (f.val x)

theorem inductionMap_intertwines :
    Specs.GeoEleven.D03.InductionFunctor.inductionMap_intertwines := by
  intro G E F _ _ _ _ _ _ _ _ _ _ _ _ H σ τ ρ ρ' hρ hρ' b g a
  apply Subtype.ext
  apply Lp.ext
  refine (inductionMap_ae (σ := σ) (τ := τ) b (ρ g a) (hρ g a)).trans ?_
  have hg := (compactHaar_measurePreserving_mul_left G g⁻¹).quasiMeasurePreserving
  exact (hg.ae_eq_comp (inductionMap_ae (σ := σ) (τ := τ) b a Filter.EventuallyEq.rfl)).symm.trans
    (hρ' g (inductionMap b a)).symm

theorem inductionMap_id : Specs.GeoEleven.D03.InductionFunctor.inductionMap_id := by
  intro G E _ _ _ _ _ _ _ _ _ _ H σ
  apply ContinuousLinearMap.ext
  intro a
  apply Subtype.ext
  apply Lp.ext
  exact inductionMap_ae (σ := σ) (τ := σ) (Representation.IntertwiningMap.id _) a
    Filter.EventuallyEq.rfl

theorem inductionMap_comp :
    Specs.GeoEleven.D03.InductionFunctor.inductionMap_comp := by
  intro G E F D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H σ τ υ b c
  apply ContinuousLinearMap.ext
  intro a
  apply Subtype.ext
  apply Lp.ext
  have hab := inductionMap_ae (σ := σ) (τ := τ) b a Filter.EventuallyEq.rfl
  exact (inductionMap_ae (σ := σ) (τ := υ) (c.comp b) a Filter.EventuallyEq.rfl).trans
    (inductionMap_ae (σ := τ) (τ := υ) c (inductionMap b a) hab).symm

variable {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E]
  {H : Subgroup G} {σ : UnitaryRepresentation H E} {τ : UnitaryRepresentation H F}


/-- The map packaged as a bounded intertwiner for the canonical induced left actions. -/
def inducedIntertwiner (b : Hom (unitaryToRepresentation σ) (unitaryToRepresentation τ)) :
    BoundedIntertwiner (unitaryToRepresentation (inducedLeft σ))
      (unitaryToRepresentation (inducedLeft τ)) :=
  ⟨inductionMap b, inductionMap_intertwines (σ := σ) (τ := τ) _ _
    (inducedLeft_ae σ) (inducedLeft_ae τ) b⟩

end

end GeoEleven.D03
