import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverPeriodImage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.TorusCoverLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianExponential

open scoped ContDiff Manifold

namespace GeoEleven.D02.CoverPeriodImage

open _root_.Specs.GeoEleven.ClosedDirections (directionsValue)
open _root_.Specs.GeoEleven.Exponential (expValue)
open _root_.Specs.GeoEleven.D02.CoverPeriodImage (coverPeriodImageType)

set_option linter.overlappingInstances false in
private theorem exists_exp_eq_of_mem
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group P] [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P] [LieGroup 𝓘(ℝ, E) ∞ P]
    (U : Subgroup P) (hClosed : IsClosed (U : Set P)) (hConnected : IsConnected (U : Set P))
    (hComm : ∀ x y : U, x * y = y * x) (u : U) :
    ∃ v : directionsValue (E := E) U, expValue (E := E) v.val = u.val := by
  let := _root_.Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := P)
  let := _root_.Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := P)
  obtain ⟨L, hL, c, m, g, hi, ⟨e, he⟩, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) U hClosed
  let B : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace B U := c
  let : IsManifold 𝓘(ℝ, B) ∞ U := m
  let : LieGroup 𝓘(ℝ, B) ∞ U := g
  let : CommGroup U := { (inferInstance : Group U) with mul_comm := hComm }
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hConnected
  let : T2Space U := Topology.IsEmbedding.subtypeVal.t2Space
  let : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨f, hf, _, hSurj, _⟩ := AbelianExponential.exists_expHom (E := B) (G := U)
  obtain ⟨v, hv⟩ := hSurj u
  let w : TangentSpace 𝓘(ℝ, B) (1 : U) := v.toAdd
  refine ⟨⟨(e w).val, hL ▸ (e w).property⟩, ?_⟩
  change expValue (E := E) (e w).val = u.val
  rw [he]
  have hExp := Exponential.map_exp (E := B) (F := E) U.subtype hi.1.1 w
  exact hExp.symm.trans (congrArg Subtype.val ((hf w).symm.trans hv))

theorem coverPeriodImage : coverPeriodImageType := by
  intro Z F E K G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    A _ _ p hp T TK hTK U tU t d hComap hConn hBij Λ Γ
  let : ChartedSpace Z A := _root_.Specs.GeoEleven.VectorGroup.chartedSpaceValue Z
  let : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
  let e : tU ≃ t := hBij.equiv d
  let expU (v : tU) : U :=
    ⟨expValue (E := Z × F) v.val, by
      have h := v.property (1 : ℝ)
      rwa [one_smul] at h⟩
  let expLift : t → U := expU ∘ e.symm
  have hClosed : IsClosed (U : Set (A × K)) := isClosed_univ.prod hTK.1.isClosed
  have hComm (x y : U) : x * y = y * x := by
    apply Subtype.ext
    change (x.val.1 * y.val.1, x.val.2 * y.val.2) =
      (y.val.1 * x.val.1, y.val.2 * x.val.2)
    exact Prod.ext (mul_comm _ _) (congrArg Subtype.val
      (hTK.2.2 ⟨x.val.2, x.property.2⟩ ⟨y.val.2, y.property.2⟩))
  have hSurj : Function.Surjective expLift := by
    intro u
    obtain ⟨v, hv⟩ := exists_exp_eq_of_mem (E := Z × F) U hClosed hConn hComm u
    refine ⟨e v, ?_⟩
    change expU (e.symm (e v)) = u
    rw [e.symm_apply_apply]
    exact Subtype.ext hv
  have hPre : expLift ⁻¹' Γ = Λ := by
    ext x
    obtain ⟨v, rfl⟩ := e.surjective x
    change p (expU (e.symm (e v))).val = 1 ↔ expValue (E := E) (d v.val) = 1
    rw [e.symm_apply_apply]
    change p (expValue (E := Z × F) v.val) = 1 ↔ expValue (E := E) (d v.val) = 1
    rw [Exponential.map_exp p hp]
  refine ⟨expLift, ?_, hSurj, hPre, ?_⟩
  · intro v
    change (expU (e.symm (e v))).val = _
    rw [e.symm_apply_apply]
  · rw [← hPre, Set.image_preimage_eq Γ hSurj]
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hu
      have huU : u ∈ U := by
        rw [← hComap]
        change p u ∈ T
        rw [MonoidHom.mem_ker.mp hu]
        exact T.one_mem
      exact ⟨⟨u, huU⟩, hu, rfl⟩

end GeoEleven.D02.CoverPeriodImage
