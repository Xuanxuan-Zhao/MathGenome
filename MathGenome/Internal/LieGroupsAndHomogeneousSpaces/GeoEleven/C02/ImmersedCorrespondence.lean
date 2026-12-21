import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LieI
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.IrrationalLine
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ImmersedCorrespondence

open scoped ContDiff Manifold Topology
open Set
open Specs.GeoEleven.ImmersedCorrespondence

set_option linter.overlappingInstances false

namespace GeoEleven.ImmersedCorrespondence

section
variable {E G A H B K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
  [ChartedSpace A H] [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
  [ChartedSpace B K] [IsManifold 𝓘(ℝ, B) ∞ K] [LieGroup 𝓘(ℝ, B) ∞ K]

open Specs.GeoEleven.ImmersedSubgroup in
private theorem algebraImage_le_of_factor
    (S : Inclusion A H E G) (T : Inclusion B K E G) (f : H →* K)
    (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f) (h : T.inclusion.comp f = S.inclusion) :
    algebraImageValue S ≤ algebraImageValue T := by
  intro v hv
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hv
  have hc := groupHomDifferential_comp (E := A) (F := B) (P := E) f T.inclusion hf T.smooth
  rw [h] at hc
  exact LinearMap.mem_range.mpr
    ⟨Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := A) (F := B) f x,
      (DFunLike.congr_fun hc x).symm.trans hx⟩

open Specs.GeoEleven.ImmersedSubgroup in
private theorem algebraImage_eq_of_sameOver
    (S : Inclusion A H E G) (T : Inclusion B K E G) (h : sameOverValue S T) :
    algebraImageValue S = algebraImageValue T := by
  obtain ⟨f, hf⟩ := h
  apply le_antisymm (algebraImage_le_of_factor S T f.val.toMonoidHom f.property.1 hf)
  apply algebraImage_le_of_factor T S f.val.symm.toMonoidHom f.property.2
  ext x
  have hx := DFunLike.congr_fun hf (f.val.symm x)
  simpa using hx.symm

end

theorem sameOver_iff_tangentImage : sameOver_iff_tangentImageType := by
  intro E G _ _ _ _ _ _ _ _ _ _ A H _ _ _ _ _ _ _ _ _ _ _
    B K _ _ _ _ _ _ _ _ _ _ _ S T
  refine ⟨algebraImage_eq_of_sameOver S T, ?_⟩
  intro h
  obtain ⟨f, hf, _⟩ := LieI.connectedImmersedSubgroup_unique S T h
  exact ⟨f, hf⟩

theorem correspondence : correspondenceType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let tangent (S : Representative E G) : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    ImmersedSubgroup.lieAlgebra S.immersion
  have hT (S : Representative E G) :
      (tangent S).toSubmodule = Specs.GeoEleven.ImmersedSubgroup.algebraImageValue S.immersion :=
    rfl
  let f : Classes E G → LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Quot.lift tangent fun S T h => LieSubalgebra.toSubmodule_injective
      ((hT S).trans ((algebraImage_eq_of_sameOver S.immersion T.immersion h).trans (hT T).symm))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    induction x using Quot.ind with
    | mk S =>
      induction y using Quot.ind with
      | mk T =>
        have hST : tangent S = tangent T := hxy
        have hIm := (hT S).symm.trans
          ((congrArg LieSubalgebra.toSubmodule hST).trans (hT T))
        obtain ⟨φ, hφ, _⟩ := LieI.connectedImmersedSubgroup_unique S.immersion T.immersion hIm
        exact Quot.sound ⟨φ, hφ⟩
  have hf_surj : Function.Surjective f := by
    intro V
    obtain ⟨H, grp, top, hausdorff, secondCountable, connected, charts, manifold,
      lieGroup, S, hIm, _⟩ := LieI.existsConnectedImmersedSubgroup (E := E) (G := G) V
    let R : Representative E G :=
      { model := Fin (Module.finrank ℝ V) → ℝ
        carrier := H
        group := grp
        topology := top
        hausdorff := hausdorff
        secondCountable := secondCountable
        connected := connected
        charted := charts
        manifold := manifold
        lieGroup := lieGroup
        immersion := S }
    exact ⟨Quot.mk _ R, LieSubalgebra.toSubmodule_injective ((hT R).trans hIm)⟩
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hT⟩

theorem generated : generatedType :=
  LieI.immersedSubgroup_generated

open Specs.GeoEleven.IrrationalLine
open scoped Specs.GeoEleven.IrrationalLine

theorem irrationalSlope : irrationalSlopeType := by
  intro α hα
  obtain ⟨hconn, S, hS⟩ := IrrationalLine.immersed α hα
  have hSlope : Specs.GeoEleven.ImmersedSubgroup.algebraImageValue S = slope α := by
    change (Specs.GeoEleven.LieGroups.groupHomDifferentialValue
      (E := ℝ) (F := TorusModel) S.inclusion).toLinearMap.range = _
    rw [hS]
    exact IrrationalLine.tangentSlope α
  obtain ⟨hd, hp⟩ := IrrationalLine.denseProper α hα
  have he := IrrationalLine.notEmbedded α hα
  refine ⟨hconn, S, hS, hSlope, hS.symm ▸ hd, hS.symm ▸ hp, hS.symm ▸ he, ?_⟩
  intro A H _ _ _ _ _ _ _ _ _ _ _ T hT
  have hIso := LieI.connectedImmersedSubgroup_unique T S (hT.trans hSlope.symm)
  refine ⟨?_, hIso⟩
  obtain ⟨f, hf, _⟩ := hIso
  ext z
  change (∃ x, T.inclusion x = z) ↔ ∃ y, S.inclusion y = z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f.val x, DFunLike.congr_fun hf x⟩
  · rintro ⟨y, rfl⟩
    refine ⟨f.val.symm y, ?_⟩
    have hy := DFunLike.congr_fun hf (f.val.symm y)
    simpa using hy.symm

end GeoEleven.ImmersedCorrespondence
