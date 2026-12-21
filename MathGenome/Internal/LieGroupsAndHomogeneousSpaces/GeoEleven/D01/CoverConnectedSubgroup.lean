import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CoverConnectedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieCoverCriterion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SimplyConnectedSheet

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace GeoEleven.D01

open Specs.GeoEleven.CoverConnectedSubgroup
open Specs.GeoEleven.TangentLie

set_option linter.overlappingInstances false

private theorem preimageIdentityComponent_carrier {G B : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group B]
    (p : G →* B) (H : Subgroup B) :
    (preimageIdentityComponent p H : Set G) =
      connectedComponentIn (p ⁻¹' (H : Set B)) 1 := by
  have h1 : (1 : G) ∈ p ⁻¹' (H : Set B) := (H.comap p).one_mem
  rw [connectedComponentIn_eq_image h1]
  rfl

section ExponentialDirections

variable {E F G B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group B] [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace F B] [IsManifold 𝓘(ℝ, F) ∞ B] [LieGroup 𝓘(ℝ, F) ∞ B]

private theorem preimageIdentityComponent_directions [IsTopologicalGroup G]
    (p : G →* B) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) (H : Subgroup B) :
    Specs.GeoEleven.ClosedDirections.directionsValue (preimageIdentityComponent p H) =
      groupHomDifferential (E := E) (F := F) p ⁻¹'
        Specs.GeoEleven.ClosedDirections.directionsValue H := by
  ext v
  let D := groupHomDifferential (E := E) (F := F) p
  let γ : ℝ → G := fun t => Exponential.exp (E := E) (t • v)
  have hγ (t : ℝ) : p (γ t) = Exponential.exp (E := F) (t • D v) := by
    rw [← D.map_smul]
    exact Exponential.map_exp p hp (t • v)
  change (∀ t, γ t ∈ (preimageIdentityComponent p H : Set G)) ↔
    ∀ t, Exponential.exp (E := F) (t • D v) ∈ H
  simp only [← hγ, preimageIdentityComponent_carrier]
  constructor
  · intro h t
    exact connectedComponentIn_subset (p ⁻¹' (H : Set B)) 1 (h t)
  · intro h t
    have hc : Continuous γ := by
      have heq : γ = Exponential.gamma (E := E) v :=
        funext fun t => (Exponential.gamma_eq_exp_smul v t).symm
      rw [heq]
      exact (Exponential.gamma_hasInitialVelocity v).1.continuous
    have hzero : γ 0 = 1 := by
      change Exponential.exp ((0 : ℝ) • v) = 1
      rw [zero_smul, Exponential.exp_zero]
    have hbase : (1 : G) ∈ range γ := ⟨0, hzero⟩
    exact (isPreconnected_range hc).subset_connectedComponentIn hbase
      (range_subset_iff.mpr h) ⟨t, rfl⟩

end ExponentialDirections

/-- The connected lift of a closed simply connected subgroup along a smooth Lie group
cover is closed, has the inverse-image Lie algebra, and projects diffeomorphically. -/
theorem coverConnectedSubgroup : coverConnectedSubgroupType := by
  intro E F G B _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp _ hDp H hH hSC
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let : SimplyConnectedSpace H := hSC
  let := tangentLieRingValue (E := E) (G := G)
  let := tangentLieAlgebraValue (E := E) (G := G)
  let := tangentLieRingValue (E := F) (G := B)
  let := tangentLieAlgebraValue (E := F) (G := B)
  let K := preimageIdentityComponent p H
  have hcarrier : (K : Set G) = connectedComponentIn (p ⁻¹' (H : Set B)) 1 :=
    preimageIdentityComponent_carrier p H
  have hone : (1 : G) ∈ p ⁻¹' (H : Set B) := (H.comap p).one_mem
  have hK : IsClosed (K : Set G) := by
    rw [hcarrier, connectedComponentIn_eq_image hone]
    exact (hH.preimage hp.continuous).isClosedMap_subtype_val _ isClosed_connectedComponent
  let : ConnectedSpace K :=
    Subtype.connectedSpace (hcarrier ▸ (isConnected_connectedComponentIn_iff.mpr hone))
  obtain ⟨L, hL, c, mK, gK, hiK, ⟨eK, heK⟩, _, _⟩ := closedSubgroup.{_, _, 0, 0, 0} (E := E) K hK
  obtain ⟨M, hM, d, mH, gH, hiH, ⟨eH, heH⟩, hfactor, hunique⟩ :=
    closedSubgroup (E := F) H hH
  let A : Submodule ℝ E := L.toSubmodule
  let D : Submodule ℝ F := M.toSubmodule
  let : ChartedSpace A K := c
  let : ChartedSpace D H := d
  let : IsManifold 𝓘(ℝ, A) ∞ K := mK
  let : IsManifold 𝓘(ℝ, D) ∞ H := mH
  let : LieGroup 𝓘(ℝ, A) ∞ K := gK
  let : LieGroup 𝓘(ℝ, D) ∞ H := gH
  let := tangentLieRingValue (E := A) (G := K)
  let := tangentLieAlgebraValue (E := A) (G := K)
  let := tangentLieRingValue (E := D) (G := H)
  let := tangentLieAlgebraValue (E := D) (G := H)
  let : SecondCountableTopology K := Subtype.secondCountableTopology (K : Set G)
  let : SecondCountableTopology H := Subtype.secondCountableTopology (H : Set B)
  let dp := groupHomDifferential (E := E) (F := F) p
  have hLM : (L : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) =
      dp ⁻¹' (M : Set (GroupLieAlgebra 𝓘(ℝ, F) B)) :=
    hL.trans ((preimageIdentityComponent_directions p hp H).trans (congrArg (dp ⁻¹' ·) hM.symm))
  have hpK (x : K) : p (x : G) ∈ H := by
    have hx := x.property
    change (x : G) ∈ (K : Set G) at hx
    rw [hcarrier] at hx
    exact connectedComponentIn_subset (p ⁻¹' (H : Set B)) 1 hx
  let q : K →* H := (p.comp K.subtype).codRestrict H hpK
  have hq : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, D) ∞ q :=
    hfactor _ hpK (hp.comp hiK.1.1)
  let dq := groupHomDifferential (E := A) (F := D) q
  let iK := groupHomDifferential (E := A) (F := E) K.subtype
  let iH := groupHomDifferential (E := D) (F := F) H.subtype
  have hcomm (v : GroupLieAlgebra 𝓘(ℝ, A) K) : iH (dq v) = dp (iK v) := by
    have h₁ := groupHomDifferential_comp q H.subtype hq hiH.1.1
    have h₂ := groupHomDifferential_comp (E := A) K.subtype p hiK.1.1 hp
    have heq : H.subtype.comp q = p.comp K.subtype := MonoidHom.ext fun _ => rfl
    rw [heq, h₂] at h₁
    exact (congrArg (fun a : _ →L[ℝ] _ => a v) h₁).symm
  have hiKinj : Injective iK := fun v w h =>
    eK.injective (Subtype.ext ((heK v).trans (h.trans (heK w).symm)))
  have hiHinj : Injective iH := fun v w h =>
    eH.injective (Subtype.ext ((heH v).trans (h.trans (heH w).symm)))
  have hbij : Bijective dq := by
    refine ⟨fun v w h => hiKinj (hDp.injective ((hcomm v).symm.trans
      ((congrArg iH h).trans (hcomm w)))), ?_⟩
    intro w
    obtain ⟨v, hv⟩ := hDp.surjective (iH w)
    change dp v = iH w at hv
    have hvL : v ∈ L := by
      rw [← SetLike.mem_coe, hLM]
      change dp v ∈ M
      have hw : (eH w : GroupLieAlgebra 𝓘(ℝ, F) B) = iH w := heH w
      rw [hv, ← hw]
      exact (eH w).property
    obtain ⟨u, hu⟩ := eK.surjective ⟨v, hvL⟩
    have hu' : iK u = v := (heK u).symm.trans (congrArg Subtype.val hu)
    exact ⟨u, hiHinj ((hcomm u).trans ((congrArg dp hu').trans hv))⟩
  obtain ⟨hsurj, hcover, hlocal, _, _⟩ := D02.lieCoverCriterion q hq hbij
  have hbased : D02.BasedCover (q : K → H) 1 1 := ⟨hcover, hsurj, q.map_one⟩
  obtain ⟨e, _, he⟩ := D02.simplyConnectedCoverDiffeomorph hbased hlocal
  have hKSC : SimplyConnectedSpace K := e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨hK, inferInstance, hKSC, L, M, hLM, hM, c, d, mK, mH, gK, gH,
    hiK, hiH, ⟨eK, heK⟩, ⟨eH, heH⟩, hunique, e, fun x => congrArg Subtype.val (he x)⟩

end GeoEleven.D01
