import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedWeylFinite
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedWeyl
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Finiteness and the action of the restricted Weyl group in D01.11. -/

noncomputable section

open scoped ContDiff Manifold
open Set Topology

namespace GeoEleven.D01.RestrictedWeylFinite

open GeoEleven.D01.RestrictedWeyl
open Specs.GeoEleven.D01.RestrictedWeylFinite
open Specs.GeoEleven.D01.CartanData
open Specs.GeoEleven.D01.RestrictedRootDefs

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

section Algebra

variable {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (ρ : K →* (L ≃ₗ[ℝ] L)) (a : Submodule ℝ L)

omit [FiniteDimensional ℝ L] in
private theorem action_injective : Function.Injective (action ρ a) :=
  QuotientGroup.kerLift_injective (restriction ρ a)

omit [FiniteDimensional ℝ L] in
private theorem rootSpace_map
    (hρ : ∀ k x y, ρ k ⁅x, y⁆ = ⁅ρ k x, ρ k y⁆)
    (k : normalizer ρ a) (χ : a →ₗ[ℝ] ℝ) :
    (rootSpaceValue L a χ).map (ρ k.val).toLinearMap =
      rootSpaceValue L a (dualAction ρ a (QuotientGroup.mk k) χ) := by
  have weight (y : a) :
      dualAction ρ a (QuotientGroup.mk k) χ (restriction ρ a k y) = χ y := by
    change χ ((restriction ρ a k).symm (restriction ρ a k y)) = χ y
    rw [LinearEquiv.symm_apply_apply]
  have transport (z : L) :
      ρ k.val z ∈ rootSpaceValue L a (dualAction ρ a (QuotientGroup.mk k) χ) ↔
        z ∈ rootSpaceValue L a χ := by
    rw [RestrictedRootDefs.mem_rootSpace, RestrictedRootDefs.mem_rootSpace]
    constructor
    · intro h y
      have he := h (restriction ρ a k y)
      rw [restriction_apply ρ a, weight, ← hρ, ← map_smul] at he
      exact (ρ k.val).injective he
    · intro h x
      obtain ⟨y, rfl⟩ := (restriction ρ a k).surjective x
      rw [restriction_apply ρ a, weight, ← hρ, h y, map_smul]
  ext z
  obtain ⟨v, rfl⟩ := (ρ k.val).surjective z
  constructor
  · rintro ⟨y, hy, h⟩
    apply (transport v).2
    rwa [← (ρ k.val).injective h]
  · intro h
    exact ⟨v, (transport v).1 h, rfl⟩

omit [FiniteDimensional ℝ L] in
private theorem root_action
    (hρ : ∀ k x y, ρ k ⁅x, y⁆ = ⁅ρ k x, ρ k y⁆)
    (w : WeylGroup ρ a) (χ : a →ₗ[ℝ] ℝ) :
    let ψ := dualAction ρ a w χ
    (ψ ∈ restrictedRootsValue L a ↔ χ ∈ restrictedRootsValue L a) ∧
    Module.finrank ℝ (rootSpaceValue L a ψ) = Module.finrank ℝ (rootSpaceValue L a χ) := by
  refine QuotientGroup.induction_on w (fun k => ?_)
  dsimp only
  have hmap := rootSpace_map ρ a hρ k χ
  refine ⟨?_, hmap ▸ (ρ k.val).finrank_map_eq (rootSpaceValue L a χ)⟩
  change (_ ≠ 0 ∧ _ ≠ ⊥) ↔ (χ ≠ 0 ∧ rootSpaceValue L a χ ≠ ⊥)
  rw [← hmap]
  have hz : dualAction ρ a (QuotientGroup.mk k) χ = 0 ↔ χ = 0 := by
    rw [← (dualAction ρ a (QuotientGroup.mk k)).map_zero]
    exact (dualAction ρ a (QuotientGroup.mk k)).injective.eq_iff
  exact and_congr (not_congr hz) (not_congr (Submodule.map_eq_bot_iff (e := ρ k.val)))

/-- Restricted roots separate points of the abelian subspace. A vector killed
by every weight acts trivially on the joint eigenspace decomposition. -/
private theorem eq_of_forall_root_apply_eq (d : Data L) (ha : isMaximalAbelianValue L d a)
    {x y : a} (h : ∀ χ ∈ restrictedRootsValue L a, χ x = χ y) : x = y := by
  classical
  let z : a := x - y
  let D := LieAlgebra.ad ℝ L (z : L)
  have htop := (RestrictedRoots.rootSpace_directSum L d a ha).submodule_iSup_eq_top
  have hker : ⊤ ≤ LinearMap.ker (D : L →ₗ[ℝ] L) := by
    rw [← htop]
    apply iSup_le
    intro χ v hv
    rw [LinearMap.mem_ker]
    change ⁅(z : L), v⁆ = 0
    rw [(RestrictedRootDefs.mem_rootSpace.mp hv) z]
    by_cases hχ : χ = 0
    · simp [hχ]
    by_cases hspace : rootSpaceValue L a χ = ⊥
    · rw [hspace, Submodule.mem_bot] at hv
      simp [hv]
    have hz : χ z = 0 := by
      change χ (x - y) = 0
      rw [map_sub, h χ ⟨hχ, hspace⟩, sub_self]
    simp [hz]
  have hD : (D : L →ₗ[ℝ] L) = 0 := by
    ext v
    exact LinearMap.mem_ker.mp (hker (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ L)))
  have hz : (z : L) = 0 := by
    by_contra hn
    have hp := d.positive (z : L) hn
    change 0 < -killingForm ℝ L (z : L) (d.theta (z : L)) at hp
    rw [killingForm_apply_apply] at hp
    change 0 < -LinearMap.trace ℝ L ((D : L →ₗ[ℝ] L) ∘ₗ _) at hp
    simp [hD] at hp
  exact sub_eq_zero.mp (Subtype.ext hz : z = 0)

private theorem weyl_finite
    (hρ : ∀ k x y, ρ k ⁅x, y⁆ = ⁅ρ k x, ρ k y⁆)
    (d : Data L) (ha : isMaximalAbelianValue L d a) :
    Finite (WeylGroup ρ a) := by
  let R := restrictedRootsValue L a
  haveI : Finite R := (RestrictedRoots.finite_restrictedRoots L d a ha).to_subtype
  let f (w : WeylGroup ρ a) (χ : R) : R :=
    ⟨dualAction ρ a w χ.val, (root_action ρ a hρ w χ.val).1.mpr χ.prop⟩
  apply Finite.of_injective f
  intro w v h
  have hinv : w⁻¹ = v⁻¹ := by
    apply action_injective ρ a
    apply LinearEquiv.ext
    intro x
    apply eq_of_forall_root_apply_eq a d ha
    intro χ hχ
    have hχ' := congrArg (fun φ : R → R => (φ ⟨χ, hχ⟩).val x) h
    change dualAction ρ a w χ x = dualAction ρ a v χ x at hχ'
    rwa [dualAction_apply ρ a, dualAction_apply ρ a] at hχ'
  exact inv_injective hinv

omit [FiniteDimensional ℝ L] in
private theorem action_preserves_killing
    (hρ : ∀ k x y, ρ k ⁅x, y⁆ = ⁅ρ k x, ρ k y⁆)
    (w : WeylGroup ρ a) (x y : a) :
    killingFormValue L (action ρ a w x : L) (action ρ a w y : L) =
      killingFormValue L (x : L) (y : L) := by
  refine QuotientGroup.induction_on w (fun k => ?_)
  rw [action_mk ρ a, restriction_apply ρ a, restriction_apply ρ a]
  let e : L ≃ₗ⁅ℝ⁆ L := { ρ k.val with map_lie' := fun {x y} => hρ k.val x y }
  exact LieAlgebra.killingForm_of_equiv_apply e x y

end Algebra

section Topology

variable {K L : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    (ρ : K →* (L ≃ₗ[ℝ] L)) (a : Submodule ℝ L)

private theorem normalizer_closed (hc : ∀ x : L, Continuous (fun k : K => ρ k x)) : IsClosed (normalizer ρ a : Set K) := by
  have he : (normalizer ρ a : Set K) = ⋂ x : a, (fun k : K => ρ k (x : L)) ⁻¹' (a : Set L) := by
    ext k
    change k ∈ normalizer ρ a ↔ _
    rw [mem_normalizer_iff ρ a]
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · intro h x
      exact h.le (Submodule.mem_map.mpr ⟨x.val, x.prop, rfl⟩)
    · intro h
      apply Submodule.eq_of_le_of_finrank_eq _ ((ρ k).finrank_map_eq a)
      rintro _ ⟨x, hx, rfl⟩
      exact h ⟨x, hx⟩
  rw [he]
  exact isClosed_iInter fun x => a.closed_of_finiteDimensional.preimage (hc x)

omit [FiniteDimensional ℝ L] in
private theorem centralizer_closed (hc : ∀ x : L, Continuous (fun k : K => ρ k x)) : IsClosed (centralizer ρ a : Set K) := by
  have he : (centralizer ρ a : Set K) = ⋂ x : a, {k : K | ρ k (x : L) = x} := by
    ext k
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe] using
      mem_centralizer_iff ρ a k
  rw [he]
  exact isClosed_iInter fun x => isClosed_eq (hc x) continuous_const

end Topology

attribute [local instance] Specs.GeoEleven.AutomorphismLie.coordinateNorm
  Specs.GeoEleven.AutomorphismLie.coordinateNormedSpace
  Specs.GeoEleven.AutomorphismLie.endComplete

set_option maxHeartbeats 800000 in
theorem restrictedWeylFinite : restrictedWeylFiniteType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  unfold restrictedWeylFiniteConclusion
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d _ A hA a ha
  let K := cartanSubgroup d A
  let ρ := cartanAction d A
  let N := normalizer ρ a
  let Z := centralizer ρ a
  have hval (k : K) (x : L) :
      ρ k x = Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) k.val x :=
    (cartanAction_apply d A k x).trans (hA k.val x)
  have hρ : ∀ (k : K) (x y : L), ρ k ⁅x, y⁆ = ⁅ρ k x, ρ k y⁆ := by
    intro k x y
    simp only [hval]
    exact GeoEleven.adjoint_preservesBracket (E := E) k.val x y
  have hfinite := weyl_finite ρ a hρ d ha
  let ρE : K →* (E ≃ₗ[ℝ] E) := ρ
  let aE : Submodule ℝ E := a
  have hcontinuous (x : E) : Continuous (fun k : K => ρE k x) := by
    have hconj : Continuous (fun g : G => GeoEleven.adjointLinear (E := E) g x) :=
      (GeoEleven.contMDiff_adjointLinear (E := E) (G := G)).continuous.clm_apply
        continuous_const
    exact (hconj.comp continuous_subtype_val).congr (fun k => (hval k x).symm)
  have hclosedN : IsClosed (N : Set K) := normalizer_closed ρE aE hcontinuous
  have hclosedZ : IsClosed (Z : Set K) := centralizer_closed ρE aE hcontinuous
  refine ⟨hclosedN, hclosedZ, ?_, hfinite, action_injective ρ a,
    action_preserves_killing ρ a hρ, root_action ρ a hρ⟩
  let C := centralizerInNormalizer ρ a
  have hclosedC : IsClosed (C : Set N) := by
    have he : (C : Set N) = (Subtype.val : N → K) ⁻¹' (Z : Set K) := by
      ext n
      exact (mem_centralizerInNormalizer_iff ρ a n).trans (mem_centralizer_iff ρ a n.val).symm
    rw [he]
    exact hclosedZ.preimage continuous_subtype_val
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  letI : T1Space (N ⧸ C) := QuotientGroup.t1Space_iff.mpr hclosedC
  letI : Finite (N ⧸ C) := hfinite
  ext X
  constructor
  · intro hX t
    have hm (s : ℝ) := Subgroup.mem_map.mp (hX s)
    let k (s : ℝ) : K := ⟨Specs.GeoEleven.Exponential.expValue (E := E) (s • X),
      (hm s).choose_spec.2 ▸ (hm s).choose.prop⟩
    have hkn (s : ℝ) : k s ∈ N := by
      obtain ⟨n, hn, he⟩ := hm s
      have : n = k s := Subtype.ext he
      exact this ▸ hn
    let n (s : ℝ) : N := ⟨k s, hkn s⟩
    have hc : Continuous n :=
      ((GeoEleven.Exponential.contMDiff_exp (E := E) (G := G)).continuous.comp
        (continuous_id.smul continuous_const)).subtype_mk _ |>.subtype_mk _
    have hzero : n 0 = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      change GeoEleven.Exponential.exp (E := E) (G := G) ((0 : ℝ) • X) = 1
      rw [zero_smul]
      exact GeoEleven.Exponential.exp_zero (E := E) (G := G)
    have hconst : (QuotientGroup.mk (n t) : N ⧸ C) = QuotientGroup.mk (n 0) :=
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ)
        (QuotientGroup.continuous_mk.comp hc)
    rw [hzero] at hconst
    have ht : n t ∈ C := (QuotientGroup.eq_one_iff _).mp hconst
    exact ⟨k t, ⟨n t, ht, rfl⟩, rfl⟩
  · intro hX t
    obtain ⟨k, ⟨n, _, rfl⟩, hk⟩ := Subgroup.mem_map.mp (hX t)
    exact ⟨n.val, n.prop, hk⟩

end GeoEleven.D01.RestrictedWeylFinite
