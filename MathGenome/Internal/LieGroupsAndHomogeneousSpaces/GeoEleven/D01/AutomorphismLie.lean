import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AutomorphismLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LinearExp

open scoped ContDiff Manifold
open Set Topology

noncomputable section

namespace GeoEleven.AutomorphismLie

open Specs.GeoEleven.AutomorphismLie

set_option backward.isDefEq.respectTransparency false

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

def automorphisms : automorphismsType := automorphismsValue
def identityComponent : identityComponentType := identityComponentValue

section

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

local notation "R" => End L
local notation "𝔾" => (End L)ˣ
local notation "I" => 𝓘(ℝ, End L)
local notation "H" => automorphismsValue L
local notation "H₀" => identityComponentValue L
local notation "ι" => (Units.val : 𝔾 → R)

attribute [local instance] LieRing.ofAssociativeRing

private def bracketMap : L →L[ℝ] R :=
  ((LinearMap.toContinuousLinearMap : (L →ₗ[ℝ] L) ≃ₗ[ℝ] R).toLinearMap.comp
    (LieAlgebra.ad ℝ L).toLinearMap).toContinuousLinearMap

private theorem bracketMap_apply (x y : L) : bracketMap x y = ⁅x, y⁆ := rfl

private theorem mem_automorphisms (A : 𝔾) :
    A ∈ H ↔ ∀ x y : L, ι A ⁅x, y⁆ = ⁅ι A x, ι A y⁆ := Iff.rfl

local instance : IsTopologicalGroup 𝔾 := topologicalGroup_of_lieGroup I ∞

private theorem isClosed_automorphisms : IsClosed (H : Set 𝔾) := by
  have hEval (x : L) : Continuous (fun A : 𝔾 => ι A x) :=
    Units.continuous_val.clm_apply continuous_const
  have heq : (H : Set 𝔾) = ⋂ x : L, ⋂ y : L,
      {A : 𝔾 | ι A ⁅x, y⁆ = bracketMap (ι A x) (ι A y)} := by
    ext A
    simp only [mem_iInter, mem_ofPred_eq, bracketMap_apply]
    exact mem_automorphisms A
  rw [heq]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (hEval ⁅x, y⁆) (((bracketMap : L →L[ℝ] R).continuous.comp
      (hEval x)).clm_apply (hEval y))

private theorem isClosed_identityComponent : IsClosed (H₀ : Set 𝔾) := by
  change IsClosed ((Subtype.val : H → 𝔾) '' connectedComponent (1 : H))
  exact (isClosed_automorphisms (L := L)).isClosedEmbedding_subtypeVal.isClosedMap
    _ isClosed_connectedComponent

local instance : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R

private theorem hasDerivAt_exp_apply (A : R) (x : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) x)
      (A (NormedSpace.exp (t • A) x)) t := by
  have h := (hasDerivAt_exp_smul_const A t).clm_apply
    (hasDerivAt_const (x := t) x)
  rw [show NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) from
    ((Commute.refl A).smul_right t).exp_right.eq.symm] at h
  rw [map_zero, add_zero] at h
  exact h

private theorem hasDerivAt_lie {f g : ℝ → L} {f' g' : L} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => ⁅f s, g s⁆) (⁅f', g t⁆ + ⁅f t, g'⁆) t := by
  simpa only [Function.comp_apply, bracketMap_apply] using ((bracketMap : L →L[ℝ] R).hasFDerivAt.comp_hasDerivAt
    t hf).clm_apply hg

private theorem exp_preserves_lie (D : LieDerivation ℝ L L) (t : ℝ) (x y : L) :
    let A : R := NormedSpace.exp (t • D.toLinearMap.toContinuousLinearMap)
    A ⁅x, y⁆ = ⁅A x, A y⁆ := by
  let A : R := D.toLinearMap.toContinuousLinearMap
  let E (s : ℝ) : R := NormedSpace.exp (s • A)
  let F (s : ℝ) : R := NormedSpace.exp (s • (-A))
  let b (s : ℝ) : L := ⁅E s x, E s y⁆
  have hb (s : ℝ) : HasDerivAt b (A (b s)) s := by
    have h := hasDerivAt_lie (hasDerivAt_exp_apply A x s) (hasDerivAt_exp_apply A y s)
    change HasDerivAt b (⁅D (E s x), E s y⁆ + ⁅E s x, D (E s y)⁆) s at h
    convert h using 1
    exact (D.apply_lie_eq_add _ _).trans (add_comm _ _)
  have hF (s : ℝ) : HasDerivAt F (F s * (-A)) s :=
    hasDerivAt_exp_smul_const (-A) s
  -- Transport the bracket along the inverse exponential and differentiate.
  have hzero (s : ℝ) : HasDerivAt (fun u => F u (b u)) 0 s := by
    have h := (hF s).clm_apply (hb s)
    have hcancel : (F s * (-A)) (b s) + F s (A (b s)) = 0 := by
      change F s (-(A (b s))) + F s (A (b s)) = 0
      rw [map_neg, neg_add_cancel]
    rw [hcancel] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
    (fun s => (hzero s).deriv) t 0
  have hinv : E t * F t = 1 := by
    dsimp only [E, F]
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (t • A)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  change E t ⁅x, y⁆ = b t
  calc
    E t ⁅x, y⁆ = E t (F 0 (b 0)) := by
      simp [E, F, b]
    _ = (E t * F t) (b t) := congrArg (E t : L → L) hconst.symm
    _ = b t := by rw [hinv]; rfl

local instance : T2Space 𝔾 := Units.isOpenEmbedding_val.isEmbedding.t2Space
local instance : SecondCountableTopology 𝔾 :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

private theorem identityComponent_le : H₀ ≤ H := by
  rintro _ ⟨a, _, rfl⟩
  exact a.property

private theorem directions_identityComponent :
    Specs.GeoEleven.ClosedDirections.directionsValue (E := R) H₀ =
      Specs.GeoEleven.ClosedDirections.directionsValue (E := R) H := by
  ext X
  constructor
  · intro h t
    exact identityComponent_le (h t)
  · intro h
    have hmem (s : ℝ) : Exponential.gamma (E := R) X s ∈ H :=
      Exponential.gamma_eq_exp_smul (E := R) X s ▸ h s
    let f (s : ℝ) : H := ⟨Exponential.gamma (E := R) X s, hmem s⟩
    have hf : Continuous f :=
      ((Exponential.gamma_hasInitialVelocity (E := R) X).1.continuous).subtype_mk hmem
    have h0 : f 0 = 1 :=
      Subtype.ext ((Exponential.gamma_hasInitialVelocity (E := R) X).2.1)
    intro t
    have hc : f t ∈ connectedComponent (1 : H) :=
      (isPreconnected_range hf).subset_connectedComponent
        (h0 ▸ mem_range_self 0) (mem_range_self t)
    change Exponential.exp (t • X) ∈ H₀
    rw [← Exponential.gamma_eq_exp_smul (E := R) X t]
    exact ⟨f t, hc, rfl⟩

private def derivationOfRule (A : R)
    (h : ∀ x y : L, A ⁅x, y⁆ = ⁅A x, y⁆ + ⁅x, A y⁆) : LieDerivation ℝ L L :=
  ⟨A.toLinearMap, fun x y => by
    change A ⁅x, y⁆ = ⁅x, A y⁆ - ⁅y, A x⁆
    rw [h, sub_eq_add_neg, lie_skew (A x) y, add_comm]⟩

private theorem directions_iff (X : GroupLieAlgebra I 𝔾) (A : R)
    (hA : A = mfderiv I I ι 1 X) :
    X ∈ Specs.GeoEleven.ClosedDirections.directionsValue (E := R) H ↔
      ∃ D : LieDerivation ℝ L L, D.toLinearMap.toContinuousLinearMap = A := by
  have hExp (t : ℝ) :
      ι (Exponential.exp (t • X)) = NormedSpace.exp (t • A) := by
    rw [LinearExp.unitsExp, hA, map_smul]
  constructor
  · intro h
    have hRule (x y : L) : A ⁅x, y⁆ = ⁅A x, y⁆ + ⁅x, A y⁆ := by
      have hEq (t : ℝ) :
          NormedSpace.exp (t • A) ⁅x, y⁆ =
            ⁅NormedSpace.exp (t • A) x, NormedSpace.exp (t • A) y⁆ := by
        rw [← hExp]
        exact (mem_automorphisms _).mp (h t) x y
      have hleft := hasDerivAt_exp_apply A ⁅x, y⁆ 0
      have hright := hasDerivAt_lie (hasDerivAt_exp_apply A x 0)
        (hasDerivAt_exp_apply A y 0)
      rw [show (fun s : ℝ => NormedSpace.exp (s • A) ⁅x, y⁆) = _ from funext hEq] at hleft
      have hu := hleft.unique hright
      rw [zero_smul, NormedSpace.exp_zero] at hu
      exact hu
    exact ⟨derivationOfRule A hRule, rfl⟩
  · rintro ⟨D, rfl⟩ t
    apply (mem_automorphisms _).mpr
    intro x y
    rw [hExp]
    exact exp_preserves_lie D t x y

open Specs.GeoEleven.TangentLie in
private theorem embeddedDerivationLieAlgebra (S : Subgroup 𝔾) (hS : IsClosed (S : Set 𝔾))
    (hDirections : Specs.GeoEleven.ClosedDirections.directionsValue (E := R) S =
      Specs.GeoEleven.ClosedDirections.directionsValue (E := R) H) :
    HasDerivationLieAlgebra L S := by
  let := tangentLieRingValue (E := R) (G := 𝔾)
  let := tangentLieAlgebraValue (E := R) (G := 𝔾)
  -- The last three universes belong to the unused factorization and uniqueness clauses.
  obtain ⟨K, hK, c, m, g, hi, ⟨k, hk⟩, _, _⟩ :=
    GeoEleven.closedSubgroup.{u, u, 0, 0, 0} (E := R) S hS
  let B : Submodule ℝ R := K.toSubmodule
  let J := 𝓘(ℝ, B)
  let : ChartedSpace B S := c
  let : IsManifold J ∞ S := m
  let : LieGroup J ∞ S := g
  let := tangentLieRingValue (E := B) (G := S)
  let := tangentLieAlgebraValue (E := B) (G := S)
  obtain ⟨e, he⟩ := (MatrixGL.unitsGeometry R).2.2.2.2
  have hDer (X : K) : ∃ D : LieDerivation ℝ L L,
      D.toLinearMap.toContinuousLinearMap = e X.val :=
    (directions_iff X.val _ (he X.val)).mp ((hK.trans hDirections) ▸ X.property)
  let d (X : K) : LieDerivation ℝ L L := Classical.choose (hDer X)
  have hd (X : K) : (d X).toLinearMap.toContinuousLinearMap = e X.val :=
    Classical.choose_spec (hDer X)
  have hd_apply (X : K) (x : L) : d X x = e X.val x :=
    DFunLike.congr_fun (hd X) x
  let f : K →ₗ⁅ℝ⁆ LieDerivation ℝ L L :=
    { toFun := d
      map_add' := fun x y => LieDerivation.ext fun z => by
        rw [LieDerivation.add_apply, hd_apply, hd_apply, hd_apply]
        change e (x.val + y.val) z = _
        rw [map_add]
        rfl
      map_smul' := fun t x => LieDerivation.ext fun z => by
        rw [LieDerivation.smul_apply, hd_apply, hd_apply]
        change e (t • x.val) z = _
        rw [map_smul]
        rfl
      map_lie' := fun {x y} => LieDerivation.ext fun z => by
        rw [LieDerivation.commutator_apply, hd_apply, hd_apply, hd_apply, hd_apply, hd_apply]
        change e ⁅x.val, y.val⁆ z = _
        rw [e.map_lie, Ring.lie_def]
        rfl }
  have hBij : Function.Bijective f := by
    constructor
    · intro x y h
      change d x = d y at h
      exact Subtype.ext (e.injective ((hd x).symm.trans (h ▸ hd y)))
    · intro D
      let X := e.symm D.toLinearMap.toContinuousLinearMap
      have hX : D.toLinearMap.toContinuousLinearMap = e X := (e.apply_symm_apply _).symm
      have hXK : X ∈ K := by
        change X ∈ (K : Set _)
        rw [hK, hDirections]
        exact (directions_iff X (e X) (he X)).mpr ⟨D, hX⟩
      refine ⟨⟨X, hXK⟩, LieDerivation.ext fun z => ?_⟩
      exact (hd_apply ⟨X, hXK⟩ z).trans (DFunLike.congr_fun hX.symm z)
  refine ⟨B, c, m, g, hi, k.trans (LieEquiv.ofBijective f hBij), fun v => ?_⟩
  change (d (k v)).toLinearMap.toContinuousLinearMap = _
  rw [hd, he, hk]
  have hdiff := groupHomDifferential_apply (E := B) (F := R) S.subtype v
  change Specs.GeoEleven.LieGroups.groupHomDifferentialValue S.subtype v =
    (show GroupLieAlgebra I 𝔾 from mfderiv J I S.subtype 1 v) at hdiff
  rw [hdiff]
  have hval : ContMDiff I I ∞ ι := Units.contMDiff_val
  exact (mfderiv_comp_apply (1 : S)
    (hval.mdifferentiableAt (by simp)) (hi.1.1.mdifferentiableAt (by simp)) v).symm

private theorem automorphism_lie_groups :
    HasDerivationLieAlgebra L H ∧ HasDerivationLieAlgebra L H₀ :=
  ⟨embeddedDerivationLieAlgebra H isClosed_automorphisms rfl,
    embeddedDerivationLieAlgebra H₀ isClosed_identityComponent directions_identityComponent⟩

end

theorem automorphismsClosed : automorphismsClosedType := @isClosed_automorphisms
theorem identityComponentClosed : identityComponentClosedType := @isClosed_identityComponent
theorem expPreservesLie : expPreservesLieType := @exp_preserves_lie
theorem automorphismLieGroups : automorphismLieGroupsType := @automorphism_lie_groups

end GeoEleven.AutomorphismLie
