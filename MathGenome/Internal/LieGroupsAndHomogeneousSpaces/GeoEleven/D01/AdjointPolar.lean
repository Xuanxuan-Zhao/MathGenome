import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AdjointPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.PositiveAutomorphismLog
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.PositiveLogSmooth
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Group

open scoped ContDiff Manifold InnerProductSpace
open Set Topology NormedSpace

noncomputable section

namespace GeoEleven.D01.AdjointPolar

universe u

open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.AdjointPolar
open Specs.GeoEleven.D01.CartanData
open Specs.GeoEleven.SymmetricMatrixExponential

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private identityComponent_le directions_iff directions_identityComponent
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AutomorphismLie
open private unitsDerivative from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL

abbrev compactSubgroup : compactSubgroupType := compactSubgroupValue

section

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

local notation "R" => End L
local notation "U" => (End L)ˣ
local notation "H" => identityComponentValue L
local notation "F" => automorphismsValue L
local notation "I" => 𝓘(ℝ, End L)

local instance coordNormL : NormedAddCommGroup L := coordinateNorm L
local instance coordSpaceL : NormedSpace ℝ L := coordinateNormedSpace L
local instance coordNormR : NormedAddCommGroup R := ContinuousLinearMap.toNormedAddCommGroup
local instance coordRing : NormedRing R := inferInstance
local instance coordAlgebra : NormedAlgebra ℝ R := inferInstance
local instance coordRational : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
local instance coordFinite : FiniteDimensional ℝ R := inferInstance
local instance coordComplete : CompleteSpace R := inferInstance
local instance coordSpace : NormedSpace ℝ R := inferInstance
local instance coordProper : ProperSpace R := FiniteDimensional.proper ℝ R

local instance : IsTopologicalGroup U := topologicalGroup_of_lieGroup I ∞
local instance : T2Space U := Units.isOpenEmbedding_val.isEmbedding.t2Space
local instance : SecondCountableTopology U :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

private theorem theta_sq (d : Data L) : thetaUnit d * thetaUnit d = 1 := by
  apply Units.ext
  exact (thetaUnit d).val_inv

private theorem theta_inv (d : Data L) : (thetaUnit d)⁻¹ = thetaUnit d :=
  inv_eq_of_mul_eq_one_right (theta_sq d)

private theorem theta_mem (d : Data L) : thetaUnit d ∈ F :=
  fun x y => d.theta.map_lie x y

private theorem theta_conj_mem (d : Data L) {A : U} (hA : A ∈ H) :
    thetaUnit d * A * thetaUnit d ∈ H := by
  rcases hA with ⟨a, ha, rfl⟩
  let f : F → F := fun b =>
    ⟨thetaUnit d * b.val * thetaUnit d, (automorphismsValue L).mul_mem ((automorphismsValue L).mul_mem (theta_mem d) b.prop) (theta_mem d)⟩
  have hf : Continuous f :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hone : f 1 = 1 := by
    apply Subtype.ext
    change thetaUnit d * 1 * thetaUnit d = 1
    rw [mul_one, theta_sq]
  have hc : f a ∈ connectedComponent (f 1) := hf.mapsTo_connectedComponent 1 ha
  rw [hone] at hc
  exact ⟨f a, hc, rfl⟩

private def ofUnit (A : U) (hA : A ∈ F) : L ≃ₗ⁅ℝ⁆ L :=
  { (ContinuousLinearEquiv.unitsEquiv ℝ L A).toLinearEquiv with
    map_lie' := fun {x y} => hA x y }

private theorem gram_mem (d : Data L) (A : H) : gramUnit d A ∈ H :=
  (identityComponentValue L).mul_mem (theta_conj_mem d ((identityComponentValue L).inv_mem A.prop)) A.prop

private def cartanConj (d : Data L) : U ≃* U := MulAut.conj (thetaUnit d)

private theorem cartanConj_apply (d : Data L) (A : U) :
    cartanConj d A = thetaUnit d * A * thetaUnit d := by
  change thetaUnit d * A * (thetaUnit d)⁻¹ = _
  rw [theta_inv]

private theorem gram_eq_conj (d : Data L) (A : H) :
    gramUnit d A = (cartanConj d A.val)⁻¹ * A.val := by
  rw [← map_inv, cartanConj_apply]
  rfl

private theorem mem_compact_iff_fixed (d : Data L) (A : H) :
    A.val ∈ compactSubgroupValue d ↔ thetaUnit d * A.val * thetaUnit d = A.val := by
  change (A.val ∈ H ∧ A.val ∈ Subgroup.centralizer {thetaUnit d}) ↔ _
  rw [and_iff_right A.prop, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    rw [← h, mul_assoc, theta_sq, mul_one]
  · intro h
    calc
      A.val * thetaUnit d = (thetaUnit d * A.val * thetaUnit d) * thetaUnit d := by rw [h]
      _ = thetaUnit d * A.val := by rw [mul_assoc (thetaUnit d * A.val), theta_sq, mul_one]

private theorem mem_compact_iff_gram (d : Data L) (A : H) :
    A.val ∈ compactSubgroupValue d ↔ gramUnit d A = 1 := by
  rw [mem_compact_iff_fixed, gram_eq_conj, ← cartanConj_apply]
  exact (inv_mul_eq_one).symm

private theorem compact_closed (d : Data L) : IsClosed (compactSubgroupValue d : Set U) :=
  (GeoEleven.AutomorphismLie.identityComponentClosed (L := L)).inter
    (Set.isClosed_centralizer _)

private def cartanTransport (d : Data L) :
    letI := normedAddCommGroup d
    letI := innerProductSpace d
    R ≃ₐ[ℝ] (L →L[ℝ] L) :=
  let e : (L →ₗ[ℝ] L) ≃ₗ[ℝ] R := LinearMap.toContinuousLinearMap
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  let f : (L →ₗ[ℝ] L) ≃ₗ[ℝ] (L →L[ℝ] L) := LinearMap.toContinuousLinearMap
  AlgEquiv.ofLinearEquiv (e.symm.trans f) rfl (fun _ _ => ContinuousLinearMap.ext fun _ => rfl)

private theorem cartanTransport_apply (d : Data L) (T : R) :
    cartanTransport d T = cartanEnd d T := rfl

private theorem gram_eq_adjoint_mul (d : Data L) (A : H) :
    letI := normedAddCommGroup d
    letI := innerProductSpace d
    letI : CompleteSpace L := FiniteDimensional.complete ℝ L
    cartanEnd d (gramUnit d A).val =
      (cartanEnd d A.val.val).adjoint * cartanEnd d A.val.val := by
  let a := ofUnit A.val (identityComponent_le A.prop)
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  have ha := GeoEleven.D01.CartanAlgebra.automorphism_adjoint d a
  have h (x : L) :
      (cartanEnd d A.val.val).adjoint x = d.theta (A.val.inv (d.theta x)) := by
    exact DFunLike.congr_fun
      ((ContinuousLinearMap.adjoint_toLinearMap (cartanEnd d A.val.val)).trans ha) x
  ext x
  exact (h (A.val.val x)).symm

private theorem gram_positive (d : Data L) (A : H) :
    letI := normedAddCommGroup d
    letI := innerProductSpace d
    PositiveDefiniteValue (cartanEnd d (gramUnit d A).val) := by
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  let T := cartanEnd d A.val.val
  have h := gram_eq_adjoint_mul d A
  change PositiveDefiniteValue (cartanEnd d (gramUnit d A).val)
  rw [h]
  refine ⟨?_, ?_⟩
  · intro x y
    change ⟪T.adjoint (T x), y⟫_ℝ = ⟪x, T.adjoint (T y)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · intro x hx
    change 0 < ⟪T.adjoint (T x), x⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact real_inner_self_pos.mpr (fun h => hx ((ofUnit A.val (identityComponent_le A.prop)).injective
      (h.trans (map_zero (ofUnit A.val (identityComponent_le A.prop))).symm)))

private theorem mem_compact_iff_preserves (d : Data L) (A : H) :
    A.val ∈ compactSubgroupValue d ↔
      ∀ x y : L, cartanFormValue L d.theta (A.val.val x) (A.val.val y) =
        cartanFormValue L d.theta x y := by
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  let T := cartanEnd d A.val.val
  have hg := gram_eq_adjoint_mul d A
  rw [mem_compact_iff_gram]
  constructor
  · intro h x y
    change ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right T]
    change ⟪x, (T.adjoint * T) y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [← hg, h]
    rfl
  · intro h
    apply Units.ext
    apply (cartanTransport d).injective
    rw [cartanTransport_apply d (gramUnit d A).val, hg, Units.val_one, map_one]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_right ℝ
    intro x
    change ⟪T.adjoint (T y), x⟫_ℝ = ⟪y, x⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact h y x

private theorem compact_isCompact (d : Data L) : IsCompact (compactSubgroupValue d : Set U) := by
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  let C := (cartanTransport d).symm.toLinearEquiv.toContinuousLinearEquiv
  have hb (a : U) (ha : a ∈ compactSubgroupValue d) : ‖a.val‖ ≤ ‖C.toContinuousLinearMap‖ := by
    let aH : H := ⟨a, ha.1⟩
    let T := cartanEnd d a.val
    have hi := (mem_compact_iff_preserves d aH).mp ha
    have hn (x : L) : ‖T x‖ = ‖x‖ := by
      apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hi x x
    have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun x => by rw [hn, one_mul]
    calc
      ‖a.val‖ = ‖C T‖ := by
        change ‖a.val‖ = ‖(cartanTransport d).symm (cartanEnd d a.val)‖
        rw [← cartanTransport_apply, AlgEquiv.symm_apply_apply]
      _ ≤ ‖C.toContinuousLinearMap‖ * ‖T‖ := C.toContinuousLinearMap.le_opNorm T
      _ ≤ ‖C.toContinuousLinearMap‖ := by
        simpa using mul_le_mul_of_nonneg_left hT (norm_nonneg C.toContinuousLinearMap)
  let f : U → R × R := fun a => (a.val, a.inv)
  have he : IsEmbedding f :=
    ((Homeomorph.refl R).prodCongr MulOpposite.opHomeomorph.symm).isEmbedding.comp
      Units.isEmbedding_embedProduct
  have hr : range f = {p | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1} := by
    ext p
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.val_inv, a.inv_val⟩
    · intro hp
      exact ⟨⟨p.1, p.2, hp.1, hp.2⟩, rfl⟩
  have hclosed : IsClosed (range f) := by
    rw [hr]
    exact (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)
  apply he.isCompact_iff.mpr
  refine (isCompact_closedBall (0 : R × R) ‖C.toContinuousLinearMap‖).of_isClosed_subset
    (show IsClosed (f '' (compactSubgroupValue d : Set U)) from
      (IsClosedEmbedding.mk he hclosed).isClosedMap _ (compact_closed d)) ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact max_le (hb a ha) (hb a⁻¹ ((compactSubgroupValue d).inv_mem ha))

private theorem adEnd_injective (d : Data L) : Function.Injective (adEnd (L := L)) := by
  intro x y h
  obtain ⟨z, _, hz⟩ := GeoEleven.D02.SemisimpleAlgebra.derivation_inner_unique
    ℝ L d.radical_eq_bot (LieDerivation.ad ℝ L x)
  have hy : LieDerivation.ad ℝ L y = LieDerivation.ad ℝ L x := by
    ext w
    change ((LieDerivation.ad ℝ L y).toLinearMap) w = ((LieDerivation.ad ℝ L x).toLinearMap) w
    simp only [LieDerivation.coe_ad_apply_eq_ad_apply]
    exact DFunLike.congr_fun h.symm w
  exact (hz x rfl).trans (hz y hy).symm

private def expUnit (T : R) : U := Exponential.exp (E := R) (G := U) T

private theorem expUnit_val (T : R) : (expUnit T).val = exp T := by
  rw [expUnit, LinearExp.unitsExp, unitsDerivative]
  rfl

private theorem expUnit_neg (T : R) : expUnit (-T) = (expUnit T)⁻¹ :=
  Exponential.exp_neg T

private theorem ad_directions (X : L) :
    (show GroupLieAlgebra I U from adEnd X) ∈
      Specs.GeoEleven.ClosedDirections.directionsValue H := by
  rw [directions_identityComponent]
  apply (directions_iff _ (adEnd X) (by rw [unitsDerivative]; rfl)).mpr
  exact ⟨LieDerivation.ad ℝ L X, by rw [LieDerivation.coe_ad_apply_eq_ad_apply]; rfl⟩

private theorem exp_ad_mem (X : L) : expUnit (adEnd X) ∈ H := by
  simpa [expUnit] using ad_directions X 1

private theorem theta_ad (d : Data L) (X : L) :
    (thetaUnit d).val * adEnd X * (thetaUnit d).val = adEnd (d.theta X) := by
  ext y
  change d.theta ⁅X, d.theta y⁆ = ⁅d.theta X, y⁆
  rw [d.theta.map_lie, d.involutive]

private theorem theta_exp_ad (d : Data L) (X : L) :
    cartanConj d (expUnit (adEnd X)) = expUnit (adEnd (d.theta X)) := by
  apply Units.ext
  change ((thetaUnit d * expUnit (adEnd X) * (thetaUnit d)⁻¹ : U).val) =
    (expUnit (adEnd (d.theta X))).val
  simp only [Units.val_mul, expUnit_val]
  rw [← exp_units_conj, theta_inv, theta_ad]

private theorem theta_exp_p (d : Data L) (X : pValue L d) :
    cartanConj d (expUnit (adEnd (X : L))) = (expUnit (adEnd (X : L)))⁻¹ := by
  rw [theta_exp_ad, (GeoEleven.D01.CartanAlgebra.mem_p_iff d).mp X.prop, map_neg, expUnit_neg]

private theorem compact_directions (d : Data L) :
    Specs.GeoEleven.ClosedDirections.directionsValue (compactSubgroupValue d) =
      adEnd (L := L) '' (kValue L d : Set L) := by
  ext T
  constructor
  · intro h
    have hH : T ∈ Specs.GeoEleven.ClosedDirections.directionsValue H := fun t => (h t).1
    rw [directions_identityComponent] at hH
    obtain ⟨D, hD⟩ := (directions_iff T T (by rw [unitsDerivative]; rfl)).mp hH
    obtain ⟨X, hX, _⟩ := GeoEleven.D02.SemisimpleAlgebra.derivation_inner_unique
      ℝ L d.radical_eq_bot D
    have hXT : adEnd X = T := by rw [← hD, ← hX, LieDerivation.coe_ad_apply_eq_ad_apply]; rfl
    refine ⟨X, (GeoEleven.D01.CartanAlgebra.mem_k_iff d).mpr ?_, hXT⟩
    apply adEnd_injective d
    have heq (t : ℝ) : exp (t • adEnd (d.theta X)) = exp (t • adEnd X) := by
      have hm : expUnit (adEnd (t • X)) ∈ compactSubgroupValue d := by
        rw [map_smul, hXT]
        exact h t
      have hf := (mem_compact_iff_fixed d ⟨_, hm.1⟩).mp hm
      have hfix : cartanConj d (expUnit (adEnd (t • X))) = expUnit (adEnd (t • X)) :=
        (cartanConj_apply d _).trans hf
      rw [theta_exp_ad, map_smul, map_smul, map_smul] at hfix
      simpa only [expUnit_val] using congrArg Units.val hfix
    have h₁ := hasDerivAt_exp_smul_const (adEnd (d.theta X)) (0 : ℝ)
    have h₂ := hasDerivAt_exp_smul_const (adEnd X) (0 : ℝ)
    rw [funext heq] at h₁
    simpa only [zero_smul, exp_zero, one_mul] using h₁.unique h₂
  · rintro ⟨X, hX, rfl⟩ t
    let S := expUnit (adEnd (t • X))
    have hS : S ∈ H := exp_ad_mem _
    have hfix : cartanConj d S = S := by
      dsimp only [S]
      rw [theta_exp_ad, map_smul, (GeoEleven.D01.CartanAlgebra.mem_k_iff d).mp hX]
    have hm : S ∈ compactSubgroupValue d :=
      (mem_compact_iff_fixed d ⟨S, hS⟩).mpr ((cartanConj_apply d S).symm.trans hfix)
    simpa only [S, map_smul, expUnit] using hm

private def logGram (d : Data L) (A : H) : R :=
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  (cartanTransport d).symm
    (positiveLogValue (cartanEnd d (gramUnit d A).val) (gram_positive d A))

private def adP (d : Data L) : pValue L d →ₗ[ℝ] R :=
  adEnd.comp (pValue L d).subtype

private theorem adP_injective (d : Data L) : Function.Injective (adP d) :=
  (adEnd_injective d).comp Subtype.val_injective

private def polarCoordinate (d : Data L) (A : H) : pValue L d :=
  (adP d).leftInverse ((2 : ℝ)⁻¹ • logGram d A)

private theorem logGram_exists (d : Data L) (A : H) :
    ∃ X : pValue L d, logGram d A = (2 : ℝ) • adP d X := by
  let a := ofUnit (gramUnit d A) (identityComponent_le (gram_mem d A))
  obtain ⟨x, ⟨hx, hlog⟩, _⟩ := PositiveAutomorphismLog.positiveLog_eq_ad d a (gram_positive d A)
  refine ⟨(2 : ℝ)⁻¹ • (⟨x, hx⟩ : pValue L d), ?_⟩
  rw [map_smul, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  apply (cartanTransport d).injective
  change (cartanTransport d) ((cartanTransport d).symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  exact ContinuousLinearMap.ext fun y => DFunLike.congr_fun hlog y

private theorem logGram_eq (d : Data L) (A : H) :
    logGram d A = (2 : ℝ) • adP d (polarCoordinate d A) := by
  obtain ⟨X, hX⟩ := logGram_exists d A
  have hinv : polarCoordinate d A = X := by
    rw [polarCoordinate, hX, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (adP_injective d)) X
  rwa [hinv]

private theorem logarithmCoordinate_polar (d : Data L) (A : H) :
    logarithmCoordinate d A (polarCoordinate d A) := by
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  refine ⟨gram_positive d A, ?_⟩
  have h := congrArg (cartanTransport d) (logGram_eq d A)
  rw [map_smul] at h
  simp only [logGram, AlgEquiv.apply_symm_apply] at h
  exact LinearMap.ext fun x => DFunLike.congr_fun h x

private theorem cartanTransport_exp (d : Data L) (T : R) :
    letI := normedAddCommGroup d
    letI := innerProductSpace d
    cartanTransport d (exp (T : R)) = exp (cartanTransport d T : L →L[ℝ] L) := by
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  letI : CompleteSpace L := FiniteDimensional.complete ℝ L
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  letI : NormedAlgebra ℚ (L →L[ℝ] L) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp (cartanTransport d)
    (cartanTransport d).toLinearEquiv.toContinuousLinearEquiv.continuous T

private theorem exp_logGram (d : Data L) (A : H) : exp (logGram d A) = (gramUnit d A).val := by
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  apply (cartanTransport d).injective
  rw [cartanTransport_exp, cartanTransport_apply d (gramUnit d A).val]
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  simp only [logGram, AlgEquiv.apply_symm_apply]
  exact (SymmetricMatrixExponential.positiveLogInverse.1 _ (gram_positive d A)).2

private theorem expUnit_twice (T : R) : expUnit ((2 : ℝ) • T) = expUnit T ^ 2 := by
  apply Units.ext
  change (expUnit ((2 : ℝ) • T)).val = (expUnit T).val ^ 2
  simp only [expUnit_val]
  have h : (2 : ℝ) • T = (2 : ℕ) • T := by
    change ((2 : ℕ) : ℝ) • T = _
    exact Nat.cast_smul_eq_nsmul ℝ 2 T
  rw [h, exp_nsmul]

private theorem square_coordinate (d : Data L) (A : H) :
    expUnit (adP d (polarCoordinate d A)) ^ 2 = gramUnit d A := by
  rw [← expUnit_twice, ← logGram_eq]
  exact Units.ext (by rw [expUnit_val, exp_logGram])

private theorem adP_symmetric (d : Data L) (X : pValue L d) :
    letI := normedAddCommGroup d
    letI := innerProductSpace d
    (cartanTransport d (adP d X)).toLinearMap.IsSymmetric := by
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  have h : adjointValue L d (LieAlgebra.ad ℝ L X) = LieAlgebra.ad ℝ L X := by
    rw [GeoEleven.D01.CartanAlgebra.ad_adjoint d,
      (GeoEleven.D01.CartanAlgebra.mem_p_iff d).mp X.prop, map_neg, neg_neg]
  have hh := (CartanData.adjoint_iff L d (LieAlgebra.ad ℝ L X) (LieAlgebra.ad ℝ L X)).mp h.symm
  exact fun x y => hh x y

private theorem coordinate_of_square (d : Data L) (A : H) (X : pValue L d)
    (h : expUnit (adP d X) ^ 2 = gramUnit d A) : polarCoordinate d A = X := by
  apply adP_injective d
  have hexp : exp ((2 : ℝ) • adP d X) = (gramUnit d A).val := by
    rw [← expUnit_val, expUnit_twice, h]
  have ht := congrArg (cartanTransport d) hexp
  rw [cartanTransport_exp, cartanTransport_apply d (gramUnit d A).val] at ht
  letI := normedAddCommGroup d
  letI := innerProductSpace d
  let T := cartanTransport d ((2 : ℝ) • adP d X)
  have hT : T.toLinearMap.IsSymmetric := by
    change (cartanTransport d ((2 : ℝ) • adP d X)).toLinearMap.IsSymmetric
    rw [map_smul, ContinuousLinearMap.toLinearMap_smul]
    exact (adP_symmetric d X).smul (by simp)
  have hp : PositiveDefiniteValue (exp T) := ht.symm ▸ gram_positive d A
  have hlog := SymmetricMatrixExponential.positiveLogInverse.2 T hT hp
  have hG : (cartanTransport d) (logGram d A) = T := by
    simp only [logGram, AlgEquiv.apply_symm_apply]
    have hpEq : exp T = cartanEnd d (gramUnit d A).val := ht
    exact (congrArg (fun P => ∀ h : PositiveDefiniteValue P, positiveLogValue P h = T) hpEq ▸
      (fun _ => hlog)) (gram_positive d A)
  have h2 : logGram d A = (2 : ℝ) • adP d X := (cartanTransport d).injective hG
  exact smul_right_injective R (by norm_num : (2 : ℝ) ≠ 0) ((logGram_eq d A).symm.trans h2)

private theorem expUnit_smooth : ContMDiff I I ∞ (expUnit (L := L)) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  change ContMDiff I I ∞ (fun x : R => (expUnit x).val)
  simp only [expUnit_val]
  exact (AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x).contMDiff

private def polarMultiply (d : Data L) (z : compactSubgroupValue d × pValue L d) : H :=
  ⟨z.1.val * expUnit (adP d z.2), (identityComponentValue L).mul_mem z.1.prop.1 (exp_ad_mem _)⟩

private theorem gram_polarMultiply (d : Data L) (z : compactSubgroupValue d × pValue L d) :
    gramUnit d (polarMultiply d z) = expUnit (adP d z.2) ^ 2 := by
  have hK : cartanConj d z.1.val = z.1.val :=
    (cartanConj_apply d _).trans ((mem_compact_iff_fixed d ⟨_, z.1.prop.1⟩).mp z.1.prop)
  rw [gram_eq_conj]
  change (cartanConj d (z.1.val * expUnit (adP d z.2)))⁻¹ *
    (z.1.val * expUnit (adP d z.2)) = _
  rw [map_mul, hK, show cartanConj d (expUnit (adP d z.2)) = _ from theta_exp_p d z.2]
  change (z.1.val * (expUnit (adP d z.2))⁻¹)⁻¹ *
    (z.1.val * expUnit (adP d z.2)) = _
  rw [pow_two]
  group

private def compactFactor (d : Data L) (A : H) : compactSubgroupValue d := by
  let S := expUnit (adP d (polarCoordinate d A))
  have hS : S ∈ H := exp_ad_mem _
  let b : H := ⟨A.val * S⁻¹, (identityComponentValue L).mul_mem A.prop ((identityComponentValue L).inv_mem hS)⟩
  refine ⟨b.val, (mem_compact_iff_gram d b).mpr ?_⟩
  have hθ : cartanConj d S = S⁻¹ := theta_exp_p d (polarCoordinate d A)
  have hSS : S ^ 2 = gramUnit d A := square_coordinate d A
  calc
    gramUnit d b = S⁻¹ * gramUnit d A * S⁻¹ := by
      rw [gram_eq_conj, gram_eq_conj]
      change (cartanConj d (A.val * S⁻¹))⁻¹ * (A.val * S⁻¹) = _
      rw [map_mul, map_inv, hθ, inv_inv]
      group
    _ = 1 := by rw [← hSS]; group

private def polarEquiv (d : Data L) : (compactSubgroupValue d × pValue L d) ≃ H where
  toFun := polarMultiply d
  invFun A := (compactFactor d A, polarCoordinate d A)
  left_inv z := by
    have h := coordinate_of_square d (polarMultiply d z) z.2 (gram_polarMultiply d z).symm
    apply Prod.ext _ h
    apply Subtype.ext
    change z.1.val * expUnit (adP d z.2) *
      (expUnit (adP d (polarCoordinate d (polarMultiply d z))))⁻¹ = z.1.val
    rw [h, mul_inv_cancel_right]
  right_inv A := by
    apply Subtype.ext
    change A.val * (expUnit (adP d (polarCoordinate d A)))⁻¹ *
      expUnit (adP d (polarCoordinate d A)) = A.val
    rw [inv_mul_cancel_right]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coordinate_smooth (d : Data L) {B : Submodule ℝ R} [ChartedSpace B H]
    (hi : ContMDiff 𝓘(ℝ, B) I ∞ ((identityComponentValue L).subtype : H → U)) :
    ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, pValue L d) ∞ (polarCoordinate d) := by
  let J := 𝓘(ℝ, B)
  let IP := 𝓘(ℝ, pValue L d)
  let invAd : R →L[ℝ] pValue L d := (adP d).leftInverse.toContinuousLinearMap
  have hInv : ContMDiff I IP ∞ invAd := invAd.contMDiff
  letI : NormedSpace ℝ B := inferInstance
  letI : NormedSpace ℝ (pValue L d) := inferInstance
  have hs : ContMDiff J I ∞ (logGram d) := by
    letI := normedAddCommGroup d
    letI := innerProductSpace d
    let T := Specs.GeoEleven.PositiveLogSmooth.symmetricEnd L
    let E := L →L[ℝ] L
    let P (A : H) : T := ⟨cartanEnd d (gramUnit d A).val, (gram_positive d A).1⟩
    let q : E →L[ℝ] T := T.subtype.leftInverse.toContinuousLinearMap
    have hq (x : T) : q (x : E) = x :=
      LinearMap.leftInverse_apply_of_inj T.ker_subtype x
    have hG : ContMDiff J I ∞ (fun A : H => gramUnit d A) := by
      change ContMDiff J I ∞ (fun A : H => thetaUnit d * A.val⁻¹ * thetaUnit d * A.val)
      exact ((contMDiff_const.mul hi.inv).mul contMDiff_const).mul hi
    have hP : ContMDiff J 𝓘(ℝ, T) ∞ P := by
      have htrans : ContMDiff I 𝓘(ℝ, E) ∞ (cartanTransport d) :=
        (cartanTransport d).toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff
      have hh := q.contMDiff.comp (htrans.comp (Units.contMDiff_val.comp hG))
      convert hh using 1
      funext A
      exact (hq (P A)).symm
    have hlog := GeoEleven.PositiveLogSmooth.positiveLogSmooth (E := L)
    have hp (A : H) : P A ∈ {x : T | PositiveDefiniteValue x.val} := gram_positive d A
    have hl := contMDiffOn_univ.mp (hlog.contMDiffOn.comp hP.contMDiffOn (fun A _ => hp A))
    have hc : ContMDiff 𝓘(ℝ, E) I ∞ (cartanTransport d).symm :=
      (cartanTransport d).symm.toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff
    have hh := hc.comp hl
    convert hh using 1
    funext A
    simp only [Function.comp_apply, dite_eq_left (gram_positive d A), P, logGram]
  have hhalf : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun _ : H => (2 : ℝ)⁻¹) := contMDiff_const
  exact hInv.comp (hhalf.smul hs)

private theorem algebra_range (d : Data L) (T : LieSubalgebra ℝ (GroupLieAlgebra I U))
    (hT : (T : Set (GroupLieAlgebra I U)) =
      Specs.GeoEleven.ClosedDirections.directionsValue (compactSubgroupValue d))
    {C : Submodule ℝ R} [ChartedSpace C (compactSubgroupValue d)]
    [LieGroup 𝓘(ℝ, C) ∞ (compactSubgroupValue d)]
    (hi : ContMDiff 𝓘(ℝ, C) I ∞ ((compactSubgroupValue d).subtype :
      compactSubgroupValue d → U))
    (he : ∀ (v : GroupLieAlgebra 𝓘(ℝ, C) (compactSubgroupValue d)), ∃ x : T, (x : GroupLieAlgebra I U) =
      Specs.GeoEleven.LieGroups.groupHomDifferentialValue (compactSubgroupValue d).subtype v)
    (hs : ∀ x : T, ∃ (v : GroupLieAlgebra 𝓘(ℝ, C) (compactSubgroupValue d)), (x : GroupLieAlgebra I U) =
      Specs.GeoEleven.LieGroups.groupHomDifferentialValue (compactSubgroupValue d).subtype v) :
    Set.range (fun v => (show R from mfderiv 𝓘(ℝ, C) I
      (fun k : compactSubgroupValue d => k.val.val) 1 v)) = adEnd '' (kValue L d : Set L) := by
  let K := compactSubgroupValue d
  have hdiff (v : GroupLieAlgebra 𝓘(ℝ, C) K) :
      (show R from mfderiv 𝓘(ℝ, C) I (fun k : K => k.val.val) 1 v) =
        Specs.GeoEleven.LieGroups.groupHomDifferentialValue K.subtype v := by
    have hv := mfderiv_comp_apply (f := (K.subtype : K → U)) (g := (Units.val : U → R)) (1 : K)
      ((Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp)) v
    rw [unitsDerivative] at hv
    change (show R from mfderiv 𝓘(ℝ, C) I (fun k : K => k.val.val) 1 v) =
      (show R from mfderiv 𝓘(ℝ, C) I K.subtype 1 v) at hv
    exact hv.trans (groupHomDifferential_apply K.subtype v).symm
  rw [← compact_directions, ← hT]
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    change (show GroupLieAlgebra I U from mfderiv 𝓘(ℝ, C) I (fun k : K => k.val.val) 1 v) ∈ T
    rw [hdiff v]
    obtain ⟨x, hx⟩ := he v
    exact hx ▸ x.prop
  · intro hx
    obtain ⟨v, hv⟩ := hs ⟨x, hx⟩
    exact ⟨v, (hdiff v).trans hv.symm⟩

end

theorem gramPositive : gramPositiveType := by
  intro L _ _ _ d A
  exact ⟨gram_mem d A, gram_positive d A⟩

theorem compactAndFixed : compactAndFixedType := by
  intro L _ _ _ d
  exact ⟨compact_isCompact d, fun A => ⟨mem_compact_iff_fixed d A, mem_compact_iff_preserves d A⟩⟩

set_option maxHeartbeats 2000000 in
theorem polar : polarType.{u} := by
  intro L _ _ _ d
  letI : NormedAddCommGroup L := coordinateNorm L
  letI : NormedSpace ℝ L := coordinateNormedSpace L
  let K := compactSubgroupValue d
  let H := identityComponentValue L
  let R := End L
  letI : CompleteSpace R := endComplete L
  let I := 𝓘(ℝ, R)
  letI : T2Space Rˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology Rˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := R) (G := Rˣ)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := R) (G := Rˣ)
  obtain ⟨S, hS, b, mb, gb, hiH, _, liftH, _⟩ :=
    GeoEleven.closedSubgroup.{u, u, u, u, 0} (E := R) H
      (GeoEleven.AutomorphismLie.identityComponentClosed (L := L))
  obtain ⟨T, hT, c, mc, gc, hiK, ⟨eK, heK⟩, liftK, _⟩ :=
    GeoEleven.closedSubgroup.{u, u, u, u, 0} (E := R) K (compact_closed d)
  let B : Submodule ℝ R := S.toSubmodule
  let C : Submodule ℝ R := T.toSubmodule
  let J := 𝓘(ℝ, B)
  let J' := 𝓘(ℝ, C)
  let P := pValue L d
  let IP := 𝓘(ℝ, P)
  letI : ChartedSpace B H := b
  letI : ChartedSpace C K := c
  letI : IsManifold J ∞ H := mb
  letI : IsManifold J' ∞ K := mc
  letI : LieGroup J ∞ H := gb
  letI : LieGroup J' ∞ K := gc
  letI : T2Space H := IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  letI : T2Space K := IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  letI : ChartedSpace (C × P) (K × P) := prodChartedSpace C K P P
  have hf : ContMDiff (J'.prod IP) J ∞ (polarMultiply d) := by
    have hz : ContMDiff IP I ∞ (fun x : P => expUnit (adP d x)) :=
      expUnit_smooth.comp (adP d).toContinuousLinearMap.contMDiff
    have hmul : ContMDiff (J'.prod IP) I ∞
        (fun z : K × P => z.1.val * expUnit (adP d z.2)) :=
      (hiK.1.1.comp contMDiff_fst).mul (hz.comp contMDiff_snd)
    have hmodel : 𝓘(ℝ, C × P) = J'.prod IP := modelWithCornersSelf_prod
    letI : IsManifold 𝓘(ℝ, C × P) ∞ (K × P) := hmodel.symm ▸
      (inferInstance : IsManifold (J'.prod IP) ∞ (K × P))
    rw [← hmodel] at hmul ⊢
    exact liftH _ (fun z => (polarMultiply d z).prop) hmul
  have hX := coordinate_smooth d hiH.1.1
  have hk : ContMDiff J J' ∞ (compactFactor d) := by
    apply liftK
    exact hiH.1.1.mul ((expUnit_smooth.comp ((adP d).toContinuousLinearMap.contMDiff.comp hX)).inv)
  refine ⟨B, C, b, c, mb, gb, mc, gc, hiH, hiK, ?_, ?_⟩
  · exact algebra_range d T hT hiK.1.1 (fun v => ⟨eK v, heK v⟩)
      (fun x => ⟨eK.symm x, (congrArg Subtype.val (eK.apply_symm_apply x)).symm.trans
        (heK (eK.symm x))⟩)
  · refine ⟨⟨polarEquiv d, hf, hk.prodMk hX⟩, ?_, logarithmCoordinate_polar d⟩
    intro k X
    change k.val.val * (expUnit (adP d X)).val = _
    rw [expUnit_val]
    rfl

end GeoEleven.D01.AdjointPolar
