import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.RegularFiber
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.EmbeddedLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.IsometryMatrices

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Set Topology

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

namespace GeoEleven.IsometryMatrices

open Specs.GeoEleven.IsometryMatrices
open Specs.GeoEleven.MatrixGL (matrixGLToEndValue endRealAlgebra)

attribute [local instance] LieRing.ofAssociativeRing

open private unitsDerivative endFinite from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R]
  [StarModule ℝ R] [FiniteDimensional ℝ R]

local notation "F" => SelfAdjointSpace R
local notation "IR" => 𝓘(ℝ, R)
local notation "IF" => 𝓘(ℝ, F)

private def starCLM : R →L[ℝ] R :=
  (starLinearEquiv ℝ : R ≃ₗ[ℝ] R).toLinearMap.toContinuousLinearMap

private def selfAdjointProjection : R →L[ℝ] F :=
  (((1 / 2 : ℝ) • (LinearMap.id + (starCLM (R := R)).toLinearMap) :
    R →ₗ[ℝ] R).codRestrict (selfAdjoint.submodule ℝ R) (fun x => by
      change star ((1 / 2 : ℝ) • (x + star x)) = _
      rw [star_smul, show star (1 / 2 : ℝ) = 1 / 2 from rfl, star_add, star_star, add_comm]
      rfl)).toContinuousLinearMap

private theorem selfAdjointProjection_apply (x : R) (hx : star x = x) :
    (selfAdjointProjection x : R) = x := by
  change (1 / 2 : ℝ) • (x + star x) = x
  rw [hx, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

private theorem gramCalculus : GramCalculus R := by
  let s := starCLM (R := R)
  let p := selfAdjointProjection (R := R)
  have hp : gram R = p ∘ (fun a : R => s a * a) := by
    funext a
    apply Subtype.ext
    exact (selfAdjointProjection_apply (star a * a) (by simp)).symm
  have hd (a u : R) : (fderiv ℝ (gram R) a u : R) = star u * a + star a * u := by
    have hmul := (s.hasFDerivAt (x := a)).mul' (hasFDerivAt_id (𝕜 := ℝ) a)
    have h := p.hasFDerivAt.comp a hmul
    rw [hp]
    change ((fderiv ℝ (p ∘ ((s : R → R) * id)) a) u : R) = _
    rw [h.fderiv]
    change (p (star a * u + star u * a) : R) = _
    rw [selfAdjointProjection_apply _ (by simp [add_comm]), add_comm]
  refine ⟨?_, hd, ?_⟩
  · rw [hp]
    exact p.contDiff.comp (s.contDiff.mul contDiff_id)
  · intro a ha y
    have hy : star (y : R) = y := y.property
    refine ⟨(1 / 2 : ℝ) • (a * (y : R)), Subtype.ext ?_⟩
    rw [hd, star_smul, show star (1 / 2 : ℝ) = 1 / 2 from rfl, star_mul, hy,
      smul_mul_assoc, mul_smul_comm, mul_assoc, ← mul_assoc (star a), ha, mul_one, one_mul,
      ← smul_add, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

variable [CompleteSpace R]

local notation "ι" => (Units.val : Rˣ → R)
local notation "H" => unitarySubgroup Rˣ

omit [NormedAlgebra ℝ R] [StarModule ℝ R] [FiniteDimensional ℝ R] [CompleteSpace R] in
private theorem mem_unitaryUnits (a : Rˣ) :
    a ∈ H ↔ star (a : R) * (a : R) = 1 := by
  rw [mem_unitarySubgroup_iff, (Group.isUnit a).mem_unitary_iff_star_mul_self]
  exact ⟨congrArg Units.val, fun h => Units.ext (by exact h)⟩

private theorem gramUnitsDerivative (a : Rˣ) :
    mfderiv IR IF (gram R ∘ ι) a = fderiv ℝ (gram R) (a : R) := by
  have hg := (gramCalculus (R := R)).1.contMDiff
  rw [mfderiv_comp a (hg.mdifferentiableAt (by simp))
    ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp)), unitsDerivative,
    mfderiv_eq_fderiv]
  ext x
  rfl

private theorem unitaryGeometry : UnitaryGeometry R := by
  let : T2Space Rˣ := (Units.isOpenEmbedding_val (R := R)).isEmbedding.t2Space
  let : SecondCountableTopology Rˣ :=
    (Units.isOpenEmbedding_val (R := R)).isEmbedding.secondCountableTopology
  let y : F := ⟨1, by change star (1 : R) = 1; exact star_one _⟩
  let f : Rˣ → F := gram R ∘ ι
  have hf : ContMDiff IR IF ∞ f :=
    (gramCalculus (R := R)).1.contMDiff.comp Units.contMDiff_val
  have hfiber : f ⁻¹' {y} = (H : Set Rˣ) := by
    ext a
    change f a = y ↔ a ∈ H
    rw [mem_unitaryUnits]
    exact ⟨congrArg Subtype.val, fun h => Subtype.ext (by exact h)⟩
  have hsur (a : f ⁻¹' {y}) : Function.Surjective (mfderiv IR IF f a.val) := by
    rw [gramUnitsDerivative]
    exact (gramCalculus (R := R)).2.2 _ (congrArg Subtype.val a.property)
  have hreg := regularFiber f y hf hsur
  dsimp only at hreg
  rw [hfiber] at hreg
  obtain ⟨c, hc, hm, he, hker⟩ := hreg
  letI := c
  letI := hm
  letI := embeddedSubgroup_lieGroup H hc
  let : T2Space H := he.2.t2Space
  let : SecondCountableTopology H := he.2.secondCountableTopology
  let A := IsometryModel R
  have hiv : ContMDiff 𝓘(ℝ, A) IR ∞ ((Subgroup.subtype H) : H → Rˣ) := he.1.1
  have hd (a : H) :
      mfderiv 𝓘(ℝ, A) IR (ι ∘ (Subgroup.subtype H)) a =
        mfderiv 𝓘(ℝ, A) IR ((Subgroup.subtype H) : H → Rˣ) a := by
    rw [mfderiv_comp a ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      (hiv.mdifferentiableAt (by simp)), unitsDerivative]
    ext x
    rfl
  refine ⟨c, hc, hm, ⟨⟨Units.contMDiff_val.comp hiv, ?_⟩,
    (Units.isOpenEmbedding_val (R := R)).isEmbedding.comp he.2⟩, inferInstance, ?_, ?_⟩
  · intro a
    change Function.Injective (mfderiv 𝓘(ℝ, A) IR (ι ∘ Subgroup.subtype H) a)
    rw [hd a]
    exact he.1.2 a
  · change Set.range (mfderiv 𝓘(ℝ, A) IR (ι ∘ Subgroup.subtype H) 1) = _
    rw [hd 1]
    change Set.range (mfderiv 𝓘(ℝ, A) IR (Subtype.val : H → Rˣ) 1) = _
    refine (hker (1 : H)).trans ?_
    ext x
    change mfderiv IR IF f (1 : Rˣ) x = 0 ↔
      star (show R from x) = -(show R from x)
    rw [gramUnitsDerivative]
    let z : R := x
    change fderiv ℝ (gram R) (1 : R) z = 0 ↔ star z = -z
    have h := (gramCalculus (R := R)).2.1 (1 : R) z
    rw [mul_one, star_one, one_mul] at h
    constructor
    · intro hx
      exact eq_neg_of_add_eq_zero_left (h.symm.trans (congrArg Subtype.val hx))
    · intro hx
      apply Subtype.ext
      change (fderiv ℝ (gram R) 1 z : R) = 0
      rw [h, hx, neg_add_cancel]
  · obtain ⟨D, hD⟩ := exists_lieHomDifferential (Subgroup.subtype H) hiv
    obtain ⟨e, heq⟩ := (MatrixGL.unitsGeometry R).2.2.2.2
    refine ⟨e.toLieHom.comp D, fun v => ?_⟩
    change e (D v) = mfderiv 𝓘(ℝ, A) IR (ι ∘ (Subgroup.subtype H)) 1 v
    rw [heq, unitsDerivative, hd, hD]
    change groupHomDifferential (Subgroup.subtype H) v = _
    rw [groupHomDifferential_apply]
    rfl

end Algebra

theorem matrixGramCalculus : matrixGramCalculusType := by
  intro n 𝕜 _ R
  let : StarModule ℝ R := realStarModule 𝕜 R
  exact gramCalculus (R := R)

theorem isometryMatricesGeometry : isometryMatricesGeometryType := by
  intro n 𝕜 _ R
  let : StarModule ℝ R := realStarModule 𝕜 R
  exact unitaryGeometry (R := R)

theorem orthonormalIsometryTransport : orthonormalIsometryTransportType := by
  intro n 𝕜 V _ _ _ _ b R T H K
  change Subgroup (Rˣ) at H
  let : NormedAlgebra ℝ T := endRealAlgebra 𝕜 V
  let : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  let : IsScalarTower ℝ 𝕜 T := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : StarModule ℝ R := realStarModule 𝕜 R
  let : StarModule ℝ T := realStarModule 𝕜 T
  let : FiniteDimensional ℝ T := endFinite 𝕜 V
  let g : Rˣ ≃* Tˣ := matrixGLToEndValue b.toBasis
  have hK (u : Tˣ) : u ∈ K ↔ Isometry (u : T) := by
    rw [mem_unitaryUnits, ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    rfl
  have hmem (u : Rˣ) : g u ∈ K ↔ u ∈ H := by
    rw [hK]
    change Isometry (g u : T) ↔ u ∈ unitarySubgroup Rˣ
    rw [mem_unitaryUnits]
    let : NormedSpace ℝ V := .restrictScalars ℝ 𝕜 V
    let : IsScalarTower ℝ 𝕜 V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact MatrixModels.orthonormalMatrixToEnd_isometry_iff b (u : R)
  let e : H ≃* K :=
    { toFun := fun u => ⟨g u, (hmem u).mpr u.property⟩
      invFun := fun v => ⟨g.symm v, (hmem (g.symm v)).mp (by simp)⟩
      left_inv := fun u => Subtype.ext (g.symm_apply_apply u)
      right_inv := fun v => Subtype.ext (g.apply_symm_apply v)
      map_mul' := fun u v => Subtype.ext (g.map_mul u v) }
  have hR : UnitaryGeometry R := unitaryGeometry
  obtain ⟨c, hc, hmc, hec, hlc, _⟩ := hR
  obtain ⟨d, hd, hmd, hed, hld, _⟩ := unitaryGeometry (R := T)
  letI : ChartedSpace (IsometryModel R) H := c
  letI : ChartedSpace (IsometryModel T) K := d
  letI : IsManifold 𝓘(ℝ, IsometryModel R) ∞ H := hmc
  letI : IsManifold 𝓘(ℝ, IsometryModel T) ∞ K := hmd
  have jR := Units.isOpenEmbedding_val (R := R)
  have jT := Units.isOpenEmbedding_val (R := T)
  let : T2Space Rˣ := jR.isEmbedding.t2Space
  let : T2Space Tˣ := jT.isEmbedding.t2Space
  let : SecondCountableTopology Rˣ := jR.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Tˣ := jT.isEmbedding.secondCountableTopology
  let : T2Space H := hec.2.t2Space
  let : T2Space K := hed.2.t2Space
  let : SecondCountableTopology H := hec.2.secondCountableTopology
  let : SecondCountableTopology K := hed.2.secondCountableTopology
  let A := IsometryModel R
  let B := IsometryModel T
  have hiH : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, R) ∞ (H.subtype : H → Rˣ) :=
    (embeddedSubgroup_manifold H hc).2.1.1
  have hiK : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, T) ∞ (K.subtype : K → Tˣ) :=
    (embeddedSubgroup_manifold K hd).2.1.1
  obtain ⟨hg, hgi⟩ := MatrixGL.matrixGLToEnd_smooth b.toBasis
  refine ⟨hK, c, d, hc, hd, hmc, hmd, hlc, hld, e, fun _ => rfl, ?_, ?_⟩
  · exact embeddedSubgroup_factor K hd (g ∘ H.subtype)
      (fun u => (hmem u).mpr u.property) (hg.comp hiH)
  · exact embeddedSubgroup_factor H hc (g.symm ∘ K.subtype)
      (fun v => (hmem (g.symm v)).mp (by simp)) (hgi.comp hiK)

theorem isometryMatricesZero : isometryMatricesZeroType := by
  intro 𝕜 _
  have : Subsingleton (Matrix (Fin 0) (Fin 0) 𝕜) :=
    ⟨fun _ _ => Matrix.ext fun i _ => Fin.elim0 i⟩
  exact ⟨fun a b => Subtype.ext (Units.ext (by exact Subsingleton.elim (a.val : Matrix (Fin 0) (Fin 0) 𝕜) b.val))⟩

end GeoEleven.IsometryMatrices
