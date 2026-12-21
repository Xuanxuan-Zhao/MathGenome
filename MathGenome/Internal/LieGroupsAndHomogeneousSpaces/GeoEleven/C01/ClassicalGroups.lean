import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.SpecialIsometries
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ClassicalGroups

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Set Topology

namespace GeoEleven

open Specs.GeoEleven.ClassicalGroups Specs.GeoEleven.MatrixModels Specs.GeoEleven.MatrixGL
open Specs.GeoEleven.IsometryMatrices

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

@[local instance]
private theorem lieGroupMinSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

private theorem matrixGeometryOfEquiv
    {E G R L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [T2Space R] [SecondCountableTopology R]
    [LieRing L] [LieAlgebra ℝ L]
    {i : G → R} {val : L → R} (hi : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, R) i)
    (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ L)
    (he : ∀ v, val (e v) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) i 1 v) :
    MatrixGroupGeometry (E := E) i val :=
  ⟨hi.2.t2Space, hi.2.secondCountableTopology, inferInstance, hi, inferInstance, e, he⟩

private theorem compatibleInclusionOfComp {E F G H R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Monoid R]
    {j : G →* H} {iG : G →* R} {iH : H →* R}
    (hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j)
    (hiH : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, R) ∞ iH) (hcomp : iH.comp j = iG) :
    CompatibleInclusion (E := E) (F := F) j iG iH := by
  refine ⟨hj, hcomp, fun v => ?_⟩
  rw [← hcomp]
  change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, R) iH 1 (groupHomDifferential j v) =
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) ((iH : H → R) ∘ (j : G → H)) 1 v
  rw [groupHomDifferential_apply]
  exact (mfderiv_comp_apply_of_eq 1 (hiH.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)) j.map_one v).symm

set_option backward.isDefEq.respectTransparency false in
theorem generalLinearMatrixGroups : generalLinearType := by
  intro n K _ _
  let R := Mat[n, K]
  letI := matrixGLChartedSpace n K
  obtain ⟨⟨ho, hs, hd, _, e, he⟩, hr, ⟨hl⟩, hfin, _, _⟩ :=
    MatrixGL.matrixGLGeometry n K
  let : LieGroup 𝓘(ℝ, R) ∞ (GLValue n K) := hl
  let : FiniteDimensional ℝ R := hfin
  refine ⟨ho, hr, matrixGeometryOfEquiv ⟨⟨hs, ?_⟩, ho.isEmbedding⟩ e he⟩
  intro a
  obtain ⟨D, hD⟩ := hd a
  change Function.Injective (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : GLValue n K → R) a)
  rw [← hD]
  exact D.injective

set_option backward.isDefEq.respectTransparency false in
theorem specialLinearMatrixGroups : specialLinearType := by
  intro n K _ hn
  let R := Mat[n, K]
  let H := SLValue n K
  let A := SpecialLinearModel n K
  letI := matrixGLChartedSpace n K
  obtain ⟨c, _, hm, hl, hi, hmat, e, he⟩ := SpecialLinear.specialLinearGeometry n K hn
  letI : ChartedSpace A H := c
  let : IsManifold 𝓘(ℝ, A) ∞ H := hm
  let : LieGroup 𝓘(ℝ, A) ∞ H := hl
  exact ⟨c, matrixGeometryOfEquiv hmat e he,
    compatibleInclusionOfComp hi.1.1 (Units.contMDiff_val (𝕜 := ℝ)) rfl⟩

private theorem lieHomCompEquiv {X Y Z : Type*}
    [LieRing X] [LieAlgebra ℝ X] [LieRing Y] [LieAlgebra ℝ Y] [LieRing Z] [LieAlgebra ℝ Z]
    (D : Y →ₗ⁅ℝ⁆ Z) (e : X ≃ₗ⁅ℝ⁆ Y) :
    ∃ D' : X →ₗ⁅ℝ⁆ Z, (∀ x, D' x = D (e x)) ∧ Set.range D' = Set.range D :=
  ⟨D.comp e.toLieHom, fun _ => rfl, e.surjective.range_comp D⟩

set_option backward.isDefEq.respectTransparency false in
/-- Recover the matrix bracket and tangent identification on any of the slice atlases
for the isometry subgroup. In particular this applies to the atlas shared with SO or SU. -/
private theorem isometryGeometryForSlice
    {n : ℕ} {K : Type*} [RCLike K] [StarModule ℝ Mat[n, K]]
    (L : LieSubalgebra ℝ Mat[n, K])
    (hL : ∀ x : Mat[n, K], star x = -x ↔ x ∈ L)
    [c : ChartedSpace (IsometryModel Mat[n, K]) (isometrySubgroupValue n K)]
    (hc : IsSliceAtlas (E := Mat[n, K]) (IsometryNormalModel Mat[n, K])
      (isometrySubgroupValue n K : Set (GLValue n K)) c)
    [IsManifold 𝓘(ℝ, IsometryModel Mat[n, K]) ∞ (isometrySubgroupValue n K)]
    [LieGroup 𝓘(ℝ, IsometryModel Mat[n, K]) ∞ (isometrySubgroupValue n K)] :
    MatrixGroupGeometry (E := IsometryModel Mat[n, K])
      (subgroupMatrixValValue (isometrySubgroupValue n K)) (Subtype.val : L → Mat[n, K]) := by
  let R := Mat[n, K]
  let A := IsometryModel R
  let H := isometrySubgroupValue n K
  let G := GLValue n K
  letI := matrixGLChartedSpace n K
  let : T2Space G := (Units.isOpenEmbedding_val (R := R)).isEmbedding.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val (R := R)).isEmbedding.secondCountableTopology
  obtain ⟨d, hd, hmD, hmatD, hlD, hr, D, hD⟩ := IsometryMatrices.isometryMatricesGeometry n K
  have hincC := (embeddedSubgroup_manifold H hc).2
  let : T2Space H := hincC.2.t2Space
  let : SecondCountableTopology H := hincC.2.secondCountableTopology
  obtain ⟨⟨f, hfSmooth, hfInvSmooth⟩, hf⟩ := @embeddedSliceUnique R A (IsometryNormalModel R) G
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H : Set G) d hmD hd A _ _ _ c ⟨inferInstance, hincC⟩
  have hfs (x : H) : f.symm x = x := f.injective ((f.apply_symm_apply x).trans (hf x).symm)
  let j := MulEquiv.refl H
  have hj := @ContMDiff.congr ℝ _ A _ _ A _ 𝓘(ℝ, A) H _ c
    A _ _ A _ 𝓘(ℝ, A) H _ d _ (j : H → H) ∞ hfSmooth (fun x => (hf x).symm)
  have hjs := @ContMDiff.congr ℝ _ A _ _ A _ 𝓘(ℝ, A) H _ d
    A _ _ A _ 𝓘(ℝ, A) H _ c _ (j.symm : H → H) ∞ hfInvSmooth (fun x => (hfs x).symm)
  obtain ⟨e, he, _⟩ := @exists_lieEquivDifferential A H _ _ _ _ _ _ _ c _ _
    A H _ _ _ _ _ _ _ d hmD hlD j hj hjs
  have hcompat := (@compatibleInclusionOfComp A A H H R
    _ _ _ _ c _ _ _ _ d _ _ _ j.toMonoidHom
    (subgroupMatrixValValue H) (subgroupMatrixValValue H) hj hmatD.1.1 rfl).2.2
  obtain ⟨D', hcompD, hrangeD⟩ := @lieHomCompEquiv _ _ R _ _ _ _ _ _ D e
  have hD' (v : GroupLieAlgebra 𝓘(ℝ, A) H) :
      D' v = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) (subgroupMatrixValValue H) 1 v :=
    (hcompD v).trans ((hD (e v)).trans ((congrArg _ (he v)).trans (hcompat v)))
  have hm' : SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, R) (subgroupMatrixValValue H) := by
    refine ⟨⟨Units.contMDiff_val.comp hincC.1.1, fun a => ?_⟩,
      MatrixModels.subgroupMatrixVal_isEmbedding H⟩
    change Function.Injective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R)
      ((Units.val : G → R) ∘ (H.subtype : H → G)) a)
    rw [mfderiv_comp a ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      (hincC.1.1.mdifferentiableAt (by simp))]
    obtain ⟨P, hP⟩ := (MatrixGL.matrixGLGeometry n K).1.2.2.1 (H.subtype a)
    rw [← hP]
    exact P.injective.comp (hincC.1.2 a)
  have hr' : D'.range = L := by
    apply SetLike.coe_injective
    change Set.range D' = (L : Set R)
    rw [hrangeD]
    have hD'range : Set.range D = {x : R | star x = -x} := by
      exact (congrArg Set.range (funext hD)).trans hr
    rw [hD'range]
    exact Set.ext hL
  have hiD' : Function.Injective D' := fun x y h =>
    hm'.1.2 1 ((hD' x).symm.trans (h.trans (hD' y)))
  subst L
  exact matrixGeometryOfEquiv hm' (D'.equivRangeOfInjective hiD') hD'

set_option backward.isDefEq.respectTransparency false in
private theorem isometryPairOfSlice
    {n : ℕ} {K : Type*} [RCLike K] [StarModule ℝ Mat[n, K]]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (hn : 1 ≤ n) (L L₀ : LieSubalgebra ℝ Mat[n, K])
    (hL : ∀ x : Mat[n, K], star x = -x ↔ x ∈ L)
    [c : ChartedSpace (IsometryModel Mat[n, K]) (isometrySubgroupValue n K)]
    [d : ChartedSpace B (specialIsometrySubgroupValue n K)]
    (hc : IsSliceAtlas (E := Mat[n, K]) (IsometryNormalModel Mat[n, K])
      (isometrySubgroupValue n K : Set (GLValue n K)) c)
    [IsManifold 𝓘(ℝ, IsometryModel Mat[n, K]) ∞ (isometrySubgroupValue n K)]
    [LieGroup 𝓘(ℝ, IsometryModel Mat[n, K]) ∞ (isometrySubgroupValue n K)]
    [IsManifold 𝓘(ℝ, B) ∞ (specialIsometrySubgroupValue n K)]
    [LieGroup 𝓘(ℝ, B) ∞ (specialIsometrySubgroupValue n K)]
    (hj : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, IsometryModel Mat[n, K]) ∞ (specialIsometryToIsometryValue n K))
    (hmat : SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, Mat[n, K])
      (subgroupMatrixValValue (specialIsometrySubgroupValue n K)))
    (e : GroupLieAlgebra 𝓘(ℝ, B) (specialIsometrySubgroupValue n K) ≃ₗ⁅ℝ⁆ L₀)
    (he : ∀ v, (e v : Mat[n, K]) = mfderiv 𝓘(ℝ, B) 𝓘(ℝ, Mat[n, K])
      (subgroupMatrixValValue (specialIsometrySubgroupValue n K)) 1 v) :
    IsometryPairGeometry n K B L L₀ := by
  let R := Mat[n, K]
  let G := GLValue n K
  let H := isometrySubgroupValue n K
  let H₀ := specialIsometrySubgroupValue n K
  let S := SLValue n K
  let A := IsometryModel R
  let C := SpecialLinearModel n K
  letI := matrixGLChartedSpace n K
  let : T2Space G := (Units.isOpenEmbedding_val (R := R)).isEmbedding.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val (R := R)).isEmbedding.secondCountableTopology
  let : T2Space H₀ := hmat.2.t2Space
  let : SecondCountableTopology H₀ := hmat.2.secondCountableTopology
  obtain ⟨s, hs, hmS, hlS, hiS, hmatS, eS, heS⟩ := SpecialLinear.specialLinearGeometry n K hn
  letI : ChartedSpace C S := s
  let : IsManifold 𝓘(ℝ, C) ∞ S := hmS
  let : LieGroup 𝓘(ℝ, C) ∞ S := hlS
  have hiH := (embeddedSubgroup_manifold H hc).2.1.1
  have hiG : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, R) ∞ (matrixValValue n K) := Units.contMDiff_val
  have hiSL : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, C) ∞ (specialIsometryToSLValue n K) := by
    exact embeddedSubgroup_factor S hs (H₀.subtype : H₀ → G)
      (fun a => a.property.2) (hiH.comp hj)
  exact ⟨c, d, s, isometryGeometryForSlice L hL hc, matrixGeometryOfEquiv hmat e he,
    matrixGeometryOfEquiv hmatS eS heS, compatibleInclusionOfComp hiH hiG rfl,
    compatibleInclusionOfComp hiS.1.1 hiG rfl, compatibleInclusionOfComp hj (hiG.comp hiH) rfl,
    compatibleInclusionOfComp hiSL hmatS.1.1 rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem orthogonalMatrixGroups : orthogonalType := by
  intro n hn
  let R := Mat[n, ℝ]
  let A := IsometryModel R
  letI : StarModule ℝ R := realStarModule ℝ R
  obtain ⟨_, _, c, d, hc, hm, hl, hm₀, hl₀, hj, _, hmat, e, he⟩ :=
    SpecialIsometries.specialOrthogonalGeometry n hn
  letI : ChartedSpace A (OValue n) := c
  letI : ChartedSpace A (SOValue n) := d
  let : IsManifold 𝓘(ℝ, A) ∞ (OValue n) := hm
  let : LieGroup 𝓘(ℝ, A) ∞ (OValue n) := hl
  let : IsManifold 𝓘(ℝ, A) ∞ (SOValue n) := hm₀
  let : LieGroup 𝓘(ℝ, A) ∞ (SOValue n) := hl₀
  refine isometryPairOfSlice hn _ _ (fun x => ?_) hc hj.1.1 hmat e he
  change star x = -x ↔ xᵀ = -x
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

set_option backward.isDefEq.respectTransparency false in
theorem unitaryMatrixGroups : unitaryType := by
  intro n hn
  let R := Mat[n, ℂ]
  let A := IsometryModel R
  let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ A - 1))
  letI : StarModule ℝ R := realStarModule ℂ R
  obtain ⟨c, d, hc, hm, hl, hm₀, hl₀, _, _, _, _, _, _, hj, hmat, e, he⟩ :=
    SpecialIsometries.specialUnitaryGeometry n hn
  letI : ChartedSpace A (UValue n) := c
  letI : ChartedSpace B (SUValue n) := d
  let : IsManifold 𝓘(ℝ, A) ∞ (UValue n) := hm
  let : LieGroup 𝓘(ℝ, A) ∞ (UValue n) := hl
  let : IsManifold 𝓘(ℝ, B) ∞ (SUValue n) := hm₀
  let : LieGroup 𝓘(ℝ, B) ∞ (SUValue n) := hl₀
  exact isometryPairOfSlice hn _ _ (fun _ => Iff.rfl) hc hj.1.1 hmat e he

end

end GeoEleven
