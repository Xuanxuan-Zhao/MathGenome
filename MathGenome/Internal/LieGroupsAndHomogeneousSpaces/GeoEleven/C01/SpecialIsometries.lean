import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.IsometryMatrices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.SpecialLinear
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.SpecialIsometries

open Set Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

namespace GeoEleven.SpecialIsometries

open Specs.GeoEleven.MatrixModels Specs.GeoEleven.MatrixGL
open Specs.GeoEleven.IsometryMatrices Specs.GeoEleven.SpecialIsometries

attribute [local instance] LieRing.ofAssociativeRing

@[local instance]
private theorem lieGroupMinSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

local notation "Mat[" n "," K "]" => Matrix (Fin n) (Fin n) K

section Transport

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E Y]

@[instance_reducible]
private def pullbackAtlas (e : X ≃ₜ Y) : ChartedSpace E X where
  atlas := e.transOpenPartialHomeomorph '' atlas E Y
  chartAt x := e.transOpenPartialHomeomorph (chartAt E (e x))
  mem_chart_source x := by
    change e x ∈ (chartAt E (e x)).source
    exact mem_chart_source E (e x)
  chart_mem_atlas x := ⟨_, chart_mem_atlas E (e x), rfl⟩

private theorem pullbackManifold [IsManifold 𝓘(ℝ, E) ∞ Y] (e : X ≃ₜ Y) :
    letI := pullbackAtlas (E := E) e
    IsManifold 𝓘(ℝ, E) ∞ X := by
  letI := pullbackAtlas (E := E) e
  refine { compatible := ?_ }
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
  exact (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible ha hb

private def pullbackDiffeomorph [IsManifold 𝓘(ℝ, E) ∞ Y] (e : X ≃ₜ Y) :
    letI := pullbackAtlas (E := E) e
    X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Y := by
  letI := pullbackAtlas (E := E) e
  letI := pullbackManifold (E := E) e
  have he (x : X) : extChartAt 𝓘(ℝ, E) x =
      (e.transOpenPartialHomeomorph (chartAt E (e x))).toPartialEquiv := by
    simp [extChartAt, OpenPartialHomeomorph.extend]
    rfl
  have hy (y : Y) : extChartAt 𝓘(ℝ, E) y = (chartAt E y).toPartialEquiv := by
    simp [extChartAt, OpenPartialHomeomorph.extend]
  refine ⟨e.toEquiv, ?_, ?_⟩
  · rw [contMDiff_iff]
    refine ⟨e.continuous, fun x y => ?_⟩
    have h := (contMDiff_iff.mp (contMDiff_id (I := 𝓘(ℝ, E)) (M := Y) (n := ∞))).2 (e x) y
    rw [he, hy]
    simp only [hy] at h
    simpa [Homeomorph.transOpenPartialHomeomorph, Function.comp_def, preimage] using h
  · rw [contMDiff_iff]
    refine ⟨e.symm.continuous, fun y x => ?_⟩
    have h := (contMDiff_iff.mp (contMDiff_id (I := 𝓘(ℝ, E)) (M := Y) (n := ∞))).2 y (e x)
    rw [hy, he]
    simp only [hy] at h
    simpa [Homeomorph.transOpenPartialHomeomorph, Function.comp_def, preimage] using h

private theorem pullbackLieGroup [Group X] [Group Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y] [LieGroup 𝓘(ℝ, E) ∞ Y]
    (e : X ≃* Y) (h : X ≃ₜ Y) (he : h.toEquiv = e.toEquiv) :
    letI := pullbackAtlas (E := E) h
    LieGroup 𝓘(ℝ, E) ∞ X := by
  letI := pullbackAtlas (E := E) h
  let d := pullbackDiffeomorph (E := E) h
  have hd : (d : X → Y) = e := congrArg DFunLike.coe he
  have hds : (d.symm : Y → X) = e.symm := congrArg (fun p : X ≃ Y => ⇑p.symm) he
  refine { compatible := (pullbackManifold (E := E) h).compatible
           contMDiff_mul := ?_
           contMDiff_inv := ?_ }
  · have hm := (d.contMDiff.comp contMDiff_fst).mul (d.contMDiff.comp contMDiff_snd)
    simpa [hd, hds, Function.comp_def, ← map_mul] using d.symm.contMDiff.comp hm
  · simpa [hd, hds, Function.comp_def, ← map_inv] using
      d.symm.contMDiff.comp d.contMDiff.inv

end Transport

/-- Put the regular-fiber geometry on the original subgroup of the ambient group. -/
private theorem subgroupRegularFiber
    {E F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, F) ∞ N]
    (H K : Subgroup G) (hKH : K ≤ H)
    [ChartedSpace E H] [IsManifold 𝓘(ℝ, E) ∞ H] [LieGroup 𝓘(ℝ, E) ∞ H]
    (f : H → N) (y : N) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hS : ∀ a : H, (a : G) ∈ K ↔ f a = y)
    (hs : ∀ a : H, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f a))
    (m : ℕ) (hm : Module.finrank ℝ E - Module.finrank ℝ F = m) :
    let A := EuclideanSpace ℝ (Fin m)
    let j : K →* H := Subgroup.inclusion hKH
    ∃ d : ChartedSpace A K,
      letI := d
      IsManifold 𝓘(ℝ, A) ∞ K ∧
      LieGroup 𝓘(ℝ, A) ∞ K ∧
      SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) j ∧
      ∀ a : K, Set.range (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) j a) =
        {v | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (j a) v = 0} := by
  let A := EuclideanSpace ℝ (Fin m)
  let L := K.subgroupOf H
  let j : K →* H := Subgroup.inclusion hKH
  have hlevel : (L : Set H) = f ⁻¹' {y} := Set.ext hS
  letI : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hr := regularFiber f y hf (fun a => hs a.val)
  dsimp only at hr
  rw [hm, ← hlevel] at hr
  obtain ⟨c, hc, hm, hi, hk⟩ := hr
  letI : ChartedSpace A L := c
  letI : IsManifold 𝓘(ℝ, A) ∞ L := hm
  letI : LieGroup 𝓘(ℝ, A) ∞ L := embeddedSubgroup_lieGroup L hc
  let e : K ≃* L := (Subgroup.subgroupOfEquivOfLe hKH).symm
  let h : K ≃ₜ L :=
    { e.toEquiv with
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  letI : ChartedSpace A K := pullbackAtlas h
  letI : IsManifold 𝓘(ℝ, A) ∞ K := pullbackManifold h
  letI : LieGroup 𝓘(ℝ, A) ∞ K := pullbackLieGroup e h rfl
  let d := pullbackDiffeomorph (E := A) h
  have hj : (j : K → H) = (Subtype.val : L → H) ∘ d := by
    funext a
    apply Subtype.ext
    rfl
  have hdiff (a : K) :
      mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) j a =
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : L → H) (d a)).comp
          (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A) d a) := by
    rw [hj]
    exact mfderiv_comp a (hi.1.1.mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp))
  have hsm : SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) j := by
    refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · rw [hj]
      exact hi.1.1.comp d.contMDiff
    · rw [hdiff]
      exact (hi.1.2 (d a)).comp (d.mfderivToContinuousLinearEquiv (by simp) a).injective
    · rw [hj]
      exact hi.2.comp h.isEmbedding
  refine ⟨pullbackAtlas h, pullbackManifold h, pullbackLieGroup e h rfl, hsm, fun a => ?_⟩
  change Set.range (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) j a) =
    {v | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (j a) v = 0}
  rw [hj]
  have h := mfderiv_comp a (hi.1.1.mdifferentiableAt (by simp))
    (d.contMDiff.mdifferentiableAt (by simp))
  calc
    _ = Set.range (fun v => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E)
        (Subtype.val : L → H) (d a) (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A) d a v)) :=
      congrArg (fun D : TangentSpace 𝓘(ℝ, A) a →L[ℝ]
        TangentSpace 𝓘(ℝ, E) ((d a : L) : H) => Set.range D) h
    _ = Set.range (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : L → H) (d a)) :=
      (d.mfderivToContinuousLinearEquiv (by simp) a).surjective.range_comp _
    _ = _ := hk (d a)

private theorem inclusion_range
    {n : ℕ} {𝕜 A B : Type*} [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {K H : Subgroup (GLValue n 𝕜)} (hle : K ≤ H)
    [ChartedSpace A H] [ChartedSpace B K]
    (hi : SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue H))
    (hj : SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, A) (Subgroup.inclusion hle)) :
    SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue K) ∧
    ∀ v,
      mfderiv 𝓘(ℝ, B) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue K) 1 v =
        mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue H) 1
          (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, A) (Subgroup.inclusion hle) 1 v) := by
  let j := Subgroup.inclusion hle
  have heq : (subgroupMatrixValValue K : K → Mat[n, 𝕜]) =
      subgroupMatrixValValue H ∘ j := rfl
  have hd (a : K) : mfderiv 𝓘(ℝ, B) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue K) a =
      (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue H) (j a)).comp
        (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, A) j a) := by
    rw [heq, mfderiv_comp a (hi.1.1.mdifferentiableAt (by simp))
      (hj.1.1.mdifferentiableAt (by simp))]
  refine ⟨⟨⟨hi.1.1.comp hj.1.1, fun a => ?_⟩, hi.2.comp hj.2⟩, fun v => ?_⟩
  · rw [hd]
    exact (hi.1.2 (j a)).comp (hj.1.2 a)
  · rw [hd]
    rfl

private theorem inclusion_lieEquiv
    {n : ℕ} {𝕜 A B : Type*} [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {K H : Subgroup (GLValue n 𝕜)} (hle : K ≤ H)
    [ChartedSpace A H] [ChartedSpace B K] [IsManifold 𝓘(ℝ, A) ∞ H] [IsManifold 𝓘(ℝ, B) ∞ K]
    [LieGroup 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, B) ∞ K]
    (hi : SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue H))
    (hj : SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, A) (Subgroup.inclusion hle))
    (D : GroupLieAlgebra 𝓘(ℝ, A) H →ₗ⁅ℝ⁆ Mat[n, 𝕜])
    (hD : ∀ v, D v = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue H) 1 v)
    (S : LieSubalgebra ℝ Mat[n, 𝕜])
    (hS : Set.range (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue K) 1) = (S : Set Mat[n, 𝕜])) :
    ∃ e : GroupLieAlgebra 𝓘(ℝ, B) K ≃ₗ⁅ℝ⁆ S,
      ∀ v, (e v : Mat[n, 𝕜]) =
        mfderiv 𝓘(ℝ, B) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue K) 1 v := by
  letI : SecondCountableTopology (GLValue n 𝕜) :=
    (Units.isOpenEmbedding_val (R := Mat[n, 𝕜])).isEmbedding.secondCountableTopology
  letI : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : SecondCountableTopology K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨L, hL⟩ := exists_lieHomDifferential (Subgroup.inclusion hle) hj.1.1
  obtain ⟨hiK, hdiff⟩ := inclusion_range hle hi hj
  let g := D.comp L
  have hg (v : GroupLieAlgebra 𝓘(ℝ, B) K) :
      g v = mfderiv 𝓘(ℝ, B) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue K) 1 v := by
    rw [show g v = D (L v) from rfl, hD, hdiff, hL]
    change mfderiv 𝓘(ℝ, A) 𝓘(ℝ, Mat[n, 𝕜]) (subgroupMatrixValValue H) 1
      (groupHomDifferential (Subgroup.inclusion hle) v) = _
    rw [groupHomDifferential_apply]
    rfl
  have hgr : g.range = S := SetLike.coe_injective (by
    change Set.range g = _
    ext x
    change (∃ v, g v = x) ↔ x ∈ (S : Set Mat[n, 𝕜])
    simp only [hg]
    exact Set.ext_iff.mp hS x)
  have hgi : Function.Injective g := fun v w heq => hiK.1.2 1 (by simpa only [hg] using heq)
  subst S
  exact ⟨g.equivRangeOfInjective hgi, hg⟩

private theorem orthogonal_det (n : ℕ) (a : OValue n) :
    let M := subgroupMatrixValValue (OValue n) a
    M.det = 1 ∨ M.det = -1 := by
  intro M
  have h := congrArg Matrix.det ((MatrixModels.mem_O a.val).mp a.property)
  change (Mᵀ * M).det = (1 : Mat[n, ℝ]).det at h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.mp h

theorem specialOrthogonalGeometry : specialOrthogonalGeometryType := by
  intro n hn R A j
  letI : StarModule ℝ R := realStarModule ℝ R
  letI : T2Space (GLValue n ℝ) := (Units.isOpenEmbedding_val (R := R)).isEmbedding.t2Space
  letI : SecondCountableTopology (GLValue n ℝ) :=
    (Units.isOpenEmbedding_val (R := R)).isEmbedding.secondCountableTopology
  let H := OValue n
  let K := SOValue n
  let hle : K ≤ H := inf_le_left
  let det : H → ℝ := fun a => (subgroupMatrixValValue H a).det
  let F := EuclideanSpace ℝ (Fin 0)
  obtain ⟨c, hc, hm, hi, hl, hr, D, hD⟩ := GeoEleven.IsometryMatrices.isometryMatricesGeometry n ℝ
  letI : ChartedSpace A H := c
  letI : IsManifold 𝓘(ℝ, A) ∞ H := hm
  letI : LieGroup 𝓘(ℝ, A) ∞ H := hl
  letI : ChartedSpace F Bool := ChartedSpace.ofDiscreteTopology
  letI : IsManifold 𝓘(ℝ, F) ∞ Bool := IsManifold.of_discreteTopology _
  have hd : Continuous det :=
    ((SpecialLinear.det_contDiff n ℝ).contMDiff.comp hi.1.1).continuous
  let f : H → Bool := fun a => if 0 < det a then true else false
  have hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, F) ∞ f := by
    intro a
    rcases orthogonal_det n a with hp | hn
    · have hpos : 0 < det a := by change det a = 1 at hp; rw [hp]; norm_num
      apply contMDiffAt_const (c := true) |>.congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hpos)] with b hb
      simp [f, hb]
    · have hneg : det a < 0 := by change det a = -1 at hn; rw [hn]; norm_num
      apply contMDiffAt_const (c := false) |>.congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hneg)] with b hb
      simp [f, not_lt.mpr hb.le]
  have hlevel (a : H) : (a : GLValue n ℝ) ∈ K ↔ f a = true := by
    change (a.val ∈ H ∧ a.val ∈ SLValue n ℝ) ↔ f a = true
    rw [and_iff_right a.property]
    refine (MatrixModels.mem_SL a.val).trans ?_
    change det a = 1 ↔ f a = true
    rcases orthogonal_det n a with h | h <;>
      change det a = _ at h <;> norm_num [f, h]
  have hass : ∀ a : H, Function.Surjective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, F) f a) := by
    intro a v
    exact ⟨0, Subsingleton.elim (α := F) _ _⟩
  have fiber := subgroupRegularFiber H K hle f true hf hlevel hass
    (Module.finrank ℝ R - Module.finrank ℝ (SelfAdjointSpace R)) (by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin _)) -
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = _
      simp only [finrank_euclideanSpace_fin, Nat.sub_zero])
  dsimp only at fiber
  obtain ⟨d, hdK, hlK, hj, hk⟩ := fiber
  letI : ChartedSpace A K := d
  letI : IsManifold 𝓘(ℝ, A) ∞ K := hdK
  letI : LieGroup 𝓘(ℝ, A) ∞ K := hlK
  have hsurj (a : K) : Function.Surjective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A) j a) := by
    intro v
    have h : v ∈ {w | mfderiv 𝓘(ℝ, A) 𝓘(ℝ, F) f (j a) w = 0} :=
      Subsingleton.elim (α := F) _ _
    exact (Set.ext_iff.mp (hk a) v).mpr h
  have htop : IsOpen (Set.range j) := by
    have heq : Set.range j = det ⁻¹' Ioi (0 : ℝ) := by
      ext a
      constructor
      · rintro ⟨x, rfl⟩
        exact by
          have hx := (hlevel (j x)).mp x.property
          simpa [f] using hx
      · intro ha
        have hx : (a : GLValue n ℝ) ∈ K := (hlevel a).mpr (by simpa [f] using ha)
        exact ⟨⟨a.val, hx⟩, rfl⟩
    rw [heq]
    exact isOpen_Ioi.preimage hd
  obtain ⟨hiK, hcomp⟩ := inclusion_range hle hi hj
  refine ⟨orthogonal_det n, ⟨hj.2, htop⟩, c, d, hc, hm, hl, hdK, hlK,
    hj, hsurj, hiK, inclusion_lieEquiv hle hi hj D hD _ ?_⟩
  let L : A → R := fun w => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) (subgroupMatrixValValue H) 1 w
  let J : A → A := fun v => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A) j 1 v
  have hrL : Set.range L = {x : R | star x = -x} := hr
  have hsurJ : Function.Surjective J := hsurj 1
  let M : A → R := fun v => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) (subgroupMatrixValValue K) 1 v
  have hML : M = L ∘ J := funext hcomp
  change Set.range M = (skewSymmetric n : Set R)
  calc
    Set.range M = Set.range (L ∘ J) := congrArg Set.range hML
    _ = Set.range L := hsurJ.range_comp L
    _ = {x : R | star x = -x} := hrL
    _ = _ := by
      ext x
      change star x = -x ↔ xᵀ = -x
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem det_mem_circle {n : ℕ} (a : UValue n) :
    (subgroupMatrixValValue (UValue n) a).det ∈ Metric.sphere (0 : ℂ) 1 := by
  let M := subgroupMatrixValValue (UValue n) a
  have h := congrArg Matrix.det ((MatrixModels.mem_isometrySubgroup a.val).mp a.property)
  change (Mᴴ * M).det = (1 : Mat[n, ℂ]).det at h
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  have hh : ‖M.det‖ ^ 2 = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] at h
    exact_mod_cast h
  rw [mem_sphere_zero_iff_norm]
  change ‖M.det‖ = 1
  nlinarith [norm_nonneg M.det]

private def unitaryDet (n : ℕ) : UValue n →* Circle where
  toFun a := ⟨_, det_mem_circle a⟩
  map_one' := Circle.ext (by simp)
  map_mul' a b := Circle.ext (by simp [Matrix.det_mul])

private def diagonalCircle {n : ℕ} (i : Fin n) (z : Circle) : UValue n := by
  let d (w : Circle) (j : Fin n) : ℂ := if j = i then (w : ℂ) else 1
  have hmul (w v : Circle) :
      Matrix.diagonal (d w) * Matrix.diagonal (d v) = Matrix.diagonal (d (w * v)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [d, hj]
  have hone : Matrix.diagonal (d 1) = 1 := by
    simp [d]
  let M : GLValue n ℂ :=
    ⟨Matrix.diagonal (d z), Matrix.diagonal (d z⁻¹),
      by rw [hmul, mul_inv_cancel, hone], by rw [hmul, inv_mul_cancel, hone]⟩
  refine ⟨M, (MatrixModels.mem_isometrySubgroup M).mpr ?_⟩
  change (Matrix.diagonal (d z))ᴴ * Matrix.diagonal (d z) = 1
  rw [Matrix.diagonal_conjTranspose]
  have hstar : star (d z) = d z⁻¹ := by
    funext j
    change star (d z j) = d z⁻¹ j
    by_cases hj : j = i
    · simp only [d, hj, ite_true, Complex.star_def, Circle.coe_inv_eq_conj]
    · simp [d, hj]
  rw [hstar, hmul, inv_mul_cancel, hone]

private theorem diagonalCircle_det {n : ℕ} (i : Fin n) (z : Circle) :
    unitaryDet n (diagonalCircle i z) = z := by
  apply Circle.ext
  change (Matrix.diagonal fun j : Fin n => if j = i then (z : ℂ) else 1).det = _
  rw [Matrix.det_diagonal, Fintype.prod_ite_eq']

attribute [local instance] finrank_real_complex_fact'

private theorem diagonalCircle_smooth {n : ℕ}
    [c : ChartedSpace (IsometryModel Mat[n, ℂ]) (UValue n)]
    (hc : IsSliceAtlas (E := Mat[n, ℂ]) (IsometryNormalModel Mat[n, ℂ])
      (UValue n : Set (GLValue n ℂ)) c)
    (i : Fin n) :
    ContMDiff (𝓡 1) 𝓘(ℝ, IsometryModel Mat[n, ℂ]) ∞ (diagonalCircle i) := by
  let R := Mat[n, ℂ]
  letI : T2Space Rˣ := (Units.isOpenEmbedding_val (R := R)).isEmbedding.t2Space
  letI : SecondCountableTopology Rˣ :=
    (Units.isOpenEmbedding_val (R := R)).isEmbedding.secondCountableTopology
  apply embeddedSubgroup_factor (UValue n) hc (fun z => (diagonalCircle i z).val)
    (fun z => (diagonalCircle i z).property)
  apply ContMDiff.of_comp_isOpenEmbedding (Units.isOpenEmbedding_val (R := R))
  let l : (Fin n → ℂ) →L[ℝ] R := (Matrix.diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  have hf : ContDiff ℝ ∞ (fun w : ℂ => fun j : Fin n => if j = i then w else 1) := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j = i
    · simp only [hj, ite_true]
      exact contDiff_id
    · simp [hj, contDiff_const]
  exact (l.contDiff.comp hf).contMDiff.comp contMDiff_coe_sphere

private theorem unitaryDet_surjective_mfderiv {n : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [ChartedSpace A (UValue n)] [IsManifold 𝓘(ℝ, A) ∞ (UValue n)]
    [LieGroup 𝓘(ℝ, A) ∞ (UValue n)]
    (hd : ContMDiff 𝓘(ℝ, A) (𝓡 1) ∞ (unitaryDet n))
    (s : Circle → UValue n) (hs : ContMDiff (𝓡 1) 𝓘(ℝ, A) ∞ s)
    (hr : ∀ z, unitaryDet n (s z) = z) :
    ∀ a : UValue n, Function.Surjective (mfderiv 𝓘(ℝ, A) (𝓡 1) (unitaryDet n) a) := by
  intro a
  let f := unitaryDet n
  let b := s (f a)
  let g : Circle → UValue n := fun z => a * b⁻¹ * s z
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, A) ∞ g := contMDiff_const.mul hs
  have hga : g (f a) = a := by simp [g, b, mul_assoc]
  have hfg : (f : UValue n → Circle) ∘ g = id := by
    funext z
    simp [g, b, hr, f]
  have hchain := mfderiv_comp (f a) (hd.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))
  change mfderiv (𝓡 1) (𝓡 1) (f ∘ g) (f a) =
    (mfderiv 𝓘(ℝ, A) (𝓡 1) f (g (f a))).comp (mfderiv (𝓡 1) 𝓘(ℝ, A) g (f a)) at hchain
  rw [hfg, mfderiv_id, hga] at hchain
  intro v
  exact ⟨mfderiv (𝓡 1) 𝓘(ℝ, A) g (f a) v,
    (congrArg (fun L => L v) hchain).symm⟩

theorem specialUnitaryGeometry : specialUnitaryGeometryType := by
  intro n hn R A B j
  letI : StarModule ℝ R := realStarModule ℂ R
  letI : T2Space (GLValue n ℂ) := (Units.isOpenEmbedding_val (R := R)).isEmbedding.t2Space
  letI : SecondCountableTopology (GLValue n ℂ) :=
    (Units.isOpenEmbedding_val (R := R)).isEmbedding.secondCountableTopology
  let H := UValue n
  let K := SUValue n
  let hle : K ≤ H := inf_le_left
  let i : Fin n := ⟨0, hn⟩
  let det := unitaryDet n
  let vH : H → R := subgroupMatrixValValue H
  obtain ⟨c, hc, hm, hi, hl, hr, D, hD⟩ := GeoEleven.IsometryMatrices.isometryMatricesGeometry n ℂ
  letI : ChartedSpace A H := c
  letI : IsManifold 𝓘(ℝ, A) ∞ H := hm
  letI : LieGroup 𝓘(ℝ, A) ∞ H := hl
  have hdetMat : ContMDiff 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ (Matrix.det : R → ℂ) :=
    (SpecialLinear.det_contDiff n ℂ).contMDiff
  have hdet : ContMDiff 𝓘(ℝ, A) (𝓡 1) ∞ det :=
    (hdetMat.comp hi.1.1).codRestrict_sphere det_mem_circle
  have hs : Function.Surjective det := fun z => ⟨diagonalCircle i z, diagonalCircle_det i z⟩
  have hsur := unitaryDet_surjective_mfderiv hdet (diagonalCircle i)
    (diagonalCircle_smooth hc i) (diagonalCircle_det i)
  have hlevel (a : H) : (a : GLValue n ℂ) ∈ K ↔ det a = 1 := by
    change (a.val ∈ H ∧ a.val ∈ SLValue n ℂ) ↔ det a = 1
    rw [and_iff_right a.property]
    refine (MatrixModels.mem_SL a.val).trans ?_
    exact Circle.coe_eq_one (x := det a)
  have hfiber : Set.range j = det ⁻¹' {1} := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact (hlevel (j x)).mp x.property
    · intro ha
      exact ⟨⟨a.val, (hlevel a).mpr ha⟩, rfl⟩
  have fiber := subgroupRegularFiber H K hle det 1 hdet hlevel hsur
    (Module.finrank ℝ A - 1) (by rw [finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)])
  dsimp only at fiber
  obtain ⟨d, hmK, hlK, hj, hk⟩ := fiber
  letI : ChartedSpace B K := d
  letI : IsManifold 𝓘(ℝ, B) ∞ K := hmK
  letI : LieGroup 𝓘(ℝ, B) ∞ K := hlK
  obtain ⟨hiK, hcomp⟩ := inclusion_range hle hi hj
  let coeCircle : Circle → ℂ := fun z => z
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ coeCircle := contMDiff_coe_sphere
  have hchain (v : TangentSpace 𝓘(ℝ, A) (1 : H)) :
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) coeCircle (det 1)
        (mfderiv 𝓘(ℝ, A) (𝓡 1) det 1 v) =
      Matrix.trace (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) vH 1 v : R) := by
    have hvH : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, R) ∞ vH := hi.1.1
    have h₁ := mfderiv_comp_apply (1 : H) (hcoe.mdifferentiableAt (by simp))
      (hdet.mdifferentiableAt (by simp)) v
    have h₂ := mfderiv_comp_apply (1 : H) (hdetMat.mdifferentiableAt (by simp))
      (hvH.mdifferentiableAt (by simp)) v
    have h := h₁.symm.trans h₂
    rw [mfderiv_eq_fderiv] at h
    have h₃ := SpecialLinear.det_fderiv n ℂ (1 : GLValue n ℂ)
      (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) vH 1 v)
    refine h.trans ?_
    change fderiv ℝ Matrix.det (1 : R) (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) vH 1 v) =
      Matrix.trace (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) vH 1 v : R)
    simpa [Specs.GeoEleven.SpecialLinear.detOnGL, matrixValValue] using h₃
  have hker (v : TangentSpace 𝓘(ℝ, A) (1 : H)) :
      mfderiv 𝓘(ℝ, A) (𝓡 1) det 1 v = 0 ↔
        Matrix.trace (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) vH 1 v : R) = 0 := by
    let C := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) coeCircle (det 1)
    have hCi : Function.Injective C := mfderiv_coe_sphere_injective (det 1)
    rw [← hchain v]
    change _ ↔ C _ = 0
    exact ⟨fun h => h ▸ C.map_zero, fun h => hCi (h.trans C.map_zero.symm)⟩
  refine ⟨c, d, hc, hm, hl, hmK, hlK, det, fun _ => rfl, hdet, hs, hsur, hfiber, hj, hiK,
    inclusion_lieEquiv hle hi hj D hD _ ?_⟩
  let L : A → R := fun w => mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) vH 1 w
  let J : B → A := fun v => mfderiv 𝓘(ℝ, B) 𝓘(ℝ, A) j 1 v
  have hrL : Set.range L = {x : R | star x = -x} := hr
  have hkJ : Set.range J = {w : A | mfderiv 𝓘(ℝ, A) (𝓡 1) det 1 w = 0} := hk 1
  let M : B → R := fun v => mfderiv 𝓘(ℝ, B) 𝓘(ℝ, R) (subgroupMatrixValValue K) 1 v
  have hML : M = L ∘ J := funext hcomp
  change Set.range M = (traceZeroSkewHermitian n : Set R)
  rw [hML]
  refine @Set.ext R _ _ (fun x => ?_)
  constructor
  · rintro ⟨v, hv⟩
    change L (J v) = x at hv
    subst x
    have hw := (Set.ext_iff.mp hkJ (J v)).mp ⟨v, rfl⟩
    exact ⟨(Set.ext_iff.mp hrL (L (J v))).mp ⟨J v, rfl⟩, (hker (J v)).mp hw⟩
  · intro hx
    change star x = -x ∧ Matrix.trace x = 0 at hx
    obtain ⟨w, hw⟩ := (Set.ext_iff.mp hrL x).mpr hx.1
    have htrace : Matrix.trace (L w) = 0 := hw.symm ▸ hx.2
    obtain ⟨v, hv⟩ := (Set.ext_iff.mp hkJ w).mpr ((hker w).mpr htrace)
    exact ⟨v, (congrArg L hv).trans hw⟩

end GeoEleven.SpecialIsometries
