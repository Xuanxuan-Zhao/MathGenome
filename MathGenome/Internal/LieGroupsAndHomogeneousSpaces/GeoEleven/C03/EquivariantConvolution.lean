import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.EquivariantConvolution
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.RealCoefficientKernels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.AutomaticSmoothness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.SmoothParameterIntegral
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.IsometryMatrices
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Filter MeasureTheory Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace GeoEleven.C03.EquivariantConvolution

open Specs.GeoEleven.C03.EquivariantConvolution
open Specs.GeoEleven.IsometryMatrices (IsometryModel UnitaryGeometry)
open Specs.GeoEleven.MatrixModels (isometrySubgroupValue)
open AN06.Groups.Haar (compactHaar)
open GeoEleven.C06.HaarProbability

noncomputable section

private theorem ambientSmooth_comp_to_normed
    {A E F H K X M : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace H X] [ChartedSpace K M]
    {I : ModelWithCorners ℝ A H} {J : ModelWithCorners ℝ E K}
    {f : X → M} {i : M → F}
    (hf : AmbientSmooth I J f) (hi : AmbientSmooth J 𝓘(ℝ, F) i) :
    AmbientSmooth I 𝓘(ℝ, F) (i ∘ f) := by
  refine ⟨((continuousOn_univ.mp hi.1).comp (continuousOn_univ.mp hf.1)).continuousOn,
    fun x _ => ?_⟩
  let e := extChartAt I x
  let d := extChartAt J (f x)
  have hx : e x ∈ e.target := mem_extChartAt_target x
  have hfx : f (e.symm (e x)) = f x := by rw [e.left_inv (mem_extChartAt_source x)]
  obtain ⟨U, u, hU, hxU, hu, heu, hux⟩ := hf.2 x (mem_univ _)
  have hi' := hi.2 (f x) (mem_univ _)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ,
    inter_univ, PartialEquiv.refl_coe, Function.id_comp] at hi'
  obtain ⟨W, w, hW, hxW, hw, hew, hwx⟩ := hi'
  have hg : ContinuousWithinAt (f ∘ e.symm) e.target (e x) :=
    (continuousOn_univ.mp hf.1).continuousAt.comp_continuousWithinAt
      ((continuousOn_extChartAt_symm x) _ hx)
  have hS : e.target ∩ (f ∘ e.symm) ⁻¹' d.source ∈ 𝓝[e.target] (e x) :=
    inter_mem self_mem_nhdsWithin
      (hg.preimage_mem_nhdsWithin (by
        rw [Function.comp_apply, hfx]
        exact (isOpen_extChartAt_source (I := J) (f x)).mem_nhds (mem_extChartAt_source (f x))))
  obtain ⟨T, hT, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
  obtain ⟨S, hST, hS, hxS⟩ := mem_nhds_iff.mp hT
  have huW : u (e x) ∈ W := by
    change u (e x) = d (f (e.symm (e x))) at hux
    rw [hux, hfx]
    exact hxW
  let N := (U ∩ u ⁻¹' W) ∩ S
  have hN : IsOpen N := (hu.continuousOn.isOpen_inter_preimage hU hW).inter hS
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ,
    inter_univ, PartialEquiv.refl_coe, Function.id_comp]
  refine ⟨N, w ∘ u, hN, ⟨⟨hxU, huW⟩, hxS⟩,
    hw.comp (hu.mono (fun _ ht => ht.1.1)) (fun _ ht => ht.1.2), ?_, ?_⟩
  · intro t ht
    have ht' := hsub ⟨hST ht.2.2, ht.1⟩
    have h := heu (show t ∈ _ ∩ U by exact ⟨⟨ht.1, ⟨trivial, ht'.2⟩⟩, ht.2.1.1⟩)
    change u t = d (f (e.symm t)) at h
    change w (u t) = i (f (e.symm t))
    calc
      w (u t) = i (d.symm (u t)) := hew ⟨h.symm ▸ d.map_source ht'.2, ht.2.1.2⟩
      _ = i (f (e.symm t)) := congrArg i (congrArg d.symm h |>.trans (d.left_inv ht'.2))
  · change w (u (e x)) = i (f (e.symm (e x)))
    change u (e x) = d (f (e.symm (e x))) at hux
    rw [hux, hfx]
    exact hwx.trans (congrArg i (d.left_inv (mem_extChartAt_source (f x))))

private theorem ambientSmooth_sum_linear
    {E H M F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ E H} {n : ℕ} {f : Fin n → M → F}
    (hf : ∀ j, AmbientSmooth J 𝓘(ℝ, F) (f j)) (lift : Fin n → F →L[ℝ] V) :
    AmbientSmooth J 𝓘(ℝ, V) (fun x => ∑ j, lift j (f j x)) := by
  refine ⟨(continuous_finsetSum _ fun j _ =>
    (lift j).continuous.comp (continuousOn_univ.mp (hf j).1)).continuousOn, fun x _ => ?_⟩
  have h (j : Fin n) := (hf j).2 x (mem_univ _)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, preimage_univ,
    inter_univ, PartialEquiv.refl_coe, Function.id_comp] at h ⊢
  choose U g hU hxU hg heq hxg using h
  let W := ⋂ j, U j
  have hmem : extChartAt J x x ∈ W := mem_iInter.mpr hxU
  refine ⟨W, fun t => ∑ j, lift j (g j t), isOpen_iInter_of_finite hU, hmem,
    (by
      have sumSmooth := ContDiffOn.sum (s := Finset.univ) (f := fun j t => lift j (g j t))
        (fun j _ => (lift j).contDiff.contDiffOn.comp
          ((hg j).mono (iInter_subset U j)) (mapsTo_univ _ _))
      simpa only [Finset.sum_apply] using sumSmooth), ?_, ?_⟩
  · intro t ht
    exact Finset.sum_congr rfl fun j _ => congrArg (lift j) (heq j ⟨ht.1, mem_iInter.mp ht.2 j⟩)
  · exact Finset.sum_congr rfl fun j _ => congrArg (lift j) (hxg j)

section Translation

variable {G F : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F]

private def leftTranslate (a : G) (f : C(G, F)) : C(G, F) :=
  ⟨fun g => f (a⁻¹ * g), f.continuous.comp (continuous_const.mul continuous_id)⟩

private def leftRepresentation (V : Submodule ℝ C(G, F))
    (hV : ∀ a f, f ∈ V → leftTranslate a f ∈ V) : G →* (V ≃ₗ[ℝ] V) where
  toFun a :=
    { toFun := fun f => ⟨leftTranslate a f, hV a f f.property⟩
      invFun := fun f => ⟨leftTranslate a⁻¹ f, hV a⁻¹ f f.property⟩
      left_inv := fun f => Subtype.ext (ContinuousMap.ext fun g => by
        change f.1 (a⁻¹ * ((a⁻¹)⁻¹ * g)) = f.1 g
        simp [← mul_assoc])
      right_inv := fun f => Subtype.ext (ContinuousMap.ext fun g => by
        change f.1 ((a⁻¹)⁻¹ * (a⁻¹ * g)) = f.1 g
        simp [← mul_assoc])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearEquiv.ext fun f => Subtype.ext (ContinuousMap.ext fun g => by
    change f.1 ((1 : G)⁻¹ * g) = f.1 g
    simp)
  map_mul' a b := LinearEquiv.ext fun f => Subtype.ext (ContinuousMap.ext fun g => by
    change f.1 ((a * b)⁻¹ * g) = f.1 (b⁻¹ * (a⁻¹ * g))
    simp [mul_assoc])

private theorem leftRepresentation_continuous [T2Space G] (V : Submodule ℝ C(G, F))
    (hV : ∀ a f, f ∈ V → leftTranslate a f ∈ V) :
    Continuous (fun q : G × V => leftRepresentation V hV q.1 q.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (G × V) × G => (q.1.2 : C(G, F)) (q.1.1⁻¹ * q.2))
  fun_prop

end Translation

section Pairing

variable {G F : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem integrable_inner (f h : C(G, F)) :
    Integrable (fun g => inner ℝ (f g) (h g)) (compactHaar G) :=
  (f.continuous.inner h.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def haarPairing (V : Submodule ℝ C(G, F)) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun f h : V => ∫ g, inner ℝ (f.1 g) (h.1 g) ∂compactHaar G)
    (fun f h k => by
      simpa only [Submodule.coe_add, ContinuousMap.add_apply, inner_add_left] using
        integral_add (integrable_inner f.1 k.1) (integrable_inner h.1 k.1))
    (fun r f h => by simp [real_inner_smul_left, integral_const_mul])
    (fun f h k => by
      simpa only [Submodule.coe_add, ContinuousMap.add_apply, inner_add_right] using
        integral_add (integrable_inner f.1 h.1) (integrable_inner f.1 k.1))
    (fun r f h => by simp [real_inner_smul_right, integral_const_mul])

private theorem haarPairing_symm (V : Submodule ℝ C(G, F)) : (haarPairing V).IsSymm :=
  ⟨fun f h => integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)⟩

private theorem haarPairing_pos (V : Submodule ℝ C(G, F)) (f : V) (hf : f ≠ 0) :
    0 < haarPairing V f f := by
  obtain ⟨g, hg⟩ : ∃ g, f.1 g ≠ 0 := by
    by_contra! h
    exact hf (Subtype.ext (ContinuousMap.ext h))
  exact integral_pos_of_integrable_nonneg_nonzero (f.1.continuous.inner f.1.continuous)
    (integrable_inner f.1 f.1) (fun _ => real_inner_self_nonneg) (real_inner_self_pos.mpr hg).ne'

private theorem haarPairing_invariant (V : Submodule ℝ C(G, F))
    (hV : ∀ a f, f ∈ V → leftTranslate a f ∈ V) (a : G) (f h : V) :
    haarPairing V (leftRepresentation V hV a f) (leftRepresentation V hV a h) =
      haarPairing V f h :=
  (compactHaar_measurePreserving_mul_left G a⁻¹).integral_comp
    (Homeomorph.mulLeft a⁻¹).measurableEmbedding (fun g => inner ℝ (f.1 g) (h.1 g))

end Pairing

private theorem orthogonalBasis
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : G →* (V ≃ₗ[ℝ] V)) (B : LinearMap.BilinForm ℝ V)
    (hs : B.IsSymm) (hp : ∀ f ≠ 0, 0 < B f f) (hL : ∀ a f h, B (L a f) (L a h) = B f h) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ V),
      (∀ j k, B (b j) (b k) = if j = k then 1 else 0) ∧
      ∀ a, let m := LinearMap.toMatrixAlgEquiv b (L a).toLinearMap
           mᴴ * m = 1 := by
  letI C : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => hs.eq y x
      re_inner_nonneg := fun x => by
        change 0 ≤ B x x
        by_cases hx : x = 0
        · simp [hx]
        · exact (hp x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp [smul_eq_mul]
      definite := fun x hx => Classical.byContradiction fun h => (hp x h).ne' hx }
  letI := C.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let b := stdOrthonormalBasis ℝ V
  refine ⟨_, b.toBasis, ?_, ?_⟩
  · exact orthonormal_iff_ite.mp b.orthonormal
  · intro a m
    apply (MatrixModels.orthonormalMatrixToEnd_isometry_iff b m).mp
    have heq (x : V) : MatrixModels.orthonormalMatrixToEnd b m x = L a x := by
      change Matrix.toLinAlgEquiv b.toBasis m x = L a x
      simp [m]
    rw [isometry_iff_dist_eq]
    intro x y
    rw [heq, heq, dist_eq_norm, dist_eq_norm, ← map_sub,
      norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact congrArg Real.sqrt (hL a (x - y) (x - y))

set_option backward.isDefEq.respectTransparency false in
private theorem smoothOrthogonalCoordinates
    {A G V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [Group G]
    [ChartedSpace A G] [IsManifold 𝓘(ℝ, A) ∞ G] [LieGroup 𝓘(ℝ, A) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : G →* (V ≃ₗ[ℝ] V)) (B : LinearMap.BilinForm ℝ V)
    (hcont : Continuous (fun q : G × V => L q.1 q.2))
    (hB : B.IsSymm) (hpos : ∀ f ≠ 0, 0 < B f f)
    (hinv : ∀ a f h, B (L a f) (L a h) = B f h) :
    HasSmoothOrthogonalCoordinates (A := A) L B := by
  obtain ⟨n, b, hb, hm⟩ := orthogonalBasis L B hB hpos hinv
  let R := Matrix (Fin n) (Fin n) ℝ
  let O := isometrySubgroupValue n ℝ
  let m : G →* R :=
    { toFun := fun a => LinearMap.toMatrixAlgEquiv b (L a).toLinearMap
      map_one' := by rw [map_one]; exact map_one (LinearMap.toMatrixAlgEquiv b)
      map_mul' a d := by
        rw [map_mul L]
        exact map_mul (LinearMap.toMatrixAlgEquiv b) _ _ }
  let σ : G →* O := m.toHomUnits.codRestrict O (fun a => (MatrixModels.mem_isometrySubgroup _).mpr (hm a))
  have hentry (a : G) (j k : Fin n) :
      ((σ a : Rˣ) : R) j k = b.repr (L a (b k)) j :=
    LinearMap.toMatrixAlgEquiv_apply _ _ _ _
  have hgeom : UnitaryGeometry R := GeoEleven.IsometryMatrices.isometryMatricesGeometry n ℝ
  obtain ⟨c, hc, hmc, hec, hgc, _⟩ := hgeom
  letI : ChartedSpace (IsometryModel R) O := c
  letI : IsManifold 𝓘(ℝ, IsometryModel R) ∞ O := hmc
  letI : LieGroup 𝓘(ℝ, IsometryModel R) ∞ O := hgc
  let : T2Space O := hec.2.t2Space
  let : SecondCountableTopology O := hec.2.secondCountableTopology
  have hσ : Continuous σ := by
    apply (MatrixModels.subgroupMatrixVal_isEmbedding O).continuous_iff.mpr
    apply continuous_matrix
    intro j k
    simp only [Function.comp_def]
    change Continuous (fun a => ((σ a : Rˣ) : R) j k)
    simp only [hentry]
    exact (b.coord j).toContinuousLinearMap.continuous.comp
      (hcont.comp (continuous_id.prodMk continuous_const))
  exact ⟨n, b, hb, c, hc, hmc, hgc, σ, continuousHomomorphism_smooth σ hσ, hentry⟩

section VectorSpace

variable {G F : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private def coordinate (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F)
    (j : Fin (Module.finrank ℝ F)) : C(G, F) →ₗ[ℝ] C(G, ℝ) where
  toFun f := ⟨fun g => b.coord j (f g), (b.coord j).toContinuousLinearMap.continuous.comp f.continuous⟩
  map_add' f h := ContinuousMap.ext fun g => (b.coord j).map_add (f g) (h g)
  map_smul' r f := ContinuousMap.ext fun g => (b.coord j).map_smul r (f g)

private def vectorSpace (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F)
    (D : Submodule ℝ C(G, ℝ)) : Submodule ℝ C(G, F) :=
  ⨅ j, D.comap (coordinate b j)

private theorem mem_vectorSpace (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F)
    (D : Submodule ℝ C(G, ℝ)) (f : C(G, F)) :
    f ∈ vectorSpace b D ↔ ∀ j, coordinate b j f ∈ D :=
  Submodule.mem_iInf _

private theorem vectorSpace_finite (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F)
    (D : Submodule ℝ C(G, ℝ)) [FiniteDimensional ℝ D] :
    FiniteDimensional ℝ (vectorSpace b D) := by
  let T : vectorSpace b D →ₗ[ℝ] (Fin (Module.finrank ℝ F) → D) :=
    { toFun := fun f j => ⟨coordinate b j f.1, (mem_vectorSpace b D f.1).mp f.2 j⟩
      map_add' := fun f h => funext fun j => Subtype.ext ((coordinate b j).map_add f.1 h.1)
      map_smul' := fun r f => funext fun j => Subtype.ext ((coordinate b j).map_smul r f.1) }
  apply FiniteDimensional.of_injective T
  intro f h heq
  apply Subtype.ext
  ext g
  apply b.repr.injective
  ext j
  exact congrArg (fun z : Fin (Module.finrank ℝ F) → D => (z j : C(G, ℝ)) g) heq

private def coefficientLift (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F)
    (D : Submodule ℝ C(G, ℝ)) (φ : D) : F →L[ℝ] vectorSpace b D :=
  (show F →ₗ[ℝ] vectorSpace b D from
    { toFun := fun v =>
        ⟨⟨fun g => φ.1 g • v, φ.1.continuous.smul continuous_const⟩,
          (mem_vectorSpace b D _).mpr fun j => by
            have h : coordinate b j
                  (⟨fun g => φ.1 g • v, φ.1.continuous.smul continuous_const⟩ : C(G, F)) =
                b.coord j v • φ.1 := by
              ext g
              change b.coord j (φ.1 g • v) = b.coord j v * φ.1 g
              rw [map_smul, smul_eq_mul, mul_comm]
            rw [h]
            exact D.smul_mem _ φ.2⟩
      map_add' v w := Subtype.ext (ContinuousMap.ext fun g => smul_add _ _ _)
      map_smul' r v := Subtype.ext (ContinuousMap.ext fun g => smul_comm _ _ _) }).toContinuousLinearMap

end VectorSpace

set_option maxHeartbeats 1000000 in
theorem equivariantConvolution : equivariantConvolutionType := by
  intro A G E H M F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J i p
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, A) ∞
  intro hs hp
  let μ := compactHaar G
  let f : G × M → F := fun q => i (q.1 • q.2)
  have hf : AmbientSmooth (𝓘(ℝ, A).prod J) 𝓘(ℝ, F) f := by
    rcases hs with ⟨ha, hi⟩ | ⟨hJ, hM, ha, hi⟩
    · exact ambientSmooth_comp_to_normed ha hi
    · letI : J.Boundaryless := hJ
      letI : IsManifold J ∞ M := hM
      let ha' := ha.contMDiff_smul
      exact ambientSmooth_of_contMDiff_boundaryless (𝓘(ℝ, A).prod J) (hi.comp ha')
  have hfc : Continuous f := continuousOn_univ.mp hf.1
  obtain ⟨D, hD, hDinv, _, n, φ, c, hexp⟩ := RealCoefficientKernels.finiteTranslationExpansion p hp
  let b := Module.finBasis ℝ F
  let V := vectorSpace (G := G) b D
  letI : FiniteDimensional ℝ V := vectorSpace_finite b D
  have hV (a : G) (u : C(G, F)) (hu : u ∈ V) : leftTranslate a u ∈ V :=
    (mem_vectorSpace b D _).mpr fun j =>
      hDinv a (coordinate b j u) ((mem_vectorSpace b D _).mp hu j)
  let L := leftRepresentation V hV
  have hL := leftRepresentation_continuous V hV
  let lift (j : Fin n) := coefficientLift b D (φ j)
  let d (j : Fin n) (x : M) : F := ∫ k, c j k⁻¹ • f (k, x) ∂μ
  have hd (j : Fin n) : AmbientSmooth J 𝓘(ℝ, F) (d j) :=
    (integral_ambientSmooth_and_chartDerivatives 𝓘(ℝ, A) J μ hf
      ((c j).continuous.comp continuous_inv)).1
  let K (x : M) : V := ∑ j, lift j (d j x)
  have hK : AmbientSmooth J 𝓘(ℝ, V) K := ambientSmooth_sum_linear hd lift
  let ev : V →L[ℝ] F := (ContinuousMap.evalCLM ℝ 1).comp V.subtypeL
  let B := haarPairing V
  have hb := haarPairing_symm V
  have hpos := haarPairing_pos V
  have hBi := haarPairing_invariant V hV
  have hchange (a : G) (q : G → F) :
      (∫ k, q (a * k) ∂μ) = ∫ k, q k ∂μ :=
    (compactHaar_measurePreserving_mul_left G a).integral_comp
      (Homeomorph.mulLeft a).measurableEmbedding q
  have hinverse (q : G → F) : (∫ k, q k⁻¹ ∂μ) = ∫ k, q k ∂μ :=
    (compactHaar_measurePreserving_inv G).integral_comp
      (Homeomorph.inv G).measurableEmbedding q
  have hK₂ (x : M) (g : G) : (K x : C(G, F)) g = ∫ k, p (g⁻¹ * k) • i (k⁻¹ • x) ∂μ := by
    letI : CompleteSpace F := FiniteDimensional.complete ℝ F
    let q (j : Fin n) (k : G) : F := c j k • i (k⁻¹ • x)
    have hq (j : Fin n) : Continuous (q j) :=
      (c j).continuous.smul (hfc.comp (continuous_inv.prodMk continuous_const))
    have hdi (j : Fin n) : d j x = ∫ k, q j k ∂μ := by
      simpa [d, f, q] using hinverse (q j)
    simp only [K, Submodule.coe_sum, ContinuousMap.sum_apply]
    change (∑ j, (φ j : C(G, ℝ)) g • d j x) = _
    simp_rw [hdi, ← integral_smul]
    rw [← integral_finsetSum Finset.univ (f := fun j k => (φ j : C(G, ℝ)) g • q j k)
      (fun j _ => ((hq j).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).smul _)]
    apply integral_congr_ae
    filter_upwards with k
    rw [hexp, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, ← smul_smul]
  have hK₁ (x : M) (g : G) : (K x : C(G, F)) g = ∫ h, p h • i ((g * h)⁻¹ • x) ∂μ := by
    rw [hK₂]
    simpa [← mul_assoc] using (hchange g (fun k => p (g⁻¹ * k) • i (k⁻¹ • x))).symm
  refine ⟨V, inferInstance, L, K, ev, B, fun _ _ _ => rfl, hL, hK, ?_, hK₁, hK₂,
    ?_, fun _ => rfl, ?_, fun _ _ => rfl, hb, hpos, hBi,
    smoothOrthogonalCoordinates L B hL hb hpos hBi⟩
  · exact contMDiffOn_univ.mp (ambientSmoothOn_contMDiffOn hK)
  · intro a x
    apply Subtype.ext
    ext g
    change (K (a • x) : C(G, F)) g = (K x : C(G, F)) (a⁻¹ * g)
    simp only [hK₁, smul_smul, mul_assoc, mul_inv_rev, inv_inv]
  · intro x
    change (K x : C(G, F)) 1 = ∫ h, p h • i (h⁻¹ • x) ∂μ
    simpa only [one_mul] using hK₁ x 1

end

end GeoEleven.C03.EquivariantConvolution
