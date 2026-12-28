import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DTransversality
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage

namespace JointTopology.DTransversality

open SmoothManifolds SmoothManifolds.MapData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.BoundaryData SmoothManifolds.SliceData SmoothManifolds.InteriorRankData
universe u v
open LinearMap

private theorem quotient_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) (Q : Submodule ℝ W) :
    Function.Surjective (Q.mkQ.comp L) ↔ range L ⊔ Q = ⊤ := by
  rw [← range_eq_top, range_comp, Submodule.map_mkQ_eq_top, sup_comm]

private theorem sum_chart {V W Z V' W' Z' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup V'] [Module ℝ V']
    [AddCommGroup W'] [Module ℝ W'] [AddCommGroup Z'] [Module ℝ Z']
    (E : V ≃ₗ[ℝ] V') (D : W ≃ₗ[ℝ] W') (H : Z ≃ₗ[ℝ] Z')
    (L : V →ₗ[ℝ] W) (I : Z →ₗ[ℝ] W) (J : V' →ₗ[ℝ] W') (K : Z' →ₗ[ℝ] W')
    (hL : ∀ v, D (L v) = J (E v)) (hI : ∀ z, D (I z) = K (H z)) :
    range L ⊔ range I = ⊤ ↔ range J ⊔ range K = ⊤ := by
  have a : D.toLinearMap.comp L = J.comp E.toLinearMap := LinearMap.ext hL
  have b : D.toLinearMap.comp I = K.comp H.toLinearMap := LinearMap.ext hI
  rw [← (Submodule.map_injective_of_injective (f := D.toLinearMap) D.injective).eq_iff,
    Submodule.map_sup, ← range_comp, ← range_comp, a, b, range_comp, range_comp,
    range_eq_top.mpr (show Function.Surjective E.toLinearMap from E.surjective),
    range_eq_top.mpr (show Function.Surjective H.toLinearMap from H.surjective),
    Submodule.map_top, Submodule.map_top, Submodule.map_top,
    range_eq_top.mpr (show Function.Surjective D.toLinearMap from D.surjective)]

private theorem normal_test {m n k : ℕ}
    (L : Euclidean m →ₗ[ℝ] Euclidean n) (I : Euclidean k →ₗ[ℝ] Euclidean n)
    (hi : Function.Injective I) :
    (range L ⊔ range I = ⊤ ↔
      Module.finrank ℝ (range ((range I).mkQ.comp L)) = n - k) ∧
    ∀ P : Euclidean n →ₗ[ℝ] Euclidean (n-k),
      Function.Surjective P → ker P = range I →
      (range L ⊔ range I = ⊤ ↔ Function.Surjective (P.comp L)) := by
  constructor
  · have dim : Module.finrank ℝ (Euclidean n ⧸ range I) = n - k := by
      rw [Submodule.finrank_quotient, finrank_range_of_inj hi]
      simp [Euclidean, ModelData.Euclidean]
    rw [← quotient_iff, ← range_eq_top, ← dim]
    exact ⟨fun h => by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩
  · intro P hp hk
    constructor
    · exact TransversePreimage.surjective_comp_of_transverse L I P hp
        (LinearMap.range_le_ker_iff.mp hk.ge)
    · intro hs
      apply top_unique
      intro y _
      obtain ⟨x, hx⟩ := hs (P y)
      refine Submodule.mem_sup.mpr ⟨L x, ⟨x,rfl⟩, y - L x, ?_, by abel⟩
      rw [← hk, mem_ker, map_sub, sub_eq_zero]
      exact hx.symm

theorem slice : DContracts.sliceType.{v} := by
  intro n k b c N _ T s R hT hR he p hp
  obtain ⟨_, d, hd, hpd, h⟩ := RegularLevels.embedded_boundaryless_slice
    T R Subtype.val hT hR he ⟨p,hp⟩
  exact ⟨d, hd, hpd, by simpa using h⟩

theorem definingSubmersion : DContracts.definingSubmersionType.{u,v} :=
  RegularLevels.local_defining_submersion

theorem submersionTest : DContracts.submersionTestType.{u,v} := by
  intro m n a b M N _ _ A T f hf x e d he hd hx hy
  have hf' := manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) hf
  refine ⟨(MapClasses.chart_invariants A T f hf' x e d he hd hx hy).2.2, ?_⟩
  intro h g hs
  obtain ⟨hle, form, _⟩ := InteriorConstantRank.interior_submersion ⊤ (by simp) A T f hf x h g hs
  exact ⟨hle, form⟩

theorem corestrict : DContracts.corestrictType.{u,v} := by
  intro m n k a b c M N _ _ A T s R g he
  constructor
  · intro hg
    exact manifoldContDiff_comp ⊤ _ _ _ R.smoothStructure.property.1.1 g Subtype.val hg he.1
  · intro hg
    exact TransversePreimage.smooth_factor_of_immersion A R T Subtype.val he.1 he.2.2.1 g
      (continuous_iff_continuousAt.mpr (fun p => tendsto_subtype_rng.mpr (hg p).1)) hg

set_option maxHeartbeats 600000 in
theorem chartTest : DContracts.chartTestType.{u,v} := by
  intro m n k a b c M N _ _ A T s R f hf he x h e d r he' hd hr hx hy hz J K
  have hf1 := manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) hf
  have hi1 := manifoldContDiff_of_le ⊤ 1 _ _ Subtype.val (by simp) he.1
  have inj : Function.Injective K := (MapClasses.chart_invariants R T Subtype.val hi1
    ⟨f x,h⟩ r d hr hd hz hy).2.1.mp (he.2.2.1 _)
  have test : IsTransverseAt A T R f x ↔ range J ⊔ range K = ⊤ := by
    constructor
    · intro ht
      obtain ⟨F,G,H,L,I,hL,hI,hs⟩ := ht h
      let := F.group
      let := F.module
      let := G.group
      let := G.module
      let := H.group
      let := H.module
      exact (sum_chart (F.coordinates e he' hx) (G.coordinates d hd hy)
        (H.coordinates r hr hz) L I J K (hL.2 e d he' hd hx hy)
        (hI.2 r d hr hd hz hy)).mp ((quotient_iff L (range I)).mp hs)
    · intro ht _
      have hA := MapClasses.smoothAtlas_contDiff_one A
      have hT := MapClasses.smoothAtlas_contDiff_one T
      have hR := MapClasses.smoothAtlas_contDiff_one R
      obtain ⟨F⟩ := FiniteRegularity.fiberModel_exists 1 (by rfl) _ hA x
      obtain ⟨G⟩ := FiniteRegularity.fiberModel_exists 1 (by rfl) _ hT (f x)
      obtain ⟨H⟩ := FiniteRegularity.fiberModel_exists 1 (by rfl) _ hR ⟨f x,h⟩
      let := F.group
      let := F.module
      let := G.group
      let := G.module
      let := H.group
      let := H.module
      obtain ⟨L,hL,_⟩ := FiniteRegularity.coordinateDifferential_exists 1 (by rfl)
        _ _ hA hT f hf1 x F G
      obtain ⟨I,hI,_⟩ := FiniteRegularity.coordinateDifferential_exists 1 (by rfl)
        _ _ hR hT Subtype.val hi1 ⟨f x,h⟩ H G
      refine ⟨F,G,H,L,I,⟨hf1 x,hL⟩,⟨hi1 _,hI⟩,(quotient_iff L (range I)).mpr ?_⟩
      exact (sum_chart (F.coordinates e he' hx) (G.coordinates d hd hy)
        (H.coordinates r hr hz) L I J K (hL e d he' hd hx hy)
        (hI r d hr hd hz hy)).mpr ht
  obtain ⟨rankTest, proj⟩ := normal_test J K inj
  exact ⟨test, test.trans rankTest, fun P hp hk => test.trans (proj P hp hk)⟩

theorem p104At : DContracts.p104AtType.{u} := by
  intro m n k a b c M N _ _ A T s R f hf he x
  by_cases h : f x ∈ s
  · obtain ⟨e, he', hx⟩ := A.smoothStructure.property.1.1 x
    obtain ⟨d, hd, hy⟩ := T.smoothStructure.property.1.1 (f x)
    obtain ⟨r, hr, hz⟩ := R.smoothStructure.property.1.1 ⟨f x,h⟩
    obtain ⟨E,hE⟩ := FiniteRegularity.exists_smooth_chart_coordinates A x e he' hx
    obtain ⟨D,hD⟩ := FiniteRegularity.exists_smooth_chart_coordinates T (f x) d hd hy
    obtain ⟨H,hH⟩ := FiniteRegularity.exists_smooth_chart_coordinates R ⟨f x,h⟩ r hr hz
    have test := (chartTest A T R f hf he x h e d r he' hd hr hx hy hz).1
    let J := (chartDerivative e d f x).toLinearMap
    let K := (chartDerivative r d Subtype.val ⟨f x,h⟩).toLinearMap
    have bridge (L : TangentData.TangentSpace A x →ₗ[ℝ] TangentData.TangentSpace T (f x))
        (I : TangentData.TangentSpace R ⟨f x,h⟩ →ₗ[ℝ] TangentData.TangentSpace T (f x))  (hL : DifferentialData.IsDifferential A T f x L)
        (hI : DifferentialData.IsDifferential R T Subtype.val ⟨f x,h⟩ I) :=
      sum_chart (V := TangentData.TangentSpace A x) (W := TangentData.TangentSpace T (f x))
        (Z := TangentData.TangentSpace R ⟨f x,h⟩) E D H L I J K
        (FiniteRegularity.smooth_jacobian_coordinateDerivative A T f hf x L hL
          e d he' hd hx hy E D hE hD)
        (FiniteRegularity.smooth_jacobian_coordinateDerivative R T Subtype.val he.1
          ⟨f x,h⟩ I hI r d hr hd hz hy H D hH hD)
    constructor
    · intro ht _ L I hL hI
      exact (bridge L I hL hI).mpr (test.mp ht)
    · intro ht
      obtain ⟨L,hL,_⟩ := differential_exists A T f hf x
      obtain ⟨I,hI,_⟩ := differential_exists R T Subtype.val he.1 ⟨f x,h⟩
      exact test.mpr ((bridge L I hL hI).mp (ht h L I hL hI))
  · exact ⟨fun _ hx => (h hx).elim, fun _ hx => (h hx).elim⟩

theorem p104On : DContracts.p104OnType.{u} := by
  intro m n k a b c M N _ _ A T s R f hf he C
  exact forall_congr' fun x => forall_congr' fun _ => p104At A T R f hf he x

theorem p104 : DContracts.p104Type.{u} := by
  intro m n k a b c M N _ _ A T s R f hf he
  exact forall_congr' (p104At A T R f hf he)

theorem boundaryP104 : DContracts.boundaryP104Type.{u} := by
  intro m n k a b c M N _ _ A T s R f hf he
  have test (B : Manifold (m-1) .euclidean (boundary A)) (hB : IsNaturalBoundaryStructure A B) :=
    p104 B T R (fun q => f q.val)
      (manifoldContDiff_comp ⊤ _ _ _ A.smoothStructure.property.1.1 Subtype.val f hB.1 hf) he
  exact ⟨fun ht B hB => (test B hB).mp (fun q => ht q.val q.property B hB),
    fun ht x hx B hB => (test B hB).mpr (ht B hB) ⟨x,hx⟩⟩

theorem boundaryP104At : DContracts.boundaryP104AtType.{u} := by
  intro m n k a b c M N _ _ A T s R f hf he x
  exact forall_congr' fun hx => forall_congr' fun B => forall_congr' fun hB =>
    p104At B T R (fun q => f q.val)
      (manifoldContDiff_comp ⊤ _ _ _ A.smoothStructure.property.1.1 Subtype.val f hB.1 hf)
      he ⟨x,hx⟩

theorem boundaryP104On : DContracts.boundaryP104OnType.{u} := by
  intro m n k a b c M N _ _ A T s R f hf he C
  exact forall_congr' fun x => forall_congr' fun _ => boundaryP104At A T R f hf he x

end JointTopology.DTransversality
