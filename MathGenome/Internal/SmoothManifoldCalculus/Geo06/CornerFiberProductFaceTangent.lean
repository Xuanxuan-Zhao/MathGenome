import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerFiberProductFaceTangent
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Batteries.Tactic.OpenPrivate

namespace Geo06.CornerFiberProductFaceTangent

open Set Filter Module
open scoped Topology ContDiff
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerProductData
open _root_.SmoothManifolds.CornerProducts (product_atlas)
open _root_.SmoothManifolds.CornerOrientationData (faceInsertion)
open Specs.Geo06.CornerManifolds
open Specs.Geo06.CornerTransverseInverseImage
open Specs.Geo06.ResolvedCornerBoundary
open Specs.Geo06.CornerFiberProduct
open Specs.Geo06.CornerFiberProductFaceTangent

open private faceChart_at basic_mem_resolvedAtlas resolvedAtlas_isAtlas faceInsertion_chartDerivative
  faceInsertion_lineality chart_domain_open mem_chart_domain
  coordinate_derivative_comp ordinary_derivative_comp
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage
open private corner_comp product_projections_smooth from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProduct
open private projection_continuous from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary

universe u v w t

abbrev FaceChartAt : FaceChartAtType.{u} := @FaceChartAtValue.{u}
noncomputable abbrev pairedProjectionDerivative : pairedProjectionDerivativeType.{u,v,w} :=
  @Specs.Geo06.CornerFiberProductFaceTangent.pairedProjectionDerivative
noncomputable abbrev differenceDerivative : differenceDerivativeType.{u,v,w} :=
  @Specs.Geo06.CornerFiberProductFaceTangent.differenceDerivative
abbrev ProjectionExact := @Specs.Geo06.CornerFiberProductFaceTangent.ProjectionExact
abbrev HasFaceTangentComparison := @Specs.Geo06.CornerFiberProductFaceTangent.HasFaceTangentComparison

private theorem one_le_smooth : (1 : ℕ∞) ≤ ⊤ := le_top

theorem faceChartAt_exists : faceChartAt_existsType.{u} := by
  intro n X _ U x hU
  obtain ⟨c, hc, i, hi, e, hcount, hsource, hx, hcoord, hinv⟩ := faceChart_at x
  have hx' := hsource ▸ hx
  have he := basic_mem_resolvedAtlas (r := ⊤) hU ⟨c, hc, i, hi, hcount, hsource, hcoord⟩
  exact ⟨⟨⟨c, hc, hx'.2.1⟩, i, hi, ⟨e, he, hx⟩, hcount, hsource, hcoord, hinv⟩⟩

private theorem faceProjection_smooth {n : ℕ} {X : Type u} [TopologicalSpace X]
    {U : Set (CornerChart (n + 1) X)} (hU : IsCornerAtlas ⊤ U) :
    CornerMapContDiffIn ⊤ (resolvedAtlas ⊤ U) U (faceProjection U) :=
  Geo06.ResolvedCornerBoundary.face_projection_contDiff one_le_smooth hU

theorem FaceChartAt.derivative : Specs.Geo06.CornerFiberProductFaceTangent.FaceChartAt.derivativeType.{u} := by
  intro n X _ U x A
  rw [faceInsertion_chartDerivative A.bulk.val A.index A.face.val A.face.property.2
    A.bulk.property.2 A.inverse (projection_continuous U)]
  rfl

theorem FaceChartAt.lineality : Specs.Geo06.CornerFiberProductFaceTangent.FaceChartAt.linealityType.{u} := by
  intro n X _ U x A
  have h := A.inverse (A.face.val.2 x) (A.face.val.2.map_source A.face.property.2)
  rw [A.face.val.2.left_inv A.face.property.2] at h
  exact faceInsertion_lineality A.index A.constrained A.count h

private theorem faceChart_zero {n : ℕ} {X : Type u} [TopologicalSpace X]
    {U : Set (CornerChart (n + 1) X)} {x : ResolvedFaceSpace U}
    (A : FaceChartAt U x) : (A.bulk.val.2 x.1).val A.index = 0 := by
  have h := A.face.property.2
  rw [A.source] at h
  exact h.2.2.1

private theorem insertion_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (faceInsertion i) :=
  Fin.insertNth_right_injective (p := i) (α := fun _ => ℝ) 0

private theorem insertion_normal_zero {n : ℕ} (i : Fin (n + 1)) (v : Euclidean n) :
    faceInsertion i v i = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 v

private theorem insertion_of_normal_zero {n : ℕ} (i : Fin (n + 1)) (v : Euclidean (n + 1))
    (hv : v i = 0) : faceInsertion i (i.removeNth v) = v :=
  Fin.insertNth_eq_iff.mpr ⟨hv.symm, rfl⟩

private theorem exact_finrank {K V W : Type*}
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {I : K →ₗ[ℝ] V} {L : V →ₗ[ℝ] W} (h : ProjectionExact I L) :
    finrank ℝ W + finrank ℝ K = finrank ℝ V := by
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h.2.2, finrank_top, ← h.2.1,
    LinearMap.finrank_range_of_inj h.1] at hr
  exact hr

private theorem compare_exact_sequences {p q r : ℕ} {F V : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup V] [Module ℝ V]
    (I : Euclidean (q + 1) →ₗ[ℝ] V) (G : Euclidean r →ₗ[ℝ] F)
    (L : V →ₗ[ℝ] Euclidean p) (L_F : F →ₗ[ℝ] Euclidean p)
    (D : F →ₗ[ℝ] V) (J : Euclidean r →ₗ[ℝ] Euclidean q)
    (j : Fin (q + 1)) (normal : V →ₗ[ℝ] ℝ)
    (hI : ProjectionExact I L) (hG : ProjectionExact G L_F)
    (hD : Function.Injective D) (hface : ∀ y, normal y = 0 → y ∈ LinearMap.range D)
    (hcomm : I.comp ((faceInsertion j).comp J) = D.comp G)
    (hquot : L_F = L.comp D) (hdim : r = q)
    (hinward : 0 ≤ normal (I (Pi.single j 1))) :
    HasFaceTangentComparison I G L L_F D J j normal := by
  have hsquare (v : Euclidean r) : I (faceInsertion j (J v)) = D (G v) :=
    DFunLike.congr_fun hcomm v
  have hinj : Function.Injective J := by
    intro v w hvw
    exact hG.1 (hD ((hsquare v).symm.trans ((congrArg (I ∘ faceInsertion j) hvw).trans
      (hsquare w))))
  let J' := LinearEquiv.ofInjectiveOfFinrankEq J hinj (by simp [hdim])
  have hsurj : Function.Surjective J := by
    rw [← LinearEquiv.coe_ofInjectiveOfFinrankEq J hinj (by simp [hdim])]
    exact J'.surjective
  obtain ⟨s, hs⟩ := L_F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hG.2.2)
  refine ⟨hcomm, hquot, hdim, ⟨hinj, hsurj⟩, ⟨s, hs, ?_⟩, ?_⟩
  · rw [← LinearMap.comp_assoc, ← hquot]
    exact hs
  let u : Euclidean (q + 1) := Pi.single j 1
  have hu : u j = 1 := Pi.single_eq_same j 1
  have hpos : 0 < normal (I u) := by
    refine lt_of_le_of_ne hinward (Ne.symm ?_)
    intro hzero
    obtain ⟨y, hy⟩ := hface (I u) hzero
    have hIy : I u ∈ LinearMap.ker L := by
      rw [← hI.2.1]
      exact ⟨u, rfl⟩
    have hyker : y ∈ LinearMap.ker L_F := by
      change L_F y = 0
      rw [hquot, LinearMap.comp_apply, hy]
      exact hIy
    rw [← hG.2.1] at hyker
    obtain ⟨v, hv⟩ := hyker
    have huv : faceInsertion j (J v) = u := hI.1 ((hsquare v).trans ((congrArg D hv).trans hy))
    have h := congrFun huv j
    rw [insertion_normal_zero, hu] at h
    exact zero_ne_one h
  refine ⟨-u, ?_, ?_⟩
  · change -(u j) < 0
    rw [hu]
    norm_num
  · simpa only [map_neg, neg_lt_zero] using hpos

private theorem corner_chain
    {a b c : ℕ} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Set (CornerChart a X)} {V : Set (CornerChart b Y)} {W : Set (CornerChart c Z)}
    {f : X → Y} {g : Y → Z}
    (hf : CornerMapContDiffIn ⊤ U V f) (hg : CornerMapContDiffIn ⊤ V W g)
    {x : X} (e : CornerChartAt U x) (d : CornerChartAt V (f x))
    (k : CornerChartAt W (g (f x))) :
    (cornerChartDerivative e.val k.val (g ∘ f) x).toLinearMap =
      (cornerChartDerivative d.val k.val g (f x)).toLinearMap.comp
        (cornerChartDerivative e.val d.val f x).toLinearMap :=
  congrArg ContinuousLinearMap.toLinearMap
    (coordinate_derivative_comp one_le_smooth e.val d.val k.val.2.source k.val.2.open_source
      (fun p => (k.val.2 p).val) hf.1 hg.1
      (hf.2 _ e.property.1 _ d.property.1) (hg.2 _ d.property.1 _ k.property.1)
      e.property.2 d.property.2 k.property.2)

private theorem product_subset_projections
    {m n q : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : Set (CornerChart m M)} {T : Set (CornerChart n N)}
    (hS : IsCornerAtlas ⊤ S) (hT : IsCornerAtlas ⊤ T)
    {C : ProductCoordinateFamily m n} {f : M → P} {g : N → P}
    (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S T))
      (fiberProduct f g) q) :
    CornerMapContDiffIn ⊤ E.manifold.atlas S (fun z => z.val.1) ∧
    CornerMapContDiffIn ⊤ E.manifold.atlas T (fun z => z.val.2) := by
  have hA := (Geo06.CornerManifolds.maximalExtensionAt_isMaximal (product_atlas C S T hS hT)).1.1
  obtain ⟨hπ₁, hπ₂⟩ := product_projections_smooth hS hT C
  exact ⟨corner_comp hA E.inclusion hπ₁, corner_comp hA E.inclusion hπ₂⟩

private theorem projection_chain
    {r q k : ℕ} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {U : Set (CornerChart r X)} {V : Set (CornerChart (q + 1) Y)} {W : Set (CornerChart k Z)}
    (hV : IsCornerAtlas ⊤ V)
    {H : X → ResolvedFaceSpace V} {π : Y → Z}
    (hH : CornerMapContDiffIn ⊤ U (resolvedAtlas ⊤ V) H)
    (hπ : CornerMapContDiffIn ⊤ V W π)
    {x : X} (e : CornerChartAt U x) (B : FaceChartAt V (H x))
    (a : CornerChartAt W (π (H x).1)) :
    (cornerChartDerivative e.val a.val (π ∘ (faceProjection V ∘ H)) x).toLinearMap =
      (cornerChartDerivative B.bulk.val a.val π (H x).1).toLinearMap.comp
        ((faceInsertion B.index).comp (cornerChartDerivative e.val B.face.val H x).toLinearMap) := by
  have hp := faceProjection_smooth hV
  have hPH := corner_comp (resolvedAtlas_isAtlas hV) hH hp
  rw [corner_chain hPH hπ e B.bulk a, corner_chain hH hp e B.face B.bulk,
    FaceChartAt.derivative B]
  rfl

private theorem corner_derivative_maps_cone
    {n m : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set (CornerChart n X)} {V : Set (CornerChart m Y)} {f : X → Y}
    (hf : CornerMapContDiffIn ⊤ U V f) {x : X}
    (e : CornerChartAt U x) (b : CornerChartAt V (f x)) :
    MapsTo (cornerChartDerivative e.val b.val f x) (modelCone (e.val.2 x))
      (modelCone (b.val.2 (f x))) := by
  let s := cornerDomain e.val b.val.2.source f
  have hs : IsOpen s := chart_domain_open e.val b.val.2.open_source hf.1
  have hx : e.val.2 x ∈ s := mem_chart_domain e.val e.property.2 b.property.2
  obtain ⟨U', hU', hxU, F, hF, hEq⟩ := hf.2 _ e.property.1 _ b.property.1 ⟨_, hx⟩
  change (e.val.2 x).val ∈ U' at hxU
  change ∀ y : s, y.val.val ∈ U' → F y.val.val = (b.val.2 (f (e.val.2.symm y.val))).val at hEq
  have hD : DifferentiableAt ℝ F (e.val.2 x).val :=
    (hF.contDiffAt (hU'.mem_nhds hxU)).differentiableAt (by simp)
  intro v hv
  rw [cornerChartDerivative, Geo06.CornerManifolds.orthantDerivative_eq_fderiv
    hs hx hU' hxU hD (fun y hy => hEq ⟨y, hy⟩)]
  obtain ⟨a, ha0, _, ha, hstay⟩ :=
    (Geo06.CornerDepth.model_velocity_cone s hs (e.val.2 x) hx v).2.mpr hv
  apply (Geo06.CornerDepth.model_velocity_cone univ isOpen_univ (b.val.2 (f x))
    (mem_univ _) _).1.mp
  have hda : HasFDerivAt F (fderiv ℝ F (e.val.2 x).val) (a 0) := by
    rw [ha0]
    exact hD.hasFDerivAt
  refine ⟨F ∘ a, ?_, (hda.comp_hasDerivAt 0 ha).hasDerivWithinAt, ?_⟩
  · rw [Function.comp_apply, ha0, hEq ⟨e.val.2 x, hx⟩ hxU, e.val.2.left_inv e.property.2]
  · have haU : ∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ U' :=
      ha.continuousAt.eventually (by rw [ha0]; exact hU'.mem_nhds hxU)
    filter_upwards [hstay, haU.filter_mono nhdsWithin_le_nhds] with t ht htU
    obtain ⟨y, hy, hyEq⟩ := ht
    refine ⟨b.val.2 (f (e.val.2.symm y)), mem_univ _, ?_⟩
    rw [Function.comp_apply, ← hyEq]
    exact (hEq ⟨y, hy⟩ (by change y.val ∈ U'; rwa [hyEq])).symm

private theorem inward_single {n : ℕ} {k : Fin (n + 2)} (x : Orthant (n + 1) k)
    (i : Fin (n + 1)) : Pi.single i 1 ∈ modelCone x := by
  classical
  intro j _ _
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

theorem left_face_tangent : left_face_tangentType.{u,v,w} := by
  intro m n p q r M N P _ _ _ S T R f g hf hg C C_F E E_F H hH hbase
    z A B b e d hd hdz I G L L_F D J hI hG
  have hS := S.maximal.1
  have hT := T.maximal.1
  have hE := E.manifold.maximal.1
  have hSF := resolvedAtlas_isAtlas hS
  have hp := faceProjection_smooth hS
  obtain ⟨hπ₁, hπ₂⟩ := product_subset_projections hS hT E
  obtain ⟨hπF₁, hπF₂⟩ := product_subset_projections hSF hT E_F
  have hsel : (H z).1.val.1 = faceProjection S.atlas z.val.1 :=
    congrArg Prod.fst (hbase z)
  have hother : (H z).1.val.2 = z.val.2 :=
    congrArg Prod.snd (hbase z)
  let aQ : CornerChartAt S.atlas (H z).1.val.1 :=
    ⟨A.bulk.val, A.bulk.property.1, by rw [hsel]; exact A.bulk.property.2⟩
  let bQ : CornerChartAt T.atlas (H z).1.val.2 :=
    ⟨b.val, b.property.1, by rw [hother]; exact b.property.2⟩
  have hπsel := projection_chain hE hH hπ₁ e B aQ
  have hπother := projection_chain hE hH hπ₂ e B bQ
  have hπFsel := corner_chain hπF₁ hp e A.face A.bulk
  rw [FaceChartAt.derivative A] at hπFsel
  have hselComp : ((fun x : fiberProduct f g => x.val.1) ∘ (faceProjection E.manifold.atlas ∘ H)) =
      faceProjection S.atlas ∘ (fun x => x.val.1) :=
    funext fun x => congrArg Prod.fst (hbase x)
  have hotherComp : ((fun x : fiberProduct f g => x.val.2) ∘ (faceProjection E.manifold.atlas ∘ H)) =
      (fun x => x.val.2) :=
    funext fun x => congrArg Prod.snd (hbase x)
  rw [hselComp] at hπsel
  rw [hotherComp] at hπother
  have hcomm : I.comp ((faceInsertion B.index).comp J) = D.comp G := by
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · exact (DFunLike.congr_fun hπsel u).symm.trans (DFunLike.congr_fun hπFsel u)
    · exact (DFunLike.congr_fun hπother u).symm
  have htarget : f (faceProjection S.atlas z.val.1) ∈ d.source := by
    rw [← hsel]
    exact hdz
  have hselDiff := congrArg ContinuousLinearMap.toLinearMap
    (ordinary_derivative_comp one_le_smooth A.face.val A.bulk.val d hp.1 hf.1
      (hp.2 _ A.face.property.1 _ A.bulk.property.1) (hf.2 _ A.bulk.property.1 _ hd)
      A.face.property.2 A.bulk.property.2 htarget)
  change (ordinaryChartDerivative A.face.val d (f ∘ faceProjection S.atlas)
      z.val.1).toLinearMap =
    (ordinaryChartDerivative A.bulk.val d f (faceProjection S.atlas
      z.val.1)).toLinearMap.comp
        (cornerChartDerivative A.face.val A.bulk.val (faceProjection S.atlas)
          z.val.1).toLinearMap at hselDiff
  rw [FaceChartAt.derivative A] at hselDiff
  have hquot : L_F = L.comp D := by
    apply LinearMap.ext
    intro u
    simp only [L_F, L, D, Specs.Geo06.CornerFiberProductFaceTangent.differenceDerivative,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.prodMap_apply, LinearMap.id_apply]
    rw [hsel, hother, hselDiff]
    rfl
  have hdim : r = q := by
    have hbulk := exact_finrank hI
    have hbranch := exact_finrank hG
    simp [Euclidean, Module.finrank_prod] at hbulk hbranch
    omega
  have hD : Function.Injective D := by
    intro u v huv
    have h₁ := congrArg Prod.fst huv
    have h₂ := congrArg Prod.snd huv
    exact Prod.ext (insertion_injective A.index h₁) h₂
  let normal : (Euclidean (m + 1) × Euclidean n) →ₗ[ℝ] ℝ :=
    (LinearMap.proj A.index).comp (LinearMap.fst ℝ _ _)
  have hinward : 0 ≤ normal (I (Pi.single B.index 1)) := by
    have hin := corner_derivative_maps_cone hπ₁ B.bulk aQ
      (inward_single (B.bulk.val.2 (H z).1) B.index)
    have hz₀ : (A.bulk.val.2 (H z).1.val.1).val A.index = 0 := by
      rw [hsel]
      exact faceChart_zero A
    exact hin A.index A.constrained hz₀
  apply compare_exact_sequences I G L L_F D J B.index normal hI hG hD ?_ hcomm hquot hdim hinward
  intro y hy
  exact ⟨(A.index.removeNth y.1, y.2), Prod.ext (insertion_of_normal_zero A.index y.1 hy) rfl⟩

theorem right_face_tangent : right_face_tangentType.{u,v,w} := by
  intro m n p q r M N P _ _ _ S T R f g hf hg C C_F E E_F H hH hbase
    z A B b e d hd hdz I G L L_F D J hI hG
  have hS := S.maximal.1
  have hT := T.maximal.1
  have hE := E.manifold.maximal.1
  have hSF := resolvedAtlas_isAtlas hT
  have hp := faceProjection_smooth hT
  obtain ⟨hπ₁, hπ₂⟩ := product_subset_projections hS hT E
  obtain ⟨hπF₁, hπF₂⟩ := product_subset_projections hS hSF E_F
  have hsel : (H z).1.val.2 = faceProjection T.atlas z.val.2 :=
    congrArg Prod.snd (hbase z)
  have hother : (H z).1.val.1 = z.val.1 :=
    congrArg Prod.fst (hbase z)
  let aQ : CornerChartAt T.atlas (H z).1.val.2 :=
    ⟨A.bulk.val, A.bulk.property.1, by rw [hsel]; exact A.bulk.property.2⟩
  let bQ : CornerChartAt S.atlas (H z).1.val.1 :=
    ⟨b.val, b.property.1, by rw [hother]; exact b.property.2⟩
  have hπsel := projection_chain hE hH hπ₂ e B aQ
  have hπother := projection_chain hE hH hπ₁ e B bQ
  have hπFsel := corner_chain hπF₂ hp e A.face A.bulk
  rw [FaceChartAt.derivative A] at hπFsel
  have hselComp : ((fun x : fiberProduct f g => x.val.2) ∘ (faceProjection E.manifold.atlas ∘ H)) =
      faceProjection T.atlas ∘ (fun x => x.val.2) :=
    funext fun x => congrArg Prod.snd (hbase x)
  have hotherComp : ((fun x : fiberProduct f g => x.val.1) ∘ (faceProjection E.manifold.atlas ∘ H)) =
      (fun x => x.val.1) :=
    funext fun x => congrArg Prod.fst (hbase x)
  rw [hselComp] at hπsel
  rw [hotherComp] at hπother
  have hcomm : I.comp ((faceInsertion B.index).comp J) = D.comp G := by
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · exact (DFunLike.congr_fun hπother u).symm
    · exact (DFunLike.congr_fun hπsel u).symm.trans (DFunLike.congr_fun hπFsel u)
  have htarget : g (faceProjection T.atlas z.val.2) ∈ d.source := by
    rw [← hsel]
    exact (H z).1.property ▸ hdz
  have hselDiff := congrArg ContinuousLinearMap.toLinearMap
    (ordinary_derivative_comp one_le_smooth A.face.val A.bulk.val d hp.1 hg.1
      (hp.2 _ A.face.property.1 _ A.bulk.property.1) (hg.2 _ A.bulk.property.1 _ hd)
      A.face.property.2 A.bulk.property.2 htarget)
  change (ordinaryChartDerivative A.face.val d (g ∘ faceProjection T.atlas)
      z.val.2).toLinearMap =
    (ordinaryChartDerivative A.bulk.val d g (faceProjection T.atlas
      z.val.2)).toLinearMap.comp
        (cornerChartDerivative A.face.val A.bulk.val (faceProjection T.atlas)
          z.val.2).toLinearMap at hselDiff
  rw [FaceChartAt.derivative A] at hselDiff
  have hquot : L_F = L.comp D := by
    apply LinearMap.ext
    intro u
    simp only [L_F, L, D, Specs.Geo06.CornerFiberProductFaceTangent.differenceDerivative,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.prodMap_apply, LinearMap.id_apply]
    rw [hsel, hother, hselDiff]
    rfl
  have hdim : r = q := by
    have hbulk := exact_finrank hI
    have hbranch := exact_finrank hG
    simp [Euclidean, Module.finrank_prod] at hbulk hbranch
    omega
  have hD : Function.Injective D := by
    intro u v huv
    have h₁ := congrArg Prod.fst huv
    have h₂ := congrArg Prod.snd huv
    exact Prod.ext h₁ (insertion_injective A.index h₂)
  let normal : (Euclidean m × Euclidean (n + 1)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj A.index).comp (LinearMap.snd ℝ _ _)
  have hinward : 0 ≤ normal (I (Pi.single B.index 1)) := by
    have hin := corner_derivative_maps_cone hπ₂ B.bulk aQ
      (inward_single (B.bulk.val.2 (H z).1) B.index)
    have hz₀ : (A.bulk.val.2 (H z).1.val.2).val A.index = 0 := by
      rw [hsel]
      exact faceChart_zero A
    exact hin A.index A.constrained hz₀
  apply compare_exact_sequences I G L L_F D J B.index normal hI hG hD ?_ hcomm hquot hdim hinward
  intro y hy
  exact ⟨(y.1, A.index.removeNth y.2), Prod.ext rfl (insertion_of_normal_zero A.index y.2 hy)⟩

end Geo06.CornerFiberProductFaceTangent
