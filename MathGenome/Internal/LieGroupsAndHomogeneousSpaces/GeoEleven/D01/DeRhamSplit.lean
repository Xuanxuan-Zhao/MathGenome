import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.DeRhamSplit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HolonomyTransportBridge
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HolonomyDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HopfRinow
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.DeRham
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductGeometry

open Set
open scoped ContDiff Manifold
open SmoothManifolds (differential differential_spec)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open P202.MetricData P202.CompletenessData P202.GeodesicData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Holonomy.GlobalProduct (GlobalIsometry)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open Specs.Geo0702.Holonomy.ProductGeometry (projections)
open Specs.GeoEleven.DeRhamSplit Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.GenomeMetrics

namespace GeoEleven.DeRhamSplit

noncomputable section

universe u

local notation "I" E => 𝓘(ℝ, E)

set_option maxHeartbeats 1500000

private theorem simplyConnected_of_retraction {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] (i : C(X, Y)) (r : C(Y, X))
    (hr : Function.LeftInverse r i) : SimplyConnectedSpace X := by
  have hs : Function.Surjective r := fun x => ⟨i x, hr x⟩
  refine simply_connected_iff_paths_homotopic'.mpr ⟨?_, ?_⟩
  · exact hs.pathConnectedSpace r.continuous
  · intro x y p q
    have h := (simply_connected_iff_paths_homotopic'.mp
      (inferInstance : SimplyConnectedSpace Y)).2 (p.map i.continuous) (q.map i.continuous)
    have hh := h.map r
    have hpath (z : Path x y) :
        (z.map i.continuous).map r.continuous =
          z.cast (hr x) (hr y) := by
      ext t
      exact hr (z t)
    rw [hpath p, hpath q] at hh
    exact hh.pathCast (hr x).symm (hr y).symm

private theorem complete_of_globalIsometry {X Y : Type u} [TopologicalSpace X]
    [t : TopologicalSpace Y] {k l : ℕ}
    {S : SmoothManifolds.AtlasData.SmoothManifold k .euclidean X} {T : SmoothManifolds.AtlasData.SmoothManifold l .euclidean Y}
    {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T}
    (e : X ≃ₜ Y) (he : GlobalIsometry g h e) (hc : LengthMetricComplete h) :
    LengthMetricComplete g := by
  obtain ⟨d, ht, hd, hcomplete⟩ := hc
  let dX : MetricSpace X := @MetricSpace.induced X Y e e.injective d
  refine ⟨dX, ?_, fun x y => (hd (e x) (e y)).trans (he.2.2 x y), ?_⟩
  · change TopologicalSpace.induced e d.toUniformSpace.toTopologicalSpace = _
    rw [ht]
    exact e.isInducing.eq_induced.symm
  · letI := d
    letI := dX
    letI : CompleteSpace Y := hcomplete
    exact (show X ≃ᵢ Y from ⟨e.toEquiv, fun _ _ => rfl⟩).completeSpace

/-- Project global geodesics with initial velocity lifted from either factor. -/
private theorem complete_factors {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y] {k l : ℕ}
    {S : SmoothManifolds.AtlasData.SmoothManifold k .euclidean X} {T : SmoothManifolds.AtlasData.SmoothManifold l .euclidean Y}
    {P : SmoothManifolds.AtlasData.SmoothManifold (k + l) .euclidean (X × Y)}
    (hP : IsOrdinaryProduct S T P) {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T}
    {G : P202.MetricData.RiemannianMetric P} (hG : HasProductPairing hP g h G)
    (hc : LengthMetricComplete G) (a : X) (b : Y) :
    LengthMetricComplete g ∧ LengthMetricComplete h := by
  let C := leviCivitaConnectionValue g
  let D := leviCivitaConnectionValue h
  let K := leviCivitaConnectionValue G
  have hC := Geo0702.leviCivitaConnection_spec g
  have hD := Geo0702.leviCivitaConnection_spec h
  have hK := Geo0702.leviCivitaConnection_spec G
  have hpc := (Geo0701.C0301.hopfRinow P G K hK).1.mp hc
  obtain ⟨F, hF⟩ := Geo0701.C0105.family_exists P K
  have full (w : Phase P) : ∃ q : ℝ → Phase P, P202.GeodesicData.IsGeodesicOn P K univ q ∧ q 0 = w := by
    have hmax := hF w
    have hi := hpc w (F.interval w) (F.curve w) hmax
    exact ⟨F.curve w, hi ▸ hmax.2.2.1, hmax.2.1⟩
  have split_q := Geo0702.Holonomy.ProductGeometry.geodesics_split hP hG hC hD hK (univ : Set ℝ)
  let J : D13Unified.OpenTimeInterval :=
    ⟨⟨univ, ⟨0, mem_univ 0⟩, ordConnected_univ⟩, isOpen_univ⟩
  constructor
  · apply (Geo0701.C0301.hopfRinow S g C hC).1.mpr
    intro w A q hq
    let p := (w.1, b)
    obtain ⟨e, he⟩ := Geo06.ProductTangentSpaces.differential_product S T P hP p
    change e.toLinearMap = projections hP p at he
    obtain ⟨r, hr, hr0⟩ := full ⟨p, e.symm (w.2, 0)⟩
    let s : ℝ → Phase S :=
      fun t => ⟨(r t).1.1, (projections hP (r t).1 (r t).2).1⟩
    have hs0 : s 0 = w := by
      change (⟨(r 0).1.1, (projections hP (r 0).1 (r 0).2).1⟩ : Phase S) = w
      rw [hr0]
      simp [← he, p]
    exact Set.eq_univ_of_forall fun t =>
      (hq.2.2.2 J s (mem_univ 0) hs0 ((split_q r).mp hr).1).1 (mem_univ t)
  · apply (Geo0701.C0301.hopfRinow T h D hD).1.mpr
    intro w A q hq
    let p := (a, w.1)
    obtain ⟨e, he⟩ := Geo06.ProductTangentSpaces.differential_product S T P hP p
    change e.toLinearMap = projections hP p at he
    obtain ⟨r, hr, hr0⟩ := full ⟨p, e.symm (0, w.2)⟩
    let s : ℝ → Phase T :=
      fun t => ⟨(r t).1.2, (projections hP (r t).1 (r t).2).2⟩
    have hs0 : s 0 = w := by
      change (⟨(r 0).1.2, (projections hP (r 0).1 (r 0).2).2⟩ : Phase T) = w
      rw [hr0]
      simp [← he, p]
    exact Set.eq_univ_of_forall fun t =>
      (hq.2.2.2 J s (mem_univ 0) hs0 ((split_q r).mp hr).2).1 (mem_univ t)

/-- Compare the exact maximal atlas supplied by the product theorem. -/
private theorem product_matches {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {k l : ℕ} [ChartedSpace (Euclidean k) X] [ChartedSpace (Euclidean l) Y]
    [IsManifold (I (Euclidean k)) ∞ X] [IsManifold (I (Euclidean l)) ∞ Y]
    {S : SmoothManifolds.AtlasData.SmoothManifold k .euclidean X} {T : SmoothManifolds.AtlasData.SmoothManifold l .euclidean Y}
    {P : SmoothManifolds.AtlasData.SmoothManifold (k + l) .euclidean (X × Y)}
    (hS : GenomeAtlas.Matches (ContinuousLinearEquiv.refl ℝ (Euclidean k)) S)
    (hT : GenomeAtlas.Matches (ContinuousLinearEquiv.refl ℝ (Euclidean l)) T)
    (hP : IsOrdinaryProduct S T P) :
    letI : ChartedSpace (Euclidean k × Euclidean l) (X × Y) :=
      prodChartedSpace (Euclidean k) X (Euclidean l) Y
    ∃ a : (Euclidean k × Euclidean l) ≃L[ℝ] Euclidean (k + l), GenomeAtlas.Matches a P := by
  letI : ChartedSpace (Euclidean k × Euclidean l) (X × Y) :=
      prodChartedSpace (Euclidean k) X (Euclidean l) Y
  have transfer (A : SmoothManifolds.AtlasData.SmoothManifold k .euclidean X) (B : SmoothManifolds.AtlasData.SmoothManifold l .euclidean Y)
      (hA : A.smoothStructure = S.smoothStructure) (hB : B.smoothStructure = T.smoothStructure)
      (c : SmoothManifolds.ProductData.ProductCoordinates k .euclidean l .euclidean .euclidean)
      (hc : P.smoothStructure.val = maximalExtension ⊤
        (SmoothManifolds.ProductData.productAtlas c A.smoothStructure.val B.smoothStructure.val)) :
      ∃ a : (Euclidean k × Euclidean l) ≃L[ℝ] Euclidean (k + l), GenomeAtlas.Matches a P := by
    obtain ⟨Q, hQ, hmax, hmatch⟩ := GenomeAtlas.product hS hT c
    have hsame : P.smoothStructure.val = Q.smoothStructure.val := by
      rw [hc, hA, hB, hmax, hQ]
    exact ⟨_, hsame.trans hmatch⟩
  rcases hP.2 with h | h
  · obtain ⟨_, _, B, hTB, hBT, c, _, hc, _⟩ := h
    exact transfer S B rfl (SmoothManifolds.CoveringStructure.smoothStructure_eq_of_id B T hBT hTB) c hc
  · obtain ⟨_, _, _, A, B, hSA, hAS, hTB, hBT, c, _, hc⟩ := h
    exact transfer A B (SmoothManifolds.CoveringStructure.smoothStructure_eq_of_id A S hAS hSA)
      (SmoothManifolds.CoveringStructure.smoothStructure_eq_of_id B T hBT hTB) c hc

/-- Differential naturality transports the whole range under the fiber equivalence. -/
private theorem differential_range {E F : Type*} {X Y : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold (I E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold (I F) ∞ Y]
    {k l : ℕ} {e : E ≃L[ℝ] Euclidean k} {d : F ≃L[ℝ] Euclidean l}
    {S : SmoothManifolds.AtlasData.SmoothManifold k .euclidean X} {T : SmoothManifolds.AtlasData.SmoothManifold l .euclidean Y}
    (hS : GenomeAtlas.Matches e S) (hT : GenomeAtlas.Matches d T)
    (L : FiberComparison E S) (K : FiberComparison F T)
    (hL : ∀ x, GenomeTangent.Evaluates x (L x))
    (hK : ∀ y, GenomeTangent.Evaluates y (K y))
    {f : X → Y} (hf : IsSmoothMap S T f) (x : X)
    {y : Y} (hy : f x = y) (U : Submodule ℝ (TangentSpace (I F) y))
    (hr : (hy ▸ LinearMap.range (differential S T f hf x)) = U.map (K y).toLinearMap) :
    LinearMap.range (hy ▸ (mfderiv (I E) (I F) f x).toLinearMap) = U := by
  subst y
  apply Submodule.map_injective_of_injective (K (f x)).injective
  rw [← hr]
  have hnat := GenomeTangent.naturality e d S T hS hT L K hL hK f
    ((GenomeAtlas.smoothMaps hS hT f).1.mpr hf) x _ (differential_spec S T f hf x)
  ext v
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨L x w, hnat w⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := (L x).surjective w
    exact ⟨_, ⟨z, rfl⟩, (hnat z).symm⟩

private theorem transport_section {X : Type*} {F : X → Type*} (s : (x : X) → F x)
    {a b : X} (h : a = b) : (h ▸ s a) = s b := by
  cases h
  rfl

attribute [local instance] SmoothManifolds.LeafData.leafTopology

theorem split : splitType.{u} := by
  intro E M _ _ _ _ _ _ _ _ _ _ g C hC hc p U V hUV hU hV hort hinv _
  obtain ⟨e⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) e
  obtain ⟨L, m, hL, hm, _, _, _, hhol⟩ := HolonomyTransportBridge.comparison hS
  let G := m g
  let U' := U.map (L p).toLinearMap
  let V' := V.map (L p).toLinearMap
  have hUV' : IsCompl U' V' := by
    exact (Submodule.orderIsoMapComap (L p)).isCompl_iff.mp hUV
  have hort' : ∀ v ∈ U', ∀ w ∈ V', pairing G p v w = 0 := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact (hm g p v w).trans (hort v hv w hw)
  have hInv := ((hhol g C hC p).2 U).mp hinv
  have hcG := (LengthDistance.complete_iff hS L hL g G (hm g)).mp hc
  obtain ⟨k, l, A, B, hA, hB, _, _, _, _, hglobal⟩ :=
    Geo0702.Holonomy.DeRham.holonomy_deRham G p U' V' hUV' hort' hInv
  obtain ⟨D, F, _, _, hleaf⟩ := hglobal inferInstance hcG
  obtain ⟨T, W, _, _, H, J, a, b, hX, hY, _, _, ha, _, _, _,
    P, hP, K, φ, hK, hφ, haxis, _, hdist⟩ := hleaf
  let X := SmoothManifolds.LeafData.leafSet D k p
  let Y := SmoothManifolds.LeafData.leafSet F l p
  letI := hX
  letI := hY
  have hp : φ (a, b) = p := (haxis a).trans ha
  obtain ⟨hH, hJ⟩ := complete_factors hP hK (complete_of_globalIsometry φ hφ hcG) a b
  letI := φ.toHomotopyEquiv.simplyConnectedSpace
  have hscX : SimplyConnectedSpace X := simplyConnected_of_retraction (Y := X × Y)
    ⟨fun x => (x, b), continuous_id.prodMk continuous_const⟩ ⟨Prod.fst, continuous_fst⟩
    (fun _ => rfl)
  have hscY : SimplyConnectedSpace Y := simplyConnected_of_retraction (Y := X × Y)
    ⟨fun y => (a, y), continuous_const.prodMk continuous_id⟩ ⟨Prod.snd, continuous_snd⟩
    (fun _ => rfl)
  letI := T.topologicalManifold.hausdorff
  letI := W.topologicalManifold.hausdorff
  letI := T.topologicalManifold.secondCountable
  letI := W.topologicalManifold.secondCountable
  let ek := ContinuousLinearEquiv.refl ℝ (Euclidean k)
  let el := ContinuousLinearEquiv.refl ℝ (Euclidean l)
  obtain ⟨ct, ht, hT⟩ := GenomeAtlas.fromGenome ek T
  letI := ct
  letI := ht
  obtain ⟨cw, hw, hW⟩ := GenomeAtlas.fromGenome el W
  letI := cw
  letI := hw
  letI : ChartedSpace (Euclidean k × Euclidean l) (X × Y) :=
      prodChartedSpace (Euclidean k) X (Euclidean l) Y
  haveI : IsManifold (I (Euclidean k × Euclidean l)) ∞ (X × Y) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod _ _
  obtain ⟨ep, hMatch⟩ := product_matches hT hW hP
  obtain ⟨LT, mt, hLT, hmt, _⟩ := GenomeMetrics.metricEquivalence ek T hT
  obtain ⟨LW, mw, hLW, hmw, _⟩ := GenomeMetrics.metricEquivalence el W hW
  obtain ⟨LP, hLP, _⟩ := GenomeTangent.fiberComparison ep P hMatch
  let h := mt.symm H
  let j := mw.symm J
  have hpH : PairingsAgree LT h H := by simpa [h] using hmt h
  have hpJ : PairingsAgree LW j J := by simpa [j] using hmw j
  have hCompleteX := (LengthDistance.complete_iff hT LT hLT h H hpH).mpr hH
  have hCompleteY := (LengthDistance.complete_iff hW LW hLW j J hpJ).mpr hJ
  obtain ⟨Dφ, hDφ, hmetric⟩ := hφ.1.2
  have hforward : ContMDiff ((I (Euclidean k)).prod (I (Euclidean l))) (I E) ∞ φ := by
    rw [← modelWithCornersSelf_prod]
    exact (GenomeAtlas.smoothMaps hMatch hS φ).1.mpr hφ.1.1.1
  have hback : ContMDiff (I E) ((I (Euclidean k)).prod (I (Euclidean l))) ∞ φ.symm := by
    rw [← modelWithCornersSelf_prod]
    exact (GenomeAtlas.smoothMaps hS hMatch φ.symm).1.mpr hφ.2.1
  let f : Diffeomorph ((I (Euclidean k)).prod (I (Euclidean l))) (I E) _ M ∞ :=
    ⟨φ.toEquiv, hforward, hback⟩
  refine ⟨k, l, X, Y, _, _, T.topologicalManifold.hausdorff, W.topologicalManifold.hausdorff,
    T.topologicalManifold.secondCountable, W.topologicalManifold.secondCountable,
    ct, cw, ht, hw, h, j, a, b, f, hX, hY,
    hscX, hscY, hCompleteX, hCompleteY, ?_, hp, ?_, ?_⟩
  · apply funext
    intro q
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change g.inner (φ q) (mfderiv _ _ φ q v) (mfderiv _ _ φ q w) =
      productTangentForm h j q v w
    refine Eq.trans ?_ (productTangentForm_apply h j q v w).symm
    have hnatφ := GenomeTangent.naturality ep e P S hMatch hS LP L hLP hL φ
      ((GenomeAtlas.smoothMaps hMatch hS φ).1.mpr hφ.1.1.1) q _ (hDφ q)
    have hfst : ContMDiff (I (Euclidean k × Euclidean l)) (I (Euclidean k)) ∞
        (Prod.fst : X × Y → X) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst
    have hsnd : ContMDiff (I (Euclidean k × Euclidean l)) (I (Euclidean l)) ∞
        (Prod.snd : X × Y → Y) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd
    have hnat₁ := GenomeTangent.naturality ep ek P T hMatch hT LP LT hLP hLT Prod.fst hfst q _
      (differential_spec P T _ hP.1.1 q)
    have hnat₂ := GenomeTangent.naturality ep el P W hMatch hW LP LW hLP hLW Prod.snd hsnd q _
      (differential_spec P W _ hP.1.2.1 q)
    have hφderiv (t : Euclidean k × Euclidean l) :
        mfderiv (I (Euclidean k × Euclidean l)) (I E) φ q t =
          mfderiv ((I (Euclidean k)).prod (I (Euclidean l))) (I E) φ q t := by
      rw [modelWithCornersSelf_prod]
    have hfstderiv (t : Euclidean k × Euclidean l) :
        mfderiv (I (Euclidean k × Euclidean l)) (I (Euclidean k)) (Prod.fst : X × Y → X) q t =
          t.1 := by
      rw [modelWithCornersSelf_prod, mfderiv_fst]
      rfl
    have hsndderiv (t : Euclidean k × Euclidean l) :
        mfderiv (I (Euclidean k × Euclidean l)) (I (Euclidean l)) (Prod.snd : X × Y → Y) q t =
          t.2 := by
      rw [modelWithCornersSelf_prod, mfderiv_snd]
      rfl
    calc
      _ = pairing G (φ q) (Dφ q (LP q v)) (Dφ q (LP q w)) := by
        rw [hnatφ v, hnatφ w, hφderiv v, hφderiv w]
        exact (hm g _ _ _).symm
      _ = pairing K q (LP q v) (LP q w) := hmetric _ _ _
      _ = _ := by
        refine (hK q (LP q v) (LP q w)).trans ?_
        rw [hnat₁ v, hnat₁ w, hnat₂ v, hnat₂ w,
          hfstderiv v, hfstderiv w, hsndderiv v, hsndderiv w]
        exact congrArg₂ (· + ·) (hpH _ _ _) (hpJ _ _ _)
  · obtain ⟨hs, _, hr, _⟩ := hdist a b
    apply differential_range hT hS LT L hLT hL hs a hp U
    rw [hr, transport_section A.fiber hp]
    exact hA
  · obtain ⟨_, hs, _, hr⟩ := hdist a b
    apply differential_range hW hS LW L hLW hL hs b hp V
    rw [hr, transport_section B.fiber hp]
    exact hB

end

end GeoEleven.DeRhamSplit
