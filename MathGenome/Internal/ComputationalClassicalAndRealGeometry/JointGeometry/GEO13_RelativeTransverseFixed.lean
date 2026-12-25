import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeTransverseFixed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseParameter
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Batteries.Tactic.OpenPrivate

open Set Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Matrix

set_option linter.style.haveILetI false
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.FrameData SmoothManifolds.MapClassData
open Specs.Geo06.ParametricTransversality
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.TransverseInverseImage (TransverseAt)

namespace JointGeometry.RelativeTransverse

open UniversalBundle RelativeSmoothing FixedSpecs
open private differential_range_eq_fderiv_range finrank_comp_le from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseParameter

theorem isOpen_differentialRank : isOpen_differentialRankType := by
  intro m k r a X _ S E hE g hg
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨W, hW, hxW, H, hH, heq⟩ := (hg x).2 c hc _ hE hxc (mem_univ _)
  have hrank (y : X) (hyc : y ∈ c.source) (hyW : (c y).val ∈ W)
      (hy : (fun z => H (c z).val) =ᶠ[𝓝 y] g) :
      Module.finrank ℝ (differentialValue S E g hg y).range =
        Module.finrank ℝ (fderiv ℝ H (c y).val).toLinearMap.range :=
    differential_range_eq_fderiv_range S E g hg y c hc hyc hE W H hW hyW hH hy
  let R : Set (Euclidean m →L[ℝ] Euclidean k) :=
    {D | (r : Cardinal) ≤ D.toLinearMap.rank}
  have hR : IsOpen R := isOpen_setOfPred_nat_le_rank r
  have hmem (D : Euclidean m →L[ℝ] Euclidean k) :
      D ∈ R ↔ r ≤ Module.finrank ℝ D.toLinearMap.range := by
    change (r : Cardinal) ≤ Module.rank ℝ D.toLinearMap.range ↔ _
    rw [← Module.finrank_eq_rank]
    norm_cast
  have hxR : fderiv ℝ H (c x).val ∈ R :=
    (hmem _).2 ((hrank x hxc hxW heq) ▸ hx)
  have hrW := (hH.continuousOn_fderiv_of_isOpen hW (by simp) _ hxW)
    |>.preimage_mem_nhdsWithin (hR.mem_nhds hxR)
  rw [hW.nhdsWithin_eq hxW] at hrW
  have hccont : ContinuousAt (fun z => (c z).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hxc)
  filter_upwards [hccont.preimage_mem_nhds hrW, hccont.preimage_mem_nhds (hW.mem_nhds hxW),
    c.open_source.mem_nhds hxc, eventually_eventually_nhds.mpr heq] with y hyR hyW hyc hye
  rw [hrank y hyc hyW hye]
  exact (hmem _).1 hyR

private theorem range_comp_eq_of_sup_ker {U V W : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (D : V →ₗ[ℝ] W) (L : U →ₗ[ℝ] V) (J : Submodule ℝ V)
    (hJ : J ≤ D.ker) (hs : L.range ⊔ J = ⊤) :
    (D.comp L).range = D.range := by
  have hj : J.map D = ⊥ := le_antisymm (Submodule.map_le_iff_le_comap.mpr hJ) bot_le
  have hm := congrArg (Submodule.map D) hs
  rw [Submodule.map_sup, hj, sup_bot_eq, Submodule.map_top, ← LinearMap.range_comp] at hm
  exact hm

private theorem scaledVector_rank_of_transverse
    {n N m : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    (B : BundleModels n N) (E : SmoothManifold N .euclidean (Euclidean N))
    (hE : SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val)
    (S : SmoothManifold m a X) (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (x : X) (hz : f x ∈ openZero n N) (h : IsSmoothMap B.total E scaledVector)
    (ht : TransverseAt S.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
      B.zero.smoothStructure.property.1.1 f x hz) :
    Module.finrank ℝ ((differentialValue B.total E scaledVector h (f x)).comp
      (differentialValue S B.total f hf x)).range = n := by
  let z : openZero n N := ⟨f x, hz⟩
  let L := differentialValue S B.total f hf x
  let D := differentialValue B.total E scaledVector h (f x)
  let J := differentialValue B.zero B.total Subtype.val B.zero_embedding.1 z
  have hts := (Geo06.TransverseInverseImage.smooth_transverseAt_iff S B.total (openZero n N)
    B.zero f hf B.zero_embedding.1 x hz).mp ht
  have hs : L.range ⊔ J.range = ⊤ := hts L J
    (Geo06.TangentDifferential.differential_spec S B.total f hf x)
    (Geo06.TangentDifferential.differential_spec B.zero B.total Subtype.val B.zero_embedding.1 z)
  have heq : (D.comp L).range = D.range := by
    let U := pointDerivations (germEvaluation S x)
    let V := pointDerivations (germEvaluation B.total z.val)
    let W := pointDerivations (germEvaluation E (scaledVector z.val))
    exact @range_comp_eq_of_sup_ker U V W U.addCommGroup U.module V.addCommGroup V.module
      W.addCommGroup W.module D L J.range (differential_scaledVector_annihilates B E h z) hs
  change Module.finrank ℝ (D.comp L).range = n
  rw [heq]
  exact scaledVector_rank_at_zero B E hE h z


open private unscale_diskCoordinates from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseGeometry
open private contDiffAt_mulVec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeSmoothing

private theorem contDiff_rescaleVector (N : ℕ) :
    ContDiff ℝ ∞ (fun u : Euclidean N => (1 - squaredLength u) • u) := by
  have hs : ContDiff ℝ ∞ (fun u : Euclidean N => squaredLength u) := by
    unfold squaredLength
    exact ContDiff.sum fun i _ => (contDiff_apply ℝ _ i).pow 2
  exact (contDiff_const.sub hs).smul contDiff_id

/-- In any source chart the squared weight makes the two scaled-vector
representatives agree to first order at a point of weight zero. -/
private theorem squared_slice_rank
    {n N m : ℕ} {a : ModelKind} {X : Type} [TopologicalSpace X]
    (S : SmoothManifold m a X) (B : BundleModels n N)
    (E : SmoothManifold N .euclidean (Euclidean N))
    (hE : SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val)
    (f g : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (hg : IsSmoothMap S B.total g)
    (b : X → unitInterval) (χ : X → ℝ) (hχ : VectorSmooth S.smoothStructure.val χ)
    (hb : ∀ x, (b x : ℝ) = χ x * χ x)
    (p : ParameterDisk N) (heq : ∀ x, g x = perturbOpenDisk (f x) (b x) p)
    (x : X) (h0 : (b x : ℝ) = 0)
    (h : IsSmoothMap B.total E scaledVector) :
    Module.finrank ℝ ((differentialValue B.total E scaledVector h (g x)).comp
      (differentialValue S B.total g hg x)).range =
    Module.finrank ℝ ((differentialValue B.total E scaledVector h (f x)).comp
      (differentialValue S B.total f hf x)).range := by
  have hflat : IsSmoothMap S B.ambient (flatCoordinates ∘ f) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ B.total.smoothStructure.property.1.1
      f flatCoordinates hf B.coordinates_embedding.1
  obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨V, hV, hxV, K, hK, hKeq⟩ := (hflat x).2 c hc _ B.ambient_chart hxc (mem_univ _)
  obtain ⟨W, hW, hxW, C, hC, hCeq⟩ := (hχ x).2 c hc hxc
  let T : Euclidean m → ThomCoordinates N := unflatten ∘ K
  have hT : ContDiffOn ℝ ∞ T V := contDiff_unflatten.comp_contDiffOn hK
  have hTeq : (fun y => T (c y).val) =ᶠ[𝓝 x] fun y => coordinates (f y).val := by
    filter_upwards [hKeq] with y hy
    change K (c y).val = flatCoordinates (f y) at hy
    change unflatten (K (c y).val) = _
    rw [hy, unflatten_flatCoordinates]
  let O := (V ∩ {y | (T y).1 ≠ 0}) ∩ W
  have hO : IsOpen O :=
    (hT.fst.continuousOn.isOpen_inter_preimage hV
      (isOpen_compl_singleton (x := (0 : ℝ)))).inter hW
  -- Use the nonzero scalar of the actual disk point to invert the scaling.
  have hxO : (c x).val ∈ O := by
    refine ⟨⟨hxV, ?_⟩, hxW⟩
    change (T (c x).val).1 ≠ 0
    rw [hTeq.eq_of_nhds]
    exact (unscale_diskCoordinates (f x)).1
  have hTO : ContDiffOn ℝ ∞ T O := hT.mono (fun _ hy => hy.1.1)
  have hCO : ContDiffOn ℝ ∞ C O := hC.mono (fun _ hy => hy.2)
  let U : Euclidean m → Euclidean N := fun y => (T y).1⁻¹ • (T y).2.2
  let P : Euclidean m → Matrix (Fin N) (Fin N) ℝ := fun y => (T y).1⁻¹ • (T y).2.1
  let A : Euclidean m → Euclidean N := fun y => ((T y).1 / 2) • (P y *ᵥ p.val)
  let w : Euclidean m → Euclidean N := fun y => U y + (C y * C y) • A y
  let R : Euclidean N → Euclidean N := fun u => (1 - squaredLength u) • u
  have hinv := hTO.fst.inv (fun y hy => hy.1.2)
  have hU : ContDiffOn ℝ ∞ U O := hinv.smul hTO.snd.snd
  have hP : ContDiffOn ℝ ∞ P O := hinv.smul hTO.snd.fst
  have hA : ContDiffOn ℝ ∞ A O := by
    intro y hy
    have hPy := (hP y hy).contDiffAt (hO.mem_nhds hy)
    have hTy := (hTO.fst y hy).contDiffAt (hO.mem_nhds hy)
    exact ((hTy.div_const 2).smul (contDiffAt_mulVec hPy contDiffAt_const)).contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ w O := hU.add ((hCO.mul hCO).smul hA)
  have hR : ContDiff ℝ ∞ R := contDiff_rescaleVector N
  have hOld : (fun y => R (U (c y).val)) =ᶠ[𝓝 x] scaledVector ∘ f := by
    filter_upwards [hTeq] with y hy
    have hy' := congrArg (fun z : OpenDisk n N => scaledVector z)
      (perturbOpenDisk_zero (f y) p)
    change (coordinates (perturbOpenDisk (f y) 0 p).val).2.2 = _ at hy'
    rw [coordinates_perturbOpenDisk] at hy'
    simpa [GeometrySpecs.displacementCoordinates, displacementCoordinates, R, U, hy] using hy'
  have hNew : (fun y => R (w (c y).val)) =ᶠ[𝓝 x] scaledVector ∘ g := by
    filter_upwards [hTeq, hCeq] with y hy hyC
    change (T (c y).val) = coordinates (f y).val at hy
    change C (c y).val = χ y at hyC
    change R (w (c y).val) = (coordinates (g y).val).2.2
    rw [heq y, coordinates_perturbOpenDisk]
    simp only [R, w, U, A, P, hy, hyC, hb, displacementCoordinates,
      GeometrySpecs.displacementCoordinates, mul_div_assoc, mul_smul]
  have hc0 : C (c x).val = 0 := by
    rw [hCeq.eq_of_nhds]
    exact mul_self_eq_zero.mp ((hb x).symm.trans h0)
  have hwval : w (c x).val = U (c x).val := by simp [w, hc0]
  have hn := hO.mem_nhds hxO
  have hdC := ((hCO _ hxO).contDiffAt hn).differentiableAt (by simp)
  have hdA := ((hA _ hxO).contDiffAt hn).differentiableAt (by simp)
  have hdU := ((hU _ hxO).contDiffAt hn).differentiableAt (by simp)
  have hsmall : HasFDerivAt (fun y => (C y * C y) • A y) (0 : Euclidean m →L[ℝ] Euclidean N) (c x).val := by
    have hsq : HasFDerivAt (C * C) (0 : Euclidean m →L[ℝ] ℝ) (c x).val := by
      simpa only [hc0, zero_smul, add_zero] using hdC.hasFDerivAt.mul hdC.hasFDerivAt
    simpa [hc0] using hsq.smul hdA.hasFDerivAt
  have hdw : HasFDerivAt w (fderiv ℝ U (c x).val) (c x).val := by
    change HasFDerivAt (U + fun y => (C y * C y) • A y) _ _
    simpa only [add_zero] using hdU.hasFDerivAt.add hsmall
  have hjet : fderiv ℝ (R ∘ w) (c x).val = fderiv ℝ (R ∘ U) (c x).val := by
    rw [((hR.differentiable (by simp) _).hasFDerivAt.comp _ hdw).fderiv,
      ((hR.differentiable (by simp) _).hasFDerivAt.comp _ hdU.hasFDerivAt).fderiv, hwval]
  obtain ⟨hf', hfcomp⟩ := Geo06.TangentDifferential.differential_comp_eq
    S B.total E f scaledVector hf h x
  obtain ⟨hg', hgcomp⟩ := Geo06.TangentDifferential.differential_comp_eq
    S B.total E g scaledVector hg h x
  rw [← hfcomp, ← hgcomp]
  have hnewRank := differential_range_eq_fderiv_range S E (scaledVector ∘ g) hg' x c hc hxc hE O
    (R ∘ w) hO hxO (hR.comp_contDiffOn hw) hNew
  have holdRank := differential_range_eq_fderiv_range S E (scaledVector ∘ f) hf' x c hc hxc hE O
    (R ∘ U) hO hxO (hR.comp_contDiffOn hU) hOld
  exact hnewRank.trans ((congrArg (fun D : Euclidean m →L[ℝ] Euclidean N =>
    Module.finrank ℝ D.toLinearMap.range) hjet).trans holdRank.symm)


private theorem scaledVector_rank_of_slice
    {n N m k : ℕ} {a q : ModelKind} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (Q : SmoothManifold k q Y) (B : BundleModels n N)
    (E : SmoothManifold N .euclidean (Euclidean N))
    (hE : SmoothManifolds.EmbeddedData.euclideanChart N ∈ E.smoothStructure.val)
    (f : X → OpenDisk n N) (hf : IsSmoothMap S B.total f)
    (G : Y → OpenDisk n N) (hG : IsSmoothMap Q B.total G)
    (s : X → Y) (hs : IsSmoothMap S Q s)
    (b : X → unitInterval) (χ : X → ℝ) (hχ : VectorSmooth S.smoothStructure.val χ)
    (hb : ∀ x, (b x : ℝ) = χ x * χ x)
    (p : ParameterDisk N) (heq : ∀ x, G (s x) = perturbOpenDisk (f x) (b x) p)
    (x : X) (h0 : (b x : ℝ) = 0) (h : IsSmoothMap B.total E scaledVector)
    (hr : n ≤ Module.finrank ℝ ((differentialValue B.total E scaledVector h (f x)).comp
      (differentialValue S B.total f hf x)).range) :
    n ≤ Module.finrank ℝ ((differentialValue B.total E scaledVector h (G (s x))).comp
      (differentialValue Q B.total G hG (s x))).range := by
  obtain ⟨hg, hcomp⟩ := Geo06.TangentDifferential.differential_comp_eq
    S Q B.total s G hs hG x
  have hslice := squared_slice_rank S B E hE f (G ∘ s) hf hg b χ hχ hb p heq x h0 h
  rw [hcomp, ← LinearMap.comp_assoc] at hslice
  let U := pointDerivations (germEvaluation S x)
  let V := pointDerivations (germEvaluation Q (s x))
  let W := pointDerivations (germEvaluation E (scaledVector (G (s x))))
  exact (hr.trans_eq hslice.symm).trans
    (@finrank_comp_le U V W U.addCommGroup U.module V.addCommGroup V.module
      W.addCommGroup W.module (Geo06.TangentDerivations.tangent_dimension E _).1
      _ (differentialValue S Q s hs x))

open private smoothFromAtlas smoothFromAtlas_map smooth_transverseAt_subatlas_iff from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.TransverseInverseImage
open private atlas_one from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorConstantRank
open private family_faces from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ParametricTransversality
open private boundary_lift_regular from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds
open private smoothConstant from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces

set_option maxHeartbeats 1000000 in
theorem exists_fixedCutoff : exists_fixedCutoffType := by
  intro M _ _ n N m a S B f V F hV hF SV hSV hK hv
  dsimp only
  let fV : V → OpenDisk n N := fun x => ⟨f x.val, hv x.val x.property⟩
  intro hf hface hfull hborder
  change IsSmoothMap SV B.total fV at hf
  obtain ⟨E, hE⟩ := JointGeometry.Smooth.euclideanAtlasExists N
  have h := smooth_scaledVector B E hE
  letI := SV.topologicalManifold.hausdorff
  letI := SV.topologicalManifold.secondCountable
  let R := smoothFromAtlas hface
  have hRi : IsSmoothMap R SV Subtype.val := smoothFromAtlas_map hface SV _
    (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ (by simp)
      _ SV.smoothStructure.property.1).2
  let fR : atlasBoundary SV.smoothStructure.val → OpenDisk n N := fV ∘ Subtype.val
  have hfR : IsSmoothMap R B.total fR :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ SV.smoothStructure.property.1.1
      Subtype.val fV hRi hf
  let gV := scaledVector ∘ fV
  let gR := scaledVector ∘ fR
  have hgV : IsSmoothMap SV E gV :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ B.total.smoothStructure.property.1.1
      fV scaledVector hf h
  have hgR : IsSmoothMap R E gR :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ B.total.smoothStructure.property.1.1
      fR scaledVector hfR h
  let Good : Set V := {x | n ≤ Module.finrank ℝ (differentialValue SV E gV hgV x).range}
  let GoodFace : Set (atlasBoundary SV.smoothStructure.val) :=
    {x | n ≤ Module.finrank ℝ (differentialValue R E gR hgR x).range}
  have hGood : IsOpen Good := isOpen_differentialRank SV E hE gV hgV
  have hGoodFace : IsOpen GoodFace := isOpen_differentialRank R E hE gR hgR
  have hclosed : IsClosed (atlasBoundary SV.smoothStructure.val) := by
    rw [Geo06.RegularLevelSubmanifolds.atlasBoundary_eq_intrinsicBoundary SV]
    exact SmoothManifolds.isClosed_intrinsicBoundary SV
  let BadFace : Set V := Subtype.val '' GoodFaceᶜ
  have hBadFace : IsClosed BadFace :=
    hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hGoodFace.isClosed_compl
  let U : Set M := Subtype.val '' (Good \ BadFace)
  have hU : IsOpen U := hV.isOpenMap_subtype_val _ (hGood.sdiff hBadFace)
  have hr : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
  have hfixed : F ∩ f ⁻¹' zeroSection n N ⊆ U := by
    intro x hx
    let y : V := ⟨x, hK hx.2⟩
    have hy : fV y ∈ openZero n N := hx.2
    obtain ⟨_, heV⟩ := Geo06.TangentDifferential.differential_comp_eq
      SV B.total E fV scaledVector hf h y
    have hvGood : y ∈ Good := by
      change n ≤ Module.finrank ℝ (differentialValue SV E gV hgV y).range
      rw [heV]
      exact (scaledVector_rank_of_transverse B E hE SV fV hf y hy h (hfull y hx.1 hy)).ge
    refine ⟨y, ⟨hvGood, ?_⟩, rfl⟩
    rintro ⟨w, hw, he⟩
    have hwz : fR w ∈ openZero n N := by
      change fV w.val ∈ openZero n N
      rwa [he]
    have hFw : w.val.val ∈ F := he.symm ▸ hx.1
    have hwT := (smooth_transverseAt_subatlas_iff R B.total B.zero (atlas_one hr hface)
        (atlas_one hr B.total.smoothStructure.property.1) (atlas_one hr B.zero.smoothStructure.property.1)
        (SmoothManifolds.subset_maximalExtension hface) subset_rfl subset_rfl hfR B.zero_embedding.1
        w hwz).mp (hborder w hFw hwz)
    have hwT' := (Geo06.TransverseInverseImage.smooth_transverseAt_iff
      R B.total (openZero n N) B.zero fR hfR B.zero_embedding.1 w hwz).mpr hwT
    have hwG : w ∈ GoodFace := by
      obtain ⟨_, heR⟩ := Geo06.TangentDifferential.differential_comp_eq
        R B.total E fR scaledVector hfR h w
      change n ≤ Module.finrank ℝ (differentialValue R E gR hgR w).range
      rw [heR]
      exact (scaledVector_rank_of_transverse B E hE R fR hfR w hwz h hwT').ge
    exact hw hwG
  obtain ⟨b, hbSmooth, hb1, hbSupp, χ, hχ, hsq⟩ :=
    exists_squaredRelativeCutoff S f hV hF hU hK hfixed
  obtain ⟨SV', _, hSV', hi'⟩ := SmoothManifolds.exists_openSubset_smoothManifold S V hV
  have hi : IsSmoothMap SV S Subtype.val := by
    change ManifoldContDiff ⊤ SV.smoothStructure.val S.smoothStructure.val Subtype.val
    change ManifoldContDiff ⊤ SV'.smoothStructure.val S.smoothStructure.val Subtype.val at hi'
    have halign : SV'.smoothStructure.val = SV.smoothStructure.val := hSV'.trans hSV.symm
    rwa [← halign]
  have hχV : VectorSmooth SV.smoothStructure.val (fun y : V => (χ y.val : ℝ)) := by
    intro y
    have hy : VectorSmoothAt S.smoothStructure.val (fun x => (χ x : ℝ)) y.val :=
      (SmoothManifolds.scalarContDiffAt_iff ⊤ _ _ y.val).mp (hχ y.val)
    exact VectorSmoothAt.comp (g := (Subtype.val : V → M)) S.smoothStructure.property.1.1 hy (hi y)
  have hχR : VectorSmooth R.smoothStructure.val (fun y => (χ y.val.val : ℝ)) :=
    fun y => VectorSmoothAt.comp (g := (Subtype.val : atlasBoundary SV.smoothStructure.val → V))
      SV.smoothStructure.property.1.1 (hχV y.val) (hRi y)
  have hbU (y : V) (hz : fV y ∈ openZero n N) (h0 : (b y.val : ℝ) = 0) :
      y ∈ Good \ BadFace := by
    have hyU : y.val ∈ U := by
      by_contra hn
      have hone := congrArg Subtype.val (hb1 y.val ⟨hz, hn⟩)
      change (b y.val : ℝ) = 1 at hone
      exact zero_ne_one (h0.symm.trans hone)
    obtain ⟨w, hw, he⟩ := hyU
    exact (Subtype.ext he : w = y) ▸ hw
  have hbOld (y : V) (p : ParameterDisk N) (h0 : (b y.val : ℝ) = 0) :
      perturbOpenDisk (fV y) (intervalProduct 1 (b y.val)) p = fV y := by
    have ht : intervalProduct 1 (b y.val) = 0 := Subtype.ext (by
      change 1 * (b y.val : ℝ) = 0
      rw [h0, mul_zero])
    rw [ht, perturbOpenDisk_zero]
  have htime (t : unitInterval) : intervalProduct 1 t = t :=
    Subtype.ext (by exact one_mul (t : ℝ))
  refine ⟨b, χ, hbSmooth, hχ, hsq, hbSupp, ?_⟩
  intro q A Q hQ hQb
  let G : V × ParameterDisk N → OpenDisk n N := fun z =>
    perturbOpenDisk (fV z.1) (intervalProduct 1 (b z.1.val)) z.2
  intro hG
  change IsSmoothMap Q B.total G at hG
  have hs (p : ParameterDisk N) : IsSmoothMap SV Q (fun y => (y, p)) :=
    (hQ.1.1.2.2 SV _).mpr
      ⟨SmoothManifolds.manifoldContDiff_id ⊤ _ SV.smoothStructure.property.1,
        smoothConstant SV A p⟩
  constructor
  · rintro ⟨y, p⟩ hz h0
    have hz' : fV y ∈ openZero n N := hbOld y p h0 ▸ hz
    have hgood := (hbU y hz' h0).1
    obtain ⟨_, he⟩ := Geo06.TangentDifferential.differential_comp_eq
      SV B.total E fV scaledVector hf h y
    change n ≤ Module.finrank ℝ (differentialValue SV E gV hgV y).range at hgood
    rw [he] at hgood
    exact transverse_of_scaledVector_rank B E Q G hG (y,p) hz h
      (scaledVector_rank_of_slice SV Q B E hE fV hf G hG _ (hs p)
        (fun w => b w.val) _ hχV (fun w => hsq w.val) p
        (fun w => congrArg (fun t => perturbOpenDisk (fV w) t p) (htime _)) y h0 h hgood)
  · intro z hz h0
    letI := Q.topologicalManifold.hausdorff
    letI := Q.topologicalManifold.secondCountable
    let T := smoothFromAtlas hQb
    have hTi : IsSmoothMap T Q Subtype.val := smoothFromAtlas_map hQb Q _
      (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ (by simp)
        _ Q.smoothStructure.property.1).2
    let Gb : atlasBoundary Q.smoothStructure.val → OpenDisk n N := G ∘ Subtype.val
    have hGb : IsSmoothMap T B.total Gb :=
      SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ Q.smoothStructure.property.1.1
        Subtype.val G hTi hG
    let p := z.val.2
    let y : atlasBoundary SV.smoothStructure.val :=
      ⟨z.val.1, (Set.ext_iff.mp (family_faces hQ) z.val |>.mp z.property).1⟩
    have hfaceSlice (w : atlasBoundary SV.smoothStructure.val) :
        (w.val, p) ∈ atlasBoundary Q.smoothStructure.val :=
      (Set.ext_iff.mp (family_faces hQ) _).mpr ⟨w.property, mem_univ _⟩
    let s : atlasBoundary SV.smoothStructure.val → atlasBoundary Q.smoothStructure.val :=
      fun w => ⟨(w.val, p), hfaceSlice w⟩
    have hRs : IsSmoothMap R Q (fun w => (w.val, p)) :=
      SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ SV.smoothStructure.property.1.1
        Subtype.val (fun w => (w, p)) hRi (hs p)
    have hraw := boundary_lift_regular (by simp) Q.smoothStructure.property.1
      (B := R.smoothStructure.val) hRs hfaceSlice
    have hmax : SmoothManifolds.maximalExtension ⊤ R.smoothStructure.val = R.smoothStructure.val :=
      R.smoothStructure.property.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas
        R.smoothStructure.property.1)
        (SmoothManifolds.subset_maximalExtension R.smoothStructure.property.1)
    have hs' : IsSmoothMap R T s := by
      have hh := (SmoothManifolds.manifoldContDiff_maximalExtension_iff ⊤ _ _
        R.smoothStructure.property.1 hQb s).mpr hraw
      rw [hmax] at hh
      exact hh
    have hz' : fV y.val ∈ openZero n N := hbOld y.val p h0 ▸ hz
    have hgood : y ∈ GoodFace := by
      by_contra hn
      exact (hbU y.val hz' h0).2 ⟨y, hn, rfl⟩
    obtain ⟨_, he⟩ := Geo06.TangentDifferential.differential_comp_eq
      R B.total E fR scaledVector hfR h y
    change n ≤ Module.finrank ℝ (differentialValue R E gR hgR y).range at hgood
    rw [he] at hgood
    have hRank := scaledVector_rank_of_slice R T B E hE fR hfR Gb hGb s hs'
      (fun w => b w.val.val) _ hχR (fun w => hsq w.val.val) p
      (fun w => congrArg (fun t => perturbOpenDisk (fR w) t p) (htime _)) y h0 h hgood
    have hyz : s y = z := Subtype.ext (Prod.eta _)
    have ht := transverse_of_scaledVector_rank B E T Gb hGb z hz h (hyz ▸ hRank)
    exact (smooth_transverseAt_subatlas_iff T B.total B.zero (atlas_one hr hQb)
      (atlas_one hr B.total.smoothStructure.property.1) (atlas_one hr B.zero.smoothStructure.property.1)
      (SmoothManifolds.subset_maximalExtension hQb) subset_rfl subset_rfl hGb B.zero_embedding.1
      z hz).mpr ((Geo06.TransverseInverseImage.smooth_transverseAt_iff T B.total (openZero n N)
        B.zero Gb hGb B.zero_embedding.1 z hz).mp ht)

end JointGeometry.RelativeTransverse
