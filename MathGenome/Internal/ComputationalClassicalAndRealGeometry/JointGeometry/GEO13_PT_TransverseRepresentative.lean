import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PT_TransverseRepresentative
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT_FiniteStages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverse
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.PT

open JointGeometry.PT.Specs
open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle JointGeometry.RelativeSmoothing
open SmoothManifolds.ModelData (Euclidean ModelChart)
open Set Topology
open scoped unitInterval ContDiff Manifold Matrix.Norms.Elementwise


noncomputable section

private def cubeInterior (q : ℕ) : Set (Euclidean q) := {x | ∀ i, |x i| < 1}

private theorem isOpen_cubeInterior (q : ℕ) : IsOpen (cubeInterior q) := by
  have h : cubeInterior q = ⋂ i : Fin q, {x : Euclidean q | |x i| < 1} := by
    ext x
    simp [cubeInterior]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).abs) continuous_const

private theorem continuous_toCube (q : ℕ) : Continuous (toCube (q := q)) :=
  continuous_pi fun i =>
    continuous_projIcc.comp (((continuous_apply i).add continuous_const).div_const _)

private theorem cubePoint_toCube_of_mem {q : ℕ} {x : Euclidean q} (hx : x ∈ cubeInterior q) :
    cubePoint 1 (toCube x) = x := by
  funext i
  have h := abs_lt.mp (hx i)
  have hi : (x i + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  unfold cubePoint toCube
  rw [Set.projIcc_of_mem zero_le_one hi]
  ring

private theorem toCube_mem_boundary {q : ℕ} {x : Euclidean q} (hx : x ∉ cubeInterior q) :
    toCube x ∈ Cube.boundary (Fin q) := by
  change ¬ (∀ i : Fin q, |x i| < 1) at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  rcases le_abs.mp hi with h | h
  · right
    exact Set.projIcc_of_right_le zero_le_one (by linarith)
  · left
    exact Set.projIcc_of_le_left zero_le_one (by linarith)

private theorem cubePoint_boundary {q : ℕ} {x : Fin q → I} (hx : x ∈ Cube.boundary (Fin q)) :
    cubePoint 1 x ∉ cubeInterior q := by
  rintro h
  obtain ⟨i, hi | hi⟩ := hx
  · have he := h i
    norm_num [cubePoint, hi] at he
  · have he := h i
    norm_num [cubePoint, hi] at he

private def extendLoop {q n N : ℕ} (f : CubicalLoop q (finiteThomStage n N)) :
    C(Euclidean q, FiniteThom n (Fin N)) :=
  ⟨fun x => f (toCube x), f.val.continuous.comp (continuous_toCube q)⟩

private theorem extendLoop_zeroLocus {q n N : ℕ}
    (f : CubicalLoop q (finiteThomStage n N)) :
    extendLoop f ⁻¹' zeroSection n N = zeroLocus f := by
  ext x
  constructor
  · intro hx
    have hi : x ∈ cubeInterior q := by
      by_contra hi
      change f (toCube x) ∈ zeroSection n N at hx
      rw [GenLoop.boundary f _ (toCube_mem_boundary hi)] at hx
      exact basepoint_not_mem_zeroSection n N hx
    exact ⟨toCube x, hx, cubePoint_toCube_of_mem hi⟩
  · rintro ⟨y, hy, rfl⟩
    change f (toCube (cubePoint 1 y)) ∈ zeroSection n N
    rwa [toCube_cubePoint]

section Perturbation

open JointGeometry.RelativeTransverse
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.FrameData
open SmoothManifolds.BoundaryData
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TransverseInverseImage (TransverseAt)
open private smoothConstant from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces

/-- Away from the fixed faces the cutoff can equal one on the whole zero
set. At a zero of the parameter family the cutoff is therefore positive. -/
private theorem perturbNearZero {n N m : ℕ} {a : ModelKind} {M : Type}
    [TopologicalSpace M] (S : SmoothManifold m a M) (B : BundleModels n N)
    (f : C(M, FiniteThom n (Fin N))) {V : Set M} (hV : IsOpen V)
    (SV : SmoothManifold m a V) (hi : IsSmoothMap SV S Subtype.val)
    (hz : f ⁻¹' zeroSection n N ⊆ V)
    (hb : ∀ x ∈ V, f x ≠ basepoint onSphere)
    (hf : IsSmoothMap SV B.total (fun x : V => ⟨f x.val, hb x.val x.property⟩)) :
    ∃ (g : C(M, FiniteThom n (Fin N))) (_ : f.HomotopyRel g Vᶜ),
      g ⁻¹' zeroSection n N ⊆ V ∧
      ∃ (gV : V → OpenDisk n N), (∀ x, (gV x).val = g x.val) ∧
        IsSmoothMap SV B.total gV ∧
        ∃ hface : IsContDiffAtlas ⊤ (boundaryAtlas SV.smoothStructure.val),
          (∀ x (hx : gV x ∈ openZero n N),
            TransverseAt SV.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
              B.zero.smoothStructure.property.1.1 gV x hx) ∧
          (∀ (x : atlasBoundary SV.smoothStructure.val) (hx : gV x.val ∈ openZero n N),
            TransverseAt hface.1 B.total.smoothStructure.property.1.1
              B.zero.smoothStructure.property.1.1 (fun q => gV q.val) x hx) := by
  obtain ⟨χ, hχ, hχone, hχs⟩ := exists_relativeCutoff S f hV
    (F := ∅) (A := ∅) isClosed_empty isOpen_empty hz (by simp)
  obtain ⟨E, A, c, hE, ha, hc, hcoord⟩ := exists_parameterChart N
  obtain ⟨q, Q, hQ⟩ := Geo06.ParametricTransversality.family_product_exists SV A
    (SmoothManifolds.intrinsicBoundary_euclidean A)
  let fV : V → OpenDisk n N := fun x => ⟨f x.val, hb x.val x.property⟩
  let Φ (z : ParameterDisk N × V) :=
    perturbOpenDisk (fV z.2) (intervalProduct 1 (χ z.2.val)) z.1
  have hG : IsSmoothMap Q B.total (fun z => Φ (z.2, z.1)) := by
    apply smooth_productPerturbation B SV E A hE ha Q hQ fV hf (fun x => χ x.val)
    intro x
    have hx : VectorSmoothAt S.smoothStructure.val (fun y => (χ y : ℝ)) x.val :=
      (SmoothManifolds.scalarContDiffAt_iff ⊤ _ _ x.val).mp (hχ x.val)
    exact VectorSmoothAt.comp (g := (Subtype.val : V → M))
      S.smoothStructure.property.1.1 hx (hi x)
  have hQb := (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ le_top
    _ Q.smoothStructure.property.1).1
  have hSVb := (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ le_top
    _ SV.smoothStructure.property.1).1
  obtain ⟨hfull, hface⟩ := positive_product_family_transverse B E A c hE hc hcoord
    SV Q hQ hQb fV (fun x => χ x.val) hG
  have hpos (p : ParameterDisk N) (x : V) (hp : Φ (p, x) ∈ openZero n N) :
      0 < (χ x.val : ℝ) := by
    by_contra! h
    have hZero : χ x.val = 0 := Subtype.ext (le_antisymm h (χ x.val).property.1)
    have heq : Φ (p, x) = fV x := by
      have ht : intervalProduct 1 (χ x.val) = 0 := Subtype.ext (by simp [intervalProduct, hZero])
      change perturbOpenDisk (fV x) (intervalProduct 1 (χ x.val)) p = fV x
      rw [ht, perturbOpenDisk_zero]
    rw [heq] at hp
    have hone := hχone x.val ⟨hp, notMem_empty _⟩
    exact zero_ne_one (hZero.symm.trans hone)
  obtain ⟨p, _, hp, hpface⟩ := exists_goodParameter SV A B.total Q B.zero Φ
    (SmoothManifolds.intrinsicBoundary_euclidean A) B.total_boundary B.zero_boundary hQ
    B.zero_embedding hG hSVb hQb
    (fun z hz => hfull z hz (hpos z.2 z.1 hz))
    (fun z hz => hface z hz (hpos z.val.2 z.val.1 hz))
    isOpen_univ ⟨zeroParameter N, mem_univ _⟩
  obtain ⟨g, H, _, hrestrict, _, hzeros⟩ :=
    exists_perturbation_homotopy f hV hz hb χ hχs p
  let gV : V → OpenDisk n N := fun x => Φ (p, x)
  have hinsert : IsSmoothMap SV Q (fun x => (x, p)) :=
    (hQ.1.1.2.2 SV _).mpr ⟨SmoothManifolds.manifoldContDiff_id ⊤ _
      SV.smoothStructure.property.1, smoothConstant SV A p⟩
  have hg : IsSmoothMap SV B.total gV := fun x =>
    SmoothManifolds.manifoldContDiffAt_comp Q.smoothStructure.property.1.1
      (hinsert x) (hG (x, p))
  exact ⟨g, { toHomotopy := H.toHomotopy
              prop' := fun t x hx => H.eq_fst t (Or.inl hx) },
    by simpa only [ContinuousMap.HomotopyWith.apply_one] using hzeros 1,
    gV, fun x => (hrestrict x).symm, hg, hSVb, hp, hpface⟩

end Perturbation

section Coordinates

open JointGeometry.RelativeTransverse
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.FrameData
open SmoothManifolds.TangentData SmoothManifolds.EmbeddedData
open Specs.Geo06.TransverseInverseImage (TransverseAt)
open Specs.Geo06.TangentDifferential (differentialValue)
open private atlasChart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations
open SmoothManifolds.DifferentialData (IsChartCoordinates)
open private normal_coordinate_range
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverse
open private range_comp_eq_of_sup_ker from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseFixed
open private map_range_of_intertwining from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TransverseInverseImage

private theorem exists_restrictionChart {m : ℕ} {V : Set (Euclidean m)}
    (S : SmoothManifold m .euclidean (Euclidean m)) (hS : euclideanChart m ∈ S.smoothStructure.val)
    (hV : IsOpen V) (SV : SmoothManifold m .euclidean V)
    (hSV : SV.smoothStructure.val = maximalExtension ⊤ (openSubsetAtlas S.smoothStructure.val V hV))
    (x : V) :
    ∃ c ∈ SV.smoothStructure.val, x ∈ c.source ∧ ∀ y : V, (c y).val = y.val := by
  let en : Nonempty V := ⟨x⟩
  let c := (euclideanChart m).subtypeRestr (s := ⟨V, hV⟩) en
  refine ⟨c, ?_, ?_, fun _ => rfl⟩
  · rw [hSV]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ S.smoothStructure.property.1 V hV)
      ⟨en, _, hS, rfl⟩
  · change x ∈ ((euclideanChart m).subtypeRestr (s := ⟨V, hV⟩) en).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _

private theorem vectorSmooth_of_contDiffOn {m : ℕ} {V : Set (Euclidean m)}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : SmoothManifold m .euclidean (Euclidean m)) (hS : euclideanChart m ∈ S.smoothStructure.val)
    (SV : SmoothManifold m .euclidean V) (hi : IsSmoothMap SV S Subtype.val)
    (hV : IsOpen V) {F : Euclidean m → W} (hF : ContDiffOn ℝ ∞ F V) :
    VectorSmooth SV.smoothStructure.val (fun x => F x.val) := by
  intro x
  have hx := hV.mem_nhds x.property
  refine ⟨(hF.continuousOn.continuousAt hx).comp continuous_subtype_val.continuousAt, ?_⟩
  intro c hc hxc
  obtain ⟨U, hU, hxU, G, hG, hEq⟩ := (hi x).2 c hc _ hS hxc (mem_univ _)
  have hxG : G (c x).val = x.val := hEq.eq_of_nhds
  let D := U ∩ G ⁻¹' V
  have hD : IsOpen D := hG.continuousOn.isOpen_inter_preimage hU hV
  exact ⟨D, hD, ⟨hxU, show G (c x).val ∈ V from hxG.symm ▸ x.property⟩, F ∘ G,
    hF.comp (hG.mono inter_subset_left) inter_subset_right, hEq.fun_comp F⟩

private theorem contDiffOn_of_vectorSmooth {m : ℕ} {V : Set (Euclidean m)} (hV : IsOpen V)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : SmoothManifold m .euclidean (Euclidean m)) (hS : euclideanChart m ∈ S.smoothStructure.val)
    (SV : SmoothManifold m .euclidean V)
    (hSV : SV.smoothStructure.val = maximalExtension ⊤ (openSubsetAtlas S.smoothStructure.val V hV))
    {F : Euclidean m → W} (hF : VectorSmooth SV.smoothStructure.val (fun x => F x.val)) :
    ContDiffOn ℝ ∞ F V := by
  intro x hx
  let y : V := ⟨x, hx⟩
  obtain ⟨c, hc, hyc, he⟩ := exists_restrictionChart S hS hV SV hSV y
  obtain ⟨U, hU, hyU, G, hG, hEq⟩ := (hF y).2 c hc hyc
  rw [he y] at hyU
  have hEq' : G =ᶠ[𝓝 x] F := by
    rw [← hV.isOpenEmbedding_subtypeVal.map_nhds_eq y]
    exact Filter.eventually_map.mpr (hEq.mono fun z hz => by simpa only [he] using hz)
  exact ((hG.contDiffAt (hU.mem_nhds hyU)).congr_of_eventuallyEq hEq'.symm).contDiffWithinAt

/-- In an open Euclidean restriction, transversality onto the zero section
gives the full tautological plane as the range of the vector derivative. -/
theorem finiteThom_vectorDerivative_range {n N m : ℕ} {V : Set (Euclidean m)}
    (B : BundleModels n N) (SV : SmoothManifold m .euclidean V)
    (c : ModelChart m .euclidean V) (hc : c ∈ SV.smoothStructure.val)
    (f : V → OpenDisk n N) (hf : IsSmoothMap SV B.total f)
    (H : Euclidean m → ThomCoordinates N) (hV : IsOpen V) (hH : ContDiffOn ℝ ∞ H V)
    (x : V) (hx : x ∈ c.source) (hcx : (c x).val = x.val)
    (he : (fun y => (H (c y).val).2.2) =ᶠ[𝓝 x] fun y => (coordinates (f y).val).2.2)
    (hz : f x ∈ openZero n N)
    (ht : TransverseAt SV.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
      B.zero.smoothStructure.property.1.1 f x hz) :
    (fderiv ℝ (fun y => (H y).2.2) x.val).toLinearMap.range =
      plane (zeroProjector ⟨f x, hz⟩) := by
  obtain ⟨E, hE⟩ := JointGeometry.Smooth.euclideanAtlasExists N
  have hs := smooth_scaledVector B E hE
  obtain ⟨hh, hcomp⟩ := Geo06.TangentDifferential.differential_comp_eq SV B.total E
    f scaledVector hf hs x
  obtain ⟨_, _, ys, IX, J, _, hys, _, hJ, hj⟩ :=
    Geo06.TangentDifferential.differential_jacobian_of_compatible_charts
      SV E (scaledVector ∘ f) hh x c (euclideanChart N)
      (atlasChart_compatible SV x c hc hx)
      (atlasChart_compatible E _ _ hE (mem_univ _))
  have hJc : IsChartCoordinates E (scaledVector (f x)) (euclideanChart N) J := ⟨ys, hys, hJ⟩
  let z : openZero n N := ⟨f x, hz⟩
  let L := differentialValue SV B.total f hf x
  let D := differentialValue B.total E scaledVector hs z.val
  let K := differentialValue B.zero B.total Subtype.val B.zero_embedding.1 z
  have hsum : L.range ⊔ K.range = ⊤ :=
    ((Geo06.TransverseInverseImage.smooth_transverseAt_iff SV B.total (openZero n N)
      B.zero f hf B.zero_embedding.1 x hz).mp ht) L K
      (Geo06.TangentDifferential.differential_spec SV B.total f hf x)
      (Geo06.TangentDifferential.differential_spec B.zero B.total Subtype.val B.zero_embedding.1 z)
  have hR : (D.comp L).range = D.range := by
    let X := pointDerivations (germEvaluation SV x)
    let Y := pointDerivations (germEvaluation B.total z.val)
    let Z := pointDerivations (germEvaluation E (scaledVector z.val))
    exact @range_comp_eq_of_sup_ker X Y Z X.addCommGroup X.module Y.addCommGroup Y.module
      Z.addCommGroup Z.module D L K.range (differential_scaledVector_annihilates B E hs z) hsum
  have hj' := hj V (fun y => (H y).2.2) hV (hcx.symm ▸ x.property) hH.snd.snd he
  rw [hcomp, hcx] at hj'
  have hm := map_range_of_intertwining IX J (D.comp L)
    (fderiv ℝ (fun y => (H y).2.2) x.val).toLinearMap hj'
  rw [← hm, hR, ← LinearMap.range_comp]
  exact normal_coordinate_range B E hE hs z J hJc

end Coordinates

section Smoothing

open JointGeometry.RelativeTransverse
open private continuous_intervalProduct from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseGeometry
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.EmbeddedData
open SmoothManifolds.RelativeManifoldApproximation

/-- Approximate only in the open disk bundle. The graph constraint keeps
the zeros inside the region where the approximation is used at full time. -/
private theorem smoothNearZero {q n N : ℕ} (B : BundleModels n N)
    (f : C(Euclidean q, FiniteThom n (Fin N)))
    (hK : IsCompact (f ⁻¹' zeroSection n N)) {U : Set (Euclidean q)}
    (hU : IsOpen U) (hKU : f ⁻¹' zeroSection n N ⊆ U)
    (hUb : ∀ x ∈ U, f x ≠ basepoint onSphere) :
    ∃ (g : C(Euclidean q, FiniteThom n (Fin N))) (_ : f.HomotopyRel g Uᶜ)
      (V : Set (Euclidean q)), IsOpen V ∧ V ⊆ U ∧
      g ⁻¹' zeroSection n N ⊆ V ∧
      (∀ x ∈ V, g x ≠ basepoint onSphere) ∧
      ContDiffOn ℝ ∞ (coordinates ∘ g) V := by
  classical
  obtain ⟨S, hS⟩ := JointGeometry.Smooth.euclideanAtlasExists q
  obtain ⟨SU, _, hSU, _⟩ := SmoothManifolds.exists_openSubset_smoothManifold S U hU
  obtain ⟨W, hW, hKW, hWU, _⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨V, hV, hKV, hVW, _⟩ := exists_open_between_and_isCompact_closure hK hW hKW
  have hVU : V ⊆ U := fun _ hx => hWU (subset_closure (hVW (subset_closure hx)))
  let fU : U → OpenDisk n N := fun x => ⟨f x.val, hUb x.val x.property⟩
  let O : Set (U × OpenDisk n N) :=
    (Subtype.val ∘ Prod.fst) ⁻¹' V ∪ Prod.snd ⁻¹' (openZero n N)ᶜ
  have hO : IsOpen O :=
    (hV.preimage (continuous_subtype_val.comp continuous_fst)).union
      (((isClosed_zeroSection n N).preimage continuous_subtype_val).isOpen_compl.preimage continuous_snd)
  have hgraph (x : U) : (x, fU x) ∈ O := by
    by_cases hx : x.val ∈ V
    · exact Or.inl hx
    · exact Or.inr (fun hz => hx (hKV hz))
  obtain ⟨G, hG, _, H, hH, h0, h1, _, hcontrol, _⟩ :=
    relative_manifold_approximation SU B.total ∅ fU O isClosed_empty
      ((f.continuous.comp continuous_subtype_val).subtype_mk _)
      (by intro x; exact (notMem_empty x.val x.property).elim) hO hgraph
  have hzero (x : U) : H ((0 : I), x) = fU x := h0 x
  have hone (x : U) : H ((1 : I), x) = G x := h1 x
  obtain ⟨ρ, hρone, hρzero, hρrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, Euclidean q)) (n := ⊤)
      isClosed_closure (by rw [hW.interior_eq]; exact hVW)
  let weight : C(Euclidean q, I) := ⟨fun x => ⟨ρ x, hρrange x⟩,
    ρ.contMDiff.continuous.subtype_mk _⟩
  let L (p : I × Euclidean q) : FiniteThom n (Fin N) :=
    if hp : p.2 ∈ U then (H (intervalProduct p.1 (weight p.2), ⟨p.2, hp⟩)).val else f p.2
  have hfix (t : I) (x : Euclidean q) (hx : x ∉ W) : L (t, x) = f x := by
    unfold L
    split
    · rename_i hxU
      have ht : intervalProduct t (weight x) = 0 := by
        apply Subtype.ext
        change (t : ℝ) * ρ x = 0
        rw [hρzero x hx, mul_zero]
      rw [ht, hzero]
    · rfl
  have hcU : ContinuousOn L (Prod.snd ⁻¹' U) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let P : (Prod.snd ⁻¹' U : Set (I × Euclidean q)) → I × U :=
      fun p => (intervalProduct p.val.1 (weight p.val.2), ⟨p.val.2, p.property⟩)
    have hP : Continuous P :=
      (continuous_intervalProduct.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (weight.continuous.comp (continuous_snd.comp continuous_subtype_val)))).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    convert continuous_subtype_val.comp (hH.comp hP) using 1
    funext p
    exact dite_eq_left p.property
  have hc : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p.2 ∈ U
    · exact hcU.continuousAt ((hU.preimage continuous_snd).mem_nhds hp)
    · have hne : p.2 ∉ closure W := fun hw => hp (hWU hw)
      refine (f.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_snd).eventually_mem hne]
        with z hz
      exact (hfix z.1 z.2 (fun hw => hz (subset_closure hw))).symm
  let g : C(Euclidean q, FiniteThom n (Fin N)) :=
    ⟨fun x => L (1, x), hc.comp (continuous_const.prodMk continuous_id)⟩
  let J : f.HomotopyRel g Uᶜ :=
    { toHomotopy :=
        { toContinuousMap := ⟨L, hc⟩
          map_zero_left := by
            intro x
            unfold L
            split
            · have ht : intervalProduct 0 (weight x) = 0 := Subtype.ext (zero_mul _)
              rw [ht, hzero]
            · rfl
          map_one_left := fun _ => rfl }
      prop' := fun t x hx => hfix t x (fun hw => hx (hWU (subset_closure hw))) }
  have hGV (x : V) : g x.val = (G ⟨x.val, hVU x.property⟩).val := by
    have hρ : ρ x.val = 1 := hρone.self_of_nhdsSet _ (subset_closure x.property)
    have ht : intervalProduct 1 (weight x.val) = 1 := Subtype.ext (by
      change (1 : ℝ) * ρ x.val = 1
      rw [hρ, mul_one])
    change L (1, x.val) = _
    unfold L
    rw [dite_eq_left (hVU x.property), ht, hone]
  refine ⟨g, J, V, hV, hVU, ?_, fun x hx => hGV ⟨x, hx⟩ ▸ (G ⟨x, hVU hx⟩).property, ?_⟩
  · intro x hz
    by_contra hxV
    by_cases hxU : x ∈ U
    · have hz' : (H (intervalProduct 1 (weight x), ⟨x, hxU⟩)).val ∈ zeroSection n N := by
        change L (1, x) ∈ zeroSection n N at hz
        simpa only [L, dite_eq_left hxU] using hz
      exact (hcontrol (intervalProduct 1 (weight x)) ⟨x, hxU⟩).elim hxV (fun h => h hz')
    · have he : g x = f x := (J.apply_one x).symm.trans (J.eq_fst 1 hxU)
      change g x ∈ zeroSection n N at hz
      rw [he] at hz
      exact hxV (hKV hz)
  · let K (x : Euclidean q) : ThomCoordinates N :=
      if hx : x ∈ U then coordinates (G ⟨x, hx⟩).val else coordinates (g x)
    have hK : ContDiffOn ℝ ∞ K U := by
      apply contDiffOn_of_vectorSmooth hU S hS SU hSU
      intro x
      exact ((smooth_openDisk_iff_coordinates SU B G).mp hG x).congr
        (Filter.Eventually.of_forall fun y => by simp only [K, dite_eq_left y.property])
    apply (hK.mono hVU).congr
    intro x hx
    change coordinates (g x) = K x
    rw [hGV ⟨x, hx⟩]
    simp only [K, dite_eq_left (hVU hx)]

end Smoothing

section EmbeddedPreimage

open JointGeometry.RelativeTransverse
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MapClassData
open SmoothManifolds.EmbeddedData SmoothManifolds.FiniteRegularityData
open SmoothManifolds.RelativeManifoldApproximation
open SmoothManifolds.GoodProjectionData
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TransverseInverseImage (TransverseAt)
open private atlasBoundary_euclidean from MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds

private theorem restriction_embedding {q : ℕ} {V : Set (Euclidean q)} (hV : IsOpen V)
    (S : SmoothManifold q .euclidean (Euclidean q)) (hS : euclideanChart q ∈ S.smoothStructure.val)
    (SV : SmoothManifold q .euclidean V)
    (hSV : SV.smoothStructure.val = maximalExtension ⊤ (openSubsetAtlas S.smoothStructure.val V hV))
    (hi : IsSmoothMap SV S Subtype.val) : IsSmoothEmbedding SV S Subtype.val := by
  refine ⟨hi, Subtype.val_injective, ?_, ⟨Topology.IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩⟩
  intro x
  obtain ⟨c, hc, hxc, hcv⟩ := exists_restrictionChart S hS hV SV hSV x
  have hi1 := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hi
  apply (SmoothManifolds.MapClasses.chart_invariants SV S Subtype.val hi1 x c _
    hc hS hxc (mem_univ _)).2.1.mpr
  have he : chartDerivative c (euclideanChart q) Subtype.val x =
      ContinuousLinearMap.id ℝ (Euclidean q) := by
    apply SmoothManifolds.FiniteRegularity.coordinateDerivative_eq
    · exact hxc
    · exact ⟨id, hasFDerivAt_id _, Filter.Eventually.of_forall hcv⟩
  rw [he]
  exact fun _ _ h => h

/-- The tangent space lies in the kernel of every local defining map.
Equality follows when that map has the full codimension as rank. -/
private theorem ambientTangent_eq_ker {d n N : ℕ}
    (E : Embedded d n) (H : Euclidean (d + n) → Euclidean N)
    {x : E.carrier} (hH : DifferentiableAt ℝ H x.val)
    (hz : ∀ y : E.carrier, H y.val = 0)
    (hr : Module.finrank ℝ (fderiv ℝ H x.val).toLinearMap.range = n) :
    JointGeometry.Smooth.ambientTangent E.manifold Subtype.val x =
      (fderiv ℝ H x.val).toLinearMap.ker := by
  obtain ⟨c, hc, hxc⟩ := E.manifold.smoothStructure.property.1.1 x
  let e := euclideanChart (d + n)
  let D := chartDerivative c e Subtype.val x
  have hD : HasCoordinateDerivative c Subtype.val x D :=
    SmoothManifolds.FiniteRegularity.chartDerivative_exists ⊤ (by simp) c e Subtype.val x
      ((E.embedding.1 x).2 c hc e E.standard hxc (mem_univ _))
  obtain ⟨F, hF, hFx⟩ := hD
  have hFx' : F (c x).val = x.val := hFx.eq_of_nhds
  have hFD : HasFDerivAt (H ∘ F) ((fderiv ℝ H x.val).comp D) (c x).val :=
    ((show HasFDerivAt H (fderiv ℝ H x.val) (F (c x).val) by rw [hFx']; exact hH.hasFDerivAt).comp _ hF)
  have heq : ∀ᶠ y in 𝓝 x, (H ∘ F) (c y).val = (0 : Euclidean N) :=
    hFx.mono fun y hy => by
      change F (c y).val = y.val at hy
      change H (F (c y).val) = 0
      rw [hy, hz]
  have hD0 : (fderiv ℝ H x.val).comp D = 0 := by
    calc
      _ = coordinateDerivative c (fun _ => (0 : Euclidean N)) x :=
        (SmoothManifolds.FiniteRegularity.coordinateDerivative_eq _ _ _ hxc _ ⟨_, hFD, heq⟩).symm
      _ = 0 := SmoothManifolds.FiniteRegularity.coordinateDerivative_eq _ _ _ hxc _
        ⟨fun _ => 0, hasFDerivAt_const _ _, Filter.Eventually.of_forall fun _ => rfl⟩
  have hDinj : Function.Injective D :=
    (SmoothManifolds.MapClasses.chart_invariants E.manifold E.ambient Subtype.val
      (SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) E.embedding.1)
      x c e hc E.standard hxc (mem_univ _)).2.1.mp (E.embedding.2.2.1 x)
  change JointGeometry.Smooth.ambientTangent E.manifold Subtype.val x = _
  rw [show JointGeometry.Smooth.ambientTangent E.manifold Subtype.val x = D.toLinearMap.range from
    SmoothManifolds.EuclideanTubular.ambientTangent_eq_chart E.manifold Subtype.val E.ambient E.standard
      E.embedding.1 x c hc hxc]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun (congrArg DFunLike.coe hD0) v)
  · have hs := (fderiv ℝ H x.val).toLinearMap.finrank_range_add_finrank_ker
    have hdim (k : ℕ) : Module.finrank ℝ (Euclidean k) = k := by
      simp [Euclidean]
    rw [hr, hdim] at hs
    rw [LinearMap.finrank_range_of_inj hDinj, hdim]
    omega

private theorem embeddedPreimage {d n N : ℕ} {V : Set (Euclidean (d + n))}
    (B : BundleModels n N)
    (S : SmoothManifold (d + n) .euclidean (Euclidean (d + n)))
    (hS : euclideanChart (d + n) ∈ S.smoothStructure.val)
    (hV : IsOpen V) (SV : SmoothManifold (d + n) .euclidean V)
    (hSV : SV.smoothStructure.val = maximalExtension ⊤ (openSubsetAtlas S.smoothStructure.val V hV))
    (hi : IsSmoothMap SV S Subtype.val)
    (f : V → OpenDisk n N) (hf : IsSmoothMap SV B.total f)
    (hface : IsContDiffAtlas ⊤ (boundaryAtlas SV.smoothStructure.val))
    (ht : ∀ x (hx : f x ∈ openZero n N),
      TransverseAt SV.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 f x hx)
    {Z : Set (Euclidean (d + n))} (hZV : Z ⊆ V) (hZ : IsCompact Z)
    (hz : ∀ x : V, f x ∈ openZero n N ↔ x.val ∈ Z) :
    ∃ E : Embedded d n, E.carrier = Z := by
  let e : (f ⁻¹' openZero n N) ≃ₜ Z :=
    { toFun := fun x => ⟨x.val.val, (hz x.val).mp x.property⟩
      invFun := fun x => ⟨⟨x.val, hZV x.property⟩, (hz _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hcompact : IsCompact (f ⁻¹' openZero n N) := by
    let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
    let : CompactSpace (f ⁻¹' openZero n N) := e.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have htf (x : atlasBoundary SV.smoothStructure.val) (hx : f x.val ∈ openZero n N) :
      TransverseAt hface.1 B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1
        (fun y => f y.val) x hx := by
    have h : x.val ∈ (∅ : Set V) :=
      (Set.ext_iff.mp (atlasBoundary_euclidean SV.smoothStructure.val) x.val).mp x.property
    exact (notMem_empty _ h).elim
  have hP := compact_transverse_preimage SV B.total B.zero f hf B.zero_embedding
    B.total_boundary B.zero_boundary hface ht htf hcompact
  have hd : (d + n) - ((n * (N - n) + n) - n * (N - n)) = d := by omega
  rw [hd] at hP
  obtain ⟨_, P, hP, _, _, _⟩ := hP
  let j : (f ⁻¹' openZero n N) → Euclidean (d + n) := fun x => x.val.val
  have hj : IsSmoothEmbedding P S j :=
    SmoothManifolds.TransversePreimage.smoothEmbedding_comp P SV S Subtype.val Subtype.val hP
      (restriction_embedding hV S hS SV hSV hi)
  have hj' : IsEuclideanImmersion P j := by
    refine ⟨fun x => ⟨(hj.1 x).1, fun c hc hx => (hj.1 x).2 c hc _ hS hx (mem_univ _)⟩, ?_⟩
    intro c hc x hx
    exact (SmoothManifolds.MapClasses.chart_invariants P S j
      (SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) hj.1)
      x c _ hc hS hx (mem_univ _)).2.1.mp (hj.2.2.1 x)
  have hjZ : IsEuclideanImmersion (transportedManifold P e) (Subtype.val : Z → _) :=
    euclideanImmersion_transport P e j hj'
  have hEmb := euclideanImmersion_isSmoothEmbedding (transportedManifold P e) S hS
    Subtype.val hjZ Subtype.val_injective ⟨Topology.IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩
  exact ⟨⟨Z, transportedManifold P e, hZ, S, hS, hEmb⟩, rfl⟩

end EmbeddedPreimage

section Representative

open JointGeometry.RelativeTransverse
open private zeroProjector_diskRepresentative from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverse
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.EmbeddedData

private theorem restrict_homotopy {q n N : ℕ}
    (u : CubicalLoop q (finiteThomStage n N)) (w : C(Euclidean q, FiniteThom n (Fin N)))
    (H : (extendLoop u).HomotopyRel w (cubeInterior q)ᶜ) :
    ∃ v : CubicalLoop q (finiteThomStage n N), GenLoop.Homotopic u v ∧
      ∀ x ∈ cubeInterior q, v (toCube x) = w x := by
  have hc : Continuous (cubePoint 1 : (Fin q → I) → Euclidean q) := by
    apply continuous_pi
    intro i
    unfold cubePoint
    fun_prop
  let v : CubicalLoop q (finiteThomStage n N) :=
    ⟨⟨w ∘ cubePoint 1, w.continuous.comp hc⟩, fun x hx => by
      change w (cubePoint 1 x) = _
      rw [← H.apply_one (cubePoint 1 x), H.eq_fst 1 (cubePoint_boundary hx)]
      change u (toCube (cubePoint 1 x)) = _
      rw [toCube_cubePoint, GenLoop.boundary u x hx]⟩
  refine ⟨v, ⟨?_⟩, fun x hx => by
    change w (cubePoint 1 (toCube x)) = w x
    rw [cubePoint_toCube_of_mem hx]⟩
  exact
    { toContinuousMap := ⟨fun z => H (z.1, cubePoint 1 z.2),
        H.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))⟩
      map_zero_left := fun x => (H.apply_zero (cubePoint 1 x)).trans
        (congrArg u (toCube_cubePoint x))
      map_one_left := fun x => H.apply_one (cubePoint 1 x)
      prop' := fun t x hx => (H.eq_fst t (cubePoint_boundary hx)).trans
        (congrArg u (toCube_cubePoint x)) }

/-- The source-regularity form of the representative theorem. -/
theorem transverseRepresentative_smooth :
    ∀ {d n : ℕ} (f : CubicalLoop (d + n) (thomStage n)),
      ∃ (g : CubicalLoop (d + n) (thomStage n)) (N : ℕ)
        (v : CubicalLoop (d + n) (finiteThomStage n N)) (E : Embedded d n),
        GenLoop.Homotopic f g ∧
        (∀ x, finiteToUniversalThom n N (v x) = g x) ∧
        E.carrier = zeroLocus v ∧
        (∀ x : E.carrier,
          JointGeometry.Smooth.ambientTangent E.manifold Subtype.val x =
            (normalDerivative v x.val).toLinearMap.ker) ∧
        ∃ V : Set (Euclidean (d + n)), IsOpen V ∧ zeroLocus v ⊆ V ∧
          (∀ x ∈ V, (∀ i, |x i| < 1) ∧ v (toCube x) ≠ basepoint onSphere) ∧
          ContDiffOn ℝ ∞ (coordinateMap v) V ∧
          ∀ x ∈ zeroLocus v, ∃ p : Disk n (Fin N),
            p.val.val.2 = 0 ∧ v (toCube x) = diskClass onSphere p ∧
            (normalDerivative v x).toLinearMap.range = plane p.val.val.1 := by
  intro d n f
  obtain ⟨N, u, hu⟩ := exists_finite_lift f
  obtain ⟨B⟩ := bundleModels n N
  let a := extendLoop u
  let U := cubeInterior (d + n) ∩ a ⁻¹' {basepoint onSphere}ᶜ
  have haC : IsCompact (a ⁻¹' zeroSection n N) := by
    rw [show a ⁻¹' zeroSection n N = zeroLocus u from extendLoop_zeroLocus u]
    exact isCompact_zeroLocus u
  have hbClosed : IsClosed ({basepoint onSphere} : Set (FiniteThom n (Fin N))) := by
    have h := (coordinates_isClosedEmbedding n N).isEmbedding
    have : T2Space (FiniteThom n (Fin N)) := h.t2Space
    exact isClosed_singleton
  have hU : IsOpen U := (isOpen_cubeInterior _).inter (hbClosed.isOpen_compl.preimage a.continuous)
  have haU : a ⁻¹' zeroSection n N ⊆ U := by
    intro x hx
    refine ⟨zeroLocus_inside_cube u ((extendLoop_zeroLocus u) ▸ hx), ?_⟩
    change a x ≠ basepoint onSphere
    intro he
    change a x ∈ zeroSection n N at hx
    rw [he] at hx
    exact basepoint_not_mem_zeroSection n N hx
  obtain ⟨b, H, V, hV, hVU, hbz, hbb, hb⟩ := smoothNearZero B a haC hU haU
    (fun _ hx => hx.2)
  obtain ⟨S, hS⟩ := JointGeometry.Smooth.euclideanAtlasExists (d + n)
  obtain ⟨SV, _, hSV, hi⟩ := SmoothManifolds.exists_openSubset_smoothManifold S V hV
  have hbs : IsSmoothMap SV B.total (fun x : V => ⟨b x.val, hbb x.val x.property⟩) :=
    (smooth_openDisk_iff_coordinates SV B _).mpr (vectorSmooth_of_contDiffOn S hS SV hi hV hb)
  obtain ⟨w, J, hwz, wV, hwV, hws, hface, htrans, _⟩ :=
    perturbNearZero S B b hV SV hi hbz hbb hbs
  have hVI : V ⊆ cubeInterior (d + n) := fun _ hx => (hVU hx).1
  let H' : a.HomotopyRel b (cubeInterior (d + n))ᶜ :=
    { toHomotopy := H.toHomotopy
      prop' := fun t x hx => H.eq_fst t (fun h => hx h.1) }
  let J' : b.HomotopyRel w (cubeInterior (d + n))ᶜ :=
    { toHomotopy := J.toHomotopy
      prop' := fun t x hx => J.eq_fst t (fun h => hx (hVI h)) }
  obtain ⟨v, huv, hv⟩ := restrict_homotopy u w (H'.trans J')
  have hZ : zeroLocus v = w ⁻¹' zeroSection n N := by
    rw [← extendLoop_zeroLocus v]
    ext x
    constructor
    · intro hx
      have hxi := zeroLocus_inside_cube v ((extendLoop_zeroLocus v) ▸ hx)
      change v (toCube x) ∈ zeroSection n N at hx
      rw [hv x hxi] at hx
      exact hx
    · intro hx
      change v (toCube x) ∈ zeroSection n N
      rw [hv x (hVI (hwz hx))]
      exact hx
  have hZV : zeroLocus v ⊆ V := hZ.symm ▸ hwz
  have hz (x : V) : wV x ∈ openZero n N ↔ x.val ∈ zeroLocus v := by
    change (wV x).val ∈ zeroSection n N ↔ _
    rw [hwV, hZ]
    rfl
  have hc : ContDiffOn ℝ ∞ (coordinateMap v) V := by
    apply contDiffOn_of_vectorSmooth hV S hS SV hSV
    intro x
    exact ((smooth_openDisk_iff_coordinates SV B wV).mp hws x).congr
      (Filter.Eventually.of_forall fun y => by
        change coordinates (wV y).val = coordinates (v (toCube y.val))
        rw [hv _ (hVI y.property), hwV])
  have hplane (x : Euclidean (d + n)) (hx : x ∈ zeroLocus v) :
      ∃ p : Disk n (Fin N), p.val.val.2 = 0 ∧ v (toCube x) = diskClass onSphere p ∧
        (normalDerivative v x).toLinearMap.range = plane p.val.val.1 := by
    let y : V := ⟨x, hZV hx⟩
    obtain ⟨c, hc', hyc, he⟩ := exists_restrictionChart S hS hV SV hSV y
    have hyz := (hz y).mpr hx
    have heq : (fun z => (coordinateMap v (c z).val).2.2) =ᶠ[𝓝 y]
        (fun z => (coordinates (wV z).val).2.2) :=
      Filter.Eventually.of_forall fun z => by
        change (coordinateMap v (c z).val).2.2 = (coordinates (wV z).val).2.2
        rw [he z]
        change (coordinates (v (toCube z.val))).2.2 = (coordinates (wV z).val).2.2
        rw [hv _ (hVI z.property), hwV]
    have hr := finiteThom_vectorDerivative_range B SV c hc' wV hws (coordinateMap v) hV hc
      y hyc (he y) heq hyz (htrans y hyz)
    let z : openZero n N := ⟨wV y, hyz⟩
    let p := diskRepresentative z.val
    have hp : p.val.val.2 = 0 :=
      (diskClass_mem_zeroSection_iff p).mp (diskRepresentative_class z.val ▸ hyz)
    have hval : v (toCube x) = diskClass onSphere p := by
      rw [hv _ (hVI y.property), ← hwV y, diskRepresentative_class]
    exact ⟨p, hp, hval, hr.trans (congrArg plane (zeroProjector_diskRepresentative z))⟩
  obtain ⟨E, hE⟩ := embeddedPreimage B S hS hV SV hSV hi wV hws hface htrans
    hZV (isCompact_zeroLocus v) hz
  have htan (x : E.carrier) :
      JointGeometry.Smooth.ambientTangent E.manifold Subtype.val x =
        (normalDerivative v x.val).toLinearMap.ker := by
    have hx : x.val ∈ zeroLocus v := hE ▸ x.property
    apply ambientTangent_eq_ker E (fun y => (coordinateMap v y).2.2)
      ((hc.contDiffAt (hV.mem_nhds (hZV hx))).snd.snd.differentiableAt (by decide))
    · intro y
      have hy : y.val ∈ zeroLocus v := hE ▸ y.property
      let z : V := ⟨y.val, hZV hy⟩
      change (coordinates (v (toCube y.val))).2.2 = 0
      rw [hv _ (hVI z.property), ← hwV z]
      exact scaledVector_zero ⟨wV z, (hz z).mpr hy⟩
    · obtain ⟨p, _, _, hr⟩ := hplane x.val hx
      change Module.finrank ℝ (normalDerivative v x.val).toLinearMap.range = n
      rw [hr]
      exact planeRank _
  let i : BasedMap (finiteThomStage n N) (thomStage n) :=
    ⟨⟨finiteToUniversalThom n N, (continuousThomInclusion n N).2⟩, rfl⟩
  have hiu : mapLoop i u = f := Subtype.ext (ContinuousMap.ext hu)
  refine ⟨mapLoop i v, N, v, E, hiu ▸ mapLoop_homotopic i huv, fun _ => rfl, hE, htan,
    V, hV, hZV, fun x hx => ⟨hVI hx, ?_⟩, hc, hplane⟩
  rw [hv x (hVI hx), ← hwV ⟨x, hx⟩]
  exact (wV ⟨x, hx⟩).property

/-- Every based loop has a finite-stage transverse representative with its
compact embedded zero locus. -/
theorem TransverseRepresentative.transverseRepresentative :
    Specs.TransverseRepresentative.expected := by
  intro d n f
  obtain ⟨g, N, v, E, hfg, hlift, hcarrier, htangent, htransverse⟩ :=
    transverseRepresentative_smooth f
  exact ⟨g, hfg, ⟨{
    ambientDim := N
    loop := v
    lifts := hlift
    transverse := htransverse
    preimage := E
    carrier_eq := hcarrier
    tangent_eq := htangent }⟩⟩

end Representative

end

end JointGeometry.PT
