import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EuclideanTubular
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.MetricImmersionNormal
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularParametrizations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BundleDiscShrinking
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.TubularLocalGeometry
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleTubularGlobalization

/-! Orthogonal normal addition on the intrinsic quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.style.haveILetI false

namespace Geo06.EuclideanTubular

open _root_.SmoothManifolds (ModelKind manifoldContDiff_comp manifoldContDiff_id
  manifoldContDiff_of_le manifoldContDiffAt_congr coordinateGerm)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.MetricSplittingData
open _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.EmbeddedData _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.FiniteRegularityData
open _root_.SmoothManifolds.FrameData _root_.SmoothManifolds.PartitionData
open Specs.Geo06.EuclideanTubular
open Specs.Geo06.TubularParametrizations
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue)
open Bundle Set Filter Topology

namespace Local

variable {m a : ℕ} {Q : Set (Euclidean a)}
  {S : SmoothManifold m .euclidean Q}
  {A : SmoothManifold a .euclidean (Euclidean a)}

variable (hA : euclideanChart a ∈ A.smoothStructure.val)
  (N : NormalBundle S A (Subtype.val : Q → Euclidean a))

local notation "ν" => NormalFiber N
local notation "Z" => NormalTotal N

private theorem ambientCoordinates_smooth
    {l : ℕ} {b : ModelKind} {X : Type} [TopologicalSpace X]
    (R : SmoothManifold l b X) :
    letI := N.ambientTangent.topology
    ∀ (f : X → SmoothManifolds.TangentBundleData.TotalSpace A),
      (∀ p, ManifoldSmoothAt R.smoothStructure.val
        N.ambientTangent.manifold.smoothStructure.val f p) →
      ∀ p, VectorSmoothAt R.smoothStructure.val
        (fun x => N.ambientTangent.fiberCoordinates.equiv (euclideanChart a)
          hA (f x).1 (mem_univ _) (f x).2) p := by
  letI := N.ambientTangent.topology
  intro f hf p
  have hs := SmoothManifolds.TangentBundle.chartFiber_smoothAt A N.ambientTangent R f p
    (euclideanChart a) hA (mem_univ _) (hf p)
  apply SmoothManifolds.FrameData.VectorSmoothAt.congr hs
  exact Eventually.of_forall (fun x => SmoothManifolds.TangentBundle.chartFiber_eq A
    N.ambientTangent (euclideanChart a) hA (f x) (mem_univ _))

private theorem smooth_pullback_to_tangent :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := N.ambientTangent.topology
    IsSmoothMap N.pullback.space.bundle.totalManifold N.ambientTangent.manifold
      (fun z => (⟨z.proj.val, z.snd⟩ : SmoothManifolds.TangentBundleData.TotalSpace A)) := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := N.ambientTangent.topology
  exact manifoldContDiff_comp _ _ _ _
    N.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1
    _ _ N.pullback.canonical_smooth N.ambientRealization.smooth_to_original

private theorem gram_smooth (i j : Fin a) (k : TangentIndex A) :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    let B := N.pullback.space.bundle
    SmoothOnBase S (fun p => dotProduct
      (ambientCoordinates hA N p ((B.trivialization k).symm p (Pi.single i 1)))
      (ambientCoordinates hA N p ((B.trivialization k).symm p (Pi.single j 1)))) (B.baseSet k) := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := N.ambientTangent.topology
  let B := N.pullback.space.bundle
  intro _ p hp
  have hopen : IsOpen (B.baseSet k) :=
    (B.trivialization_baseSet k) ▸ (B.trivialization k).open_baseSet
  have hsection (v : Euclidean a) : ManifoldSmoothAt S.smoothStructure.val
      B.totalManifold.smoothStructure.val
      (fun x => ⟨x, (B.trivialization k).symm x v⟩) p := by
    apply SmoothManifolds.Frames.smoothAt_from_trivialization B S.smoothStructure.property.1 k hp
      (manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1 p)
      (SmoothManifolds.FrameData.VectorSmoothAt.const _ v p) (fun _ => rfl)
    filter_upwards [hopen.mem_nhds hp] with x hx
    exact (B.fiberCoordinates k x hx).apply_symm_apply v
  have hs (v : Euclidean a) : VectorSmoothAt S.smoothStructure.val
      (fun x => ambientCoordinates hA N x ((B.trivialization k).symm x v)) p := by
    let F : Bundle.TotalSpace (Euclidean a) (fun x : Q => TangentSpace A x.val) →
        SmoothManifolds.TangentBundleData.TotalSpace A := fun z => ⟨z.proj.val, z.snd⟩
    have hF := ambientCoordinates_smooth hA N B.totalManifold F (smooth_pullback_to_tangent N)
    exact (hF _).comp B.totalManifold.smoothStructure.property.1.1 (hsection v)
  change VectorSmoothAt _ _ _
  unfold dotProduct
  apply SmoothManifolds.FrameData.VectorSmoothAt.sum
  intro l
  have hli := (hs (Pi.single i 1)).postcomp (ContinuousLinearMap.proj (R := ℝ) l).contDiff
  have hlj := (hs (Pi.single j 1)).postcomp (ContinuousLinearMap.proj (R := ℝ) l).contDiff
  exact (hli.prod hlj).postcomp (contDiff_fst.mul contDiff_snd)

private noncomputable def euclideanMetric :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    SmoothFiberMetric N.pullback.space.bundle := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  let form (p : Q) : LinearMap.BilinForm ℝ (TangentSpace A p.val) :=
    ∑ j : Fin a, LinearMap.BilinForm.linMulLin
      ((LinearMap.proj j).comp (ambientCoordinates hA N p).toLinearMap)
      ((LinearMap.proj j).comp (ambientCoordinates hA N p).toLinearMap)
  have hform (p : Q) (u v : TangentSpace A p.val) :
      form p u v = dotProduct (ambientCoordinates hA N p u) (ambientCoordinates hA N p v) := by
    simp [form, dotProduct]
  refine ⟨form, ?_, ?_, ?_⟩
  · intro p u v
    rw [hform, hform, dotProduct_comm]
  · intro p u hu
    rw [hform]
    have hu' : ambientCoordinates hA N p u ≠ 0 := by
      simpa only [map_zero] using
        (ambientCoordinates hA N p).injective.ne hu
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr hu'))
  · intro k i j p hp
    simpa only [hform] using gram_smooth hA N i j k p hp

private theorem euclideanMetric_apply :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    ∀ p u v, (euclideanMetric hA N).form p u v =
      dotProduct (ambientCoordinates hA N p u) (ambientCoordinates hA N p v) := by
  intro p u v
  simp [euclideanMetric, dotProduct]

private theorem orthogonalLift_exists
    (hi : IsSmoothEmbeddingValue S A Subtype.val) :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := normalTopology N
    ∃ t : SmoothBundleMorphism (normalBundle N) N.pullback.space.bundle,
      IsOrthogonalLift hA N t.linearMap := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := normalTopology N
  let g := euclideanMetric hA N
  obtain ⟨_, hcompl, H, hincl, e, he⟩ :=
    (MetricImmersionNormal.metric_normal S A Subtype.val hi.2 hi.1.1).2 N g
  letI := H.topology
  let t (p : Q) : ν p →ₗ[ℝ] TangentSpace A p.val :=
    (orthogonal N.pullback.space.bundle g (fun x => (N.differential x).range) p).subtype.comp
      (e.equiv p).symm.toLinearMap
  have hts : IsSmoothMap (normalBundle N).totalManifold N.pullback.space.bundle.totalManifold
      (fun q : Z => ⟨q.proj, t q.proj q.snd⟩) :=
    manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ H.bundle.totalManifold.smoothStructure.property.1.1
      _ _ e.inverse_smooth hincl
  have hright (p : Q) (v : ν p) : normalProjection N p (t p v) = v :=
    (he p ((e.equiv p).symm v)).symm.trans ((e.equiv p).apply_symm_apply v)
  have horth (p : Q) (v : ν p) (w : TangentSpace S p) :
      dotProduct (ambientCoordinates hA N p (N.differential p w))
        (ambientCoordinates hA N p (t p v)) = 0 := by
    rw [← euclideanMetric_apply hA N]
    exact ((e.equiv p).symm v).property (N.differential p w) ⟨w, rfl⟩
  refine ⟨⟨t, hts⟩, hright, horth, ?_, hts⟩
  intro p v u hu horthu
  have hproj : normalProjection N p (u - t p v) = 0 := by
    rw [(normalProjection N p).map_sub, hu, hright, sub_self]
  have him : u - t p v ∈ (N.differential p).range :=
    (Submodule.Quotient.mk_eq_zero _).mp hproj
  have hCu : u ∈ orthogonal N.pullback.space.bundle g (fun x => (N.differential x).range) p := by
    rintro _ ⟨w, rfl⟩
    change g.form p (N.differential p w) u = 0
    rw [euclideanMetric_apply hA N]
    exact horthu w
  have hCt : t p v ∈ orthogonal N.pullback.space.bundle g (fun x => (N.differential x).range) p :=
    ((e.equiv p).symm v).property
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp (hcompl p).disjoint _ him
    (Submodule.sub_mem _ hCu hCt))

private noncomputable def addition
    (t : (p : Q) → ν p →ₗ[ℝ] TangentSpace A p.val) (z : Z) : Euclidean a :=
  z.proj.val + ambientCoordinates hA N z.proj (t z.proj z.snd)

private theorem addition_zero
    (t : (p : Q) → ν p →ₗ[ℝ] TangentSpace A p.val) (p : Q) :
    addition hA N t ⟨p, 0⟩ = p.val := by simp [addition]

private theorem addition_smooth (hi : IsSmoothMap S A Subtype.val) :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := normalTopology N
    ∀ t : SmoothBundleMorphism (normalBundle N) N.pullback.space.bundle,
      SmoothManifolds.GoodProjectionData.IsSmoothEuclidean (normalBundle N).totalManifold
        (addition hA N t.linearMap) := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := normalTopology N
  letI := N.ambientTangent.topology
  intro t
  have hD := ambientCoordinates_smooth hA N N.ambientTangent.manifold id
    (manifoldContDiff_id (⊤ : ℕ∞) _ N.ambientTangent.manifold.smoothStructure.property.1)
  have hid : SmoothManifolds.GoodProjectionData.IsSmoothEuclidean A id := fun x =>
    SmoothManifolds.TubularLocalGeometry.smoothAt_target_chart _ _ id x
      (manifoldContDiff_id (⊤ : ℕ∞) _ A.smoothStructure.property.1 x)
      (euclideanChart a) hA (mem_univ _)
  exact SmoothManifolds.TubularLocalGeometry.normal_addition_smooth N hi id hid
    (fun p => (N.ambientTangent.fiberCoordinates.equiv (euclideanChart a)
      hA p (mem_univ _)).toLinearMap) hD t


private theorem addition_derivative
    (t : (p : Q) → ν p →ₗ[ℝ] TangentSpace A p.val)
    (hF : letI := normalTopology N
      SmoothManifolds.GoodProjectionData.IsSmoothEuclidean (normalBundle N).totalManifold (addition hA N t))
    (p k : Q) (hpk : letI := normalTopology N; p ∈ (normalBundle N).baseSet k)
    (c : ModelChart m .euclidean Q) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source) :
    letI := normalTopology N
    let B := normalBundle N
    let b := bundleChart B.coordinates (B.trivialization k) c
    let K := ((ambientCoordinates hA N p).toLinearMap.comp
      ((t p).comp (B.fiberCoordinates k p hpk).symm.toLinearMap)).toContinuousLinearMap
    (coordinateDerivative b (addition hA N t) ⟨p, 0⟩).comp
      B.coordinates.linearEquiv.toContinuousLinearMap =
      (chartDerivative c (euclideanChart a) Subtype.val p).coprod K := by
  letI := normalTopology N
  let B := normalBundle N
  let b := bundleChart B.coordinates (B.trivialization k) c
  let K := ((ambientCoordinates hA N p).toLinearMap.comp
    ((t p).comp (B.fiberCoordinates k p hpk).symm.toLinearMap)).toContinuousLinearMap
  have hv : HasFDerivAt
      (fun v => addition hA N t ⟨p, (B.fiberCoordinates k p hpk).symm v⟩) K 0 :=
    K.hasFDerivAt.const_add p.val
  obtain ⟨L, hL, heq⟩ := SmoothManifolds.TubularLocalGeometry.bundle_derivative_at_zero B
    (addition hA N t) Subtype.val p k hpk c hc hp (hF ⟨p, 0⟩)
    (addition_zero hA N t) K hv
  have hb : (⟨p, 0⟩ : Z) ∈ b.source := (mem_bundleChart_source _ _ _ _).mpr
    ⟨(B.trivialization_baseSet k).symm ▸ hpk, hp⟩
  change (coordinateDerivative b (addition hA N t) ⟨p, 0⟩).comp
    B.coordinates.linearEquiv.toContinuousLinearMap = _
  rw [SmoothManifolds.FiniteRegularity.coordinateDerivative_eq b _ _ hb L hL]
  exact heq

private theorem addition_has_local_inverses
    (hi : IsSmoothMap S A Subtype.val) :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := normalTopology N
    ∀ (t : SmoothBundleMorphism (normalBundle N) N.pullback.space.bundle),
      IsOrthogonalLift hA N t.linearMap →
      ∀ p : Q, ∃ e : OpenPartialHomeomorph Z (Euclidean a),
        (⟨p, 0⟩ : Z) ∈ e.source ∧ EqOn e (addition hA N t.linearMap) e.source ∧
        ManifoldSmoothOn A.smoothStructure.val (normalBundle N).totalManifold.smoothStructure.val
          e.symm e.target := by
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := normalTopology N
  intro t ht p
  let B := normalBundle N
  let F := addition hA N t.linearMap
  have hF := addition_smooth hA N hi t
  obtain ⟨k, hk⟩ := B.covers p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let b := bundleChart B.coordinates (B.trivialization k) c
  have hb : (⟨p, 0⟩ : Z) ∈ b.source := (mem_bundleChart_source _ _ _ _).mpr
    ⟨(B.trivialization_baseSet k).symm ▸ hk, hp⟩
  let K := ((ambientCoordinates hA N p).toLinearMap.comp
    ((t.linearMap p).comp (B.fiberCoordinates k p hk).symm.toLinearMap)).toContinuousLinearMap
  have hsum := SmoothManifolds.TubularLocalGeometry.normal_coprod_bijective_coordinates N hi
    t ht.rightInverse p c (euclideanChart a) hc hA hp (mem_univ _) k hk K (fun _ => rfl)
  have hbder := addition_derivative hA N t.linearMap hF p k hk c hc hp
  have hbij : Function.Bijective (chartDerivative b (euclideanChart a) F ⟨p, 0⟩) := by
    change Function.Bijective (coordinateDerivative b F ⟨p, 0⟩)
    have hcomp : Function.Bijective
        ((coordinateDerivative b F ⟨p, 0⟩) ∘ B.coordinates.linearEquiv) := by
      change Function.Bijective ((coordinateDerivative b F ⟨p, 0⟩).comp
        B.coordinates.linearEquiv.toContinuousLinearMap)
      rw [hbder]
      exact hsum
    exact (B.coordinates.linearEquiv.bijective.of_comp_iff _).mp hcomp
  exact SmoothManifolds.EuclideanTubular.local_inverse_of_bijective_chartDerivative
    B.totalManifold A F (SmoothManifolds.TubularLocalGeometry.smoothEuclidean_to_smoothMap
      B.totalManifold F A hA hF) ⟨p, 0⟩ b (euclideanChart a)
    (B.chart_mem k c hc) hA hb (mem_univ _) hbij

private theorem addition_vertical
    (t : (p : Q) → ν p →ₗ[ℝ] TangentSpace A p.val)
    (θ : letI := normalTopology N; Tube (normalBundle N) A)
    (hθ : letI := normalTopology N; θ.map = addition hA N t) (p : Q) (v : ν p) :
    letI := normalTopology N
    θ.IsVerticalImage p v (t p v) := by
  letI := normalTopology N
  obtain ⟨w, hw, _⟩ := Geo06.TubularParametrizations.verticalImage_existsUnique θ p v
  let C := ambientCoordinates hA N p
  have hC := N.ambientTangent.fiberCoordinates.isCoordinates (euclideanChart a)
    hA p.val (mem_univ _)
  obtain ⟨coords, hcoords, hCeq⟩ := hC
  have hcurve : (fun s => (euclideanChart a ((θ.map ∘ fiberRay p v) s)).val) =
        fun s : ℝ => p.val + s • C (t p v) := by
    funext s
    rw [Function.comp_apply, hθ]
    change p.val + C (t p (s • v)) = _
    rw [map_smul, map_smul]
  have hd : HasDerivWithinAt
      (fun s => (euclideanChart a ((θ.map ∘ fiberRay p v) s)).val)
      (C (t p v)) (curveParameterSet .twoSided) 0 := by
    rw [hcurve]
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (C (t p v))).const_add p.val).hasDerivWithinAt
  have heq : w = t p v := by
    apply C.injective
    funext i
    change ambientCoordinates hA N p w i = C (t p v) i
    unfold ambientCoordinates
    rw [hCeq]
    have hi := SmoothManifolds.curve_coordinate_values A p.val (euclideanChart a)
      hA (mem_univ _) .twoSided (θ.map ∘ fiberRay p v) w hw (C (t p v)) hd i
    have hci : coords i = coordinateGerm A p.val (euclideanChart a) hA (mem_univ _) i :=
      Subtype.ext (hcoords i)
    rw [hci]
    exact hi
  exact heq ▸ hw

private theorem addition_tube_derivative
    (t : (p : Q) → ν p →ₗ[ℝ] TangentSpace A p.val)
    (hF : letI := normalTopology N
      SmoothManifolds.GoodProjectionData.IsSmoothEuclidean (normalBundle N).totalManifold (addition hA N t))
    (τ : NormalizedTube N) (hτ : letI := normalTopology N; τ.tube.map = addition hA N t)
    (hi : IsSmoothMap S A Subtype.val) :
    IsAdditionTube hA N t τ := by
  letI := normalTopology N
  refine ⟨fun z => congrFun hτ z, ?_⟩
  intro p k hpk c hc hp w v
  let B := normalBundle N
  let C := N.sourceTangent.fiberCoordinates.equiv c hc p hp
  let Cv := B.fiberCoordinates k p hpk
  let b := bundleChart B.coordinates (B.trivialization k) c
  change coordinateDerivative b τ.tube.map ⟨p, 0⟩
      (B.coordinates.linearEquiv (C w, Cv v)) = _
  rw [hτ]
  have hD := addition_derivative hA N t hF p k hpk c hc hp
  have h := DFunLike.congr_fun hD (C w, Cv v)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply] at h
  refine h.trans ?_
  have hhor := SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative S A Subtype.val hi p
    (N.differential p) (N.isDifferential p) c (euclideanChart a) hc hA hp (mem_univ _)
    C (ambientCoordinates hA N p)
    (N.sourceTangent.fiberCoordinates.isCoordinates c hc p hp)
    (N.ambientTangent.fiberCoordinates.isCoordinates _ hA _ (mem_univ _)) w
  change chartDerivative c (euclideanChart a) Subtype.val p (C w) +
    ambientCoordinates hA N p (t p (Cv.symm (Cv v))) = _
  rw [← hhor, Cv.symm_apply_apply, map_add]

end Local

section Gluing

variable {m a r : ℕ} {Q : Set (Euclidean a)}
  {S : SmoothManifold m .euclidean Q} {A : SmoothManifold a .euclidean (Euclidean a)}
  {ι : Type} {E : Q → Type} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  (B : SmoothVectorBundle S r ι E)

local notation "X" => Bundle.TotalSpace (Euclidean r) E

/-- An open injectivity set inside the locus of smooth local inverses gives a tube. -/
private theorem tube_of_injective
    (F : X → Euclidean a) (hF : IsSmoothMap B.totalManifold A F)
    (O : Set X) (hlocal : ∀ x ∈ O, ∃ e : OpenPartialHomeomorph X (Euclidean a),
      x ∈ e.source ∧ EqOn e F e.source ∧
      ManifoldSmoothOn A.smoothStructure.val B.totalManifold.smoothStructure.val e.symm e.target)
    (V : Set X) (hV : IsOpen V) (hVO : V ⊆ O) (hinj : InjOn F V)
    (hz : ∀ p : Q, (⟨p, 0⟩ : X) ∈ V) (hFz : ∀ p : Q, F ⟨p, 0⟩ = p.val) :
    ∃ θ : Tube B A, θ.source = V ∧ θ.map = F := by
  classical
  let W := F '' V
  have hW : IsOpen W := SmoothManifolds.BundleTubularGlobalization.open_image_of_local_inverses F O
    (fun x hx => by
      obtain ⟨e, hxe, he, _⟩ := hlocal x hx
      exact ⟨e, hxe, he⟩) hV hVO
  let hj : BijOn F V W := ⟨mapsTo_image _ _, hinj, surjOn_image _ _⟩
  let g : W → V := (hj.equiv F).symm
  have hg (y : W) : F (g y).val = y.val :=
    congrArg Subtype.val ((hj.equiv F).apply_symm_apply y)
  refine ⟨⟨V, W, hV, hW, F, hj, fun x _ => hF x, ?_, hz, hFz⟩, rfl, rfl⟩
  intro y
  obtain ⟨e, he, heF, hInv⟩ := hlocal (g y).val (hVO (g y).property)
  have hey : e (g y).val = y.val := (heF he).trans (hg y)
  have hyt : y.val ∈ e.target := hey ▸ e.map_source he
  have hev : e.symm y.val ∈ V := by rw [← hey, e.left_inv he]; exact (g y).property
  have hcont := e.symm.continuousAt hyt
  have ht := continuous_subtype_val.continuousAt (x := y)
  apply manifoldContDiffAt_congr
    (SmoothManifolds.BundleTubularGlobalization.smoothAt_domRestrict hW (hInv y.val hyt))
  filter_upwards [ht.preimage_mem_nhds (e.open_target.mem_nhds hyt),
    (hcont.comp ht).preimage_mem_nhds (hV.mem_nhds hev)] with w hwt hwV
  apply hinj hwV (g w).property
  change F (e.symm w.val) = F (g w).val
  rw [hg w, ← heF (e.map_target hwt), e.right_inv hwt]

end Gluing

private theorem embedding_change_model
    {m a : ℕ} {b : ModelKind} {Q : Set (Euclidean a)}
    {S : SmoothManifold m b Q} {E : SmoothManifold m .euclidean Q}
    {A : SmoothManifold a .euclidean (Euclidean a)}
    (hSE : IsSmoothMap S E id) (hES : IsSmoothMap E S id)
    (he : IsSmoothEmbeddingValue S A Subtype.val) :
    IsSmoothEmbeddingValue E A Subtype.val := by
  let f : Q → Euclidean a := Subtype.val
  have hEf : IsSmoothMap E A f := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    S.smoothStructure.property.1.1 id f hES he.2
  refine ⟨⟨?_, he.1.2⟩, hEf⟩
  intro p
  obtain ⟨c, hc, hp⟩ := E.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hpd⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨e, he', hpe⟩ := A.smoothStructure.property.1.1 (f p)
  have hd1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ f (by simp) he.2
  have he1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ f (by simp) hEf
  have hD := ((SmoothManifolds.MapClasses.chart_invariants S A f hd1 p d e hd he' hpd hpe).2.1).mp
    (he.1.1 p)
  apply ((SmoothManifolds.MapClasses.chart_invariants E A f he1 p c e hc he' hp hpe).2.1).mpr
  have hleft : (chartDerivative d c id p).comp (chartDerivative c d id p) =
      ContinuousLinearMap.id ℝ (Euclidean m) := by
    have hh := SmoothManifolds.FiniteRegularity.chartDerivative_comp (⊤ : ℕ∞) (by simp) c d c id id p hp
      ((hES p).1) ((hES p).2 c hc d hd hp hpd) ((hSE p).2 d hd c hc hpd hp)
    exact hh.symm.trans (SmoothManifolds.FiniteRegularity.chartDerivative_id c p hp)
  have hcinj : Function.Injective (chartDerivative c d id p) := by
    apply Function.LeftInverse.injective (g := chartDerivative d c id p)
    intro x
    exact DFunLike.congr_fun hleft x
  have hchain := SmoothManifolds.FiniteRegularity.chartDerivative_comp (⊤ : ℕ∞) (by simp) c d e id f p hp
    ((hES p).1) ((hES p).2 c hc d hd hp hpd) ((he.2 p).2 d hd e he' hpd hpe)
  rw [show f ∘ id = f from rfl] at hchain
  rw [hchain]
  exact hD.comp hcinj

theorem euclidean_tubular : euclidean_tubularType := by
  classical
  intro m a b Q S A hA hboundary hS
  obtain ⟨E, hSE, hES⟩ :=
    OpenSubmanifoldsAndProducts.exists_boundaryless_euclidean_smoothManifold S hboundary
  have he := embedding_change_model hSE hES hS
  obtain ⟨N⟩ := Geo06.TubularParametrizations.normalBundle_exists E A he
  letI := N.ambientRealization.space.topology
  letI := N.pullback.space.topology
  letI := normalTopology N
  let B := normalBundle N
  obtain ⟨t, ht⟩ := Local.orthogonalLift_exists hA N he
  let F := Local.addition hA N t.linearMap
  have hF := Local.addition_smooth hA N he.2 t
  have hFs := SmoothManifolds.TubularLocalGeometry.smoothEuclidean_to_smoothMap B.totalManifold F A hA hF
  have hz := Local.addition_zero hA N t.linearMap
  have hloc := Local.addition_has_local_inverses hA N he.2 t ht
  let zero (p : Q) : NormalTotal N := ⟨p, 0⟩
  obtain ⟨O, hO, hzO, _, _, hlocal⟩ :=
    SmoothManifolds.TubularLocalGeometry.local_inverse_locus B.totalManifold.smoothStructure.val
      A.smoothStructure.val F univ (range zero) (fun x _ => hFs x) (by
        rintro _ ⟨p, rfl⟩
        obtain ⟨e, hxe, heF, hei⟩ := hloc p
        exact ⟨e, hxe, subset_univ _, heF, hei⟩)
  have hl' (x) (hx : x ∈ O) : ∃ e : OpenPartialHomeomorph (NormalTotal N) (Euclidean a),
      x ∈ e.source ∧ EqOn e F e.source := by
    obtain ⟨e, hxe, _, heF, _⟩ := hlocal x hx
    exact ⟨e, hxe, heF⟩
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hFs x).1)
  obtain ⟨V, hV, hVO, hzV, hVi⟩ :=
    SmoothManifolds.BundleTubularGlobalization.injective_near_zero E A B Subtype.val O F
      Topology.IsEmbedding.subtypeVal hO (fun p => hzO ⟨p, rfl⟩) hz
      (hFc.comp continuous_subtype_val) hl'
  have hlocO (x) (hx : x ∈ O) :
      ∃ e : OpenPartialHomeomorph (NormalTotal N) (Euclidean a),
        x ∈ e.source ∧ EqOn e F e.source ∧
        ManifoldSmoothOn A.smoothStructure.val B.totalManifold.smoothStructure.val
          e.symm e.target := by
    obtain ⟨e, hxe, _, heF, hei⟩ := hlocal x hx
    exact ⟨e, hxe, heF, hei⟩
  have makeTube (U : Set (NormalTotal N)) (hU : IsOpen U) (hUV : U ⊆ V)
      (hzU : ∀ p : Q, zero p ∈ U) :
      ∃ τ : NormalizedTube N, τ.tube.source = U ∧ IsAdditionTube hA N t.linearMap τ := by
    obtain ⟨θ, hθ, hθF⟩ := tube_of_injective B F hFs O hlocO U hU (hUV.trans hVO)
      (hVi.mono hUV) hzU hz
    let τ : NormalizedTube N := ⟨θ, fun p v =>
      ⟨t.linearMap p v, Local.addition_vertical hA N t.linearMap θ hθF p v, ht.rightInverse p v⟩⟩
    exact ⟨τ, hθ, Local.addition_tube_derivative hA N t.linearMap hF τ hθF he.2⟩
  obtain ⟨τ, hτV, hτ⟩ := makeTube V hV subset_rfl hzV
  refine ⟨E, hSE, hES, N, t.linearMap, ht, τ, hτ, ?_, ?_⟩
  · let e := τ.tube.bijOn.equiv τ.tube.map
    let retract : τ.tube.target → Q := fun y => (e.symm y).val.proj
    have hr : ManifoldSmooth
        (openSubsetAtlas A.smoothStructure.val τ.tube.target τ.tube.open_target)
        E.smoothStructure.val retract :=
      manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ B.totalManifold.smoothStructure.property.1.1
        _ _ τ.tube.inverse_smooth B.projection_smooth
    refine ⟨retract, manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      E.smoothStructure.property.1.1 _ id hr hES, fun _ => rfl, ?_⟩
    intro p hp
    have hep : e ⟨zero p, τ.tube.zero_mem p⟩ = ⟨p.val, hp⟩ := Subtype.ext (τ.tube.zero_eq p)
    rw [← hep]
    change (e.symm (e ⟨zero p, τ.tube.zero_mem p⟩)).val.proj = p
    rw [e.symm_apply_apply]
  · intro g
    obtain ⟨ε, hε, hεpos, hD, hzD, hDV⟩ :=
      BundleDiscShrinking.exists_smooth_disc_neighborhood g V hV hzV
    obtain ⟨σ, hσ, hσadd⟩ := makeTube _ hD hDV hzD
    refine ⟨ε, σ, ?_, hεpos, hσ, ?_, hσadd⟩
    · intro p
      exact SmoothManifolds.FrameData.VectorSmoothAt.comp
        (f := fun q : Q => (fun _ : Fin 1 => ε q)) (g := id)
        E.smoothStructure.property.1.1 (hε p) (hSE p)
    · rw [hσ, hτV]
      exact hDV

end Geo06.EuclideanTubular
