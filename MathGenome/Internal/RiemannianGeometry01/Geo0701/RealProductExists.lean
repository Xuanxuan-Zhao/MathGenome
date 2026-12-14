import MathGenome.Internal.RiemannianGeometry01.Geo0701.RealProduct
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RealProductExists
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics

set_option autoImplicit false

namespace Geo0701

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.MapData SmoothManifolds.ProductData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.BundleData SmoothManifolds.FrameData
  SmoothManifolds.PartitionData
open SmoothManifolds (appendCoordinates appendCoordinates_castAdd productAtlas_isContDiffAtlas
  productChart_source productChart_val manifoldContDiffAt_iff_oneChart scalarContDiffAt_of_chart
  differential differential_spec differential_jacobian exists_product_smoothManifold
  manifoldContDiffAt_comp subset_maximalExtension)
open P202.MetricData P202.ConnectionData
open Geo0701Specs.RealProduct (tangentProjections)
open Filter Set
open scoped Topology ContDiff

universe u

private noncomputable def lineProductCoordinates (m : ℕ) :
    ProductCoordinates 1 .euclidean m .euclidean .euclidean :=
  ⟨appendCoordinates 1 m, fun z => by simp [modelSet]⟩

private theorem product_chart_in_atlas {m : ℕ} {N : Type u} [TopologicalSpace N]
    (L : SmoothManifold 1 .euclidean ℝ) (S : SmoothManifold m .euclidean N)
    (C : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hP : P.smoothStructure.val =
      maximalExtension ⊤ (productAtlas C L.smoothStructure.val S.smoothStructure.val))
    (e : ModelChart 1 .euclidean ℝ) (he : e ∈ L.smoothStructure.val)
    (d : ModelChart m .euclidean N) (hd : d ∈ S.smoothStructure.val) :
    productChart C e d ∈ P.smoothStructure.val := by
  rw [hP]
  exact subset_maximalExtension (productAtlas_isContDiffAtlas C _ _ _
    L.smoothStructure.property.1 S.smoothStructure.property.1) ⟨e, he, d, hd, rfl⟩

/-- The real factor and the other factor may lie in different universes. -/
private theorem smooth_product_projections {m : ℕ} {N : Type u} [TopologicalSpace N]
    (L : SmoothManifold 1 .euclidean ℝ) (S : SmoothManifold m .euclidean N)
    (C : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hP : P.smoothStructure.val =
      maximalExtension ⊤ (productAtlas C L.smoothStructure.val S.smoothStructure.val)) :
    IsSmoothMap P L Prod.fst ∧ IsSmoothMap P S Prod.snd := by
  have chartData (p : ℝ × N) :
      ∃ (e : ModelChart 1 .euclidean ℝ) (d : ModelChart m .euclidean N),
        e ∈ L.smoothStructure.val ∧ d ∈ S.smoothStructure.val ∧
        p.1 ∈ e.source ∧ p.2 ∈ d.source ∧
        productChart C e d ∈ P.smoothStructure.val ∧ p ∈ (productChart C e d).source := by
    obtain ⟨e, he, hep⟩ := L.smoothStructure.property.1.1 p.1
    obtain ⟨d, hd, hdp⟩ := S.smoothStructure.property.1.1 p.2
    exact ⟨e, d, he, hd, hep, hdp, product_chart_in_atlas L S C P hP e he d hd,
      (productChart_source C e d).symm ▸ (show p ∈ e.source ×ˢ d.source from ⟨hep, hdp⟩)⟩
  constructor
  · intro p
    obtain ⟨e, d, he, _, hep, _, hmem, hsrc⟩ := chartData p
    apply (manifoldContDiffAt_iff_oneChart _ _ _ P.smoothStructure.property.1
      L.smoothStructure.property.1 _ p).mpr
    exact ⟨continuous_fst.continuousAt, productChart C e d, hmem, e, he, hsrc, hep,
      univ, isOpen_univ, mem_univ _, fun z => (C.linearEquiv.symm z).1,
      C.linearEquiv.symm.contDiff.fst.contDiffOn,
      Eventually.of_forall (fun q => by simp only [productChart_val,
        C.linearEquiv.symm_apply_apply])⟩
  · intro p
    obtain ⟨e, d, _, hd, _, hdp, hmem, hsrc⟩ := chartData p
    apply (manifoldContDiffAt_iff_oneChart _ _ _ P.smoothStructure.property.1
      S.smoothStructure.property.1 _ p).mpr
    exact ⟨continuous_snd.continuousAt, productChart C e d, hmem, d, hd, hsrc, hdp,
      univ, isOpen_univ, mem_univ _, fun z => (C.linearEquiv.symm z).2,
      C.linearEquiv.symm.contDiff.snd.contDiffOn,
      Eventually.of_forall (fun q => by simp only [productChart_val,
        C.linearEquiv.symm_apply_apply])⟩

private theorem scalarDerivative_chartCoordinate {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (c : ModelChart n .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (p : M) (hp : p ∈ c.source)
    (i : Fin n) (f : M → ℝ) (hf : ∀ x, (c x).val i = f x)
    (v : TangentSpace S p) :
    scalarDerivative S f p v = (tangentStructure S).fiberCoordinates.equiv c hc p hp v i := by
  classical
  have hs : ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val f p :=
    scalarContDiffAt_of_chart S.smoothStructure.property.1 hc hp
      ⟨univ, isOpen_univ, mem_univ _, fun z => z i,
        (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffOn, Eventually.of_forall hf⟩
  obtain ⟨coords, hcoords, hval⟩ := (tangentStructure S).fiberCoordinates.isCoordinates c hc p hp
  have hg : scalarGerm S f p = coords i := by
    apply Subtype.ext
    simp only [scalarGerm, dite_eq_left hs]
    rw [hcoords]
    exact congrArg Germ.ofFun (funext hf).symm
  change v.val (scalarGerm S f p) = _
  rw [hg, hval]

private theorem lineProduct_first_coordinate {m : ℕ} {N : Type u} [TopologicalSpace N]
    (e : ModelChart 1 .euclidean ℝ) (hcoord : ∀ x : ℝ, (e x).val 0 = x)
    (d : ModelChart m .euclidean N) (p : ℝ × N) :
    (productChart (lineProductCoordinates m) e d p).val ((0 : Fin 1).castAdd m) = p.1 := by
  rw [productChart_val]
  exact (appendCoordinates_castAdd 1 m ((e p.1).val, (d p.2).val) 0).trans (hcoord p.1)

private theorem product_tangent_bijective {m : ℕ} {N : Type u} [TopologicalSpace N]
    (L : SmoothManifold 1 .euclidean ℝ) (S : SmoothManifold m .euclidean N)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas (lineProductCoordinates m) L.smoothStructure.val S.smoothStructure.val))
    (e : ModelChart 1 .euclidean ℝ) (he : e ∈ L.smoothStructure.val)
    (heU : e.source = univ) (hcoord : ∀ x : ℝ, (e x).val 0 = x)
    (hsnd : IsSmoothMap P S Prod.snd) (p : ℝ × N) :
    Function.Bijective (tangentProjections S P hsnd p) := by
  let C := lineProductCoordinates m
  obtain ⟨d, hd, hdp⟩ := S.smoothStructure.property.1.1 p.2
  let c := productChart C e d
  have hc : c ∈ P.smoothStructure.val := product_chart_in_atlas L S C P hP e he d hd
  have hp : p ∈ c.source := by
    change p ∈ (productChart C e d).source
    rw [productChart_source, heU]
    exact ⟨mem_univ _, hdp⟩
  let EP := (tangentStructure P).fiberCoordinates.equiv c hc p hp
  let EN := (tangentStructure S).fiberCoordinates.equiv d hd p.2 hdp
  -- In product coordinates the second projection has the constant Jacobian B.
  let B : Euclidean (1 + m) →L[ℝ] Euclidean m :=
    (ContinuousLinearMap.snd ℝ (Euclidean 1) (Euclidean m)).comp
      C.linearEquiv.symm.toContinuousLinearMap
  have hB (v : TangentSpace P p) :
      EN (differential P S Prod.snd hsnd p v) = (C.linearEquiv.symm (EP v)).2 := by
    have h := differential_jacobian P S Prod.snd hsnd p _
      (differential_spec P S Prod.snd hsnd p)
      c d hc hd hp hdp EP EN
      ((tangentStructure P).fiberCoordinates.isCoordinates c hc p hp)
      ((tangentStructure S).fiberCoordinates.isCoordinates d hd p.2 hdp)
      univ B isOpen_univ (mem_univ _) B.contDiff.contDiffOn
      (Eventually.of_forall (fun q => by simp [B, c])) v
    rw [B.fderiv] at h
    exact h
  let e0 : Euclidean 1 ≃ₗ[ℝ] ℝ :=
    { toFun := fun z => z 0
      invFun := fun t _ => t
      left_inv := fun z => funext (fun j => congrArg z (Subsingleton.elim 0 j))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let E := (EP.trans C.linearEquiv.symm.toLinearEquiv).trans (e0.prodCongr EN.symm)
  have heq : (tangentProjections S P hsnd p : TangentSpace P p → ℝ × TangentSpace S p.2) = E := by
    funext v
    apply Prod.ext
    · change scalarDerivative P Prod.fst p v = (C.linearEquiv.symm (EP v)).1 0
      rw [scalarDerivative_chartCoordinate P c hc p hp _ Prod.fst
        (lineProduct_first_coordinate e hcoord d)]
      have heq := appendCoordinates_castAdd 1 m (C.linearEquiv.symm (EP v)) 0
      change C.linearEquiv (C.linearEquiv.symm (EP v)) ((0 : Fin 1).castAdd m) = _ at heq
      simpa only [C.linearEquiv.apply_symm_apply] using heq
    · change differential P S Prod.snd hsnd p v = EN.symm (C.linearEquiv.symm (EP v)).2
      apply EN.injective
      exact (hB v).trans (EN.apply_symm_apply _).symm
  rw [heq]
  exact E.bijective

private theorem scalarDerivative_smooth_along_lift {n : ℕ} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n .euclidean M)
    (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val)
    (i : Fin n) (f : M → ℝ) (hf : ∀ q, (c q).val i = f q)
    (v : ∀ q, TangentSpace S q) (p : M) (hp : p ∈ c.source)
    (hv : ManifoldSmoothAt S.smoothStructure.val
      (tangentRealization S).space.bundle.totalManifold.smoothStructure.val
      (fun q => (⟨q, v q⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) p) :
    VectorSmoothAt S.smoothStructure.val (fun q => scalarDerivative S f q (v q)) p := by
  let K := tangentStructure S
  let R := tangentRealization S
  let _ := K.topology
  have hv' := manifoldContDiffAt_comp R.space.bundle.totalManifold.smoothStructure.property.1.1
    hv (R.smooth_to_original ⟨p, v p⟩)
  have h : VectorSmoothAt S.smoothStructure.val
      (fun q => SmoothManifolds.TangentBundle.chartFiber K c hc ⟨q, v q⟩) p :=
    SmoothManifolds.TangentBundle.chartFiber_smoothAt S K S
    (fun q => (⟨q, v q⟩ : SmoothManifolds.TangentBundleData.TotalSpace S)) p c hc hp hv'
  have hi := h.postcomp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
  apply hi.congr
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  rw [SmoothManifolds.TangentBundle.chartFiber_eq S K c hc ⟨q, v q⟩ hq,
    scalarDerivative_chartCoordinate S c hc q hq i f hf]

private noncomputable def lineProductForm {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hsnd : IsSmoothMap P S Prod.snd) (p : ℝ × N) :
    LinearMap.BilinForm ℝ (TangentSpace P p) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (scalarDerivative P Prod.fst p) (scalarDerivative P Prod.fst p) +
    pullbackForm g Prod.snd (differential P S Prod.snd hsnd) p

private theorem lineProductForm_apply {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hsnd : IsSmoothMap P S Prod.snd) (p : ℝ × N) (v w : TangentSpace P p) :
    lineProductForm S g P hsnd p v w =
      (tangentProjections S P hsnd p v).1 * (tangentProjections S P hsnd p w).1 +
      pairing g p.2 (tangentProjections S P hsnd p v).2
        (tangentProjections S P hsnd p w).2 := rfl

private theorem lineProductForm_smooth {m : ℕ} {N : Type u} [TopologicalSpace N]
    (L : SmoothManifold 1 .euclidean ℝ) (S : SmoothManifold m .euclidean N)
    (g : RiemannianMetric S) (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas (lineProductCoordinates m) L.smoothStructure.val S.smoothStructure.val))
    (e : ModelChart 1 .euclidean ℝ) (he : e ∈ L.smoothStructure.val)
    (heU : e.source = univ) (hcoord : ∀ x : ℝ, (e x).val 0 = x)
    (hsnd : IsSmoothMap P S Prod.snd) :
    ∀ (i : TangentIndex P) (j k : Fin (1 + m)),
      SmoothOnBase P (fun p => lineProductForm S g P hsnd p
        (((tangentRealization P).space.bundle.trivialization i).symm p (Pi.single j 1))
        (((tangentRealization P).space.bundle.trivialization i).symm p (Pi.single k 1)))
        ((tangentRealization P).space.bundle.baseSet i) := by
  intro i j k p hp
  obtain ⟨d, hd, hdp⟩ := S.smoothStructure.property.1.1 p.2
  let C := lineProductCoordinates m
  let c := productChart C e d
  have hc : c ∈ P.smoothStructure.val := product_chart_in_atlas L S C P hP e he d hd
  have hpc : p ∈ c.source := by
    change p ∈ (productChart C e d).source
    rw [productChart_source, heU]
    exact ⟨mem_univ _, hdp⟩
  let B := (tangentRealization P).space.bundle
  let field (a : Fin (1 + m)) (q : ℝ × N) : TangentSpace P q :=
    (B.trivialization i).symm q (Pi.single a 1)
  have hfield (a : Fin (1 + m)) := P202.Geometry.SmoothMetrics.localFrame_smoothAt i a p hp
  have hreal (a : Fin (1 + m)) :=
    scalarDerivative_smooth_along_lift P c hc ((0 : Fin 1).castAdd m) Prod.fst
      (lineProduct_first_coordinate e hcoord d) (field a) p hpc (hfield a)
  have hrealPair := ((hreal j).prod (hreal k)).postcomp (contDiff_fst.mul contDiff_snd)
  let D := differential P S Prod.snd hsnd
  have hD := P202.Geometry.SmoothMetrics.differential_totalMap_smooth Prod.snd hsnd D
    (differential_spec P S Prod.snd hsnd)
  have hpush (a : Fin (1 + m)) := manifoldContDiffAt_comp
    B.totalManifold.smoothStructure.property.1.1 (hfield a) (hD ⟨p, field a p⟩)
  have hright := P202.Geometry.SmoothMetrics.metric_pairing_smoothAt P
    (tangentRealization S).space.bundle g Prod.snd
    (fun q => D q (field j q)) (fun q => D q (field k q)) p (hsnd p) (hpush j) (hpush k)
  exact (hrealPair.prod hright).postcomp (contDiff_fst.add contDiff_snd)

/-- The product atlas admits the metric obtained by adding the real-coordinate
square pairing and the pullback of the metric on the second factor. -/
theorem exists_real_product {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N) (g : RiemannianMetric S) :
    ∃ (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) (h : RiemannianMetric P),
      RealProduct S g P h := by
  obtain ⟨L, gL, hL⟩ := exists_standard_real_line
  obtain ⟨e, he, heU, _, hcoord⟩ := hL.1
  let C := lineProductCoordinates m
  obtain ⟨P, _, hP⟩ := exists_product_smoothManifold L S C
  obtain ⟨hfst, hsnd⟩ := smooth_product_projections L S C P hP
  have hbij := product_tangent_bijective L S P hP e he heU hcoord hsnd
  let gProd : RiemannianMetric P :=
    { form := lineProductForm S g P hsnd
      symmetric := by
        intro p v w
        rw [lineProductForm_apply, lineProductForm_apply, mul_comm]
        exact congrArg (_ + ·) (g.symmetric _ _ _)
      positive := by
        intro p v hv
        rw [lineProductForm_apply]
        let E := tangentProjections S P hsnd p
        change 0 < (E v).1 * (E v).1 + pairing g p.2 (E v).2 (E v).2
        by_cases h : (E v).2 = 0
        · have ha : (E v).1 ≠ 0 := by
            intro h₁
            apply hv
            apply (hbij p).1
            rw [map_zero]
            exact Prod.ext h₁ h
          simp only [h, map_zero, add_zero]
          exact mul_self_pos.mpr ha
        · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (g.positive _ _ h)
      smooth := lineProductForm_smooth L S g P hP e he heU hcoord hsnd }
  exact ⟨P, gProd, L, gL, C, hL, hP, hfst, hsnd, hbij,
    lineProductForm_apply S g P hsnd⟩

end Geo0701
