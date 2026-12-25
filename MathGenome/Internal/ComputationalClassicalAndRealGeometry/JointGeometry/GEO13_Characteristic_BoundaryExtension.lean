import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic_BoundaryExtension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_BundleAlgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ManifoldBundles

namespace JointGeometry.Characteristic

noncomputable section

open Bundle Set Topology CategoryTheory
open scoped Bundle JointGeometry.Characteristic.Specs
open SmoothManifolds (ModelKind manifoldContDiffAt_iff_oneChart)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.MapData (IsSmoothMap)
open SmoothManifolds.TensorData (IsLocalDiffeomorphism)
open JointGeometry.Smooth (Manifold Tangent TangentBundle boundary HasInducedBoundaryCharts)
open JointGeometry.Homology.Specs (HC cohomologyFunctor)
open JointGeometry.WhitneySum (totalPullback totalPullback_component)
open JointGeometry.WhitneySum.Specs (Cohomology IsSumTopology IsTrivial)
open JointGeometry.Characteristic.Specs (bundleClass tangentClass)
open JointGeometry.Characteristic.BoundaryExtensionSpecs (ambientTangentClass)
open P202Specs.RelativeFundamentalClass (boundaryPair)
open P202.MetricData (tangentStructure tangentRealization)
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle standardMetric)
open private bundleClass_empty from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_BundleAlgebra
open private continuous_standardMetric euclideanCoordinates from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization

set_option autoImplicit false

universe u v

private theorem inducedBoundary_smooth_id
    {n : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W]
    (S : Manifold (n + 1) a W) (T B : Manifold n .euclidean (boundary S))
    (hT : HasInducedBoundaryCharts (n + 1) S T)
    (hB : HasInducedBoundaryCharts (n + 1) S B) :
    IsSmoothMap T B id := by
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p.val
  obtain ⟨t, ht, htface⟩ := hT c hc ⟨⟨p, hp⟩⟩
  obtain ⟨b, hb, hbface⟩ := hB c hc ⟨⟨p, hp⟩⟩
  have hpt : p ∈ t.source := htface.1.symm ▸ hp
  have hpb : p ∈ b.source := hbface.1.symm ▸ hp
  apply (manifoldContDiffAt_iff_oneChart _ _ _
    T.smoothStructure.property.1 B.smoothStructure.property.1 id p).mpr
  refine ⟨continuousAt_id, t, ht, b, hb, hpt, hpb, univ, isOpen_univ, mem_univ _,
    id, contDiff_id.contDiffOn, ?_⟩
  filter_upwards [t.open_source.mem_nhds hpt] with q hq
  have hqb : q ∈ b.source := hbface.1.symm ▸ (htface.1 ▸ hq)
  exact funext fun i => (htface.2.2 q hq i).trans (hbface.2.2 q hqb i).symm

private theorem inducedBoundary_tangentClass
    {n : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W]
    (S : Manifold (n + 1) a W) (T B : Manifold n .euclidean (boundary S))
    (hT : HasInducedBoundaryCharts (n + 1) S T)
    (hB : HasInducedBoundaryCharts (n + 1) S B) (lam : Nat.Partition n) :
    tangentClass T lam = tangentClass B lam := by
  have hid : IsLocalDiffeomorphism T B id :=
    ⟨inducedBoundary_smooth_id S T B hT hB,
      fun p => ⟨id, inducedBoundary_smooth_id S B T hB hT p, rfl, Filter.EventuallyEq.rfl,
        Filter.EventuallyEq.rfl⟩⟩
  have h := BundleAlgebra.tangentClass_localDiffeomorphism T B id hid lam
  -- The pullback of the identity acts as the identity in each degree.
  ext i
  have hi := congrArg (fun c : Cohomology (TopCat.of (boundary S)) => c i) h
  rw [totalPullback_component] at hi
  change _ = ((cohomologyFunctor F₂ (i : ℤ)).map (𝟙 _)).hom _ at hi
  let F := cohomologyFunctor F₂ (i : ℤ)
  let Y := Opposite.op (TopCat.of (boundary S))
  have hm := F.map_id Y
  exact hi.trans (congrArg (fun k : F.obj Y ⟶ F.obj Y =>
    k.hom ((tangentClass B lam) i)) hm)

private def tangentTotalHomeomorph
    {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (S : Manifold n a X) (D : TangentBundle S) :
    @Homeomorph (TotalSpace (Euclidean n) (Tangent S)) (Σ p, Tangent S p)
      (tangentRealization S).space.topology D.topology := by
  let R := tangentRealization S
  let A := tangentStructure S
  letI := R.space.topology
  letI := A.topology
  let e : @Homeomorph (TotalSpace (Euclidean n) (Tangent S)) (Σ p, Tangent S p)
      R.space.topology A.topology :=
    { toFun := fun z => ⟨z.proj, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_iff_continuousAt.mpr fun z => (R.smooth_to_original z).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun z => (R.smooth_from_original z).1 }
  have hmap (B C : TangentBundle S) :
      @Continuous (Σ p, Tangent S p) (Σ p, Tangent S p) B.topology C.topology id := by
    have h := SmoothManifolds.TangentBundle.map_smooth S S B C id
      (SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1) (fun _ => LinearMap.id)
      (SmoothManifolds.differential_id S)
    exact @continuous_iff_continuousAt _ _ B.topology C.topology _ |>.mpr
      fun z => (h z).1
  let g := @Homeomorph.mk (Σ p, Tangent S p) (Σ p, Tangent S p) A.topology D.topology
    (Equiv.refl _) (hmap A D) (hmap D A)
  exact @Homeomorph.trans _ _ _ R.space.topology A.topology D.topology e g

private theorem ambientTangentClass_zero {a : ModelKind} {W : Type u} [TopologicalSpace W]
    (S : Manifold 1 a W) (lam : Nat.Partition 0) :
    ambientTangentClass S lam = 1 := by
  have hl : lam = Nat.Partition.ofMultiset 0 := by
    apply Nat.Partition.ext
    simp only [Nat.Partition.ofMultiset_parts, Multiset.filter_zero]
    apply Multiset.eq_zero_of_forall_notMem
    intro i hi
    exact (not_lt_of_ge (Nat.Partition.le_of_mem_parts hi)) (lam.parts_pos hi)
  subst lam
  unfold ambientTangentClass
  exact bundleClass_empty _

private def transportChart {X : Type u} [TopologicalSpace X] {m : ℕ}
    {E F : X → Type u}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (e : TotalSpace (Euclidean (m + 1)) E ≃ₜ TotalSpace (Euclidean (m + 1)) F)
    (he : ∀ z, (e z).proj = z.proj)
    (c : Trivialization (Euclidean (m + 1)) (TotalSpace.proj (E := F) (F := Euclidean (m + 1)))) :
    Trivialization (Euclidean (m + 1)) (TotalSpace.proj (E := E) (F := Euclidean (m + 1))) where
  toOpenPartialHomeomorph := e.transOpenPartialHomeomorph c.toOpenPartialHomeomorph
  baseSet := c.baseSet
  open_baseSet := c.open_baseSet
  source_eq := by
    change e ⁻¹' c.source = _
    rw [c.source_eq, preimage_preimage]
    exact congrArg (fun f => f ⁻¹' c.baseSet) (funext he)
  target_eq := c.target_eq
  proj_toFun z hz := (c.proj_toFun (e z) hz).trans (he z)

private def transportMetric {X : Type u} [TopologicalSpace X] {m : ℕ}
    {I : Type v} {E F : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (B : MetricBundle m I F) (g : ∀ x, E x ≃ₗ[ℝ] F x)
    (e : TotalSpace (Euclidean (m + 1)) E ≃ₜ TotalSpace (Euclidean (m + 1)) F)
    (he : ∀ z, e z = ⟨z.proj, g z.proj z.2⟩) : MetricBundle m I E := by
  let c i := transportChart e (fun z => congrArg TotalSpace.proj (he z)) (B.chart i)
  refine {
    chart := c
    covers := B.covers
    linear := ?_
    metric := fun x => (B.metric x).compl₁₂ (g x).toLinearMap (g x).toLinearMap
    symmetric := fun x a b => B.symmetric x (g x a) (g x b)
    positive := fun x a ha => B.positive x (g x a) (fun h => ha ((g x).map_eq_zero_iff.mp h))
    continuousMetric := ?_ }
  · intro i
    let := B.linear i
    refine ⟨fun x hx => ?_⟩
    have hcoord (a : E x) : (c i ⟨x, a⟩).2 = (B.chart i ⟨x, g x a⟩).2 := by
      change (B.chart i (e ⟨x, a⟩)).2 = _
      rw [he]
    simp only [hcoord]
    exact ((IsLinearMap.mk' _ ((B.chart i).linear ℝ hx)).comp (g x).toLinearMap).isLinear
  · intro i
    have hs (x : (c i).baseSet) (a : Euclidean (m + 1)) :
        g x.val ((c i).symm x.val a) = (B.chart i).symm x.val a := by
      have h := (c i).apply_mk_symm x.property a
      change B.chart i (e ⟨x.val, (c i).symm x.val a⟩) = _ at h
      rw [he] at h
      have h' := (B.chart i).symm_apply_apply_mk x.property (g x.val ((c i).symm x.val a))
      rw [congrArg Prod.snd h] at h'
      exact h'.symm
    change Continuous fun p : (B.chart i).baseSet × Euclidean (m + 1) × Euclidean (m + 1) =>
      B.metric p.1.val (g p.1.val ((c i).symm p.1.val p.2.1))
        (g p.1.val ((c i).symm p.1.val p.2.2))
    refine (B.continuousMetric i).congr ?_
    intro p
    rw [hs p.1 p.2.1, hs p.1 p.2.2]

private def pullbackTotalHomeomorph
    {n : ℕ} {a : ModelKind} {W X : Type u} [TopologicalSpace W] [TopologicalSpace X]
    (S : Manifold n a W) (f : X → W) :
    letI := JointGeometry.ManifoldBundles.pullbackTopology (tangentStructure S).topology f
    letI := (tangentRealization S).space.topology
    (Σ x : X, Tangent S (f x)) ≃ₜ TotalSpace (Euclidean n) (f *ᵖ (Tangent S)) := by
  let A := tangentStructure S
  letI := A.topology
  letI := (tangentRealization S).space.topology
  letI := JointGeometry.ManifoldBundles.pullbackTopology A.topology f
  let e := tangentTotalHomeomorph S A
  let pullbackEmbedding (z : Σ x : X, Tangent S (f x)) :
      X × (Σ y, Tangent S y) := (z.1, ⟨f z.1, z.2⟩)
  have hs : IsInducing pullbackEmbedding := ⟨rfl⟩
  have ht := inducing_pullbackTotalSpaceEmbedding (Euclidean n) (Tangent S) f
  refine {
    toFun := fun z => ⟨z.1, z.2⟩
    invFun := fun z => ⟨z.proj, z.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ht.continuous_iff.mpr ?_
    continuous_invFun := hs.continuous_iff.mpr ?_ }
  · exact (continuous_id.prodMap e.symm.continuous).comp hs.continuous
  · exact (continuous_id.prodMap e.continuous).comp ht.continuous

/-- The trivial line has a fiber in the carrier universe, with coordinates
in the ordinary rank-one real model. -/
private abbrev Line (X : Type u) := Bundle.Trivial X (ULift.{u} (Euclidean 1))

private def lineCoordinates : ULift.{u} (Euclidean 1) ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.ulift : ULift.{u} (Euclidean 1) ≃L[ℝ] Euclidean 1).trans
    (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))

private instance lineTopology {X : Type u} [TopologicalSpace X] {K : Type} :
    TopologicalSpace (TotalSpace K (Line X)) :=
  .induced (fun z => (z.proj, z.2)) inferInstance

private def lineTotalHomeomorph (X : Type u) [TopologicalSpace X] :
    TotalSpace (Euclidean 1) (Line X) ≃ₜ X × ULift.{u} (Euclidean 1) :=
  ({ toFun := fun z => (z.proj, z.2)
     invFun := fun z => ⟨z.1, z.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } : _ ≃ _).toHomeomorphOfIsInducing ⟨rfl⟩

private def trivialLineMetric (X : Type u) [TopologicalSpace X] :
    MetricBundle 0 (ULift.{u} Unit) (Line X) := by
  let e : ULift.{u} (Euclidean 1) ≃L[ℝ] Euclidean 1 := ContinuousLinearEquiv.ulift
  let g := (lineTotalHomeomorph X).trans ((Homeomorph.refl X).prodCongr e.toHomeomorph)
  let c : Trivialization (Euclidean 1) (TotalSpace.proj (F := Euclidean 1) (E := Line X)) :=
    { toOpenPartialHomeomorph := g.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := univ_prod_univ.symm
      proj_toFun := fun _ _ => rfl }
  refine {
    chart := fun _ => c
    covers := fun x => ⟨⟨()⟩, mem_univ x⟩
    linear := fun _ => ⟨fun x _ => e.toLinearEquiv.toLinearMap.isLinear⟩
    metric := fun _ => (standardMetric 0).compl₁₂ e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap
    symmetric := fun _ x y =>
      real_inner_comm (euclideanCoordinates 0 (e y)) (euclideanCoordinates 0 (e x))
    positive := ?_
    continuousMetric := ?_ }
  · intro _ x hx
    change 0 < inner ℝ (euclideanCoordinates 0 (e x)) (euclideanCoordinates 0 (e x))
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx
      (e.injective ((euclideanCoordinates 0).injective
        (h.trans (by simp only [map_zero]))))))
  · intro _
    have hs (x : c.baseSet) (v : Euclidean 1) : e (c.symm x.val v) = v :=
      congrArg Prod.snd (c.apply_mk_symm x.property v)
    change Continuous fun p : c.baseSet × Euclidean 1 × Euclidean 1 =>
      standardMetric 0 (e (c.symm p.1.val p.2.1)) (e (c.symm p.1.val p.2.2))
    refine ((continuous_standardMetric (m := 0)).comp
      (continuous_snd : Continuous (Prod.snd : c.baseSet ×
        (Euclidean 1 × Euclidean 1) → Euclidean 1 × Euclidean 1))).congr ?_
    intro p
    rw [hs p.1 p.2.1, hs p.1 p.2.2]
    rfl

@[instance_reducible] private def sumTopology {X : Type u} [TopologicalSpace X] {m : ℕ}
    (E : X → Type u) [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] :
    TopologicalSpace (TotalSpace (Euclidean ((m + 1) + 1))
      (fun x => E x × Line X x)) :=
  .induced (fun z =>
    ((⟨z.proj, z.2.1⟩ : TotalSpace (Euclidean (m + 1)) E),
      (⟨z.proj, z.2.2⟩ : TotalSpace (Euclidean 1) (Line X)))) inferInstance

set_option maxHeartbeats 500000 in
private def sumTangentHomeomorph
    {m : ℕ} {X : Type u} [TopologicalSpace X]
    (B : Manifold (m + 1) .euclidean X) (D : TangentBundle B) :
    @Homeomorph (TotalSpace (Euclidean ((m + 1) + 1))
      (fun x => Tangent B x × Line X x))
      ((Σ x, Tangent B x) × ℝ)
      (@sumTopology X _ m (Tangent B) (tangentRealization B).space.topology)
      (@instTopologicalSpaceProd _ _ D.topology inferInstance) := by
  letI := D.topology
  letI := (tangentRealization B).space.topology
  letI := sumTopology (m := m) (Tangent B)
  let e := tangentTotalHomeomorph B D
  let l := lineCoordinates.{u}
  have hproj : Continuous (fun z : (Σ x, Tangent B x) => z.1) :=
    continuous_iff_continuousAt.mpr fun z =>
      (SmoothManifolds.TangentBundle.projection_smooth B D z).1
  have hi : IsSumTopology (X := X) (m := m) (n := 0)
      (E := Tangent B) (F := Line X) := ⟨rfl⟩
  refine {
    toFun := fun z => (⟨z.proj, z.2.1⟩, l z.2.2)
    invFun := fun z => ⟨z.1.1, (z.1.2, l.symm z.2)⟩
    left_inv := fun z => by cases z; simp
    right_inv := fun z => by rcases z with ⟨⟨x, v⟩, r⟩; simp
    continuous_toFun := ?_
    continuous_invFun := hi.continuous_iff.mpr ?_ }
  · exact (e.continuous.comp hi.continuous.fst).prodMk
      (l.continuous.comp ((lineTotalHomeomorph X).continuous.comp
        hi.continuous.snd).snd)
  · exact (e.symm.continuous.comp continuous_fst).prodMk
      ((lineTotalHomeomorph X).symm.continuous.comp
        ((hproj.comp continuous_fst).prodMk (l.symm.continuous.comp continuous_snd)))

set_option maxHeartbeats 1250000 in
private theorem ambientTangentClass_pullback
    {m : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W] [CompactSpace W]
    (S : Manifold ((m + 1) + 1) a W)
    (T : Manifold (m + 1) .euclidean (boundary S))
    (hT : HasInducedBoundaryCharts ((m + 1) + 1) S T) (lam : Nat.Partition (m + 1)) :
    tangentClass T lam = totalPullback (boundaryPair W (boundary S)).inclusion
      (ambientTangentClass S lam) := by
  obtain ⟨B, D, _, hB, E, _, h, he⟩ := JointGeometry.ManifoldBundles.boundaryTangent S (tangentStructure S)
  rw [inducedBoundary_tangentClass S T B hT hB lam]
  let X := boundary S
  let f : C(X, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let R := tangentRealization S
  let Q := tangentRealization B
  let := R.space.topology
  let := Q.space.topology
  let := D.topology
  let := JointGeometry.ManifoldBundles.pullbackTopology (tangentStructure S).topology (f : X → W)
  let := sumTopology (m := m) (Tangent B)
  let A := (Geo0702.Spin.Projectivization.underlyingMetricBundle R.space.bundle
    (Classical.choice (Geo0702.exists_riemannianMetric S))).val
  let C := (Geo0702.Spin.Projectivization.underlyingMetricBundle Q.space.bundle
    (Classical.choice (Geo0702.exists_riemannianMetric B))).val
  let : ∀ x : X, AddCommGroup (((f : X → W) *ᵖ (Tangent S)) x) :=
    fun x => inferInstanceAs (AddCommGroup (Tangent S (f x)))
  let : ∀ x : X, Module ℝ (((f : X → W) *ᵖ (Tangent S)) x) :=
    fun x => inferInstanceAs (Module ℝ (Tangent S (f x)))
  let P := Geo0702.Spin.StiefelWhitney.pullbackMetricBundle A f
  let L := trivialLineMetric X
  let l := lineCoordinates.{u}
  let G (x : X) : (Tangent B x × Line X x) ≃ₗ[ℝ]
      ((f : X → W) *ᵖ (Tangent S)) x :=
    ((LinearEquiv.refl ℝ (Tangent B x)).prodCongr l.toLinearEquiv).trans (E x)
  let e := (sumTangentHomeomorph B D).trans (h.trans (pullbackTotalHomeomorph S (f : X → W)))
  have hG (z : TotalSpace (Euclidean ((m + 1) + 1))
      (fun x => Tangent B x × Line X x)) :
      e z = ⟨z.proj, G z.proj z.2⟩ := by
    change pullbackTotalHomeomorph S (f : X → W) (h (⟨z.proj, z.2.1⟩, l z.2.2)) = _
    rw [he]
    rfl
  let U := transportMetric P G e hG
  have hsum : IsSumTopology (X := X) (m := m) (n := 0)
      (E := Tangent B) (F := Line X) := ⟨rfl⟩
  have htriv : IsTrivial (E := Line X) 0 :=
    ⟨L.chart ⟨()⟩, L.linear ⟨()⟩, rfl⟩
  have hcont : Continuous (fun z : TotalSpace (Euclidean ((m + 1) + 1))
      (fun x => Tangent B x × Line X x) =>
      (⟨f z.proj, G z.proj z.2⟩ : TotalSpace (Euclidean ((m + 1) + 1)) (Tangent S))) := by
    have hc := (Pullback.continuous_lift (Euclidean ((m + 1) + 1)) (Tangent S)
      (f : X → W)).comp e.continuous
    exact hc.congr fun z => congrArg (Pullback.lift (F := Euclidean ((m + 1) + 1)) (f : X → W)) (hG z)
  change bundleClass C lam = totalPullback (TopCat.ofHom f) (bundleClass A lam)
  have hstable : bundleClass U lam = bundleClass C lam :=
    BundleAlgebra.bundleClass_stabilization (m := m) (n := 0)
      (E := Tangent B) (F := Line X) C L U hsum htriv lam
  have hnatural : bundleClass U lam = totalPullback (TopCat.ofHom f) (bundleClass A lam) :=
    BundleAlgebra.bundleClass_pullback_of_linear (m := m + 1)
      (E := fun x : X => Tangent B x × Line X x) (F := Tangent S) U A f G hcont lam
  exact hstable.symm.trans hnatural

theorem boundaryTangentClass_restriction :
    BoundaryExtensionSpecs.boundaryTangentClass_restriction_type.{u} := by
  intro d a W _ _ S T hT lam
  let f := (boundaryPair W (boundary S)).inclusion
  have h : tangentClass T lam = totalPullback f (ambientTangentClass S lam) := by
    cases d with
    | zero =>
      rw [ambientTangentClass_zero]
      exact (map_one (totalPullback f)).symm
    | succ m => exact ambientTangentClass_pullback S T hT lam
  exact (congrArg (fun c : Cohomology (TopCat.of (boundary S)) => c d) h).trans
    (totalPullback_component f _ d)

theorem boundaryTangentClass_extends :
    BoundaryExtensionSpecs.boundaryTangentClass_extends_type.{u} := by
  intro d a W _ _ S T hT lam
  exact ⟨ambientTangentClass S lam d, boundaryTangentClass_restriction S T hT lam⟩

end

end JointGeometry.Characteristic
