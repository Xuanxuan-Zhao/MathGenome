import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerClassComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.RelativeIntegration
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerGlobalAssembly
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AuxMetric
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.SchurComplement

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularPeriod
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

namespace Geo0702.Euler.EulerClassComparison

open CategoryTheory HomologicalComplex Filter
open scoped Topology
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open P202.ConnectionData
open Geo0702.BundleData (IsMetricCompatible)
open Geo0702.Cohomology.Spec
open Geo0702.ThomData.Spec
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.DeRhamBridge
open Specs.Geo0702.Euler.RelativeIntegration
open Specs.Geo0702.Euler.AngularPeriod
open Specs.Geo0702.Core.GoodCover
open P202Specs.UniversalCoefficients.Algebraic (cycles)
open P202Specs.UniversalCoefficientsCohomology (cycleClass)
open Top03Specs.DeRham.RelativeCochains (openPair)
open Top03.DeRham.ExactComparisonSpec (degreeCast)
open Specs.Geo0702.Euler.Pfaffian (frameDomainValue)
open SmoothManifolds.SmoothSingularData
open SmoothManifolds.CornerData (simplexBarycentric)
open P202Specs.SmoothSingularComparison P202Specs.DeRhamComparison
open P202.DeRhamComparison (p104SimplexEquiv smoothSimplexMap smoothOrdinaryMap_generator
  p104Simplex_face smoothBoundary_generator)
open P202Specs.SingularChains

open private formsPullback_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.RelativeIntegration
open private smoothMap_comp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts

universe u v

private theorem intersection_contractible {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : P202.MetricData.RiemannianMetric S}
    {C : Connection (tangentBundle S)} {V : Set M} {σ : M → M → ℝ → M}
    (h : IsIntersectionConnector S g C V σ) (hV : V.Nonempty) :
    ContractibleSpace V := by
  obtain ⟨p, hp⟩ := hV
  apply (contractible_iff_id_nullhomotopic V).mpr
  refine ⟨⟨p,hp⟩, ⟨⟨⟨fun w => ⟨σ p w.2 (1 - w.1.val), ?_⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · exact (h.1 p hp w.2 w.2.property).2.2.2.2 _ (by
      exact ⟨sub_nonneg.mpr w.1.property.2, sub_le_self _ w.1.property.1⟩) |>.1
  · apply Continuous.subtype_mk
    let f (w : unitInterval × V) : ℝ × M := (1 - w.1.val, w.2.val)
    have hf : Continuous f :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact (h.2 p hp).2.comp_continuous hf (fun w =>
      ⟨⟨sub_nonneg.mpr w.1.property.2, sub_le_self _ w.1.property.1⟩, w.2.property⟩)
  · intro x
    apply Subtype.ext
    simpa using (h.1 p hp x x.property).2.1
  · intro x
    apply Subtype.ext
    simpa using (h.1 p hp x x.property).1

/-- A smooth bundle over a boundaryless base has a locally finite trivializing
good cover, obtained by restricting the original linear trivializations. -/
theorem exists_trivializingGoodCover {n d : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : SmoothVectorBundle S d ι E) :
    ∃ J : Type u, Nonempty (Geo0702.Thom.Spec.TrivializingGoodCover (ofSmoothBundle B) J) := by
  obtain ⟨g⟩ := Geo0702.exists_riemannianMetric S
  let A := ofSmoothBundle B
  have hcov : (⋃ i, A.baseSet i) = Set.univ :=
    Set.iUnion_eq_univ_iff.mpr A.covers
  obtain ⟨C, J, p, U, σ, ρ, hC, hcount, hUcov, hlf, hconv, hcompact,
    hrefine, hfin, hagree, hconnector, hρ, hsub⟩ :=
    Geo0702.exists_goodCover S g A.baseSet (fun i => (A.trivialization i).open_baseSet) hcov
  choose j hj using hrefine
  let e (i : J) := (A.trivialization (j i)).restrOpen (U i) (hconv i).1
  refine ⟨J, ⟨{
    cover := ⟨U, fun i => (hconv i).1, Set.iUnion_eq_univ_iff.mp hUcov⟩
    locallyFinite := hlf
    good := ?_
    chart := e
    chart_baseSet := fun i => Set.inter_eq_right.mpr (hj i)
    chart_linear := ?_ }⟩⟩
  · intro s hs hV
    obtain ⟨i, hi⟩ := hs
    exact intersection_contractible (hconnector s i hi) hV
  · intro i
    refine ⟨fun p hp => ?_⟩
    let := A.linear (j i)
    exact Bundle.Trivialization.linear ℝ (A.trivialization (j i)) hp.1

open private mem_punctured_bundle from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

private theorem bundlePair_subspace {n d : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : SmoothVectorBundle S d ι E) :
    (bundlePair (ofSmoothBundle B)).subspace = Specs.Geo0702.Euler.AngularForm.nonzeroSet d E := by
  ext x
  exact mem_punctured_bundle (ofSmoothBundle B) x

open SmoothManifolds.OrientationData (IsPositive)
open SmoothManifolds.MetricVolumeResults (wedge_basis_expansion)

private theorem basisWedge_ne_zero {d : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin d) ℝ V) : exteriorPower.ιMulti ℝ d b ≠ 0 := by
  intro h
  have hz := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h
  simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self,
    map_zero, one_ne_zero] at hz

private def basisRay {d : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin d) ℝ V) : Module.Ray ℝ (⋀[ℝ]^d V) :=
  rayOfNeZero ℝ _ (basisWedge_ne_zero b)

private theorem basisRay_eq_iff {d : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (b c : Module.Basis (Fin d) ℝ V) :
    basisRay c = basisRay b ↔ c.orientation = b.orientation := by
  rw [eq_comm (a := c.orientation), b.orientation_eq_iff_det_pos]
  unfold basisRay
  rw [ray_eq_iff]
  rw [wedge_basis_expansion b c]
  exact sameRay_smul_left_iff_of_ne (basisWedge_ne_zero b) (b.isUnit_det c).ne_zero

private theorem basisRay_map {d : ℕ} {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (b : Module.Basis (Fin d) ℝ V) (L : V ≃ₗ[ℝ] W) :
    Module.Ray.map (LinearEquiv.ofBijective (exteriorPower.map d L.toLinearMap)
      ⟨exteriorPower.map_injective_field L.injective, exteriorPower.map_surjective L.surjective⟩)
      (basisRay b) = basisRay (b.map L) := by
  unfold basisRay
  rw [Module.Ray.map_apply]
  congr 1
  exact exteriorPower.map_apply_ιMulti _ _

private theorem smoothFrame_basis_continuous {n d : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    {B : SmoothVectorBundle S d ι E} {U : Set M} {hU : IsOpen U}
    (b : LocalFrame B U hU) (j : Fin d) :
    Continuous (fun x : U => (⟨x.val, b.basis x j⟩ : Bundle.TotalSpace (Euclidean d) E)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  simpa only [b.basis_eq] using (b.smooth j x).1

private theorem exists_compatibleOrientation {n d : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    {B : SmoothVectorBundle S d ι E} (o : Geo0702.FrameData.BundleOrientation B) :
    ∃ O : Geo0702.ThomData.Spec.BundleOrientation (ofSmoothBundle B),
      ∀ p (b : Module.Basis (Fin d) ℝ (E p)),
        IsPositive (O.val p) (exteriorPower.ιMulti ℝ d b) ↔ b.orientation = o.fiber p := by
  classical
  let A := ofSmoothBundle B
  have hp (p : M) : ∃ b : Module.Basis (Fin d) ℝ (E p), b.orientation = o.fiber p := by
    obtain ⟨U, hU, hp, b, hb⟩ := o.local_positive p
    exact ⟨b.basis ⟨p,hp⟩, hb ⟨p,hp⟩⟩
  choose b hb using hp
  let r (p : M) := basisRay (b p)
  have hr (p : M) (c : Module.Basis (Fin d) ℝ (E p)) :
      basisRay c = r p ↔ c.orientation = o.fiber p := by
    rw [← hb p]
    exact basisRay_eq_iff _ _
  refine ⟨⟨r, ?_⟩, ?_⟩
  · intro i
    let W := A.baseSet i
    let L (x : W) := A.fiberCoordinates i x.val x.property
    let f (x : W) := basisRay ((b x.val).map (L x))
    have he : (fun x : W =>
        Module.Ray.map (LinearEquiv.ofBijective (exteriorPower.map d (L x).toLinearMap)
          ⟨exteriorPower.map_injective_field (L x).injective,
            exteriorPower.map_surjective (L x).surjective⟩) (r x.val)) = f := by
      funext x
      change _ = basisRay ((b x.val).map (L x))
      change Module.Ray.map _ (basisRay (b x.val)) = _
      exact basisRay_map (b x.val) (L x)
    change IsLocallyConstant (fun x : W =>
      Module.Ray.map (LinearEquiv.ofBijective (exteriorPower.map d (L x).toLinearMap)
        ⟨exteriorPower.map_injective_field (L x).injective,
          exteriorPower.map_surjective (L x).surjective⟩) (r x.val))
    rw [he, IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨U, hU, hx, c, hc⟩ := o.local_positive x.val
    let V := W ∩ U
    let inc (z : V) : W := ⟨z.val,z.property.1⟩
    let framePoint (z : V) : U := ⟨z.val,z.property.2⟩
    let c' (z : V) : Module.Basis (Fin d) ℝ (Euclidean d) :=
      (c.basis (framePoint z)).map (L (inc z))
    let z₀ : V := ⟨x.val,x.property,hx⟩
    have hc' (z : V) : basisRay (c' z) = f (inc z) := by
      unfold c' f
      rw [← basisRay_map, ← basisRay_map, (hr _ _).mpr (hc (framePoint z))]
    have hcont (j : Fin d) : Continuous (fun z : V => c' z j) := by
      let e := A.trivialization i
      let s (z : V) : Bundle.TotalSpace (Euclidean d) E :=
        ⟨z.val, c.basis (framePoint z) j⟩
      have hs : Continuous s :=
        (smoothFrame_basis_continuous c j).comp (continuous_subtype_val.subtype_mk _)
      have hs' : Set.MapsTo s Set.univ e.source :=
        fun z _ => e.mem_source.mpr z.property.1
      exact continuous_snd.comp (continuousOn_univ.mp (e.continuousOn.comp hs.continuousOn hs'))
    have hm : Continuous (fun z : V => (c' z₀).toMatrix (c' z)) := by
      apply continuous_matrix
      intro i j
      change Continuous (fun z : V => (c' z₀).coord i (c' z j))
      exact (LinearMap.continuous_of_finiteDimensional ((c' z₀).coord i)).comp (hcont j)
    have hd : Continuous (fun z : V => (c' z₀).det (c' z)) := by
      simpa only [Module.Basis.det_apply] using hm.matrix_det
    have hnear : ∀ᶠ z in nhds z₀, f (inc z) = f x := by
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds
        (show 0 < (c' z₀).det (c' z₀) by rw [Module.Basis.det_self]; exact zero_lt_one))] with z hz
      rw [← hc' z, ← show basisRay (c' z₀) = f x from hc' z₀, basisRay_eq_iff]
      exact (((c' z₀).orientation_eq_iff_det_pos (c' z)).mpr hz).symm
    have hopen : IsOpenMap inc := by
      intro s hs
      have heq : inc '' s = Subtype.val ⁻¹' ((Subtype.val : V → M) '' s) := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w, hw, rfl⟩
        · rintro ⟨w, hw, he⟩
          exact ⟨w, hw, Subtype.ext he⟩
      rw [heq]
      exact (((A.trivialization i).open_baseSet.inter hU).isOpenMap_subtype_val s hs).preimage
        continuous_subtype_val
    exact hopen.nhds_le z₀ hnear
  · intro p c
    change (∃ h : exteriorPower.ιMulti ℝ d c ≠ 0,
      rayOfNeZero ℝ _ h = r p) ↔ _
    exact ⟨fun h => (hr p c).mp h.2, fun h => ⟨basisWedge_ne_zero c, (hr p c).mpr h⟩⟩

private theorem compare_of_relativeClass {n d : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) E)]
    (B : SmoothVectorBundle S d ι E) (hd : 0 < d)
    (O : Geo0702.ThomData.Spec.BundleOrientation (ofSmoothBundle B))
    (F : CoefficientMaps.{0,u} (Int.castAddHom ℝ))
    (t : Relative ℤ (bundlePair (ofSmoothBundle B)) d)
    (ht : IsThomClass ℤ (ofSmoothBundle B) hd O t)
    (r : Relative ℝ (bundlePair (ofSmoothBundle B)) d)
    (hr : IsThomClass ℝ (ofSmoothBundle B) hd O r)
    (c : Absolute ℝ (TopCat.of M) (d : ℤ))
    (h : forgetRelative ℝ (bundlePair (ofSmoothBundle B)) d r =
      Geo0702.Cohomology.Spec.pullback ℝ (TopCat.ofHom ⟨Bundle.TotalSpace.proj,
        Geo0702.Thom.Spec.project_continuous (ofSmoothBundle B)⟩) d c) :
    c =
      absoluteCoefficientMap (Int.castAddHom ℝ) F (TopCat.of M) d
        (eulerClass ℤ (ofSmoothBundle B) t) := by
  let A := ofSmoothBundle B
  let s := relativeCoefficientMap (Int.castAddHom ℝ) F (bundlePair A) d t
  have hCoef : IsThomClass ℝ A hd O s ∧
    eulerClass ℝ A s = absoluteCoefficientMap (Int.castAddHom ℝ) F (TopCat.of M) d
      (eulerClass ℤ A t) :=
    Geo0702.Thom.coefficientExtension A hd O F t ht
  obtain ⟨hs, hEuler⟩ := hCoef
  obtain ⟨r₀, _, hu⟩ := Geo0702.Thom.thomClass_existsUnique ℝ A hd O
  have he : s = r := (hu _ hs).trans (hu _ hr).symm
  rw [he] at hEuler
  rw [← hEuler]
  change _ = Geo0702.Cohomology.Spec.pullback ℝ (zeroSection A) d (forgetRelative ℝ (bundlePair A) d r)
  rw [h]
  let H := P202Specs.CohomologyPairs.ordinaryCohomologyFunctor ℝ ℝ (d : ℤ)
  let π := TopCat.ofHom ⟨Bundle.TotalSpace.proj, Geo0702.Thom.Spec.project_continuous A⟩
  have hπ : zeroSection A ≫ π = 𝟙 (TopCat.of M) := by
    ext p
    rfl
  change _ = (H.map π.op ≫ H.map (zeroSection A).op) _
  have hh : H.map π.op ≫ H.map (zeroSection A).op = 𝟙 _ := by
    rw [← H.map_comp, ← op_comp, hπ, op_id, H.map_id]
  exact (congrArg (fun f => f c) hh).symm


private theorem pullback_comp {n m l : ℕ} {a b c : ModelKind}
    {M N X : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {W : SmoothManifold l c X}
    {f : M → N} {g : N → X} (hf : IsSmoothMap S T f) (hg : IsSmoothMap T W g)
    (q : ℕ) (ω : smoothFormValue W q) :
    pullbackValue f hf q (pullbackValue g hg q ω) =
      pullbackValue (g ∘ f) (smoothMap_comp hf hg) q ω := by
  exact congrArg (fun H : forms W ⟶ forms S => H.f (q : ℤ) ω)
    (formsPullback_comp S T W f g hf hg (smoothMap_comp hf hg))

private theorem pullback_d {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n a M}
    {T : SmoothManifold m b N} {f : M → N} (hf : IsSmoothMap S T f)
    (q : ℕ) (ω : smoothFormValue T q) :
    exteriorDerivativeValue S q (pullbackValue f hf q ω) =
      pullbackValue f hf (q+1) (exteriorDerivativeValue T q ω) :=
  ((Geo06.DeRhamComplex.pullback (canonicalCalculusValue S) (canonicalCalculusValue T)
    f hf).comm q ω).symm

private theorem frameDomain_identity_smooth {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) :
    IsSmoothMap (inducedOpen S U) (frameDomainValue S U U.isOpen).manifold id := by
  unfold IsSmoothMap
  rw [(frameDomainValue S U U.isOpen).induced, ← P202.DeRhamComparison.openSubmanifold_atlas]
  exact SmoothManifolds.manifoldContDiff_id _ _ (inducedOpen S U).smoothStructure.property.1

/-- Transfer the angular primitive through the identity between the two
realizations of the induced smooth atlas on the punctured total space. -/
private theorem transferred_boundary_derivative {n m k : ℕ} {a b : ModelKind}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n a M}
    {T : SmoothManifold m b N} (U : TopologicalSpace.Opens M)
    (f : M → N) (hf : IsSmoothMap S T f)
    (hf' : IsSmoothMap (frameDomainValue S U U.isOpen).manifold T (f ∘ Subtype.val))
    (ω : smoothFormValue T (k+1))
    (ψ : smoothFormValue (frameDomainValue S U U.isOpen).manifold k)
    (hψ : exteriorDerivativeValue _ k ψ = -pullbackValue (f ∘ Subtype.val) hf' (k+1) ω) :
    exteriorDerivativeValue (inducedOpen S U) k
      (-pullbackValue id (frameDomain_identity_smooth S U) k ψ) =
      pullbackValue Subtype.val (P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U)
        (k+1) (pullbackValue f hf (k+1) ω) := by
  let hi := frameDomain_identity_smooth S U
  let hj := P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U
  let P := pullbackValue id hi (k+1)
  calc
    _ = -P (exteriorDerivativeValue _ k ψ) := by
      let A := exteriorDerivativeValue (inducedOpen S U) k
      let y := pullbackValue id hi k ψ
      have hn : A (-y) = -A y := by
        exact map_neg A y
      exact hn.trans
        (congrArg (fun x : smoothFormValue (inducedOpen S U) (k+1) => -x) (pullback_d hi k ψ))
    _ = P (pullbackValue (f ∘ Subtype.val) hf' (k+1) ω) := by
      let y := pullbackValue (f ∘ Subtype.val) hf' (k+1) ω
      have hn : P (-y) = -P y := by
        exact map_neg P y
      exact (congrArg (fun x => -P x) hψ).trans
        ((congrArg (fun x : smoothFormValue (inducedOpen S U) (k+1) => -x) hn).trans (neg_neg (P y)))
    _ = pullbackValue (f ∘ Subtype.val) (smoothMap_comp hj hf) (k+1) ω :=
      pullback_comp hi hf' (k+1) ω
    _ = _ := (pullback_comp hj hf (k+1) ω).symm

private theorem degreeCast_d {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) {i i' j j' : ℤ} (hi : i = i') (hj : j = j')
    (x : (forms S).X i) :
    (forms S).d i' j' (degreeCast (forms S) hi x) =
      degreeCast (forms S) hj ((forms S).d i j x) := by
  subst i' j'
  simp

private def coneCycle {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    (α : (calculus S).closed (k+1)) (β : smoothFormValue (inducedOpen S U) k)
    (h : exteriorDerivativeValue (inducedOpen S U) k β =
      pullbackValue Subtype.val (P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U)
        (k+1) α.val) :
    cycles (relativeForms S U) ((k+1 : ℕ) : ℤ) := by
  let q : ℤ := ((k+1 : ℕ) : ℤ)
  have hk : (k : ℤ) = q + (-1) := by dsimp [q]; omega
  refine ⟨(α.val, degreeCast (forms (inducedOpen S U)) hk β), ?_⟩
  change ((relativeForms S U).d q ((ComplexShape.up ℤ).next q)).hom _ = 0
  rw [CochainComplex.next, Geo0702.Euler.RelativeIntegration.coneDifferential S U]
  have hd : ((forms S).d q (q+1)).hom α.val = 0 := by
    change ((forms S).d (Int.ofNat (k+1)) (Int.ofNat (k+1)+1)).hom α.val = 0
    have hh : (forms S).d (Int.ofNat (k+1)) (Int.ofNat (k+1)+1) =
      ModuleCat.ofHom (exteriorDerivativeValue S (k+1)) := CochainComplex.of_d _ _ _
    rw [hh]
    exact α.property
  let T := inducedOpen S U
  have hq : q = q + 1 + (-1) := by omega
  have hb : (forms T).d (k : ℤ) q β = (formsRestriction S U).f q α.val := by
    change ((forms T).d (Int.ofNat k) (Int.ofNat k + 1)).hom β = _
    have hh : (forms T).d (Int.ofNat k) (Int.ofNat k + 1) =
      ModuleCat.ofHom (exteriorDerivativeValue T k) := CochainComplex.of_d _ _ _
    rw [hh]
    exact h
  have hc := degreeCast_d T hk hq β
  change (_, degreeCast (forms T) hq ((formsRestriction S U).f q α.val) -
    (forms T).d (q + (-1)) (q + 1 + (-1)) (degreeCast (forms T) hk β)) = (0, 0)
  rw [hc, hb, sub_self, hd]


private def centeredLinearMap (d : ℕ) : Euclidean d →ₗ[ℝ] Euclidean d where
  toFun x i := x i + ∑ j, x j
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]

private theorem centeredLinearMap_det (d : ℕ) :
    LinearMap.det (centeredLinearMap d) = 1 + (d : ℝ) := by
  let b := Pi.basisFun ℝ (Fin d)
  let J := Matrix.replicateCol Unit (fun _ : Fin d => (1 : ℝ)) *
    Matrix.replicateRow Unit (fun _ : Fin d => (1 : ℝ))
  have hM : LinearMap.toMatrix b b (centeredLinearMap d) = 1 + J := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (b.repr (centeredLinearMap d (b j))) i = (1 + J) i j
    simp [b, J, centeredLinearMap, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

private def centeredSimplex (d : ℕ) : Euclidean d ≃ᵃ[ℝ] Euclidean d :=
  let L := LinearEquiv.ofBijective (centeredLinearMap d) (by
    have hinj : Function.Injective (centeredLinearMap d) := by
      rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot,
        centeredLinearMap_det]
      positivity
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    )
  (AffineEquiv.constVAdd ℝ (Euclidean d) (fun _ => -1 / ((d : ℝ) + 1))).trans L.toAffineEquiv

private theorem centeredSimplex_apply (d : ℕ) (x : Euclidean d) (i : Fin d) :
    centeredSimplex d x i = x i - simplexBarycentric x 0 := by
  change (-1 / ((d : ℝ) + 1) + x i) +
    (∑ j : Fin d, (-1 / ((d : ℝ) + 1) + x j)) = x i - (1 - ∑ j, x j)
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem centeredSimplex_det_pos (d : ℕ) :
    0 < LinearMap.det (centeredSimplex d).linear.toLinearMap := by
  change 0 < LinearMap.det (centeredLinearMap d)
  rw [centeredLinearMap_det]
  positivity

private theorem centeredSimplex_barycentric_pos (d : ℕ) (i : Fin (d+1)) :
    0 < simplexBarycentric ((centeredSimplex d).symm 0) i := by
  let x := (centeredSimplex d).symm 0
  have he (j : Fin d) : x j = simplexBarycentric x 0 := by
    have hz := congrFun ((centeredSimplex d).apply_symm_apply 0) j
    rw [centeredSimplex_apply] at hz
    exact sub_eq_zero.mp hz
  have h0 : simplexBarycentric x 0 = 1 / ((d : ℝ) + 1) := by
    have hs : simplexBarycentric x 0 = 1 - ∑ j, x j := rfl
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    apply (eq_div_iff (by positivity : (d : ℝ) + 1 ≠ 0)).mpr
    linarith
  refine Fin.cases (by rw [h0]; positivity) (fun j => ?_) i
  change 0 < x j
  rw [he, h0]
  positivity

private theorem basisChange_det_pos {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e b : Module.Basis (Fin d) ℝ V) (h : b.orientation = e.orientation) :
    0 < LinearMap.det (b.equivFun.symm.trans e.equivFun).toLinearMap := by
  let L := e.equivFun.trans b.equivFun.symm
  have hL : e.map L = b := by
    ext i : 1
    change b.equivFun.symm (e.equivFun (e i)) = b i
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [e.equivFun_self, b.equivFun_self]
  have hpos := (e.orientation_comp_linearEquiv_eq_iff_det_pos L).mp (by rw [hL, h])
  let M := b.equivFun.symm.trans e.equivFun
  have hh : M = (e.equivFun.symm.trans L).trans e.equivFun := by
    ext x : 1
    change e.equivFun (b.equivFun.symm x) =
      e.equivFun (b.equivFun.symm (e.equivFun (e.equivFun.symm x)))
    rw [LinearEquiv.apply_symm_apply]
  rw [show b.equivFun.symm.trans e.equivFun = M from rfl, hh]
  have hc : ((e.equivFun.symm.trans L).trans e.equivFun).toLinearMap =
      e.equivFun.toLinearMap ∘ₗ L.toLinearMap ∘ₗ e.equivFun.symm.toLinearMap := by
    ext x
    rfl
  rw [hc, LinearMap.det_conj]
  exact hpos


private theorem fiberAffine_param {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e b : Module.Basis (Fin d) ℝ V) (y : BarycentricSimplex d) :
    let L := b.equivFun.symm.trans e.equivFun
    let A := (centeredSimplex d).trans L.toAffineEquiv
    e.equivFun.symm (A (toCorner d y).val) =
      b.equivFun.symm (P202Specs.ComplexProjectiveRing.positiveSimplexCoordinates d y) := by
  change e.equivFun.symm (e.equivFun (b.equivFun.symm (centeredSimplex d (toCorner d y).val))) =
    b.equivFun.symm _
  rw [LinearEquiv.symm_apply_apply]
  apply congrArg b.equivFun.symm
  funext i
  rw [centeredSimplex_apply]
  change y.weights i.succ - simplexBarycentric (toCorner d y).val 0 =
    y.weights i.succ - y.weights 0
  rw [← toBarycentric_weights, toBarycentric_toCorner]

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]

private def generator (S : SmoothManifold n a M) {q : ℕ} (σ : SmoothSimplex S q) :
    (smoothChains S).X (q : ℤ) := (smoothDegreeIso S q).inv (smoothGenerator S σ)

private theorem generator_boundary (S : SmoothManifold n a M) {q : ℕ}
    (σ : SmoothSimplex S (q+1)) :
    (smoothChains S).d (q+1 : ℕ) (q : ℤ) (generator S σ) =
      ∑ j : Fin (q+2), (-1 : ℝ)^j.val • generator S
        ⟨P202Specs.SingularChains.face j σ.val, isSmoothSimplex_face S σ.property j⟩ := by
  have hi : (degreeEmbedding 0).f (q+1) = ((q+1 : ℕ) : ℤ) := by
    change (0 : ℤ) + (q+1 : ℕ) = (q+1 : ℕ)
    omega
  have hj : (degreeEmbedding 0).f q = (q : ℤ) := by
    change (0 : ℤ) + q = q
    omega
  rw [show (smoothChains S).d (q+1 : ℕ) (q : ℤ) =
      (smoothDegreeIso S (q+1)).hom ≫ (smoothComplex S).d (q+1) q ≫
        (smoothDegreeIso S q).inv from HomologicalComplex.extend_d_eq _ _ hi hj]
  simp only [generator, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  change (smoothDegreeIso S q).inv
    ((smoothComplex S).d (q+1) q (smoothGenerator S σ)) = _
  rw [smoothBoundary_generator, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

open private chainCast chainD_cast chainMap_cast from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.RelativeIntegration

private def cycleOfSimplex (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    {q : ℕ} (σ : SmoothSimplex S (q+1)) (τ : Fin (q+2) → SmoothSimplex (inducedOpen S U) q)
    (h : ∀ j, smoothSimplexMap (inducedOpen S U) S Subtype.val
      (P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U) (τ j) =
        ⟨P202Specs.SingularChains.face j σ.val, isSmoothSimplex_face S σ.property j⟩) :
    SmoothRelativeCycle S U ((q+1 : ℕ) : ℤ) where
  chain := generator S σ
  boundary := chainCast (smoothChains (inducedOpen S U)) (show (q : ℤ) = (q+1 : ℕ) + (-1 : ℤ) by omega)
    (∑ j : Fin (q+2), (-1 : ℝ)^j.val • generator (inducedOpen S U) (τ j))
  boundary_eq := by
    rw [← chainMap_cast, ← chainD_cast S (show (q : ℤ) = (q+1 : ℕ) + (-1 : ℤ) by omega)]
    congr 1
    rw [generator_boundary]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [openChainInclusion, generator, smoothOrdinaryMap_generator, h]
    rfl

private theorem inclusion_generator (S : SmoothManifold n a M) {q : ℕ}
    (σ : SmoothSimplex S q) :
    (ordinaryInclusion S).f (q : ℤ) (generator S σ) =
      (ordinaryNonnegativeIso ℝ ℝ (TopCat.of M) q).inv (Finsupp.single σ.val 1) := by
  have hq : (degreeEmbedding 0).f q = (q : ℤ) := by
    change (0 : ℤ) + q = q
    omega
  rw [show (ordinaryInclusion S).f (q : ℤ) =
    (smoothDegreeIso S q).hom ≫ (inclusion S).f q ≫
      (ordinaryNonnegativeIso ℝ ℝ (TopCat.of M) q).inv from
    HomologicalComplex.extendMap_f _ _ hq]
  simp only [generator, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

open scoped Simplicial
open Opposite
open Top03.DeRham.ExactComparisonSpec (degreeCast)

private theorem ordinaryMap_generator {X Y : TopCat.{u}} (f : X ⟶ Y) (q : ℕ)
    (σ : P202Specs.SingularChains.Simplex X q) :
    ((ordinaryFunctor ℝ ℝ).map f).f (q : ℤ)
      ((ordinaryNonnegativeIso ℝ ℝ X q).inv (Finsupp.single σ 1)) =
      (ordinaryNonnegativeIso ℝ ℝ Y q).inv
        (Finsupp.single ((TopCat.toSSet.map f).app (op ⦋q⦌) σ) 1) := by
  have hq : (degreeEmbedding 0).f q = (q : ℤ) := by
    change (0 : ℤ) + q = q
    omega
  rw [show ((ordinaryFunctor ℝ ℝ).map f).f (q : ℤ) =
    (ordinaryNonnegativeIso ℝ ℝ X q).hom ≫ (chainMap ℝ ℝ f).f q ≫
      (ordinaryNonnegativeIso ℝ ℝ Y q).inv from HomologicalComplex.extendMap_f _ _ hq]
  simp only [ModuleCat.comp_apply]
  let eX := ordinaryNonnegativeIso ℝ ℝ X q
  let eY := ordinaryNonnegativeIso ℝ ℝ Y q
  let F := (chainMap ℝ ℝ f).f q
  let w : (complex ℝ ℝ X).X q := Finsupp.single σ 1
  change eY.inv (F (eX.hom (eX.inv w))) = _
  exact congrArg (fun v => eY.inv (F v)) (Iso.inv_hom_id_apply eX w) |>.trans
    (congrArg (fun v => eY.inv v) (P202.SingularChains.chainMap_single ℝ ℝ f q σ 1))

open P202.Homology.DiskBridge
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.UniversalCoefficients.Algebraic (cycles cyclesMap)
open P202Specs.UniversalCoefficientsCohomology (cycleClass)
open Geo0702.ThomData.Spec
open CategoryTheory.Limits
open private simplexBoundaryLift from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.ThomData

private theorem ordinaryTransport_generator {X : TopCat.{0}} {Y : TopCat.{u}}
    (e : X ≃ₜ Y) (q : ℕ) (σ : P202Specs.SingularChains.Simplex X q) :
    (ordinaryTransport ℝ ℝ e).hom.f (q : ℤ)
      ((ordinaryNonnegativeIso ℝ (ULift.{u} ℝ) X q).inv (Finsupp.single σ ⟨1⟩)) =
      (ordinaryNonnegativeIso ℝ ℝ Y q).inv
        (Finsupp.single (simplexTransport e q σ) 1) := by
  have hq : (degreeEmbedding 0).f q = (q : ℤ) := by
    change (0 : ℤ) + q = q
    omega
  rw [show (ordinaryTransport ℝ ℝ e).hom.f (q : ℤ) =
    (ordinaryNonnegativeIso ℝ (ULift.{u} ℝ) X q).hom ≫
      (complexTransport ℝ ℝ e).hom.f q ≫ (ordinaryNonnegativeIso ℝ ℝ Y q).inv from
        HomologicalComplex.extendMap_f _ _ hq]
  simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  change (ordinaryNonnegativeIso ℝ ℝ Y q).inv
    (chainsTransport ℝ ℝ e q (Finsupp.single σ ⟨1⟩)) = _
  rw [chainsTransport_single]

private theorem simplexClass_cycle (d : ℕ) :
    ∃ z : cycles (ordinary ℝ ℝ (liftedSimplex.{u} d)) (d : ℤ),
      cycleClass ℝ _ (d : ℤ) z = simplexClass ℝ d ∧
      z.val = (projection (ordinaryFunctor ℝ ℝ) (liftedSimplex.{u} d)).f (d : ℤ)
        ((ordinaryNonnegativeIso ℝ ℝ (liftedSimplex.{u} d).space d).inv
          (Finsupp.single (simplexTransport Homeomorph.ulift.symm d (affineSimplex d)) 1)) := by
  let P := simplexPair d
  let Q := liftedSimplex.{u} d
  let e : P.space ≃ₜ Q.space := Homeomorph.ulift.symm
  let T := relativeTransport ℝ ℝ (Q := Q) e (simplexBoundaryLift d) (fun _ => rfl)
  let x : cycles (ordinary ℝ (ULift.{u} ℝ) P) (d : ℤ) :=
    ⟨relativeAffineChain ℝ (ULift.{u} ℝ) d ⟨1⟩, by
      change ((ordinary ℝ (ULift.{u} ℝ) P).d (d : ℤ) ((ComplexShape.down ℤ).next (d : ℤ))).hom _ = 0
      rw [show (ComplexShape.down ℤ).next (d : ℤ) = (d : ℤ)-1 from
        (ComplexShape.down ℤ).next_eq' (by simp)]
      exact P202.SpheresDisks.relativeAffineChain_cycle ℝ (ULift.{u} ℝ) d ⟨1⟩⟩
  refine ⟨cyclesMap T.hom (d : ℤ) x, ?_, ?_⟩
  · rw [← P202.UniversalCoefficientsCohomology.cycleClass_map]
    unfold simplexClass
    congr 1
    rw [P202.UniversalCoefficientsCohomology.cycleClass_eq]
    change _ = (ordinary ℝ (ULift.{u} ℝ) P).homologyπ (d : ℤ)
      (P202.SpheresDisks.affineCycleMap ℝ (ULift.{u} ℝ) d ⟨1⟩)
    congr 1
    apply (ModuleCat.mono_iff_injective ((ordinary ℝ (ULift.{u} ℝ) P).iCycles (d : ℤ))).mp inferInstance
    have hh := congrArg (fun H => H x)
      ((ordinary ℝ (ULift.{u} ℝ) P).sc (d : ℤ) |>.moduleCatCyclesIso_inv_iCycles)
    change (ordinary ℝ (ULift.{u} ℝ) P).iCycles (d : ℤ)
      (((ordinary ℝ (ULift.{u} ℝ) P).sc (d : ℤ)).moduleCatCyclesIso.inv x) = x.val at hh
    refine hh.trans ?_
    let K := ordinary ℝ (ULift.{u} ℝ) P
    have hl : P202.SpheresDisks.affineCycleMap ℝ (ULift.{u} ℝ) d ≫ K.iCycles (d : ℤ) =
      ModuleCat.ofHom (P202.SpheresDisks.relativeAffineLinear ℝ (ULift.{u} ℝ) d) :=
      HomologicalComplex.liftCycles_i _ _ _ _ _
    exact (congrArg (fun G => G (ULift.up (1 : ℝ))) hl).symm
  · let p := projection (ordinaryFunctor ℝ (ULift.{u} ℝ)) P
    let p' := projection (ordinaryFunctor ℝ ℝ) Q
    have hc : p ≫ T.hom = (ordinaryTransport ℝ ℝ e).hom ≫ p' := by
      apply cokernel.π_desc
    have h := congrArg (fun H : ordinaryComplex ℝ (ULift.{u} ℝ) P.space ⟶ ordinary ℝ ℝ Q =>
      H.f (d : ℤ) (affineChainZ ℝ (ULift.{u} ℝ) d ⟨1⟩)) hc
    change (T.hom.f (d : ℤ)) x.val = _
    change (T.hom.f (d : ℤ)) x.val =
      p'.f (d : ℤ) ((ordinaryTransport ℝ ℝ e).hom.f (d : ℤ) (affineChainZ ℝ (ULift.{u} ℝ) d ⟨1⟩)) at h
    refine h.trans ?_
    exact congrArg (fun c => p'.f (d : ℤ) c) (ordinaryTransport_generator e d (affineSimplex d))

private theorem integral_generator (S : SmoothManifold n a M) {q : ℕ}
    (ω : smoothFormValue S q) (σ : SmoothSimplex S q) :
    integral S (q : ℤ) ω (generator S σ) =
      SmoothManifolds.IntegrationCochainData.simplexIntegral S (cotangentValue S) ω.val
        (p104Simplex S σ) :=
  Geo0702.Euler.DeRhamBridge.simplexEvaluation S q ω σ

private theorem integral_generator_pullback {m : ℕ} {b : ModelKind}
    {N : Type u} [TopologicalSpace N] {S : SmoothManifold n a M}
    {T : SmoothManifold m b N} {f : M → N} (hf : IsSmoothMap S T f)
    {q : ℕ} (ω : smoothFormValue T q) (σ : SmoothSimplex S q) :
    integral S (q : ℤ) (pullbackValue f hf q ω) (generator S σ) =
      integral T (q : ℤ) ω (generator T (smoothSimplexMap S T f hf σ)) := by
  change evaluateSmoothCochain S (integrateCochainValue S q (pullbackValue f hf q ω)) σ =
    evaluateSmoothCochain T (integrateCochainValue T q ω) (smoothSimplexMap S T f hf σ)
  rw [Geo0702.Euler.DeRhamBridge.cochainNaturality f hf q ω]
  exact P202.DeRhamComparison.evaluateSmoothCochain_pullback S T f hf _ σ

private theorem simplexClass_map_of_generator (S : SmoothManifold n a M)
    (U : TopologicalSpace.Opens M) {d : ℕ}
    (f : liftedSimplex.{u} d ⟶ Top03Specs.DeRham.RelativeCochains.openPair U)
    (σ : SmoothSimplex S d)
    (hσ : ∀ y, simplexEquiv (TopCat.of M) d σ.val y = f.map (ULift.up y))
    (z : cycles (ordinary ℝ ℝ (Top03Specs.DeRham.RelativeCochains.openPair U)) (d : ℤ))
    (hz : z.val = (quotientChainMap S U).f (d : ℤ) (generator S σ)) :
    cycleClass ℝ _ (d : ℤ) z =
      ((relativeHomologyFunctor ℝ ℝ (d : ℤ)).map f) (simplexClass ℝ d) := by
  obtain ⟨x, hx, hxval⟩ := simplexClass_cycle.{u} d
  rw [← hx]
  change _ = homologyMap (relativeMap (ordinaryFunctor ℝ ℝ) f) (d : ℤ) (cycleClass ℝ _ (d : ℤ) x)
  rw [P202.UniversalCoefficientsCohomology.cycleClass_map]
  congr 1
  apply Subtype.ext
  rw [hz]
  let K := ordinaryFunctor ℝ ℝ
  let P := liftedSimplex.{u} d
  let Q := Top03Specs.DeRham.RelativeCochains.openPair U
  let σ₀ := simplexTransport (Y := P.space) Homeomorph.ulift.symm d (affineSimplex d)
  have hmap := congrArg (fun H : ordinaryComplex ℝ ℝ P.space ⟶ ordinary ℝ ℝ Q =>
    H.f (d : ℤ) ((ordinaryNonnegativeIso ℝ ℝ P.space d).inv (Finsupp.single σ₀ 1)))
    (projection_map K f)
  change (projection K Q).f (d : ℤ) ((ordinaryInclusion S).f (d : ℤ) (generator S σ)) =
    (relativeMap K f).f (d : ℤ) x.val
  rw [hxval, inclusion_generator]
  change (relativeMap K f).f (d : ℤ) ((projection K P).f (d : ℤ) _) =
    (projection K Q).f (d : ℤ) ((K.map f.map).f (d : ℤ) _) at hmap
  change (projection K Q).f (d : ℤ) _ =
    (relativeMap K f).f (d : ℤ) ((projection K P).f (d : ℤ)
      ((ordinaryNonnegativeIso ℝ ℝ P.space d).inv (Finsupp.single σ₀ 1)))
  rw [hmap, ordinaryMap_generator]
  have he : (TopCat.toSSet.map f.map).app (op ⦋d⦌) σ₀ = σ.val := by
    apply (simplexEquiv (TopCat.of M) d).injective
    refine (P202.SingularChains.simplexEquiv_postcomp f.map d σ₀).trans ?_
    apply ContinuousMap.ext
    intro y
    exact (hσ y).symm
  exact congrArg (fun w => (projection K Q).f (d : ℤ)
    ((ordinaryNonnegativeIso ℝ ℝ Q.space d).inv (Finsupp.single w 1))) he.symm

private theorem relative_evaluation_of_simplex
    (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    {T : SmoothManifold n a U} (hi : IsSmoothMap (inducedOpen S U) T id) (hj : IsSmoothMap T (inducedOpen S U) id)
    (F : ComparisonFamily.{u}) (hF : IsEvaluation F) {q : ℕ}
    (α : smoothFormValue S (q+1)) (ψ : smoothFormValue T q)
    (x : cycles (relativeForms S U) ((q+1 : ℕ) : ℤ))
    (hx : x.val = (α, degreeCast (forms (inducedOpen S U))
      (show (q : ℤ) = (q+1 : ℕ) + (-1 : ℤ) by omega) (-pullbackValue id hi q ψ)))
    (f : liftedSimplex.{u} (q+1) ⟶ Top03Specs.DeRham.RelativeCochains.openPair U)
    (σ : SingularSimplex S (q+1)) (τ : Fin (q+2) → SingularSimplex T q)
    (hσ : ∀ y, σ.val (toCorner (q+1) y) = f.map (ULift.up y))
    (hτ : ∀ j y, (τ j |>.val y).val = σ.val (SmoothManifolds.SmoothSingularData.face j y))
    (hbulk : SmoothManifolds.IntegrationCochainData.simplexIntegral S (cotangentValue S) α.val σ = 0)
    (hfaces : ∑ j : Fin (q+2), (-1 : ℝ)^j.val *
      SmoothManifolds.IntegrationCochainData.simplexIntegral T (cotangentValue T) ψ.val (τ j) = 1) :
    Geo0702.Cohomology.Spec.relativeEval ℝ (Top03Specs.DeRham.RelativeCochains.openPair U)
      ((q+1 : ℕ) : ℤ) (F S U _ (cycleClass ℝ _ _ x))
      (((relativeHomologyFunctor ℝ ℝ ((q+1 : ℕ) : ℤ)).map f) (simplexClass ℝ (q+1))) = 1 := by
  let s := (p104SimplexEquiv S (q+1)).symm σ
  let t (j : Fin (q+2)) : SmoothSimplex (inducedOpen S U) q :=
    (p104SimplexEquiv (inducedOpen S U) q).symm
      ⟨(τ j).val, by
        change SimplexSmooth (inducedOpen S U) (id ∘ (τ j).val)
        exact SmoothManifolds.SmoothSingular.smooth_postcompose hj (τ j).property⟩
  have ht (j : Fin (q+2)) :
      (p104Simplex (inducedOpen S U) (t j)).val = (τ j).val :=
    congrArg Subtype.val ((p104SimplexEquiv (inducedOpen S U) q).apply_symm_apply _)
  have hs : p104Simplex S s = σ := (p104SimplexEquiv S (q+1)).apply_symm_apply _
  have hf (j : Fin (q+2)) :
      smoothSimplexMap (inducedOpen S U) S Subtype.val
        (P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U) (t j) =
      ⟨P202Specs.SingularChains.face j s.val, isSmoothSimplex_face S s.property j⟩ := by
    apply (p104SimplexEquiv S q).injective
    apply Subtype.ext
    funext y
    change (p104Simplex S (smoothSimplexMap _ _ _ _ (t j))).val y =
      (p104Simplex S ⟨_, isSmoothSimplex_face S s.property j⟩).val y
    rw [P202.DeRhamComparison.p104Simplex_map, p104Simplex_face, hs]
    exact (congrArg (fun z : SmoothManifolds.SmoothSingularData.Simplex q → U => (z y).val)
      (ht j)).trans (hτ j y)
  let c := cycleOfSimplex S U s t hf
  obtain ⟨c', hc'⟩ := Geo0702.Euler.RelativeIntegration.relativeCycle S U _ c
  have hsc : ∀ y, simplexEquiv (TopCat.of M) (q+1) s.val y = f.map (ULift.up y) := hσ
  rw [← simplexClass_map_of_generator S U f s hsc c' hc', hF S U _ x c c' hc']
  rw [hx]
  have hfirst : integral S ((q+1 : ℕ) : ℤ) α c.chain = 0 := by
    change integral S ((q+1 : ℕ) : ℤ) α (generator S s) = 0
    rw [integral_generator, hs, hbulk]
  have hsecond : integral (inducedOpen S U) (((q+1 : ℕ) : ℤ) + (-1))
      (degreeCast (forms (inducedOpen S U))
        (show (q : ℤ) = (q+1 : ℕ) + (-1 : ℤ) by omega) (-pullbackValue id hi q ψ))
      c.boundary = -1 := by
    let W := inducedOpen S U
    let k : (q : ℤ) = (q+1 : ℕ) + (-1 : ℤ) := by omega
    let w : (smoothChains W).X (q : ℤ) :=
      ∑ j : Fin (q+2), (-1 : ℝ)^j.val • generator W (t j)
    have htrans : ∀ (i j : ℤ) (h : i = j) (η : (forms W).X i)
        (z : (smoothChains W).X i),
        integral W j (degreeCast (forms W) h η) (chainCast (smoothChains W) h z) =
        integral W i η z := by
      intros i j h η z
      subst j
      simp [degreeCast, chainCast]
    change integral W _ (degreeCast (forms W) k (-pullbackValue id hi q ψ))
      (chainCast (smoothChains W) k w) = -1
    rw [htrans]
    -- Integration of the signed boundary sum is the negative angular period.
    change (show (smoothChains W).X (q : ℤ) →ₗ[ℝ] ℝ from
      integrateCochainValue W q (-pullbackValue id hi q ψ)) w = -1
    let P := integrateCochainValue W q
    let ev (c : (smoothCochains W).X (q : ℤ)) :=
      (show (smoothChains W).X (q : ℤ) →ₗ[ℝ] ℝ from c) w
    have hneg := congrArg ev (P.map_neg (pullbackValue id hi q ψ))
    change ev (P (-pullbackValue id hi q ψ)) = -1
    rw [hneg]
    change -(show (smoothChains W).X (q : ℤ) →ₗ[ℝ] ℝ from
      integrateCochainValue W q (pullbackValue id hi q ψ)) w = -1
    congr 1
    unfold w
    rw [map_sum]
    refine Eq.trans ?_ hfaces
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    congr 1
    change integral W (q : ℤ) (pullbackValue id hi q ψ) (generator W (t j)) = _
    rw [integral_generator_pullback hi, integral_generator]
    congr 1
  rw [hfirst, hsecond]
  ring


open private relativeEvaluation_pullback from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
open Geo0702.Euler.EulerFrameComparison (ambientField ambientField_pullback)
open Specs.Geo0702.Euler.PfaffianAlgebra (IsEulerForm)
open Geo0702.Euler.EulerGlobalAssembly (positiveDomain_cover)

private theorem eulerForms_eq {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : Geo0702.FrameData.BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form)
    {ω η : smoothFormValue S (2*m)}
    (hω : IsEulerForm hm g o C hC ω) (hη : IsEulerForm hm g o C hC η) : ω = η := by
  apply Subtype.ext
  funext p
  obtain ⟨⟨U, e, he⟩, hp⟩ := positiveDomain_cover g o p
  let O := frameDomainValue S U U.isOpen
  have h := (hω U U.isOpen e he).trans (hη U U.isOpen e he).symm
  have h' := congrArg (ambientField O) h
  rw [ambientField_pullback, ambientField_pullback] at h'
  exact congrFun h' ⟨p,hp⟩

private theorem frameDomain_identity_smooth_rev {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M) :
    IsSmoothMap (frameDomainValue S U U.isOpen).manifold (inducedOpen S U) id := by
  unfold IsSmoothMap
  rw [(frameDomainValue S U U.isOpen).induced, ← P202.DeRhamComparison.openSubmanifold_atlas]
  exact SmoothManifolds.manifoldContDiff_id _ _ (inducedOpen S U).smoothStructure.property.1

private theorem forgetRelative_pullback_identity {M : Type u} [TopologicalSpace M]
    {P Q : Set M} (f : Geo0702.Cohomology.Spec.pair M P ⟶ Geo0702.Cohomology.Spec.pair M Q) (hf : f.map = 𝟙 (TopCat.of M)) (d : ℤ)
    (r : Relative ℝ (Geo0702.Cohomology.Spec.pair M Q) d) :
    forgetRelative ℝ (Geo0702.Cohomology.Spec.pair M P) d (relativePullback ℝ f d r) =
      forgetRelative ℝ (Geo0702.Cohomology.Spec.pair M Q) d r := by
  have he := ((P202.CohomologyPairs.long_exact ℝ ℝ).choose_spec.2 _ _ f).1 d
  have hh := congrArg (fun m => m r) he
  have hip : Geo0702.Cohomology.Spec.pullback ℝ f.map d (forgetRelative ℝ _ d r) =
      forgetRelative ℝ _ d (relativePullback ℝ f d r) := hh
  rw [← hip, hf]
  let H := P202Specs.CohomologyPairs.ordinaryCohomologyFunctor ℝ ℝ d
  let y := forgetRelative ℝ (Geo0702.Cohomology.Spec.pair M Q) d r
  have hI : H.map (𝟙 (TopCat.of M)).op = 𝟙 _ := by rw [op_id, H.map_id]
  exact congrArg (fun F => F y) hI


private theorem angularPeriod_for_eulerForm
    (period : angularPeriodType.{u,v})
    {n m : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : Geo0702.FrameData.BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form)
    (ω : smoothFormValue S (2*m)) (hω : IsEulerForm hm g o C hC ω) :
    ∃ hU : IsOpen (Specs.Geo0702.Euler.AngularForm.nonzeroSet (2*m) E),
      let U : TopologicalSpace.Opens _ :=
        ⟨Specs.Geo0702.Euler.AngularForm.nonzeroSet (2*m) E,hU⟩
      let T := (frameDomainValue B.totalManifold U hU).manifold
      ∃ (hp : IsSmoothMap T S (Bundle.TotalSpace.proj ∘ Subtype.val))
        (ψ : smoothFormValue T (2*m-1)),
        cast (congrArg (smoothFormValue T) (by omega : (2*m-1)+1 = 2*m))
          (exteriorDerivativeValue T (2*m-1) ψ) =
            -pullbackValue (Bundle.TotalSpace.proj ∘ Subtype.val) hp (2*m) ω ∧
        ∀ p : M, ∃ e : Module.Basis (Fin (2*m)) ℝ (E p),
          IsPositiveOrthonormalBasis (B := B) g o p e ∧
          affineSimplexPeriod (B := B) (hU := hU) hm p e ω ψ := by
  unfold angularPeriodType at period
  have H := @period n m .euclidean M _ S ι E _ _ _ B hm g o C hC
  obtain ⟨hU, H⟩ := H
  obtain ⟨hp, H⟩ := H
  obtain ⟨g', o', s, D₁, hD, hD₁, H⟩ := H
  obtain ⟨hg', ho', hs, hskew, hcorr, hpar, hpf, H⟩ := H
  obtain ⟨ω', ψ, hω', hpol, hdiff, hradial, harea, hperiods⟩ := H
  have he : ω' = ω := eulerForms_eq (B := B) hm g o C hC hω' hω
  refine ⟨hU, hp, ψ, hdiff.trans ?_, fun p => ?_⟩
  · exact congrArg (fun η : smoothFormValue S (2*m) =>
      -pullbackValue (Specs.Geo0702.Euler.AngularForm.projection (r := 2*m) (E := E))
        hp (2*m) η) he
  · obtain ⟨_, ⟨e, he'⟩, h⟩ := hperiods p
    exact ⟨e, he', he ▸ (h e he').2⟩

private theorem relativeComparison_exists :
    ∃ D : ComparisonFamily.{u}, IsForgetful D ∧ IsEvaluation D := by
  have H := Geo0702.Euler.RelativeIntegration.comparison.{u}
  unfold Specs.Geo0702.Euler.RelativeIntegration.comparisonType at H
  obtain ⟨D, _, _, _, hforget, heval, _⟩ := H
  exact ⟨D, hforget, heval⟩

set_option maxHeartbeats 5500000 in
theorem eulerClassComparison_conditional
    (period : Specs.Geo0702.Euler.AngularPeriod.angularPeriodType.{u,v}) :
    Specs.Geo0702.Euler.EulerClassComparison.eulerClassComparisonType.{u,v} := by
  classical
  unfold Specs.Geo0702.Euler.EulerClassComparison.eulerClassComparisonType
  intro n m M _ S ι E _ _ _ B hm g o C hC
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let d := 2 * (m'+1)
  let k := 2 * m' + 1
  have hd : 0 < d := by dsimp [d]; omega
  let A := ofSmoothBundle B
  obtain ⟨O, hO⟩ := exists_compatibleOrientation o
  obtain ⟨J, ⟨cover⟩⟩ := exists_trivializingGoodCover B
  have hthom {R : Type} [CommRing R] (t : Relative R (bundlePair A) d) :
      HasFiberValues R A (fun p b => b.orientation = o.fiber p) t ↔
        IsThomClass R A hd O t :=
    ⟨fun ht p b hb => ht p b ((hO p b).mp hb), fun ht p b hb => ht p b ((hO p b).mpr hb)⟩
  have hZ := Geo0702.Thom.existsUnique ℤ A cover hd O
  have hz : ∃! t : Relative ℤ (bundlePair A) (d : ℤ),
      HasFiberValues ℤ A (fun p b => b.orientation = o.fiber p) t :=
    (existsUnique_congr fun t => hthom t).mpr hZ
  have hGlobal : Specs.Geo0702.Euler.PfaffianAlgebra.globalEulerType.{u,v} :=
    @Geo0702.Euler.EulerGlobalAssembly.globalEuler.{u,v}
  unfold Specs.Geo0702.Euler.PfaffianAlgebra.globalEulerType at hGlobal
  obtain ⟨η, ⟨hη, hdη⟩, _⟩ := @hGlobal n .euclidean M _ S (m'+1) ι E _ _ _ B hm g o C hC
  refine ⟨hz, ⟨⟨η, hdη⟩, hη⟩, ?_⟩
  intro t ht F ω hω
  obtain ⟨hU, hp, ψ, hdiff, hperiods⟩ :=
    angularPeriod_for_eulerForm period hm g o C hC ω.val hω
  let S' := B.totalManifold
  let U : TopologicalSpace.Opens _ := ⟨Specs.Geo0702.Euler.AngularForm.nonzeroSet d E, hU⟩
  let T := (frameDomainValue S' U U.isOpen).manifold
  let hi := frameDomain_identity_smooth S' U
  let hj := frameDomain_identity_smooth_rev S' U
  let Pπ := Geo06.DeRhamComplex.pullback (canonicalCalculusValue S') (canonicalCalculusValue S)
    Bundle.TotalSpace.proj B.projection_smooth
  let α : (calculus S').closed (k+1) := Pπ.closed (k+1) ω
  let β := -pullbackValue id hi k ψ
  have hψ : exteriorDerivativeValue T k ψ =
      -pullbackValue (Bundle.TotalSpace.proj ∘ Subtype.val) hp (k+1) ω.val := by
    exact hdiff
  have hβ := transferred_boundary_derivative U Bundle.TotalSpace.proj B.projection_smooth hp ω.val ψ hψ
  let x := coneCycle S' U α β hβ
  obtain ⟨D, hforget, heval⟩ := relativeComparison_exists.{u}
  let r : Relative ℝ (openPair U) ((k+1 : ℕ) : ℤ) :=
    D S' U ((k+1 : ℕ) : ℤ) (cycleClass ℝ (relativeForms S' U) ((k+1 : ℕ) : ℤ) x)
  let j : bundlePair A ⟶ openPair U := ⟨𝟙 _, by
    intro z hz
    change z ∈ (bundlePair A).subspace at hz
    change z ∈ Specs.Geo0702.Euler.AngularForm.nonzeroSet d E
    exact (bundlePair_subspace B) ▸ hz⟩
  let r' := relativePullback ℝ j (d : ℤ) r
  refine compare_of_relativeClass B hd O F t ((hthom t).mp ht) r' ?_
    (comparisonValue S d (deRhamClassValue S d ω)) ?_
  · intro p b hb
    rw [relativeEvaluation_pullback, ← ModuleCat.comp_apply, ← Functor.map_comp]
    obtain ⟨e, he, hperiodₚ⟩ := hperiods p
    let L := b.equivFun.symm.trans e.equivFun
    let f := (centeredSimplex (k+1)).trans L.toAffineEquiv
    have hdet : 0 < LinearMap.det f.linear.toLinearMap := by
      change 0 < LinearMap.det (L.toLinearMap.comp (centeredSimplex (k+1)).linear.toLinearMap)
      rw [LinearMap.det_comp]
      exact mul_pos (basisChange_det_pos e b (((hO p b).mp hb).trans he.2.symm))
        (centeredSimplex_det_pos (k+1))
    have hinterior : ∀ i, 0 < simplexBarycentric (f.symm 0) i := by
      intro i
      change 0 < simplexBarycentric ((centeredSimplex (k+1)).symm (L.symm 0)) i
      rw [map_zero]
      exact centeredSimplex_barycentric_pos (k+1) i
    unfold affineSimplexPeriod at hperiodₚ
    obtain ⟨σ, τ, hσ, hτ, hbulk, hfaces, _⟩ := hperiodₚ f hdet hinterior
    refine relative_evaluation_of_simplex S' U hi hj D heval α.val ψ x rfl
      (fiberSimplex A p b ≫ j) σ τ ?_ hτ hbulk hfaces
    intro y
    rw [hσ]
    change (⟨p, e.equivFun.symm (L (centeredSimplex (k+1) (toCorner (k+1) y).val))⟩ :
      Bundle.TotalSpace (Euclidean d) E) =
      ⟨p, b.equivFun.symm (P202Specs.ComplexProjectiveRing.positiveSimplexCoordinates (k+1) y)⟩
    exact congrArg (fun z : E p => (⟨p,z⟩ : Bundle.TotalSpace (Euclidean d) E))
      (fiberAffine_param e b y)
  · have h := hforget S' U (k+1) x α rfl
    have h' := forgetRelative_pullback_identity j rfl (d : ℤ) r
    have hn := Geo0702.Euler.DeRhamBridge.naturality Bundle.TotalSpace.proj B.projection_smooth d
      (deRhamClassValue S d ω)
    exact h'.trans (h.trans hn)

end Geo0702.Euler.EulerClassComparison

universe v8_closure_4c749d3036ca7025_u0 v8_closure_4c749d3036ca7025_u1
theorem _root_.«Geo0702».«Euler».«EulerClassComparison».«eulerClassComparison» : _root_.«Specs».«Geo0702».«Euler».«EulerClassComparison».«eulerClassComparisonType».{v8_closure_4c749d3036ca7025_u0, v8_closure_4c749d3036ca7025_u1} :=
  @_root_.«Geo0702».«Euler».«EulerClassComparison».«eulerClassComparison_conditional».{v8_closure_4c749d3036ca7025_u0, v8_closure_4c749d3036ca7025_u1} (@_root_.«Geo0702».«Euler».«AngularPeriod».«angularPeriod».{v8_closure_4c749d3036ca7025_u0, v8_closure_4c749d3036ca7025_u1})
