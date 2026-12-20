import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ModelObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CWEquiv
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.FrameTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.StiefelWhitney
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinObstruction
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Spin.ModelObstruction

open Set CategoryTheory Opposite TopologicalSpace
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.MetricData P202.ConvexNormalData
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)
open Geo0702.CoverComplex.Spec (AbsolutePair Subordinate intersection Tuple)
open Geo0702.DoubleObstruction.Spec (IsObstruction SingularClass)
open Specs.Geo0702.Core.Principal (PrincipalIso)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.SpinObstruction (SpinObstruction)

open private CWEquiv.intersectionContractible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CWEquiv
open private FrameTransport.flattenPullback FrameTransport.isoTrans from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.FrameTransport
open private spinTopologicalGroup from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

universe u

attribute [local instance] Specs.Geo0702.Spin.ModelObstruction.pulledAddCommGroup

local notation "cohomologyPullback" => Geo0702.Cohomology.Spec.pullback (ZMod 2)

private theorem vertexStarsGood {M ι : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [LinearOrder ι] (U : Nerve.OpenCover M ι)
    (V : OpenCover (TopCat.of (Nerve.nerve U.sets).Realization) ι)
    (hsets : V.sets = Nerve.vertexStar (Nerve.nerve U.sets)) : GoodCover V := by
  classical
  intro p t ht
  let s := Finset.univ.image t
  have hs : s.Nonempty := ⟨t 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have he : intersection (P := AbsolutePair _) V t =
      Nerve.starIntersection (Nerve.nerve U.sets) s := by
    ext x
    change x ∈ ⋂ j, V.sets (t j) ↔ ∀ i ∈ s, x ∈ Nerve.vertexStar _ i
    rw [mem_iInter, hsets]
    constructor
    · intro hx i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hx j
    · intro hx j
      exact hx (t j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [he] at ht ⊢
  exact ((Nerve.vertexStarCover U).2.2.2 s hs).2 ht

private theorem goodCoverSubordinate {M X : Type u} [TopologicalSpace M]
    [TopologicalSpace X] {n : ℕ} {ι : Type u} [LinearOrder ι]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (f : C(M, X)) (V : OpenCover (TopCat.of X) ι) :
    ∃ (κ : Type u) (_ : LinearOrder κ) (W : OpenCover (TopCat.of M) κ)
      (index : κ → ι), (∀ i, MapsTo f (W.sets i) (V.sets (index i))) ∧ GoodCover W := by
  classical
  obtain ⟨D, κ, p, W, σ, ρ, _, _, hcov, _, hconv, _, hrefine, _, _, hconnect, _, _⟩ :=
    Geo0702.exists_goodCover S g (fun i => f ⁻¹' V.sets i)
      (fun i => (V.isOpen i).preimage f.continuous)
      (iUnion_eq_univ_iff.mpr fun x => V.covers (f x))
  let order : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
  let W' : OpenCover (TopCat.of M) κ :=
    ⟨W, fun i => (hconv i).1, iUnion_eq_univ_iff.mp hcov⟩
  choose index hindex using hrefine
  refine ⟨κ, order, W', index, hindex, ?_⟩
  intro p' t ht
  let s := Finset.univ.image t
  have h0 : t 0 ∈ s := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have he : intersection (P := AbsolutePair _) W' t = ⋂ j ∈ s, W j := by
    ext x
    change x ∈ ⋂ j, W (t j) ↔ x ∈ ⋂ j ∈ s, W j
    rw [mem_iInter, mem_iInter₂]
    constructor
    · intro hx j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact hx i
    · intro hx j
      exact hx (t j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [he] at ht ⊢
  exact CWEquiv.intersectionContractible (hconnect s (t 0) h0) ht

private theorem pullback_homotopic {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) (c : SingularClass Y) :
    cohomologyPullback (TopCat.ofHom f) 2 c = cohomologyPullback (TopCat.ofHom g) 2 c := by
  obtain ⟨H⟩ := h
  have he := (P202.CohomologyPairs.homotopy_invariant (ZMod 2) (ZMod 2)).1
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H 2
  exact congrArg (fun k => k.hom c) he

private theorem pullback_comp_apply {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    (c : SingularClass Z) :
    cohomologyPullback (TopCat.ofHom (g.comp f)) 2 c =
      cohomologyPullback (TopCat.ofHom f) 2 (cohomologyPullback (TopCat.ofHom g) 2 c) := by
  change cohomologyPullback (TopCat.ofHom f ≫ TopCat.ofHom g) 2 c = _
  simp only [Geo0702.Cohomology.Spec.pullback, op_comp, Functor.map_comp, ModuleCat.hom_comp]
  rfl

private theorem pullback_id_apply {X : Type u} [TopologicalSpace X] (c : SingularClass X) :
    cohomologyPullback (TopCat.ofHom (ContinuousMap.id X)) 2 c = c := by
  change cohomologyPullback (𝟙 (TopCat.of X)) 2 c = c
  simp only [Geo0702.Cohomology.Spec.pullback, op_id]
  rw [(P202Specs.CohomologyPairs.ordinaryCohomologyFunctor (ZMod 2) (ZMod 2) 2).map_id]
  rfl

private theorem pullback_leftInverse {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
    (f : C(M, X)) (h : C(X, M)) (hh : (h.comp f).Homotopic (ContinuousMap.id M)) :
    Function.LeftInverse (cohomologyPullback (TopCat.ofHom f) 2)
      (cohomologyPullback (TopCat.ofHom h) 2) := by
  intro c
  rw [← pullback_comp_apply, pullback_homotopic hh, pullback_id_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem modelObstruction_conditional (spinObstruction : SpinObstruction.{u}) :
    Specs.Geo0702.Spin.ModelObstruction.ModelObstruction.{u} := by
  classical
  intro m M _ S g
  letI := (tangentRealization S).space.topology
  intro o B L J F hr e he q ι _ U K X f h hM hX
  letI := S.topologicalManifold.hausdorff
  letI := S.topologicalManifold.secondCountable
  letI := SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
  letI : MetrizableSpace M := inferInstance
  letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  letI := F.topology
  let C := F.bundle.toPrincipalBundle
  let P := Specs.Geo0702.Core.Principal.pullback C h h.continuous
  obtain ⟨hmet, _, _, hpath⟩ := Nerve.realizationTopology U
  letI : MetrizableSpace X := hmet
  letI : LocallyPathConnectedSpace X := hpath
  obtain ⟨hopen, _, hcov, _⟩ := Nerve.vertexStarCover U
  let V : OpenCover (TopCat.of X) ι :=
    ⟨Nerve.vertexStar K, hopen, iUnion_eq_univ_iff.mp hcov⟩
  have hV : GoodCover V := vertexStarsGood U V rfl
  obtain ⟨κ, order, W, index, hindex, hW⟩ := goodCoverSubordinate S g f V
  letI := order
  let r : Subordinate (P := AbsolutePair _) (Q := AbsolutePair _) W V :=
    ⟨⟨TopCat.ofHom f, by simp [AbsolutePair]⟩, index, hindex⟩
  letI := spinTopologicalGroup hr
  obtain ⟨c, hc, hunique⟩ := DoubleObstruction.obstruction q P V hV
  obtain ⟨d, hd, _⟩ := DoubleObstruction.obstruction q C W hW
  obtain ⟨j, _, _⟩ := FrameTransport.frameAndTangentTransport g o F f h hM
  let hiso : PrincipalIso
      (Specs.Geo0702.Core.Principal.pullback P f f.continuous) C :=
    FrameTransport.isoTrans (FrameTransport.flattenPullback C f h) j
  obtain ⟨d', hd', _⟩ := DoubleObstruction.obstruction q
    (Specs.Geo0702.Core.Principal.pullback P f f.continuous) W hW
  have hnat := DoubleObstruction.naturality q P hW hV r c d' hc hd'
  have hsame := DoubleObstruction.isoInvariant q hiso W hW d' d hd' hd
  have hbase : d = w B.val 2 (by decide) hr :=
    spinObstruction S g o B F hr e he q W hW d hd
  have hpull : cohomologyPullback (TopCat.ofHom f) 2 c = d := hnat.trans hsame
  have hc_eq : c = cohomologyPullback (TopCat.ofHom h) 2 (w B.val 2 (by decide) hr) :=
    (pullback_leftInverse h f hX).injective
      (hpull.trans (hbase.trans ((pullback_leftInverse f h hM) _).symm))
  let A := StiefelWhitney.pullbackMetricBundle B.val h
  have hSW : w A 2 (by decide) hr =
      cohomologyPullback (TopCat.ofHom h) 2 (w B.val 2 (by decide) hr) :=
    StiefelWhitney.w_pullback B.val h V W hV hW 2 (by decide) hr
  have hcA : c = w A 2 (by decide) hr := hc_eq.trans hSW.symm
  refine ⟨V, hmet, hpath, ?_⟩
  refine ⟨A, ?_⟩
  refine ⟨rfl, hV, fun _ => rfl, fun _ => rfl, hSW, ?_, ?_⟩
  · exact hcA ▸ hc
  · intro b hb
    exact (hunique b hb).trans hcA

end Geo0702.Spin.ModelObstruction

universe v8_closure_bb316d90fd87d9d1_u0
theorem _root_.«Geo0702».«Spin».«ModelObstruction».«modelObstruction» : _root_.«Specs».«Geo0702».«Spin».«ModelObstruction».«ModelObstruction».{v8_closure_bb316d90fd87d9d1_u0} :=
  @_root_.«Geo0702».«Spin».«ModelObstruction».«modelObstruction_conditional».{v8_closure_bb316d90fd87d9d1_u0} (@_root_.«Geo0702».«Spin».«SpinObstruction».«spinObstruction».{v8_closure_bb316d90fd87d9d1_u0})
