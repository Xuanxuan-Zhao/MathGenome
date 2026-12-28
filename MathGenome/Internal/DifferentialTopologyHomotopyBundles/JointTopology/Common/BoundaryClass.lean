import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.BoundaryClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass

noncomputable section
open CategoryTheory SmoothManifolds SmoothManifolds.CollarData
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass
open P202.RelativeFundamentalClass
namespace JointTopology.BoundaryClass
open BoundarySpec DiskSpec LinearSignSpec
universe u v

theorem geometry : geometryType.{v} := by
  intro n M _ S
  let A : ModelData.TopologicalManifold n .halfSpace M :=
    ⟨S.topologicalManifold.hausdorff, S.topologicalManifold.secondCountable,
      S.smoothStructure.val, S.smoothStructure.property.1.1⟩
  obtain ⟨hB,hI⟩ := boundaryGeometry.1 n M A
  obtain ⟨T,hT,_⟩ := DCoordinates.boundary.{v,v} S
  obtain ⟨c⟩ := Collars.collar_exists S
  refine ⟨hB,hI,⟨T,hT⟩,⟨c,c.zero_section⟩,?_⟩
  intro hn
  subst n
  exact manifoldBoundary_zero A

theorem interior : interiorType.{u,v} := interiorClass

theorem positive : positiveType.{u,v} := by
  intro R _ q M _ _ B hB c AI AB o hM
  obtain ⟨hu,hb⟩ := inducedBoundary R q M B hB c AI AB o hM
  refine ⟨fundamentalClass_hasInteriorValues R _ M B hB c AI o hM,
    fun a ha => (fundamentalClass_eq_of_hasInteriorValues R _ M B hB c AI o hM a ha).symm,
    hu, ?_⟩
  intro b ho
  exact ⟨P202.RelativeSingularChains.sequence_shortExact (ordinaryFunctor R R)
    (boundaryPair M B), hb b ho _⟩

theorem canonical : canonicalType.{v} := JointTopology.Orientation.modTwo

theorem empty : emptyType.{u,v} := by
  refine ⟨emptyBoundary, ?_⟩
  intro R _ M _ n
  exact ⟨P202.RelativeSingularChains.sequence_shortExact (ordinaryFunctor R R)
    (boundaryPair M ∅), boundaryHom_empty R _ n⟩

theorem zero : zeroType.{u,v} := zeroBoundary

private theorem outward_det {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (a : V ≃L[ℝ] V) :
    (LinearEquiv.det (outward V a).toLinearEquiv).val = -(LinearEquiv.det a.toLinearEquiv).val := by
  rw [LinearEquiv.coe_det, LinearEquiv.coe_det]
  have h : (outward V a).toLinearEquiv.toLinearMap =
      LinearMap.prodMap ((-1 : ℝ) • (1 : Module.End ℝ ℝ)) a.toLinearEquiv.toLinearMap := by
    ext x <;> simp [outward]
  rw [h, LinearMap.det_prodMap, LinearMap.det_smul]
  simp

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem frame_action (R : Type u) [CommRing R] {n : ℕ} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : E n ≃L[ℝ] W) (A : W ≃L[ℝ] W)
    (x : LocalGroup R W 0 n) :
    (relativeHomologyFunctor R R n).map (induced A) x =
      if 0 < (LinearEquiv.det A.toLinearEquiv).val then x else -x := by
  obtain ⟨g,⟨hg,hgen⟩,_⟩ := DLinearSign.generators R n W e 1
  obtain ⟨r,rfl⟩ := hgen.2 x
  have hd : LinearEquiv.det ((e.trans A).trans e.symm).toLinearEquiv =
      LinearEquiv.det A.toLinearEquiv :=
    LinearEquiv.det_conj A.toLinearEquiv e.toLinearEquiv.symm
  change (relativeHomologyFunctor R R n).map (induced A) (r • g) = _
  rw [map_smul, DLinearSign.action R n W W e e A 1 1 g g hg hg]
  unfold sign
  rw [hd]
  split <;> simp

theorem determinant : determinantType.{u} := by
  intro R _ q V _ _ _ hdim a
  refine ⟨outward_det a, ?_⟩
  intro z hz H x
  let e : E (q+1) ≃L[ℝ] (ℝ × V) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, Module.finrank_prod, hdim, Module.finrank_self, Nat.add_comm])
  have h := frame_action R e (outward V a) x
  simp only [outward_det, neg_pos] at h
  rcases lt_or_gt_of_ne (LinearEquiv.det a.toLinearEquiv).ne_zero with ha|ha
  · simpa only [ite_eq_left ha, ite_eq_right (not_lt.mpr ha.le)] using h
  · simpa only [ite_eq_left ha, ite_eq_right (not_lt.mpr ha.le)] using h

/-- Use the natural smooth boundary and the actual collar map. The local
orientation may be specified after choosing the interior atlas. -/
theorem smoothBoundary (R : Type u) [CommRing R] (q : ℕ) (M : Type v)
    [TopologicalSpace M] (S : JointTopology.Manifold (q+1) .halfSpace M)
    (c : SmoothCollar S) (hM : IsCompact (Set.univ : Set M)) :
    let B := JointTopology.boundary S
    ∃ (AI : P202Specs.LocalOrientation.Manifold (q+1) (Interior B))
      (T : JointTopology.Manifold q .euclidean B),
      BoundaryRegularLevelData.IsNaturalBoundaryStructure S T ∧
      ∀ o : Orientation R AI,
        HasInteriorValues R B (q+1) o.val (fundamentalClass R B (q+1) o.val) ∧
        ∃ (b : Orientation R (forgetSmooth T))
          (h : P202Specs.ChainLES.DegreewiseShortExact
            (sequence (ordinaryFunctor R R) (boundaryPair M B))),
          IsOutwardNormalFirst R B (underlying c) q o.val b.val ∧
          boundaryHomSucc R B h q (fundamentalClass R B (q+1) o.val) =
            boundaryClass R B q b.val := by
  letI := S.topologicalManifold.hausdorff
  obtain ⟨hB,⟨AI⟩,⟨T,hT⟩,_⟩ := geometry _ M S
  refine ⟨AI,T,hT,?_⟩
  intro o
  obtain ⟨hg,_,⟨b,hb,_⟩,he⟩ :=
    positive R q M _ hB (underlying c) AI (forgetSmooth T) o hM
  obtain ⟨h,_,hδ⟩ := he b hb
  exact ⟨hg,b,h,hb,hδ⟩

end JointTopology.BoundaryClass
