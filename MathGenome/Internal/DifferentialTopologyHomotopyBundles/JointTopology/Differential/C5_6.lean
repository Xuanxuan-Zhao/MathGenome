import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalBalance
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCancelZeros
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.DoubleCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Differential
open SmoothManifolds ParametricTransversalityData DoubleData BundleDefs
  NormalIndex Filter Topology Set FiniteRegularityData MapData RegularLevelData AtlasData
open scoped ContDiff
universe u
set_option maxHeartbeats 1200000
open private LocalImm imm_of_local planeExpr fromPlanes toPi from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalBalance


variable {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N}

private lemma restrictConstant {X Y : Type*} [TopologicalSpace X] {U V : Set X}
    (h : ∀ x, x ∈ U) (g : ↥(U ∩ V) → Y) (hg : IsLocallyConstant g) :
    IsLocallyConstant (fun x : V => g ⟨x.val,h _,x.property⟩) :=
  hg.comp_continuous (f := fun x : V => (⟨x.val,h _,x.property⟩ : ↥(U ∩ V)))
    (continuous_subtype_val.subtype_mk _)

private lemma globalOrientation (L : OrientationCoverData.LocalOrientation T)
    (h : ∀ x, x ∈ L.domain) : Nonempty (DetData.SmoothOrientation T) := by
  refine ⟨⟨fun x => L.ray ⟨x,h x⟩, ?_⟩⟩
  intro J c hc
  exact restrictConstant (U := L.domain) (V := c.source) h _ (L.continuous J c hc)

private lemma orientChart (e : BundleOperationsData.TangentIndex T)
    (he : e.val.source = univ) : Nonempty (DetData.SmoothOrientation T) := by
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists T
  let L := OrientationCover.coordinateLocal K e.val e.property
  apply globalOrientation L
  intro x
  change x ∈ e.val.source
  rw [he]
  trivial

private lemma removeAll [ConnectedSpace M] (hm : 2 ≤ m) (hc : IsClosedManifold S)
    (B : NormalBundle S T f) (o : DetData.SmoothOrientation T)
    (p : NormalSection B) (hs : NormalIndex.HasSum B o p 0) :
    ∃ q : NormalSection B, ∀ x, q.val x ≠ 0 := by
  classical
  obtain ⟨Z,s,hZ,hu,hs⟩ := hs
  induction Z using Finset.strongInductionOn generalizing p with
  | _ Z ih =>
    rcases Z.eq_empty_or_nonempty with h|hne
    · exact ⟨p,fun x hx => by simpa [h] using (hZ x).mpr hx⟩
    have units (x) (hx : x ∈ Z) := sign_unit B o p (hu x hx)
    have plus : ∃ x ∈ Z, s x = 1 := by
      by_contra! h
      exact (Finset.sum_neg (s := Z) (f := s) (fun x hx => by
        rw [(units x hx).resolve_left (h x hx)]; norm_num) hne).ne hs
    have minus : ∃ x ∈ Z, s x = -1 := by
      by_contra! h
      exact (Finset.sum_pos (s := Z) (f := s) (fun x hx => by
        rw [(units x hx).resolve_right (h x hx)]; norm_num) hne).ne' hs
    obtain ⟨x,hx,sx⟩ := plus
    obtain ⟨y,hy,sy⟩ := minus
    have ne : x ≠ y := by intro e; rw [e,sy] at sx; norm_num at sx
    have fin : {z | p.val z = 0}.Finite :=
      Z.finite_toSet.subset fun z hz => (hZ z).mpr hz
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,hq,_,pres⟩ :=
      CancelZeros.cancel hc hm B o p fin x y ne 1 (sx ▸ hu x hx) (sy ▸ hu y hy)
    have hy' := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
    refine ih ((Z.erase x).erase y)
      (lt_of_le_of_lt (Finset.erase_subset ..) (Finset.erase_ssubset hx)) q ?_ ?_ ?_
    · intro z
      simp only [Finset.mem_erase,hZ,hq]
      tauto
    · intro z hz
      obtain ⟨ny,hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨nx,hz''⟩ := Finset.mem_erase.mp hz'
      exact (pres z nx ny _).mpr (hu z hz'')
    · have h1 := Finset.sum_erase_add _ s hx
      have h2 := Finset.sum_erase_add _ s hy'
      linarith only [h1,h2,hs,sx,sy]

/-- Restate the coordinate conclusion of 5.2 after changing 2*m to m+m. -/
private lemma initial (hm : 2 ≤ m) (hc : IsClosedManifold S) :
    ∃ R : Manifold (m+m) .euclidean (Euclidean (m+m)), HasStandardEuclideanChart R ∧
      ∃ g : M → Euclidean (m+m), IsSmoothImmersion S R g ∧ TripleFree g ∧
        ∀ x y, DoublePair g x y →
          ∀ c ∈ S.smoothStructure.val, x ∈ c.source →
          ∀ d ∈ S.smoothStructure.val, y ∈ d.source →
          IsCompl (LinearMap.range (coordinateDerivative c g x).toLinearMap)
            (LinearMap.range (coordinateDerivative d g y).toLinearMap) := by
  rw [← two_mul]
  obtain ⟨R,hr,g,hi,ht,_,hd⟩ := (transverseDoublePoints (by omega) S hc).1
  exact ⟨R,hr,g.val,hi,ht,hd⟩

private lemma liftGeneric (hm : 2 ≤ m) (hc : IsClosedManifold S)
    {A : Manifold (m+m) .euclidean (ULift.{u} (Euclidean (m+m)))}
    (ha : liftedEuclideanChart (m+m) ∈ A.smoothStructure.val) :
    ∃ f, IsSmoothImmersion S A f ∧ TripleFree f ∧
      ∀ x y, DoublePair f x y → TransverseDouble S A f x y := by
  obtain ⟨R,⟨j,hj,hs,hv⟩,g,hi,ht,hd⟩ := initial hm hc
  let e : BundleOperationsData.TangentIndex A := ⟨_,ha⟩
  have he : e.val.source = univ := rfl
  let F := fun x => ULift.up.{u} (g x)
  have loc (x : M) : LocalImm S e F x := by
    obtain ⟨c,hc',hx⟩ := S.smoothStructure.property.1.1 x
    have hjx : g x ∈ j.source := by rw [hs]; trivial
    obtain ⟨U,ho,hu,G,hG,eq⟩ := (hi.1 x).2 c hc' j hj hx hjx
    have h1 := manifoldContDiff_of_le ⊤ 1 _ _ g (by simp) hi.1
    have inj := (MapClasses.chart_invariants S R g h1 x c j hc' hj hx hjx).2.1.mp (hi.2 x)
    change Function.Injective (coordinateDerivative c (fun y => (j (g y)).val) x) at inj
    rw [FiniteRegularity.coordinateDerivative_eq c _ x hx _
      ⟨G,((hG.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt,eq⟩]
      at inj
    refine ⟨c,hc',G,⟨hx,(ho.eventually_mem hu).mono fun z hz =>
      hG.contDiffAt (ho.mem_nhds hz),?_⟩,inj⟩
    filter_upwards [eq] with y hy
    exact hy.trans (hv _)
  have hF := imm_of_local e he loc
  obtain ⟨B⟩ := SubbundleResults.immersion S A F hF
  refine ⟨F,hF,?_,?_⟩
  · intro z
    rcases ht z.down with h|⟨x,y,h⟩
    · exact Or.inl fun _ hx _ hy => h (congrArg ULift.down hx) (congrArg ULift.down hy)
    · exact Or.inr ⟨x,y,fun p hp => h p (congrArg ULift.down hp)⟩
  · intro x y h
    obtain ⟨c,hc',G,hg,_⟩ := loc x
    obtain ⟨d,hd',H,hh,_⟩ := loc y
    have comp := hd x y ⟨h.1,congrArg ULift.down h.2⟩ c hc' hg.1 d hd' hh.1
    rw [FiniteRegularity.coordinateDerivative_eq c g x hg.1 _
          ⟨G,(hg.2.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt,hg.2.2⟩,
        FiniteRegularity.coordinateDerivative_eq d g y hh.1 _
          ⟨H,(hh.2.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt,hh.2.2⟩] at comp
    apply fromPlanes e he B hF.1 h
    rw [planeExpr e he B hF.1 hc' hg,planeExpr e he B hF.1 hd' hh]
    exact Submodule.isCompl_map (toPi m).symm.toLinearEquiv comp

theorem nowhereZeroNormal : Contracts.nowhereZeroNormalType.{u} := by
  intro m hm a M _ _ S hc
  obtain ⟨A,ha⟩ := BoundaryInverse.smoothManifold_of_globalChart
    (liftedEuclideanChart.{u} (m+m)) rfl
  obtain ⟨f,hi,ht,hd⟩ := liftGeneric hm hc ha
  let e : BundleOperationsData.TangentIndex A := ⟨_,ha⟩
  obtain ⟨o⟩ := orientChart e rfl
  obtain ⟨g,_,ig,tg,dg,B,p,_,hs⟩ := balance S A f hm hc hi ht hd e rfl o
  exact ⟨A,ha,g,ig,tg,dg,B,removeAll hm hc B o p hs⟩

end JointTopology.Differential
