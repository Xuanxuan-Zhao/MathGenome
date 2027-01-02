import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPiKill
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiHandle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_7
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling

noncomputable section
namespace IndexGeometry.TOP08.Support.NormalPiKill
open NormalSpec PDSpec NormalPiSpec Surgery Surgery.Effects Surgery.Reduction
open P202Specs.Topology P202.Topology SurfacePolygonProof
open scoped unitInterval
set_option maxHeartbeats 1800000

/-- Descend the path homotopy along the interval parametrization of the circle,
then cone it off with the exact prescribed boundary. -/
lemma fill {M : Geometry.Space} {X : Type} [TopologicalSpace X] (f : C(M,X))
    {x : M} (p : Path x x) (h : piMap f x (loopClass p) = 1) :
    ∃ g : C(CoreSpec.Disk 2,X), ∀ z : S 1, g (CoreSpec.rim z) = f (circleMap (M:=M) p z) := by
  have eq : Path.Homotopic (p.map f.continuous) (Path.refl (f x)) := by
    apply Path.Homotopic.Quotient.eq.mp
    unfold piMap at h
    rw [inducedFormula] at h
    exact congrArg pathClass h
  obtain ⟨H⟩ := eq
  let Q : C(I × I,I × Circle) :=
    ⟨fun a => (a.1,circleIntervalParam a.2),
      continuous_fst.prodMk (circleIntervalParam.continuous.comp continuous_snd)⟩
  have hQ : Topology.IsQuotientMap Q := by
    apply Q.continuous.isClosedMap.isQuotientMap Q.continuous
    rintro ⟨t,c⟩
    obtain ⟨s,rfl⟩ := circleIntervalParam_surjective c
    exact ⟨(t,s),rfl⟩
  have fac : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t,s⟩ ⟨u,r⟩ he
    obtain ⟨rfl,hs⟩ := Prod.mk.inj he
    exact circleIntervalParam_factors (H.eval t) hs
  let L := hQ.lift H.toContinuousMap fac
  have hl (t s : I) : L (t,circleIntervalParam s) = H (t,s) :=
    DFunLike.congr_fun (hQ.lift_comp H.toContinuousMap fac) (t,s)
  let E := euclideanBoundaryCircleHomeomorph
  have null : (f.comp (circleMap (M:=M) p)).Nullhomotopic := by
    refine ⟨f x,⟨⟨⟨fun a => L (a.1,E a.2),L.continuous.comp
      (continuous_fst.prodMk (E.continuous.comp continuous_snd))⟩,?_,?_⟩⟩⟩
    · intro z
      change L (0,E z) = f (loopCircle p (E z))
      obtain ⟨s,hs⟩ := circleIntervalParam_surjective (E z)
      rw [← hs,hl,H.apply_zero,show loopCircle p (circleIntervalParam s) = p s from loopCircle_cover p s]
      rfl
    · intro z
      change L (1,E z) = f x
      obtain ⟨s,hs⟩ := circleIntervalParam_surjective (E z)
      rw [← hs,hl,H.apply_one]
      rfl
  obtain ⟨g,hg⟩ := DiskBoundaryFilling.sphere_filling_of_nullhomotopic
    (boundarySpherePoint 0) _ null
  exact ⟨⟨fun z => g ⟨z.val,mem_closedBall_zero_iff.mp z.property⟩,
    g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,hg⟩

/-- The image of the path through the trace gives the target whisker at the new end. -/
lemma compareLabels {M N W X : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace W] [TopologicalSpace X]
    (i : C(M,W)) (j : C(N,W)) (l : C(W,X)) (f : C(M,X)) (g : C(N,X))
    (hf : f = l.comp i) (hg : g = l.comp j)
    {x : X} {m : M} {n : N} (d : Path x (f m)) (p : Path (i m) (j n))
    (u : Pi1 M m →* Pi1 N n)
    (comm : ∀ a, changeBasepoint p (piMap j n (u a)) = piMap i m a) :
    ∃ d' : Path x (g n), ∀ a, changeBasepoint d' (piMap g n (u a)) =
      changeBasepoint d (piMap f m a) := by
  subst f g
  refine ⟨d.trans (p.map l.continuous), fun a => ?_⟩
  rw [Span.transport,Span.transported_map i j l p a _ (comm a)]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

/-- Kill one kernel element by an interior two-handle, retaining both marked ends. -/
theorem killLoop : NormalPiSpec.killType := by
  intro X Y n z ξ x hn B b hb
  obtain ⟨p,rfl⟩ := loopClass_surjective b
  have hp : piMap B.L.R.f B.m (loopClass p) = 1 :=
    (changeBasepoint B.d).injective (hb.trans (map_one _).symm)
  obtain ⟨g,hg⟩ := fill (M:=B.L.R.M) B.L.R.f p hp
  let c : CoreSpec.ClassData B.L.R 2 := ⟨circleMap (M:=B.L.R.M) p,g,hg⟩
  obtain ⟨K,h,F,_,h0,h1,_⟩ := NormalPiHandle.realizeMove B.L hn 1 (.inr rfl) c
  have rep : Represents h.a (loopClass p) :=
    represents_of_homotopy p h.a ⟨⟨F,h0,h1⟩⟩
  have : ConnectedSpace B.L.R.M := B.conn
  have hq : 2 ≤ h.r := by
    have hd := h.a.dim
    rw [B.L.R.dim] at hd
    omega
  have : ConnectedSpace (Outgoing h.a) :=
    Reduction.connected h.a (IndexGeometry.TOP08.Rounding.exterior_closed h.a) hq
  obtain ⟨ho,bo⟩ := Effects.outgoing h.a le_rfl inferInstance hq
  obtain ⟨J,E,bot,top,lab,_⟩ := h.realized.2
  let D := h.P.level.trans J.toHomeomorph
  have conn : ConnectedSpace K.R.M := D.surjective.connectedSpace D.continuous
  have : PathConnectedSpace B.L.R.M := (Covering.manifold B.L.R.M.model B.L.R.M).2.1
  obtain ⟨y,⟨d⟩⟩ := trace_path h.a B.m
  let i := E.toHomotopyEquiv.toFun.comp (start h.a)
  let o : C(Outgoing h.a, Surgery.Trace h.a) := ⟨outgoingMap h.a,ho⟩
  let j := E.toHomotopyEquiv.toFun.comp (o.comp D.symm.toHomotopyEquiv.toFun)
  let k := D y
  have iso : Function.Bijective (piMap j k) := by
    unfold j
    rw [Span.pi_comp,Span.pi_comp]
    exact (Span.bi_equiv E.toHomotopyEquiv _).comp
      ((bo _).comp (Span.bi_equiv D.symm.toHomotopyEquiv _))
  let t : Path (i B.m) (j k) :=
    (d.map E.continuous).cast rfl (congrArg (fun a => E (o a)) (D.symm_apply_apply y))
  let e := (MulEquiv.ofBijective _ iso).trans (changeBasepoint t)
  let u := e.symm.toMonoidHom.comp (piMap i B.m)
  have comm (a : fundamental B) :
      changeBasepoint t (piMap j k (u a)) = piMap i B.m a := e.apply_symm_apply _
  let l := h.f.comp E.symm.toHomotopyEquiv.toFun
  have hi : B.L.R.f = l.comp i := by
    apply ContinuousMap.ext
    intro a
    change B.L.R.f a = h.f (E.symm (E (incoming h.a a)))
    rw [E.symm_apply_apply]
    exact (h.glued.1 a 0).symm
  have hj : K.R.f = l.comp j := by
    apply ContinuousMap.ext
    intro a
    change K.R.f a = h.f (E.symm (E (o (D.symm a))))
    rw [E.symm_apply_apply]
    exact (congrArg K.R.f (D.apply_symm_apply a)).symm.trans (lab _)
  obtain ⟨dk,hd⟩ := compareLabels i j l _ _ hi hj B.d t u comm
  let C' : Based z ξ x := ⟨K,conn,k,dk⟩
  refine ⟨C',u,⟨DFunLike.ext _ _ hd,h,i,j,bot,?_,iso,t,comm⟩,?_⟩
  · intro a
    exact (top (D.symm a)).trans (congrArg (Surgery.Normal.atEnd h.w.top)
      (D.apply_symm_apply a))
  · obtain ⟨sur,ker⟩ := start_ker Effects.two h.a rep
    have bi := Span.bi_equiv E.toHomotopyEquiv (start h.a B.m)
    unfold u i
    rw [Span.pi_comp]
    refine ⟨e.symm.surjective.comp (bi.surjective.comp sur),?_⟩
    rw [MonoidHom.ker_comp_of_injective _ _ e.symm.injective,
      MonoidHom.ker_comp_of_injective _ _ bi.injective]
    exact ker

end IndexGeometry.TOP08.Support.NormalPiKill
