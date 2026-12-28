import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObPiece
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObCo

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObPiece
open P202.Cellular P202Specs.Topology SubgroupCover HCG HCG.Spec HTransport.Spec C1_5.Spec
open HObCo.Spec HObChange.Spec
set_option backward.isDefEq.respectTransparency false
open HObReturn.Spec HDiffDisk.Spec

open P202.Topology P202.Topology.DiskCollar
set_option maxHeartbeats 800000

/-- Normalize in the path space, then reverse time to start at the image of the center disks. -/
private theorem reverseGlue {m : ℕ} {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Frame m) (k : C(Z,Y)) (a b : C(ClosedDisk m,Z)) (h : Same a b)
    (f g : C(ClosedDisk m,Y)) (s : Same f g)
    (U V : C(ClosedDisk m × I,Y))
    (seam : ∀ z ∈ DiskBoundary _, ∀ t, U (z,t) = V (z,t))
    (u0 : ∀ z, U (z,0) = f z) (v0 : ∀ z, V (z,0) = g z)
    (u1 : ∀ z, U (z,1) = k (a z)) (v1 : ∀ z, V (z,1) = k (b z)) :
    ∃ d : Path (k (b (DiskCollar.center _))) (g (DiskCollar.center _)),
      Nonempty (MovingCubeHomotopy d (cubeMap ⟨k,rfl⟩ (glued e a b h)) (glued e f g s)) := by
  let H : Same U.curry V.curry := fun z hz => ContinuousMap.ext (seam z hz)
  let N := DiskCollar.normalize U.curry V.curry H
  let d : Path (g (DiskCollar.center _)) (k (b (DiskCollar.center _))) :=
    ⟨V.curry (DiskCollar.center _), v0 _, v1 _⟩
  refine ⟨d.symm, ⟨{ toFun := fun q => N (e.d q.2) (unitInterval.symm q.1)
                     continuous_toFun := by fun_prop
                     map_zero_left := ?_
                     map_one_left := ?_
                     boundary := ?_ }⟩⟩
  · intro z
    change N (e.d z) (unitInterval.symm 0) = k (DiskCollar.normalize a b h (e.d z))
    rw [unitInterval.symm_zero]
    simp only [N, DiskCollar.normalize, ContinuousMap.coe_mk]
    split
    · exact u1 _
    · exact v1 _
  · intro z
    change N (e.d z) (unitInterval.symm 1) = DiskCollar.normalize f g s (e.d z)
    rw [unitInterval.symm_one]
    simp only [N, DiskCollar.normalize, ContinuousMap.coe_mk]
    split
    · exact u0 _
    · exact v0 _
  · intro t z hz
    exact congrArg (fun l : C(I,Y) => l (unitInterval.symm t))
      (normalize_boundary U.curry V.curry H ((e.bd z).mp hz))

variable {X : Type w} [TopologicalSpace X] {E : Type u} {B : Type v}
  [TopologicalSpace E] [TopologicalSpace B] {f : C(X,B)} {p : C(E,B)}
  {b x : X} {m : ℕ} {g : PathClass b x} {G : C(↥(Sphere m) × I,HCover.Spec.Total b)}

private lemma atPoint (R : Return f p g G) (z : ↥(Sphere m)) {y : X}
    (hy : tip G z = y) (α : PathClass b y) (ha : G (z,1) = mkClass ⊥ α) :
    ∃ (γ : Path y x) (k : C(HTransport.Spec.Fiber p (f y),HTransport.Spec.Fiber p (f x))),
      Along p (γ.map f.continuous) k ∧ α.trans (Path.Homotopic.Quotient.mk γ) = g ∧
      ∀ a z' e (he : p e = f (tip G z')), z' = z → e = val a → R.run z' e he = k a := by
  subst y
  obtain ⟨γ,k,hk,along,law⟩ := R.along z
  refine ⟨γ,k,along,law α ha,?_⟩
  intro a z' e he hz eq
  subst z' e
  exact (hk a).symm

private lemma run_eq (R : Return f p g G) {z z' : ↥(Sphere m)} {e e' : E}
    {h : p e = f (tip G z)} {h' : p e' = f (tip G z')}
    (hz : z = z') (he : e = e') : R.run z e h = R.run z' e' h' := by
  subst z' e'
  rfl

theorem pieceTransport_conditional : Spec.pieceTransport.{u,v,w} := by
  intro X _ _ _ E B _ _ _ _ f p hp r hc L A b a Q c l g hg G hG hs R t s v hv e h j hj J k q
  obtain ⟨D,U,V,K,M,H,D0,D1,init,base,seam,last,rep⟩ := hv.2.2 e
  let d := characteristic X (r+2) e.val
  let o := HObCo.Spec.center (r+2)
  have tipj (z) : tip G (j z) = d z := (congrArg (endpoint ⊥) (hj z)).trans (h.property z)
  obtain ⟨α,hα⟩ := HObCo.pathOfPoint _ (h.property o)
  obtain ⟨γ,w,hw,law,act⟩ := atPoint R (j o) (tipj o) α ((hj o).trans hα)
  -- Evaluate the same return operation along both tracks of the given contraction.
  let Z : C(ClosedDisk (r+2) × I,↥(Sphere (r+3))) :=
    ⟨fun z => j (D (diskId _ z.1,z.2)), by fun_prop⟩
  have overU (z) : p (U z) = f (tip G (Z z)) :=
    (base z.1 z.2).1.trans (congrArg f (tipj _).symm)
  have overV (z) : p (V z) = f (tip G (Z z)) :=
    (base z.1 z.2).2.trans (congrArg f (tipj _).symm)
  let P : C(ClosedDisk (r+2) × I,HTransport.Spec.Fiber p _) :=
    ⟨fun z => R.run (Z z) (U z) (overU z), R.small Z U overU⟩
  let N : C(ClosedDisk (r+2) × I,HTransport.Spec.Fiber p _) :=
    ⟨fun z => R.run (Z z) (V z) (overV z), R.small Z V overV⟩
  have eq (z) (hz : z ∈ DiskBoundary _) (i : I) : P (z,i) = N (z,i) :=
    run_eq R rfl (seam z hz i)
  have start (z) : P (z,0) = k z ∧ N (z,0) = q z := by
    obtain ⟨x,hx,ht,hs'⟩ := init z
    have ex : x = (⟨tip G (J z),hs (J z,1)⟩ : stage A (r+3)) :=
      Subtype.ext (hx.trans (tipj _).symm)
    have ez : Z (z,0) = J z := congrArg j (D0 _)
    exact ⟨run_eq R ez (ht.trans (congrArg t.map ex)),run_eq R ez (hs'.trans (congrArg s.map ex))⟩
  refine ⟨fun z hz => (start z).1.symm.trans ((eq z hz 0).trans (start z).2),?_⟩
  intro S
  have finish (z) : Z (z,1) = j o := congrArg j (D1 _)
  obtain ⟨δ,mov⟩ := reverseGlue Q.frame w K M H k q S P N eq
    (fun z => (start z).1) (fun z => (start z).2)
    (fun z => act _ _ _ (overU _) (finish z) (last z).1)
    (fun z => act _ _ _ (overV _) (finish z) (last z).2)
  refine (congrArg (fun β => L.T β a (q (DiskCollar.center _)) (v e h)) law.symm).trans ?_
  rw [L.comp α _ a (M (DiskCollar.center _))]
  refine (congrArg (L.T (Path.Homotopic.Quotient.mk γ) (M (DiskCollar.center _)) (q (DiskCollar.center _))) (rep h α hα)).trans ?_
  exact L.computes γ w hw _ _ δ _ _ mov

end JointTopology.Homotopy.HObPiece

theorem _root_.«JointTopology».«Homotopy».«HObPiece».«pieceTransport» : _root_.«JointTopology».«Homotopy».«HObPiece».«Spec».«pieceTransport» :=
  @_root_.«JointTopology».«Homotopy».«HObPiece».«pieceTransport_conditional»
