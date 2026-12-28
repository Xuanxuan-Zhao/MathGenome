import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMoore
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKill
import Mathlib.Algebra.Group.Equiv.TypeTags
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMoore
noncomputable section
open P202.Cellular P202Specs.Topology Set JointTopology.HCWGlueSpec
open scoped Simplicial
universe u
namespace JointTopology.Homotopy.C3_5
open Bar
set_option maxHeartbeats 1000000

private theorem degreeOne (G : Type u) [Group G] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CWStructure X)
      (M : HEM.Spec.Model G 0 X), HEM.Spec.sparse M := by
  obtain ⟨⟨⟨e,_,cw⟩,charts⟩,_,ctr,_,high,iso,_⟩ := classifyingSpace.{u}
  obtain ⟨C,idx,he,_⟩ := cw (orbits G)
  let : CWStructure (BG G) := C
  let : ContractibleSpace (EG G) := (ctr G).1
  have pc := (bar_quotient_map G).surjective.connectedSpace (bar_quotient_map G).continuous
  let p := (projection G).app (Opposite.op ⦋0⦌) (fun _ => 1)
  let a : (orbits G).nonDegenerate 0 := ⟨p, by rw [SSet.nonDegenerate_zero]; trivial⟩
  let v := (idx 0).symm a
  have hv : vertex G ∈ openCell (BG G) 0 v := by
    obtain ⟨_,_,t,_,ht⟩ := charts G
    let z : OpenDisk 0 := ⟨0,by simp⟩
    refine ⟨z,?_⟩
    change characteristic (BG G) 0 v (interiorInclusion 0 z) = _
    rw [ht]
    exact (he 0 v _).trans (by
      rw [show idx 0 v = a from (idx 0).apply_symm_apply a,
        Subsingleton.elim (e 0 (interiorInclusion 0 z)) t])
  have hu (w : Cell (BG G) 0) : w = v := by
    apply (idx 0).injective
    rw [show idx 0 v = a from (idx 0).apply_symm_apply a]
    apply Subtype.ext
    obtain ⟨x,hx⟩ := Quotient.exists_rep (s := orbit G (Opposite.op ⦋0⦌)) (idx 0 w).val
    rw [← hx]
    apply Quotient.sound
    refine ⟨(x 0)⁻¹,fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rw [hi, mul_inv_cancel]
  refine ⟨BG G,_,C,⟨vertex G,?_,pc,(higherPiOneEquiv _).trans (iso G),?_⟩,
    ⟨v,trivial,fun w _ => hu w⟩,fun j hj h => by omega⟩
  · exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by simp,mem_iUnion.mpr ⟨v,hv⟩⟩⟩
  · rintro (_|j) h
    · contradiction
    · exact high G j


open HKill
open private Stage Stage.mk Stage.space Stage.cw Step Step.i Step.sub Step.low Step.fill
  stages step unionExists stable preserves bound lowPi vanish fill_image from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKill

private lemma sparseOfSkeleton {G Y : Type u} [Group G] [TopologicalSpace Y] [CWStructure Y]
    {r : ℕ} (M : HEM.Spec.Model G r Y)
    (hs : skeletonLT Y (r+1) ⊆ {M.point}) : HEM.Spec.sparse M := by
  obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp M.vertex
  obtain rfl : m = 0 := by omega
  obtain ⟨v,hv⟩ := mem_iUnion.mp h
  have eq (j : ℕ) (hj : j < r+1) (c : Cell Y j) :
      (⟨j,c⟩ : Σ k, Cell Y k) = ⟨0,v⟩ := by
    let z : OpenDisk j := ⟨0,by simp⟩
    have hz : interiorMap Y j c z ∈ openCell Y j c := ⟨z,rfl⟩
    have he : interiorMap Y j c z = M.point :=
      hs (mem_iUnion₂.mpr ⟨j,hj,mem_iUnion.mpr ⟨c,hz⟩⟩)
    exact CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
      hz (he.symm ▸ hv : interiorMap Y j c z ∈ openCell Y 0 v)
  refine ⟨⟨v,trivial,fun w _ => ?_⟩,fun j hj h => ⟨fun c => ?_⟩⟩
  · exact eq_of_heq (Sigma.mk.inj (eq 0 (by omega) w)).2
  · exact hj.ne' (congrArg Sigma.fst (eq j h c))

private theorem higherDegrees (moore : HMoore.Spec.moore.{u})
    (A : Type u) [AddCommGroup A] (k : ℕ) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
      (M : HEM.Spec.Model (Multiplicative A) (k+1) Y), HEM.Spec.sparse M := by
  obtain ⟨X,top,cw,x,v,unique,hv,empty,conn,⟨label⟩⟩ := moore A k
  let : PathConnectedSpace X := conn.2.1 (by omega)
  have hx : x ∈ skeletonLT X 1 :=
    mem_iUnion₂.mpr ⟨0,by decide,mem_iUnion.mpr ⟨v,by rw [hv]; trivial⟩⟩
  have small : skeletonLT X (k+2) ⊆ {x} := by
    intro z hz
    obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp hz
    obtain ⟨c,hc⟩ := mem_iUnion.mp h
    by_cases h0 : m = 0
    · subst m
      rwa [unique c,hv] at hc
    · exact (empty m h0 (by omega) (by omega)).false c |>.elim
  let n := k+2
  let S := stages (@Stage.mk.{u} (TopCat.of X) cw) n
  let T (l : ℕ) := step (S l) (n+l+2)
  let i (l : ℕ) : C((Stage.space (S l)),(Stage.space (S (l+1)))) := (Step.i (T l))
  have sub (l : ℕ) : @SubcomplexMap (Stage.space (S l)) (Stage.space (S (l+1))) _ _
      (Stage.cw (S l)) (Stage.cw (S (l+1))) (i l) := (Step.sub (T l))
  obtain ⟨Y,ty,cy,f,inc,comm,origin⟩ :=
    @unionExists (fun l => (Stage.space (S l))) (fun l => (Stage.space (S l)).str) (fun l => (Stage.cw (S l))) i sub
  let j : C(X,Y) := f 0
  have hj : SubcomplexMap j := inc 0
  have hy : j x ∈ skeletonLT Y 1 := preserves hj 1 hx
  have fixed := stable n S i sub (fun l => (Step.low (T l))) f comm origin
  have old : skeletonLT Y (k+2) ⊆ j '' skeletonLT X (k+2) :=
    stable k S i sub (fun l m hm => (Step.low (T l)) m (by omega)) f comm origin 0
  have rel : CWSpec.lowerBound Y (range j) (n+2) := by
    obtain ⟨L,hL,_⟩ := hj.2
    exact bound ⟨L,hL⟩ _ ((fixed 0).trans (image_subset_range _ _))
  let : PathConnectedSpace (range j) := hj.1.isEmbedding.toHomeomorph.pathConnectedSpace
  let : PathConnectedSpace Y := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (j x)⟩,(HAttConn.comparison (by omega) rel).1.subsingleton⟩
  let e := MulEquiv.ofBijective _ (lowPi x j hj.1 n rel (k+1) le_rfl)
  refine ⟨Y,ty,cy,⟨j x,?_,inferInstance,e.symm.trans (AddEquiv.toMultiplicativeRight label),
    ?_⟩,?_⟩
  · rwa [← P202.Topology.skeletonIndexing 0] at hy
  · intro r hr
    rcases lt_or_gt_of_ne hr with h|h
    · let := conn.2.2 r (by omega) x
      exact (lowPi x j hj.1 n rel r (by omega)).2.subsingleton
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ r by omega)
      apply vanish (n+l) (j x) (P202.Topology.HomotopyExtension.skeletonLT_mono (by omega) hy)
      apply fill_image (inc l).1 _ (fixed l)
      intro a ha
      obtain ⟨b,hb⟩ := (Step.fill (T l)) a ha
      exact ⟨(f (l+1)).comp b,fun z =>
        (congrArg (f (l+1)) (hb z)).trans (DFunLike.congr_fun (comm l) (a z))⟩
  · apply sparseOfSkeleton
    intro z hz
    obtain ⟨w,hw,rfl⟩ := old hz
    exact congrArg j (show w = x from small hw)

theorem existence_conditional (moore : HMoore.Spec.moore.{u}) : Spec.existence.{u} := by
  refine ⟨?_,degreeOne⟩
  intro A _ r
  cases r with
  | zero => exact degreeOne (Multiplicative A)
  | succ k => exact higherDegrees moore A k

end JointTopology.Homotopy.C3_5

universe v8_closure_dad25fa142630715_u0
theorem _root_.«JointTopology».«Homotopy».«C3_5».«existence» : _root_.«JointTopology».«Homotopy».«C3_5».«Spec».«existence».{v8_closure_dad25fa142630715_u0} :=
  @_root_.«JointTopology».«Homotopy».«C3_5».«existence_conditional».{v8_closure_dad25fa142630715_u0} (@_root_.«JointTopology».«Homotopy».«HMoore».«moore».{v8_closure_dad25fa142630715_u0})
