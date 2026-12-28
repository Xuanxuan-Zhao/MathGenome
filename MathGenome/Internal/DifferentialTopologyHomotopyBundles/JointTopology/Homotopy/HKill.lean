import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HKill
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import Mathlib.Order.DirectedInverseSystem
import Batteries.Tactic.OpenPrivate

noncomputable section
open P202.Cellular P202Specs.Topology Set Topology
open JointTopology.HCWGlueSpec
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.HKill
open private skeletonPair from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology

private theorem unionExists (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)]
    [∀ n, CWStructure (X n)] (i : ∀ n, C(X n,X (n+1))) (hi : ∀ n, SubcomplexMap (i n)) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y) (f : ∀ n, C(X n,Y)),
      (∀ n, SubcomplexMap (f n)) ∧ (∀ n, (f (n+1)).comp (i n) = f n) ∧
      ∀ m (c : Cell Y m), ∃ (n : ℕ) (d : Cell (X n) m),
        characteristic Y m c = (f n).comp (characteristic (X n) m d) := by
  let g (a b : ℕ) (h : a ≤ b) : X a ↪ X b :=
    ⟨Nat.leRecOn (C := X) h (fun {k} => i k),
      Nat.leRecOn_injective h _ (fun k => (hi k).1.injective)⟩
  let : DirectedSystem X (fun {a b} h => ⇑(g a b h)) :=
    ⟨fun _ x => Nat.leRecOn_self x, fun _ _ _ h k x => (Nat.leRecOn_trans h k x).symm⟩
  let Y := DirectLimit X g
  let q : (Σ n, X n) → Y := Quotient.mk _
  let : TopologicalSpace Y := TopologicalSpace.coinduced q inferInstance
  have hq : IsQuotientMap q := ⟨⟨rfl⟩, Quotient.mk_surjective⟩
  let f (n) : C(X n,Y) := ⟨fun x => q ⟨n,x⟩, hq.continuous.comp continuous_sigmaMk⟩
  have inj (n) : Function.Injective (f n) := by
    intro x y e
    obtain ⟨m,h,_,he⟩ := Quotient.exact (show q ⟨n,x⟩ = q ⟨n,y⟩ from e)
    exact Nat.leRecOn_injective (C := X) (show n ≤ m from h) (fun {k} => i k)
      (fun k => (hi k).1.injective) he
  have comm (n) : (f (n+1)).comp (i n) = f n := by
    ext x
    have e := DirectLimit.mk_apply (f := g) n (n+1) x n.le_succ
    change q ⟨n+1,Nat.leRecOn (C := X) n.le_succ (fun {k} => i k) x⟩ = q ⟨n,x⟩ at e
    rw [Nat.leRecOn_succ'] at e
    exact e
  have cover (y : Y) : ∃ n, y ∈ range (f n) := by
    obtain ⟨⟨n,x⟩,rfl⟩ := hq.surjective y
    exact ⟨n,x,rfl⟩
  have fin (B : Set Y) : IsClosed B ↔ ∀ n, IsClosed (f n ⁻¹' B) := by
    rw [hq.isClosed_preimage.symm, isClosed_sigma_iff]
    rfl
  obtain ⟨cw,sub,cells⟩ := HCWGlue.unionCW X i hi Y f inj comm cover fin
  exact ⟨Y,_,cw,f,sub,comm,cells⟩


private structure Stage where
  space : TopCat.{u}
  [cw : CWStructure space]

attribute [instance] Stage.cw

private structure Step (A : Stage.{u}) (d : ℕ) where
  B : Stage.{u}
  i : C(A.space,B.space)
  sub : SubcomplexMap i
  low : ∀ m < d, ∀ c : Cell B.space m, ∃ b : Cell A.space m,
    characteristic B.space m c = i.comp (characteristic A.space m b)
  fill : ∀ a : C(Sphere d,A.space), range a ⊆ skeletonLT A.space d →
    ∃ b : C(Disk d,B.space), ∀ z, b (boundaryInclusion d z) = i (a z)

/-- Attach one disk for every sphere map into the preceding skeleton.
This includes representatives of every based class by attachment connectivity. -/
private def step (A : Stage.{u}) (d : ℕ) : Step A d := by
  let J := {a : C(Sphere d,A.space) // range a ⊆ skeletonLT A.space d}
  let a : J → C(Sphere d,A.space) := Subtype.val
  let h := HCWGlue.attach A.space J d a (fun j => j.property)
  let W := h.choose
  let B := @Stage.mk.{u} (TopCat.of (P202.Attachments.Attached (fun _ : J => d) a)) W.cw
  refine ⟨B,P202.Attachments.inclusion (fun _ : J => d) a,h.choose_spec,?_,?_⟩
  · intro m hm c
    cases e : W.labels m c with
    | inl b => exact ⟨b,W.old_chart m c b e⟩
    | inr j => exact False.elim ((Nat.ne_of_gt hm) j.property)
  · intro b hb
    let j : J := ⟨b,hb⟩
    exact ⟨P202.Attachments.cell (fun _ : J => P202.Attachments.diskBoundary d) a j,
      fun z => P202.Attachments.cell_boundary _ a j z⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y]

private lemma bound {A : Set X} (hp : CWSpec.pair X A) (d : ℕ)
    (hs : skeletonLT X d ⊆ A) : CWSpec.lowerBound X A d := by
  obtain ⟨L,rfl⟩ := hp
  obtain ⟨R,_,e⟩ := CWTopology.relativeStages L
  refine ⟨R,fun m hm => ⟨fun b => ?_⟩⟩
  obtain ⟨E,_⟩ := e m
  let c := E.symm b
  let z : OpenDisk m := ⟨0,by simp⟩
  apply c.property
  apply P202.Topology.HomotopyExtension.selected_of_openCell_mem L c.val
    (show interiorMap X m c.val z ∈ openCell X m c.val from ⟨z,rfl⟩)
  exact hs (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,mem_iUnion.mpr ⟨c.val,z,rfl⟩⟩⟩)

private lemma preserves {f : C(X,Y)} (h : SubcomplexMap f) (d : ℕ) :
    MapsTo f (skeletonLT X d) (skeletonLT Y d) := by
  obtain ⟨_,_,_,e,he⟩ := h
  intro x hx
  simp only [skeletonLT,mem_iUnion,openCell,mem_range] at hx ⊢
  obtain ⟨m,hm,c,z,rfl⟩ := hx
  exact ⟨m,hm,(e m c).val,z,DFunLike.congr_fun (he m c) (interiorInclusion m z)⟩

/-- Every cell below the next attaching dimension already occurs at stage k.
The union theorem supplies a stage of origin, and the old charts let us
move it back to k if necessary. -/
private lemma stable (n : ℕ) (S : ℕ → Stage.{u}) (i : ∀ k, C((S k).space,(S (k+1)).space))
    (sub : ∀ k, SubcomplexMap (i k))
    (low : ∀ k m, m < n+k+2 → ∀ c : Cell (S (k+1)).space m, ∃ b : Cell (S k).space m,
      characteristic (S (k+1)).space m c = (i k).comp (characteristic (S k).space m b))
    (f : ∀ k, C((S k).space,Y)) (comm : ∀ k, (f (k+1)).comp (i k) = f k)
    (cells : ∀ m (c : Cell Y m), ∃ (k : ℕ) (b : Cell (S k).space m),
        characteristic Y m c = (f k).comp (characteristic (S k).space m b)) (k : ℕ) :
    skeletonLT Y (n+k+2) ⊆ f k '' skeletonLT (S k).space (n+k+2) := by
  intro y hy
  simp only [skeletonLT,mem_iUnion,openCell,mem_range] at hy
  obtain ⟨m,hm,c,z,rfl⟩ := hy
  obtain ⟨l,b,hb⟩ := cells m c
  rcases le_total l k with h|h
  · have mono : Monotone (fun j => f j '' skeletonLT (S j).space (n+k+2)) := by
      apply monotone_nat_of_le_succ
      intro t
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨i t x,preserves (sub t) _ hx,DFunLike.congr_fun (comm t) x⟩
    exact mono h ⟨interiorMap _ m b z,mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,
        mem_iUnion.mpr ⟨b,z,rfl⟩⟩⟩,(DFunLike.congr_fun hb (interiorInclusion m z)).symm⟩
  · induction l,h using Nat.le_induction with
    | base =>
      exact ⟨interiorMap _ m b z,mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,
        mem_iUnion.mpr ⟨b,z,rfl⟩⟩⟩,(DFunLike.congr_fun hb (interiorInclusion m z)).symm⟩
    | succ t ht ih =>
      obtain ⟨a,ha⟩ := low t m (by omega) b
      rw [ha,← ContinuousMap.comp_assoc,comm] at hb
      exact ih a hb

/-- Lift a class to the skeleton, represent it by a sphere there, and
contract the filling disk to the marked boundary point. -/
private lemma vanish (r : ℕ) (y : Y) (hy : y ∈ skeletonLT Y (r+2))
    (fill : ∀ a : C(Sphere (r+2),skeletonLT Y (r+2)),
      ∃ b : C(Disk (r+2),Y), ∀ z, b (boundaryInclusion _ z) = (a z).val) :
    Subsingleton (HigherPi (r+1) Y y) := by
  let A := skeletonLT Y (r+2)
  let x : A := ⟨y,hy⟩
  have h := bound (skeletonPair Y (r+2)) (r+2) Subset.rfl
  have sur := ((HAttConn.comparison (by omega) h).2.2 x r).1 (by omega)
  obtain ⟨p,q,_,hq,_,rep⟩ := C1_1.spheres.{u} r
  obtain ⟨F,form,onto,_⟩ := rep A x
  suffices zero : ∀ a : HigherPi (r+1) Y y, a = 1 from
    ⟨fun a b => (zero a).trans (zero b).symm⟩
  intro a
  obtain ⟨c,rfl⟩ := sur a
  obtain ⟨g,rfl⟩ := onto c
  obtain ⟨v,hv,e⟩ := form g
  rw [e,P202.Topology.higherInducedFormula,← (C1_1.operations.1 r Y y).2.1]
  obtain ⟨b,hb⟩ := fill g.map
  let D := boundaryInclusion (r+2)
  let H (t : I) (z : Sphere (r+2)) : Disk (r+2) :=
    ⟨z.val + t.val • (p.val - z.val),
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin (r+2))) 1).add_smul_sub_mem
        (D z).property (D p).property t.property⟩
  have fixp (t : I) : H t p = D p := Subtype.ext (by simp [H,D,boundaryInclusion])
  have hp : b (D p) = y := (hb p).trans (congrArg Subtype.val g.point)
  apply (C1_1.representatives.2 _ _ _ _ _).mpr
  refine ⟨{ toFun := fun z => b (H z.1 (q z.2))
            continuous_toFun := by unfold H; fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    have eq : H 0 (q t) = D (q t) := Subtype.ext (by simp [H,D,boundaryInclusion])
    exact (congrArg b eq).trans ((hb _).trans
      (congrArg Subtype.val (DFunLike.congr_fun hv t).symm))
  · intro t
    have eq : H 1 (q t) = D p := Subtype.ext (by simp [H,D,boundaryInclusion])
    exact (congrArg b eq).trans hp
  · intro u t ht
    change b (H u (q t)) = (v.val t).val
    rw [(hq t).mpr ht,fixp,hp]
    exact congrArg Subtype.val (GenLoop.boundary v t ht).symm

private lemma homeoPi {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (x : A) (r : ℕ) :
    Function.Bijective (higherInduced r (PointedMap.mk (⟨e,e.continuous⟩ : C(A,B))
      (show e x = e x from rfl))) := by
  let f : PointedMap A B x (e x) := ⟨⟨e,e.continuous⟩,rfl⟩
  let g : PointedMap B A (e x) x := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_apply x⟩
  change Function.Bijective (higherInduced r f)
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨higherInduced r g,?_,?_⟩
  · intro a
    obtain ⟨v,rfl⟩ := C1_1.representatives.1 r A x a
    rw [P202.Topology.higherInducedFormula,P202.Topology.higherInducedFormula]
    apply congrArg cubeClass
    ext t
    exact e.symm_apply_apply _
  · intro a
    obtain ⟨v,rfl⟩ := C1_1.representatives.1 r B (e x) a
    rw [P202.Topology.higherInducedFormula,P202.Topology.higherInducedFormula]
    apply congrArg cubeClass
    ext t
    exact e.apply_symm_apply _

omit [CWStructure X] [CWStructure Y] in
private lemma lowPi (x : X) (i : C(X,Y)) (hi : IsClosedEmbedding i)
    (n : ℕ) (h : CWSpec.lowerBound Y (range i) (n+2)) (r : ℕ) (hr : r+1 ≤ n) :
    Function.Bijective (higherInduced r (PointedMap.mk i (show i x = i x from rfl))) := by
  let e := hi.isEmbedding.toHomeomorph
  let f : PointedMap X (range i) x (e x) := ⟨⟨e,e.continuous⟩,rfl⟩
  let g := C1_4.Spec.incl (e x)
  change Function.Bijective (higherInduced r (g.comp f))
  rw [P202.Topology.higherFunctoriality.2]
  exact (((HAttConn.comparison (by omega) h).2.2 (e x) r).2 (by omega)).comp
    (homeoPi e x r)


private lemma fill_image {f : C(X,Y)} (hf : IsClosedEmbedding f) (d : ℕ)
    (hs : skeletonLT Y d ⊆ f '' skeletonLT X d)
    (fill : ∀ a : C(Sphere d,X), range a ⊆ skeletonLT X d →
      ∃ b : C(Disk d,Y), ∀ z, b (boundaryInclusion d z) = f (a z))
    (a : C(Sphere d,skeletonLT Y d)) :
    ∃ b : C(Disk d,Y), ∀ z, b (boundaryInclusion d z) = (a z).val := by
  choose g hg he using fun z => hs (a z).property
  have cg : Continuous g := hf.isEmbedding.continuous_iff.mpr
    (show Continuous (f ∘ g) by
      rw [show f ∘ g = fun z => (a z).val from funext he]
      exact continuous_subtype_val.comp a.continuous)
  obtain ⟨b,hb⟩ := fill ⟨g,cg⟩ (by rintro _ ⟨z,rfl⟩; exact hg z)
  exact ⟨b,fun z => (hb z).trans (he z)⟩

private def stages (A : Stage.{u}) (n : ℕ) : ℕ → Stage.{u}
  | 0 => A
  | k+1 => (step (stages A n k) (n+k+2)).B

set_option maxHeartbeats 800000 in
theorem truncation : Spec.truncation.{u} := by
  intro X top cw conn x hx n hn
  let S := stages (@Stage.mk.{u} (TopCat.of X) cw) n
  let t (k : ℕ) := step (S k) (n+k+2)
  let i (k : ℕ) : C((S k).space,(S (k+1)).space) := (t k).i
  have hi (k : ℕ) : @SubcomplexMap (S k).space (S (k+1)).space _ _ (S k).cw (S (k+1)).cw (i k) := (t k).sub
  obtain ⟨Y,topY,cwY,f,sub,comm,cells⟩ :=
    @unionExists (fun k => (S k).space) (fun k => (S k).space.str) (fun k => (S k).cw) i hi
  have hs := stable n S i hi (fun k => (t k).low) f comm cells
  let j : C(X,Y) := f 0
  have hj : SubcomplexMap j := sub 0
  have h : CWSpec.lowerBound Y (range j) (n+2) := by
    obtain ⟨L,hL,_⟩ := hj.2
    exact bound ⟨L,hL⟩ _ ((hs 0).trans (image_subset_range _ _))
  have hv : j x ∈ skeletonLT Y 1 := by
    apply preserves hj
    rwa [← P202.Topology.skeletonIndexing 0]
  let := CWTopology.localPaths X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace (range j) := hj.1.isEmbedding.toHomeomorph.pathConnectedSpace
  have pc : PathConnectedSpace Y := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (j x)⟩,(HAttConn.comparison (by omega) h).1.subsingleton⟩
  refine ⟨Y,topY,cwY,j,pc,?_,hj,h,?_,lowPi x j hj.1 n h,?_⟩
  · rwa [← P202.Topology.skeletonIndexing 0] at hv
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ =>
      ⟨ZerothHomotopy.mk x,Subsingleton.elim _ _⟩⟩
  · intro r hr
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ r by omega)
    apply vanish (n+k) (j x) (P202.Topology.HomotopyExtension.skeletonLT_mono (by omega) hv)
    apply fill_image (sub k).1 _ (hs k)
    intro a ha
    obtain ⟨b,hb⟩ := (t k).fill a ha
    refine ⟨(f (k+1)).comp b,fun z => ?_⟩
    exact (congrArg (f (k+1)) (hb z)).trans (DFunLike.congr_fun (comm k) (a z))

end JointTopology.Homotopy.HKill
