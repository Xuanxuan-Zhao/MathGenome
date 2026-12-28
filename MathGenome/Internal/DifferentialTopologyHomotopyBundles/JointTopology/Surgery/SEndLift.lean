import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SEndLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDeckAction
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace JointTopology.Surgery.SEndLift
open HandleData SurgeryData P202Specs.Topology Set Topology ContinuousMap
open SmoothManifolds ModelData
universe u v w

private theorem modelConvex (n : ℕ) (k : ModelKind) : Convex ℝ (modelSet n k) := by
  cases k with
  | euclidean => exact convex_univ
  | halfSpace =>
    cases n with
    | zero => exact convex_univ
    | succ n =>
      intro x hx y hy a b ha hb _
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem manifoldGood {X : Type u} [TopologicalSpace X] {n : ℕ} {k : ModelKind}
    (M : Manifold n k X) : Spec.Good X := by
  have basis (x : X) (U : Set X) (ho : IsOpen U) (hx : x ∈ U) :
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContractibleSpace V := by
    obtain ⟨c, _, hc⟩ := M.topologicalManifold.covers x
    have h := c.map_source hc
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (c.open_target.mem_nhds h)
        (c.continuousAt_symm h (ho.mem_nhds (show c.symm (c x) ∈ U by rwa [c.left_inv hc]))))
    let D := Metric.ball (c x) r
    have hd : D ⊆ c.symm.source := fun _ hy => (hs hy).1
    have hm : c x ∈ D := Metric.mem_ball_self hr
    refine ⟨c.symm '' D, c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hd,
      ⟨_, hm, c.left_inv hc⟩, image_subset_iff.mpr (fun _ hy => (hs hy).2), ?_⟩
    have eq : Subtype.val '' D = modelSet n k ∩ Metric.ball (c x).val r := by
      ext y
      exact ⟨by rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩,
        fun hy => ⟨⟨y,hy.1⟩,hy.2,rfl⟩⟩
    have : ContractibleSpace (Subtype.val '' D) := by
      rw [eq]
      exact ((modelConvex n k).inter (convex_ball _ _)).contractibleSpace
        ⟨_, (c x).property, Metric.mem_ball_self hr⟩
    have : ContractibleSpace D := (IsEmbedding.subtypeVal.homeomorphImage D).contractibleSpace
    exact (c.symm.homeomorphOfImageSubsetSource hd rfl).symm.contractibleSpace
  constructor
  · apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
    intro x U ho hx
    obtain ⟨V,hV,hxV,hsub,hc⟩ := basis x U ho hx
    have hp : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    exact Filter.mem_of_superset (hV.mem_nhds hxV) (hp.subset_pathComponentIn hxV hsub)
  · intro x
    obtain ⟨V,hV,hxV,_,hc⟩ := basis x univ isOpen_univ (mem_univ _)
    refine ⟨V,hV,hxV,?_⟩
    intro a ha
    let y : V := ⟨x,hxV⟩
    let b : Path y y := ⟨⟨fun t => ⟨a t,ha t⟩, a.continuous.subtype_mk _⟩,
      Subtype.ext a.source, Subtype.ext a.target⟩
    have h : Path.Homotopic a (Path.refl x) :=
      (SimplyConnectedSpace.paths_homotopic b (Path.refl y)).map
        ⟨Subtype.val,continuous_subtype_val⟩
    exact congrArg ofClass (Quotient.sound h)

variable {B : Type u} [TopologicalSpace B] {E : Type v} [TopologicalSpace E]
    {p : E → B}

private theorem lift {X : Type w} [TopologicalSpace X] (hp : Covering p)
    {a b : C(X,B)} (H : a.Homotopy b) (f : C(X,E)) (hf : ∀ x, p (f x) = a x) :
    ∃ (g : C(X,E)) (L : f.Homotopy g), (∀ x, p (g x) = b x) ∧
      ∀ t x, p (L (t,x)) = H (t,x) := by
  let F : C(X × unitInterval,B) := ⟨fun q => H q.swap, H.continuous.comp continuous_swap⟩
  obtain ⟨M,⟨hm,h0⟩,_⟩ := P202.Topology.homotopyLifting E B X p hp F f
    (fun x => (hf x).trans (H.apply_zero x).symm)
  exact ⟨⟨fun x => M (x,1), by fun_prop⟩,
    ⟨⟨fun q => M q.swap, M.continuous.comp continuous_swap⟩, h0, fun _ => rfl⟩,
    fun x => (hm (x,1)).trans (H.apply_one x), fun t x => hm (x,t)⟩

/-- Reverse transport along the projected family gives a left inverse even
when the lifted subspace is not yet known to be connected. -/
private theorem reverseTransport (hp : Covering p) {A : Set B}
    (d : C(↥(p ⁻¹' A), ↥(p ⁻¹' A)))
    (i : C(↥(p ⁻¹' A), E)) (hi : ∀ x, i x = x.val)
    (L : i.Homotopy (i.comp d)) (hd : ∀ x, p (i (d x)) = p (i x))
    (hinv : ∀ t x, p (L (t,d x)) = p (L (t,x))) :
    ∃ r : C(↥(p ⁻¹' A), ↥(p ⁻¹' A)), r.comp d = ContinuousMap.id _ := by
  have hc := P202.Topology.covering_to_library hp
  let P : C(E,B) := ⟨p,hc.continuous⟩
  obtain ⟨g,M,hg,hm⟩ := lift hp ((ContinuousMap.Homotopy.refl P).comp L.symm) i
    (fun x => (hd x).symm)
  have mem (x) : p (g x) ∈ A := by
    rw [hg]
    change p (i x) ∈ A
    rw [hi]
    exact x.property
  refine ⟨⟨fun x => ⟨g x,mem x⟩,g.continuous.subtype_mk _⟩, ?_⟩
  apply ContinuousMap.ext
  intro x
  have he := hc.eq_of_comp_eq
    (g₁ := fun t : unitInterval => M (t,d x)) (g₂ := fun t => L.symm (t,x))
    (by fun_prop) (by fun_prop) (funext fun t =>
      (hm t (d x)).trans (hinv (unitInterval.symm t) x)) 0
    ((M.apply_zero (d x)).trans (L.symm.apply_zero x).symm)
  exact Subtype.ext ((M.apply_one (d x)).symm.trans
    ((congrFun he 1).trans ((L.symm.apply_one x).trans (hi x))))

private theorem cancel {X : Type u} [TopologicalSpace X] (i : C(X,E)) (g : C(E,X))
    (h : (i.comp g).Homotopic (ContinuousMap.id E))
    (d r : C(X,X)) (k : (g.comp i).Homotopic d) (hr : r.comp d = ContinuousMap.id X) :
    (g.comp i).Homotopic (ContinuousMap.id X) := by
  have a : ((r.comp g).comp i).Homotopic (ContinuousMap.id X) :=
    hr ▸ ((Homotopic.refl r).comp k : (r.comp (g.comp i)).Homotopic (r.comp d))
  have b : g.Homotopic (r.comp g) :=
    (a.symm.comp (Homotopic.refl g)).trans ((Homotopic.refl (r.comp g)).comp h)
  exact (b.comp (Homotopic.refl i)).trans a

theorem liftedSubspace (hp : Covering p) [SimplyConnectedSpace E] (A : Set B)
    (e : (↥A) ≃ₕ B) (he : ⇑e.toFun = Subtype.val) : Spec.Lifted p A := by
  have hc := P202.Topology.covering_to_library hp
  have hq : Covering (A.restrictPreimage p) := by
    apply (P202.Topology.coveringBridge _ _ _).mpr
    refine ⟨hc.restrictPreimage A, ?_⟩
    intro x
    obtain ⟨y, hy⟩ := hp.1 x.val
    exact ⟨⟨y,show p y ∈ A from hy.symm ▸ x.property⟩, Subtype.ext hy⟩
  let P : C(E,B) := ⟨p,hc.continuous⟩
  let Q : C(↥(p ⁻¹' A), ↥A) :=
    ⟨A.restrictPreimage p,(P202.Topology.covering_to_library hq).continuous⟩
  let i : C(↥(p ⁻¹' A),E) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨H⟩ := e.right_inv.symm
  obtain ⟨K⟩ := e.left_inv
  obtain ⟨f,L,hf,hl⟩ := lift hp (H.compContinuousMap P) (ContinuousMap.id E) (fun _ => rfl)
  have hf' (x) : p (f x) = (e.invFun (p x)).val :=
    (hf x).trans (congrFun he _)
  let g : C(E,↥(p ⁻¹' A)) := ⟨fun x => ⟨f x, show p (f x) ∈ A by
    rw [hf']; exact (e.invFun (p x)).property⟩,f.continuous.subtype_mk _⟩
  obtain ⟨d,M,hd,hm⟩ := lift hq (K.compContinuousMap Q) (g.comp i) (by
    intro x
    apply Subtype.ext
    change p (f (i x)) = (e.invFun (e.toFun (Q x))).val
    rw [hf',he]
    rfl)
  have hd' (x) : p (i (d x)) = p (i x) := congrArg Subtype.val (hd x)
  let N := (L.compContinuousMap i).trans
    ((ContinuousMap.Homotopy.refl i).comp M)
  have hinv (t x) : p (N (t,d x)) = p (N (t,x)) := by
    unfold N
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    try dsimp only
    split
    · simp only [ContinuousMap.Homotopy.compContinuousMap_apply, hl]
      change H (_,p (i (d x))) = H (_,p (i x))
      rw [hd']
    · have aux (s : unitInterval) (y) : p (i (M (s,y))) = (K (s,Q y)).val :=
        congrArg Subtype.val (hm s y)
      change p (i (M (_,d x))) = p (i (M (_,x)))
      rw [aux,aux,show Q (d x) = Q x from hd x]
  obtain ⟨r,hr⟩ := reverseTransport hp d i (fun _ => rfl) N hd' hinv
  have right : (i.comp g).Homotopic (ContinuousMap.id E) := ⟨L.symm⟩
  let u : (↥(p ⁻¹' A)) ≃ₕ E := ⟨i,g,cancel i g right d r ⟨M⟩ hr,right⟩
  exact ⟨hq,u.simplyConnectedSpace,u,rfl⟩

private theorem liftedRange (hp : Covering p) [SimplyConnectedSpace E]
    {X : Type w} [TopologicalSpace X] {j : X → B} (hj : IsEmbedding j)
    (e : X ≃ₕ B) (he : ⇑e.toFun = j) : Spec.Lifted p (range j) := by
  refine liftedSubspace hp _ (hj.toHomeomorph.symm.toHomotopyEquiv.trans e) ?_
  funext y
  change e.toFun (hj.toHomeomorph.symm y) = y.val
  rw [he]
  exact congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply y)

private theorem collarEquiv {X : Type w} [TopologicalSpace X] {J : Set ℝ}
    (hJ : Convex ℝ J) (z : J) {j : X × J → B} (hj : Continuous j)
    (e : X ≃ₕ B) (he : ∀ x, j (x,z) = e.toFun x) :
    ∃ a : (X × J) ≃ₕ B, ⇑a.toFun = j := by
  let s : C(X,X × J) := ⟨fun x => (x,z),by fun_prop⟩
  let r : C(X × J,X) := ⟨Prod.fst,continuous_fst⟩
  let f : C(X × J,B) := ⟨j,hj⟩
  have h : (s.comp r).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨⟨fun q => (q.2.1,⟨(1-q.1.val)*z.val + q.1.val*q.2.2.val,?_⟩),?_⟩,?_,?_⟩⟩
    · exact hJ z.property q.2.2.property (sub_nonneg.mpr q.1.property.2)
        q.1.property.1 (sub_add_cancel _ _)
    · fun_prop
    · intro x
      exact Prod.ext rfl (Subtype.ext (by simp [s,r]))
    · intro x
      exact Prod.ext rfl (Subtype.ext (by simp))
  have eq : f.comp s = e.toFun := ContinuousMap.ext he
  have k : (e.toFun.comp r).Homotopic f := by
    rw [← eq]
    exact (Homotopic.refl f).comp h
  let a : (X × J) ≃ₕ B := (ContinuousMap.HomotopyEquiv.mk r s h
    (Homotopic.refl (ContinuousMap.id X))).trans e
  exact ⟨⟨f,a.invFun, ((Homotopic.refl a.invFun).comp k.symm).trans a.left_inv,
    (k.symm.comp (Homotopic.refl a.invFun)).trans a.right_inv⟩,rfl⟩

private theorem faceResult {n : ℕ} {W : Body.{u} (n+1)} {A : Closed.{u} n}
    (F : Face W A) {q : E → W.X} (hq : Covering q) [SimplyConnectedSpace E]
    (h : ∃ e : A.X ≃ₕ W.X, ⇑e.toFun = F.map) : Spec.EndResult q F.map := by
  obtain ⟨e,he⟩ := h
  have : CompactSpace A.X := A.closed.1
  have : T2Space W.X := W.smooth.topologicalManifold.hausdorff
  have hc : Continuous F.map := he ▸ e.toFun.continuous
  have hi : IsEmbedding F.map :=
    (hc.isClosedEmbedding (Subtype.val_injective.comp F.embedding.2.1)).isEmbedding
  refine ⟨manifoldGood A.smooth, liftedRange hq hi e he, ?_⟩
  intro J hJ z j hj hjz
  obtain ⟨a,ha⟩ := collarEquiv hJ z hj.continuous e
    (fun x => (hjz x).trans (congrFun he x).symm)
  exact liftedRange hq hj a ha

theorem endLift : Spec.endLiftType.{u,v} := by
  intro n A B C hC h
  have hw := manifoldGood C.W.smooth
  have : LocallyPathConnectedSpace C.W.X := hw.1
  refine ⟨hw,PathConnectedSpace.of_locallyPathConnectedSpace,?_⟩
  intro E _ p hp hsc
  exact ⟨faceResult C.incoming hp h.1, faceResult C.outgoing hp h.2⟩

end JointTopology.Surgery.SEndLift
