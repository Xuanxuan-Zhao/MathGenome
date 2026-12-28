import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_6
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelBoundary
noncomputable section
namespace JointTopology.Bundles.Stages.FirstGroup
open JointTopology.Homotopy HSphereConn.Spec C1_8.Spec C1_4.Spec P202Specs.Topology
open P202.Topology P202.Cellular
open scoped unitInterval Topology
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {N j n : ℕ}
private def inducedEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (m : ℕ) (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    HigherPi (m+1) X x ≃* HigherPi (m+1) Y y := by
  let f : PointedMap X Y x y := ⟨⟨e,e.continuous⟩,h⟩
  let g : PointedMap Y X y x := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩
  apply MulEquiv.ofBijective (higherInduced m f)
  have l : Function.LeftInverse (higherInduced m g) (higherInduced m f) := by
    intro a
    obtain ⟨b,rfl⟩ := cubeClass_surjective a
    exact congrArg cubeClass (show cubeMap g (cubeMap f b) = b from
      Subtype.ext (ContinuousMap.ext fun _ => e.symm_apply_apply _))
  refine ⟨l.injective, fun a => ⟨higherInduced m g a,?_⟩⟩
  obtain ⟨b,rfl⟩ := cubeClass_surjective a
  exact congrArg cubeClass (show cubeMap f (cubeMap g b) = b from
    Subtype.ext (ContinuousMap.ext fun _ => e.apply_symm_apply _))

private lemma coords (h : BundleAt ℝ N j (n+1)) (x : Frames N j) :
    Nonempty (DegreeCoord n x) := by
  obtain ⟨e,_,⟨f⟩⟩ := h.2 (drop x)
  let u : ↥(F drop x) ≃ₜ ↥(Sphere (n+2)) := e.trans f
  let p := u (pt drop x)
  suffices Nonempty (HigherPi (n+1) _ p ≃* Multiplicative ℤ) from
    this.map fun d => (inducedEquiv n u (x := pt drop x) rfl).trans d
  cases n with
  | zero =>
    obtain ⟨w,_⟩ := windingNumber
    let v : ↥(Sphere 2) ≃ₜ Circle := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype
      fun z => by
        change z ∈ Metric.sphere 0 1 ↔ Complex.orthonormalBasisOneI.repr.symm z ∈ Metric.sphere 0 1
        rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map]
    obtain ⟨q⟩ := PathConnectedSpace.joined (v p) (1 : Circle)
    obtain ⟨E,_⟩ := higherBasepointTransport 0 _ _ _ q
    exact ⟨(inducedEquiv 0 v (x := p) rfl).trans (E.trans ((higherPiOneEquiv _).trans w))⟩
  | succ m =>
    obtain ⟨⟨q,hq⟩,hd⟩ := C2_6.degree m p
    obtain ⟨_,d,_⟩ := hd q hq
    exact ⟨d.toMultiplicativeRight⟩

-- Exactness reduces each relation to a boundary. Descent lets us apply
-- the parity computation to a based sphere representative of its preimage.
private lemma kernel (B : Connecting.statement) (h : N = j + (n+2)) (x : Frames N j)
    (d : DegreeCoord n x) (a : FiberGroup n x) (ha : inclusion n x a = 1) :
    Even (d a).toAdd := by
  obtain ⟨_,L,hL,_,ex⟩ := prove_relations N j n (by omega) x
  obtain ⟨z,rfl⟩ := (ex a).mpr ha
  obtain ⟨p,_⟩ := HSphereConn.sphere (n+2) (by omega)
  obtain ⟨q,hq⟩ := (C2_6.degree n p).1
  obtain ⟨G,hG,_,s,_⟩ := HCubeSphere.descent (n+1) p q.val hq.1 hq.2.1 hq.2.2 _ (drop x)
  obtain ⟨f,hf⟩ := s z
  change cubeClass (G f) = z at hf
  rw [show G f = cubeMap f q from Subtype.ext (hG f)] at hf
  obtain ⟨w,hw⟩ := (B N j n h x L hL p q hq f).1
  rw [← hf,hw,pow_two,map_mul,toAdd_mul]
  exact ⟨_,rfl⟩

private abbrev unitZ := Multiplicative.ofAdd (1 : ℤ)
private lemma expand {A : Type} [Group A] (d : A ≃* Multiplicative ℤ) (a : A) :
    a = (d.symm unitZ) ^ (d a).toAdd := by
  apply d.injective
  rw [map_zpow,d.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  simp [unitZ]

private lemma sign {x : Frames N j} {a b : GroupAt n x}
    (ha : Generator n x a) (hb : Generator n x b) : a = b ∨ a = b⁻¹ := by
  obtain ⟨d,rfl⟩ := ha
  obtain ⟨e,rfl⟩ := hb
  let u := d.symm unitZ
  let v := e.symm unitZ
  have k := expand e u
  have l := expand d v
  have eq : (d v).toAdd * (e u).toAdd = 1 := by
    have t := congrArg (fun a => (d a).toAdd) k
    simpa [u,v,unitZ,mul_comm] using t.symm
  change inclusion n x u = inclusion n x v ∨ _
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm _ _ |>.trans eq) with h|h
  · left
    rw [h,zpow_one] at k
    exact congrArg _ k
  · right
    rw [h,zpow_neg_one] at k
    exact (congrArg (inclusion n x) k).trans (map_inv _ _)


private def Normal {x : Frames N j} (l : Character n x) : Prop :=
  ∀ a, Generator n x a → (l a).toAdd = 1

private lemma formula {x : Frames N j} {l : Character n x} (hl : Normal l)
    (d : DegreeCoord n x) (a : FiberGroup n x) :
    (l (inclusion n x a)).toAdd = ((d a).toAdd : ZMod 2) := by
  have H := hl _ ⟨d,rfl⟩
  conv => lhs; rw [expand d a,map_zpow,map_zpow,toAdd_zpow,H]
  simp

private lemma character {x : Frames N j} (d : DegreeCoord n x)
    (s : Function.Surjective (inclusion n x))
    (h : ∀ a, inclusion n x a = 1 → Even (d a).toAdd) :
    ∃ l : Character n x, Normal l := by
  let m := (Int.castRingHom (ZMod 2)).toAddMonoidHom.toMultiplicative.comp d.toMonoidHom
  have hk : (inclusion n x).ker ≤ m.ker := by
    intro a ha
    change ((d a).toAdd : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact even_iff_two_dvd.mp (h a ha)
  let l := (inclusion n x).liftOfSurjective s ⟨m,hk⟩
  have H : (l (inclusion n x (d.symm unitZ))).toAdd = 1 := by
    have eq : l (inclusion n x (d.symm unitZ)) = m (d.symm unitZ) :=
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    rw [eq]
    change ((d (d.symm unitZ)).toAdd : ZMod 2) = 1
    simp [unitZ]
  refine ⟨l,fun a ha => ?_⟩
  rcases sign ha (show Generator n x (inclusion n x (d.symm unitZ)) from ⟨d,rfl⟩) with e|e
  · exact e.symm ▸ H
  · rw [e,map_inv,toAdd_inv,H]
    decide

private lemma unique {x : Frames N j} (d : DegreeCoord n x)
    (s : Function.Surjective (inclusion n x))
    {l m : Character n x} (hl : Normal l) (hm : Normal m) : l = m := by
  apply MonoidHom.ext
  intro a
  obtain ⟨b,rfl⟩ := s a
  exact Multiplicative.toAdd.injective ((formula hl d b).trans (formula hm d b).symm)

private abbrev Orth (N : ℕ) := Ambient ℝ N ≃ₗᵢ[ℝ] Ambient ℝ N

private lemma unrotate (R : Orth N) (x : Frames N j) : rotate R.symm (rotate R x) = x :=
  Subtype.ext (funext fun i => R.symm_apply_apply (x.val i))

private def onFiber (R : Orth N) (x : Frames N j) :
    ↥(F drop x) ≃ₜ ↥(F drop (rotate R x)) where
  toFun a := ⟨rotate R a.val, Subtype.ext (funext fun i =>
    congrArg R (congrArg (fun z : V ℝ N j => z.val i) a.property))⟩
  invFun b := ⟨rotate R.symm b.val, Subtype.ext (funext fun i =>
    (congrArg R.symm (congrArg (fun z : V ℝ N j => z.val i) b.property)).trans
      (R.symm_apply_apply _))⟩
  left_inv a := Subtype.ext (unrotate R a.val)
  right_inv b := Subtype.ext (unrotate R.symm b.val)
  continuous_toFun := ((rotate R).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((rotate R.symm).continuous.comp continuous_subtype_val).subtype_mk _

private def makeOrth (f g : Ambient ℝ N → Ambient ℝ N)
    (gf : Function.LeftInverse g f) (fg : Function.LeftInverse f g)
    (iso : ∀ v w, inner ℝ (f v) (f w) = inner ℝ v w) : Orth N where
  toFun := f
  invFun := g
  left_inv := gf
  right_inv := fg
  map_add' u v := by
    apply ext_inner_left ℝ
    intro z
    obtain ⟨w,rfl⟩ := fg.surjective z
    rw [iso,inner_add_right,inner_add_right,iso,iso]
  map_smul' c v := by
    apply ext_inner_left ℝ
    intro z
    obtain ⟨w,rfl⟩ := fg.surjective z
    simp only [RingHom.id_apply,iso,inner_smul_right]
  norm_map' v := by change ‖f v‖ = ‖v‖; rw [norm_eq_sqrt_re_inner (𝕜 := ℝ),iso,← norm_eq_sqrt_re_inner]

private def Slice {X : Type} [TopologicalSpace X] (p : I → X)
    (H : C(I × UnitCube (n+1),X)) (h : ∀ t z, z ∈ CubeBoundary (n+1) → H (t,z) = p t)
    (t : I) : CubeMap (n+1) (p t) :=
  ⟨H.curry t,h t⟩

private lemma along (rep : C1_1.Spec.representatives.{0})
    (p : I → Frames N j) (H : C(I × UnitCube (n+1),Frames N j))
    (h : ∀ t z, z ∈ CubeBoundary (n+1) → H (t,z) = p t)
    (t : I) (U : Set I) (ht : t ∈ U) (hc : IsPathConnected U)
    (R : U → Orth N) (he : ∀ s, rotate (R s) (p s.val) = p t)
    (cr : Continuous (fun z : U × Ambient ℝ N => R z.1 z.2))
    (s : I) (hs : s ∈ U) :
    let b (u : U) := cubeMap (⟨rotate (R u),he u⟩ : PointedMap _ _ (p u.val) (p t))
      (Slice p H h u.val)
    cubeClass (b ⟨s,hs⟩) = cubeClass (b ⟨t,ht⟩) := by
  obtain ⟨q,hq⟩ := hc.joinedIn s hs t ht
  let a (r : I) : U := ⟨q r,hq r⟩
  have ca : Continuous a := q.continuous.subtype_mk _
  intro b
  apply (rep.2 _ _ _ _ _).mpr
  refine ⟨{ toFun := fun z => (b (a z.1)).val z.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have c := H.continuous.comp ((q.continuous.comp continuous_fst).prodMk
      (continuous_snd (X := I) (Y := UnitCube (n+1))))
    exact cr.comp ((ca.comp continuous_fst).prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp c)))
  · intro z
    change (b (a 0)).val z = _
    rw [show a 0 = ⟨s,hs⟩ from Subtype.ext q.source]
  · intro z
    change (b (a 1)).val z = _
    rw [show a 1 = ⟨t,ht⟩ from Subtype.ext q.target]
  · intro r z hz
    exact ((b (a r)).property z hz).trans ((b ⟨s,hs⟩).property z hz).symm

private lemma rotated {x y : Frames N j} (R : Orth N) (e : rotate R x = y)
    {a : GroupAt n x} (ha : Generator n x a) :
    Generator n y (higherInduced n (⟨rotate R,e⟩ : PointedMap _ _ x y) a) := by
  subst y
  obtain ⟨d,rfl⟩ := ha
  let E := inducedEquiv n (onFiber R x) (x := pt drop x) (y := pt drop (rotate R x)) rfl
  refine ⟨E.symm.trans d,?_⟩
  change inclusion n _ (E (d.symm unitZ)) = _
  generalize d.symm unitZ = a
  obtain ⟨b,rfl⟩ := cubeClass_surjective a
  rfl

private lemma rotate_iff {x y : Frames N j} (R : Orth N) (e : rotate R x = y)
    (a : CubeMap (n+1) x) :
    Generator n y (cubeClass (cubeMap (⟨rotate R,e⟩ : PointedMap _ _ x y) a)) ↔
      Generator n x (cubeClass a) := by
  subst y
  refine ⟨fun h => ?_,rotated R rfl⟩
  have H := rotated R.symm (unrotate R x) h
  let f : PointedMap _ _ x (rotate R x) := ⟨rotate R,rfl⟩
  let g : PointedMap _ _ (rotate R x) x := ⟨rotate R.symm,unrotate R x⟩
  change Generator n x (cubeClass (cubeMap g (cubeMap f a))) at H
  rw [show cubeMap g (cubeMap f a) = a from
    Subtype.ext (ContinuousMap.ext fun z => unrotate R _)] at H
  exact H

private lemma localOrth (p : I → Frames N j) (hp : Continuous p) (t : I) :
    ∃ (U : Set I), (U ∈ 𝓝 t ∧ t ∈ U) ∧ IsPathConnected U ∧ ∃ R : U → Orth N,
      (∀ s, rotate (R s) (p s.val) = p t) ∧
      Continuous (fun z : U × Ambient ℝ N => R z.1 z.2) := by
  obtain ⟨f,g,_,hg⟩ := Stages.transport p hp t
  let : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨U,⟨ho,ht,hc⟩,hu⟩ := (isOpen_isPathConnected_basis t).mem_iff.mp hg
  have good (s : U) : Good p t f g s.val := hu s.property
  let A (s : U) := makeOrth (f s.val) (g s.val) (good s).gf (good s).fg (good s).iso
  let R (s : U) := (LinearIsometryEquiv.neg ℝ (E := Ambient ℝ N)).trans (A s).symm
  refine ⟨U,⟨ho.mem_nhds ht,ht⟩,hc,R,?_,?_⟩
  · intro s
    apply Subtype.ext
    funext i
    change (A s).symm (-(p s.val).val i) = _
    exact (A s).symm_apply_eq.mpr ((good s).col i).symm
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact (good z.1).cg.eval (continuous_subtype_val.comp continuous_fst).continuousAt
      (continuous_snd.neg.continuousAt) rfl

-- After rotating nearby base frames to a fixed frame, the moving cubes
-- give a based homotopy. Thus being a generator is locally constant.
private lemma moving {x y : Frames N j} {p : Path x y}
    {a : CubeMap (n+1) x} {b : CubeMap (n+1) y} (W : MovingCubeHomotopy p a b)
    (ha : Generator n x (cubeClass a)) : Generator n y (cubeClass b) := by
  let H : C(I × UnitCube (n+1),Frames N j) := W.toHomotopy.toContinuousMap
  let Q (t : I) := Generator n (p t) (cubeClass (Slice p H W.boundary t))
  have lc : IsLocallyConstant Q := by
    apply (IsLocallyConstant.iff_eventually_eq Q).mpr
    intro t
    obtain ⟨U,ht,hc,R,e,cr⟩ := localOrth p p.continuous t
    apply Filter.eventually_of_mem ht.1
    intro s hs
    apply propext
    unfold Q
    rw [← rotate_iff (R ⟨s,hs⟩) (e ⟨s,hs⟩) (Slice p H W.boundary s),
        ← rotate_iff (R ⟨t,ht.2⟩) (e ⟨t,ht.2⟩) (Slice p H W.boundary t)]
    exact Iff.of_eq <| congrArg (Generator n (p t))
      (along C1_1.representatives p H W.boundary t U ht.2 hc R e cr s hs)
  have endpoint (t : I) (z : Frames N j) (hz : p t = z)
      (c : CubeMap (n+1) z) (hc : ∀ u, H (t,u) = c.val u) :
      Q t ↔ Generator n z (cubeClass c) := by
    subst z
    have eq : Slice p H W.boundary t = c := Subtype.ext (ContinuousMap.ext hc)
    unfold Q
    rw [eq]
  apply (endpoint 1 y p.target b W.toHomotopy.map_one_left).mp
  rw [lc.apply_eq_of_preconnectedSpace 1 0]
  exact (endpoint 0 x p.source a W.toHomotopy.map_zero_left).mpr ha

theorem stiefel_conditional (B : Connecting.statement) : statement := by
  intro N j n h
  have hs := prove_realStages N j (by omega)
  rw [show N - (j+1) = n+1 by omega] at hs
  have s (x : Frames N j) : Function.Surjective (inclusion n x) :=
    (prove_relations N j n (by omega) x).1
  let d (x : Frames N j) := Classical.choice (coords hs.1 x)
  refine ⟨hs.2,hs.1,?_,?_⟩
  · intro x
    refine ⟨⟨d x⟩,s x,kernel B h x,?_,fun _ _ => sign⟩
    intro a b
    obtain ⟨u,rfl⟩ := s x a
    obtain ⟨v,rfl⟩ := s x b
    rw [← map_mul,← map_mul]
    apply congrArg (inclusion n x)
    apply (d x).injective
    rw [map_mul,map_mul,mul_comm]
  choose l hl using fun x => character (d x) (s x) (kernel B h x (d x))
  have natural (x y : Frames N j) (T : GroupAt n x →* GroupAt n y)
      (ht : ∀ a, Generator n x a → Generator n y (T a)) :
      ∀ a, l y (T a) = l x a := by
    have e : (l y).comp T = l x :=
      unique (d x) (s x) (fun a ha => hl y _ (ht a ha)) (hl x)
    exact fun a => DFunLike.congr_fun e a
  refine ⟨l,fun x => formula (hl x),fun x _ hm => unique (d x) (s x) hm (hl x),?_,?_⟩
  · intro x y p
    obtain ⟨E,hE⟩ := higherBasepointTransport n _ x y p
    have he (a) (ha : Generator n x a) : Generator n y (E a) := by
      obtain ⟨u,rfl⟩ := cubeClass_surjective a
      obtain ⟨v,⟨W⟩⟩ := movingCubeLift n _ x y p u
      rw [hE u v ⟨W⟩]
      exact moving W ha
    exact ⟨E,fun a b W => hE a b ⟨W⟩,he,natural x y E.toMonoidHom he⟩
  · intro R x T
    have ht (a) (ha : Generator n x a) : Generator n (rotate R x) (T a) :=
      rotated R rfl ha
    exact ⟨ht,natural _ _ T ht⟩

end JointTopology.Bundles.Stages.FirstGroup

theorem _root_.«JointTopology».«Bundles».«Stages».«FirstGroup».«stiefel» : _root_.«JointTopology».«Bundles».«Stages».«FirstGroup».«statement» :=
  @_root_.«JointTopology».«Bundles».«Stages».«FirstGroup».«stiefel_conditional» (@_root_.«JointTopology».«Bundles».«Stages».«Connecting».«boundaryTheorem»)
