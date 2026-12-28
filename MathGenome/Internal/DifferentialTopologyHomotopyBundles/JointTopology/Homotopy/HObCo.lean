import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObCo
open Spec P202.Cellular P202Specs.Topology SubgroupCover HCG.Spec HTransport.Spec C1_5.Spec
open P202.Topology.CubeCollar
open private paste paste_boundary continuous_paste from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy
set_option backward.isDefEq.respectTransparency false
section
variable {Y Z W : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {r : ℕ}

lemma simply (h : ConnectedThrough Y (r+2)) : SimplyConnectedSpace Y := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨h.1,fun y g => ?_⟩
  have := h.2 0 (by omega) y
  have eq : loopClass g = loopClass (Path.refl y) :=
    (higherPiOneEquiv y).symm.injective (Subsingleton.elim _ _)
  exact Path.Homotopic.Quotient.eq.mp (congrArg pathClass eq)

private lemma collar_eq [SimplyConnectedSpace Y] {a b : Y} (g h : Path a b)
    (i : CubeMap (r+2) a) : cubeClass (cube g i) = cubeClass (cube h i) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic g h
  have e (t : I) z hz := (GenLoop.boundary i z hz).trans (H.source t).symm
  apply (P202.Topology.higherClassEquality _ _ _ _ _).mpr
  refine ⟨{ toFun := paste (fun _ => 1) (fun p => i p.2) H
            continuous_toFun := continuous_paste _ _ _ continuous_const
              (i.val.continuous.comp continuous_snd) H.continuous e
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    change (if _ then _ else H (0,_)) = (if _ then _ else _)
    dsimp only [id_eq]
    split_ifs
    · rfl
    · exact H.toHomotopy.apply_zero _
  · intro z
    change (if _ then _ else H (1,_)) = (if _ then _ else _)
    dsimp only [id_eq]
    split_ifs
    · rfl
    · exact H.toHomotopy.apply_one _
  · intro t z hz
    change paste (fun _ => 1) (fun p => i p.2) H (t,z) = _
    rw [paste_boundary _ _ _ e t z hz]
    exact (H.target t).trans (GenLoop.boundary (cube g i) z hz).symm

private def joinMove {a b c : Y} {g : Path a b} {h : Path b c}
    {i : CubeMap (r+2) a} {j : CubeMap (r+2) b} {k : CubeMap (r+2) c}
    (H : MovingCubeHomotopy g i j) (K : MovingCubeHomotopy h j k) :
    MovingCubeHomotopy (g.trans h) i k where
  toHomotopy := H.toHomotopy.trans K.toHomotopy
  boundary t z hz := by
    rw [ContinuousMap.Homotopy.trans_apply,Path.trans_apply]
    split_ifs
    · exact H.boundary _ _ hz
    · exact K.boundary _ _ hz

private def send (r : ℕ) [PathConnectedSpace Z] (k : C(Y,Z)) (a : Y) (b : Z) :
    M r a →+ M r b where
  toFun x := Additive.ofMul (transport (PathConnectedSpace.somePath (k a) b)
    (higherInduced (r+1) ⟨k,rfl⟩ x.toMul))
  map_zero' := by
    change (equiv (n := r+1) (PathConnectedSpace.somePath (k a) b))
      (higherInduced (r+1) ⟨k,rfl⟩ 1) = 1
    rw [map_one,map_one]
  map_add' x y := by
    apply congrArg Additive.ofMul
    exact ((equiv (n := r+1) (PathConnectedSpace.somePath (k a) b)).toMonoidHom.comp
      (higherInduced (r+1) ⟨k,rfl⟩)).map_mul x.toMul y.toMul

private lemma compute [SimplyConnectedSpace Z] (k : C(Y,Z)) (a : Y) (b : Z)
    (d : Path (k a) b) (i : CubeMap (r+2) a) (j : CubeMap (r+2) b)
    (H : MovingCubeHomotopy d (cubeMap ⟨k,rfl⟩ i) j) :
    send r k a b (Additive.ofMul (cubeClass i)) = Additive.ofMul (cubeClass j) :=
  congrArg Additive.ofMul ((collar_eq (PathConnectedSpace.somePath (k a) b) d
    (cubeMap ⟨k,rfl⟩ i)).trans (class_eq_of_moving H))

private lemma send_hom [SimplyConnectedSpace Z] (r : ℕ) {k l : C(Y,Z)}
    (h : k.Homotopic l) (a : Y) (b : Z) : send r k a b = send r l a b := by
  obtain ⟨H⟩ := h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨i,hi⟩ := P202.Topology.cubeClass_surjective x.toMul
  change send r k a b (Additive.ofMul x.toMul) = send r l a b (Additive.ofMul x.toMul)
  rw [← hi]
  exact compute k a b _ i _ (joinMove (P202.Topology.cubeUnbasedHomotopy k l H a i)
    (lift (PathConnectedSpace.somePath (l a) b) _))

private lemma send_id [SimplyConnectedSpace Y] (r : ℕ) (a : Y) :
    send r (ContinuousMap.id Y) a a = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨i,hi⟩ := P202.Topology.cubeClass_surjective x.toMul
  change send r _ a a (Additive.ofMul x.toMul) = Additive.ofMul x.toMul
  rw [← hi]
  exact compute (ContinuousMap.id Y) a a (Path.refl a) i i
    ⟨ContinuousMap.Homotopy.refl i.val,fun _ z hz => GenLoop.boundary i z hz⟩

private lemma send_comp [SimplyConnectedSpace Z] [SimplyConnectedSpace W] (r : ℕ)
    (k : C(Y,Z)) (l : C(Z,W)) (a : Y) (b : Z) (c : W) :
    send r (l.comp k) a c = (send r l b c).comp (send r k a b) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨i,hi⟩ := P202.Topology.cubeClass_surjective x.toMul
  change send r (l.comp k) a c (Additive.ofMul x.toMul) =
    send r l b c (send r k a b (Additive.ofMul x.toMul))
  rw [← hi]
  let d := PathConnectedSpace.somePath (k a) b
  let H := lift d (cubeMap ⟨k,rfl⟩ i)
  let J : MovingCubeHomotopy (d.map l.continuous) (cubeMap ⟨l.comp k,rfl⟩ i)
      (cubeMap ⟨l,rfl⟩ (cube d (cubeMap ⟨k,rfl⟩ i))) :=
    { toFun := fun z => l (H.toHomotopy z)
      continuous_toFun := l.continuous.comp H.toHomotopy.continuous
      map_zero_left := fun z => congrArg l (H.toHomotopy.apply_zero z)
      map_one_left := fun z => congrArg l (H.toHomotopy.apply_one z)
      boundary := fun t z hz => congrArg l (H.boundary t z hz) }
  exact compute _ a c _ i _ (joinMove J (lift (PathConnectedSpace.somePath (l b) c) _))
end

variable {X : Type w} [TopologicalSpace X] [CWStructure X]
  {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(X,B)} {p : C(E,B)} {r m : ℕ}
local notation "Fib" => HTransport.Spec.Fiber

omit [CWStructure X] in
theorem system [HCG.Spec.Generated E] [HCG.Spec.Generated B] (f : C(X,B)) (hp : IsHurewiczFibration.{u,v,u} p)
    (hc : ∀ y, ConnectedThrough (Fib p y) (r+2)) : Nonempty (System f p r) := by
  have sc (y : B) := simply (hc y)
  obtain ⟨ex,uniq,re,co,_⟩ := HTransport.transport p hp
  have aux (x y : X) (g : PathClass x y) :
      ∃ k : C(Fib p (f x),Fib p (f y)), ∀ d : Path x y, Path.Homotopic.Quotient.mk d = g →
        ∀ l, Along p (d.map f.continuous) l → k.Homotopic l := by
    obtain ⟨e,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    obtain ⟨k,hk⟩ := ex (e.map f.continuous)
    refine ⟨k,fun d hd l hl => uniq hk hl ?_⟩
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hd.symm
    exact ⟨H.map f⟩
  choose K hK using aux
  let T {x y : X} (g : PathClass x y) a b := send r (K x y g) a b
  have un (x : X) (a : Fib p (f x)) : T (Path.Homotopic.Quotient.refl x) a a =
      AddMonoidHom.id _ := by
    exact (send_hom r (hK x x _ (Path.refl x) rfl _ (re (f x))) a a).trans (send_id r a)
  have comp {x y z : X} (g : PathClass x y) (h : PathClass y z) a b c :
      T (g.trans h) a c = (T h b c).comp (T g a b) := by
    obtain ⟨d,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    obtain ⟨e,rfl⟩ := Path.Homotopic.Quotient.mk_surjective h
    obtain ⟨k,hk⟩ := ex (d.map f.continuous)
    obtain ⟨l,hl⟩ := ex (e.map f.continuous)
    unfold T
    rw [send_hom r (hK x y _ d rfl k hk),send_hom r (hK y z _ e rfl l hl)]
    refine (send_hom r (hK x z _ (d.trans e) rfl (l.comp k) ?_) a c).trans
      (send_comp r k l a b c)
    rw [Path.map_trans]
    exact co hk hl
  have inv {x y : X} (g : PathClass x y) a b :
      Function.LeftInverse (T g.symm b a) (T g a b) := by
    intro t
    change ((T g.symm b a).comp (T g a b)) t = t
    rw [← comp,Path.Homotopic.Quotient.trans_symm,un]
    rfl
  let R {x y : X} (g : PathClass x y) a b : M r a ≃+ M r b :=
    { toFun := T g a b
      invFun := T g.symm b a
      left_inv := inv g a b
      right_inv := by
        intro t
        change ((T g a b).comp (T g.symm b a)) t = t
        rw [← comp,Path.Homotopic.Quotient.symm_trans,un]
        rfl
      map_add' := map_add _ }
  refine ⟨⟨@R,?_,?_,?_⟩⟩
  · intro x a
    apply AddEquiv.ext
    exact fun t => DFunLike.congr_fun (un x a) t
  · intro x y z g h a b c
    apply AddEquiv.ext
    exact fun t => DFunLike.congr_fun (comp g h a b c) t
  · rintro x y g k hk a b d i j ⟨H⟩
    change send r (K x y _) a b _ = _
    rw [send_hom r (hK x y _ g rfl k hk)]
    exact compute k a b d i j H

private lemma splitDisk (z : Disk m) :
    (∃ t, z = boundaryInclusion m t) ∨ (∃ t, z = interiorInclusion m t) := by
  rcases (Metric.mem_closedBall.mp z.property).eq_or_lt with h|h
  · exact .inl ⟨⟨z.val,h⟩,rfl⟩
  · exact .inr ⟨⟨z.val,h⟩,rfl⟩

omit [CWStructure X] in
private lemma glue {U V : Set X} (D : CellAttachment U V m) (s : LiftOn f p U)
    (k : ∀ _ : D.Index, C(Disk m,E)) (hk : ∀ i z, p (k i z) = f (D.disk i z).val)
    (hb : ∀ i t, k i (boundaryInclusion m t) = s.map (D.attach i t)) :
    ∃ t : LiftOn f p V, Extends s t := by
  let P := U ⊕ (Σ _ : D.Index, Disk m)
  let q : P → V := Sum.elim (Set.inclusion D.le) (fun z => D.disk z.1 z.2)
  let F : C(P,E) := ⟨Sum.elim s.map (fun z => k z.1 z.2),
    continuous_sum_dom.mpr ⟨s.map.continuous,continuous_sigma fun i => (k i).continuous⟩⟩
  have dich (z : P) :
      (∃ u : U, q z = Set.inclusion D.le u ∧ F z = s.map u) ∨
      ∃ i x, q z = D.disk i (interiorInclusion m x) ∧ F z = k i (interiorInclusion m x) := by
    rcases z with u|⟨i,z⟩
    · exact .inl ⟨u,rfl,rfl⟩
    rcases splitDisk z with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact .inl ⟨_,D.boundary i t,hb i t⟩
    · exact .inr ⟨i,t,rfl,rfl⟩
  have dis (u : U) i x (e : Set.inclusion D.le u = D.disk i (interiorInclusion m x)) :
      False := D.interior_new i x (e ▸ (show (Set.inclusion D.le u).val ∈ U from u.property))
  have fac : Function.FactorsThrough F q := by
    intro x y h
    rcases dich x with ⟨u,eu,hu⟩|⟨i,t,ei,hi⟩ <;>
      rcases dich y with ⟨v,ev,hv⟩|⟨j,z,ej,hj⟩
    · have he : u = v := Subtype.ext (congrArg (Subtype.val : V → X) (eu.symm.trans (h.trans ev)))
      rw [hu,hv,he]
    · exact (dis u j z (eu.symm.trans (h.trans ej))).elim
    · exact (dis v i t (ev.symm.trans (h.symm.trans ei))).elim
    · have he : (i,t) = (j,z) := D.interior_distinct (ei.symm.trans (h.trans ej))
      cases he
      exact hi.trans hj.symm
  have hq : Topology.IsQuotientMap q := D.quotient_map
  let Q : C(P,V) := ⟨q,hq.continuous⟩
  have hQ : Topology.IsQuotientMap Q := hq
  let G := hQ.lift F fac
  have ge (z : P) : G (q z) = F z := DFunLike.congr_fun (hQ.lift_comp F fac) z
  refine ⟨⟨G,?_⟩,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := hq.surjective y
    rw [ge]
    rcases z with u|⟨i,z⟩
    · exact s.over u
    · exact hk i z
  · intro x y h
    change s.map x = G y
    rw [← show q (.inl x) = y from Subtype.ext h,ge]
    rfl

open private layer from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology

def Fills (p : C(E,B)) (a : C(Disk m,B)) (s : C(↥(Sphere m),E)) :=
  ∃ l : C(Disk m,E), (∀ z, p (l z) = a z) ∧ ∀ t, l (boundaryInclusion m t) = s t

theorem step {A : Subcomplex X} (s : LiftOn f p (stage A m)) :
    (∃ t : LiftOn f p (stage A (m+1)), Extends s t) ↔
      ∀ c : RelCell A m, Fills p (f.comp (characteristic X m c.val)) (attaching s c.val) := by
  let D := layer A m
  constructor
  · rintro ⟨t,ht⟩ c
    refine ⟨t.map.comp (D.disk c),fun z => t.over _,fun z => ?_⟩
    exact (ht (D.attach c z) (D.disk c (boundaryInclusion m z)) rfl).symm
  · intro h
    unfold Fills at h
    choose k hk hb using h
    exact glue D s k hk hb
open HCG HCGMaps HPrism.Spec
open private serre pasteFaces cv from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport

def Bounds {Y : Type u} [TopologicalSpace Y] (k : C(↥(Sphere m),Y)) :=
  ∃ l : C(Disk m,Y), ∀ t, l (boundaryInclusion m t) = k t

private lemma reverseDisk [HCG.Spec.Generated E] [HCG.Spec.Generated B] (hp : IsHurewiczFibration.{u,v,u} p)
    (a : C(Disk m,B)) (s : C(↥(Sphere m),E)) (k : C(↥(Sphere m),Fib p (a (center m))))
    (h : Transported a s k) (hk : Bounds k) : Fills p a s := by
  obtain ⟨D,H,d0,d1,h0,h1,proj⟩ := h
  obtain ⟨l,hl⟩ := hk
  obtain ⟨d,hd⟩ := HCubeSphere.disk m
  let j : C(↥(bd m),↥(Sphere m)) :=
    ⟨fun z => ⟨(d z.val).val,(hd _).mpr z.property⟩,
      (continuous_subtype_val.comp (d.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let W : C(↥(bd m) × I,E) := ⟨fun z => H (j z.1,σ z.2),by fun_prop⟩
  let L : C(Cube m,E) := ⟨fun z => val (l (d z)),cv.comp (l.continuous.comp d.continuous)⟩
  have seam (z : bd m) : W (z,0) = L z.val := by
    change H (j z,σ 0) = val (l (boundaryInclusion m (j z)))
    rw [unitInterval.symm_zero,h1,hl]
  obtain ⟨G,G0,Gs⟩ := pasteFaces L W seam
  let b : C(Prism m,B) := ⟨fun z => a (D (d z.1,σ z.2)),by fun_prop⟩
  have hg (z : faces m) : p (G z) = b z.val := by
    rcases z.property with e|e
    · rw [G0 z e]
      change p (val (l _)) = a (D (_,σ z.val.2))
      rw [e,unitInterval.symm_zero,d1]
      exact (forgetK (l _)).property
    · rw [Gs z e]
      exact proj (j ⟨_,e⟩) _
  obtain ⟨R,hr,pr⟩ := HPrism.relativeDiskLift p (serre hp) m b G hg
  refine ⟨⟨fun z => R (d.symm z,1),by fun_prop⟩,fun z => ?_,fun t => ?_⟩
  · exact (pr (d.symm z,1)).trans (by simp [b,d0])
  · let z := d.symm (boundaryInclusion m t)
    have hz : z ∈ bd m := (hd z).mp (by simp [z,boundaryInclusion])
    let v : faces m := ⟨(z,1),Or.inr hz⟩
    refine (hr v).trans ((Gs v hz).trans ?_)
    have ej : j ⟨z,hz⟩ = t := Subtype.ext (congrArg (Subtype.val : Disk m → _)
      (d.apply_symm_apply (boundaryInclusion m t)))
    change H (j ⟨z,hz⟩,σ 1) = _
    rw [ej,unitInterval.symm_one,h0]

private def shrink (m : ℕ) : C(Disk m × I,Disk m) :=
  ⟨fun z => ⟨(σ z.2 : ℝ) • z.1.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (σ z.2).property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (σ z.2).property.2).trans (mem_closedBall_zero_iff.mp z.1.property)⟩,
    by fun_prop⟩

theorem diskCriterion [HCG.Spec.Generated E] [HCG.Spec.Generated B] (hp : IsHurewiczFibration.{u,v,u} p)
    (a : C(Disk m,B)) (s : C(↥(Sphere m),E))
    (hs : ∀ z, p (s z) = a (boundaryInclusion m z)) :
    ∃ k : C(↥(Sphere m),Fib p (a (center m))), Transported a s k ∧
      (Fills p a s ↔ Bounds k) := by
  have d0 (z : Disk m) : shrink m (z,0) = z := by ext1; simp [shrink]
  have d1 (z : Disk m) : shrink m (z,1) = center m := by ext1; simp [shrink,center]
  let T := K {z : E × Disk m // p z.1 = a z.2}
  let e : C(T,E) := ⟨fun z => (forgetK z).val.1,(continuous_subtype_val.comp forgetContinuous).fst⟩
  let x : C(T,Disk m) := ⟨fun z => (forgetK z).val.2,(continuous_subtype_val.comp forgetContinuous).snd⟩
  let b : C(T × I,B) := ⟨fun z => a (shrink m (x z.1,z.2)),by fun_prop⟩
  have init (z : T) : p (e z) = b (z,0) :=
    (forgetK z).property.trans (congrArg a (d0 (x z)).symm)
  obtain ⟨R,h0,hR⟩ := hp T ⟨_,b.continuous.comp forgetContinuous⟩ e init
  let H : C(T × I,E) := ⟨_,R.continuous.comp (product T I)⟩
  have pr (z : T) (t : I) : p (H (z,t)) = a (shrink m (x z,t)) := hR z t
  let := generatedProduct T I
  have endpt (z : T) : p (H (z,1)) = a (center m) := (pr z 1).trans (congrArg a (d1 _))
  let K' : C(T,Fib p (a (center m))) := ⟨fun z => forgetK.symm ⟨_,endpt z⟩,
    liftContinuous ((H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk endpt)⟩
  let := raiseProbes.{0,u} ↥(Sphere m)
  let := raiseProbes.{0,u} ↥(Disk m)
  have cb : Continuous (boundaryInclusion m) := continuous_subtype_val.subtype_mk _
  let j : C(↥(Sphere m),T) := ⟨fun z => forgetK.symm ⟨(s z,boundaryInclusion m z),hs z⟩,
    liftContinuous ((s.continuous.prodMk cb).subtype_mk hs)⟩
  have tr : Transported a s (K'.comp j) :=
    ⟨shrink m,⟨fun z => H (j z.1,z.2),by fun_prop⟩,d0,d1,fun z => h0 (j z),
      fun _ => rfl,fun z => pr (j z)⟩
  refine ⟨_,tr,?_,reverseDisk hp a s _ tr⟩
  rintro ⟨l,hl,hb⟩
  let i : C(Disk m,T) := ⟨fun z => forgetK.symm ⟨(l z,z),hl z⟩,
    liftContinuous ((l.continuous.prodMk continuous_id).subtype_mk hl)⟩
  exact ⟨K'.comp i,fun z => congrArg K' (forgetK.injective (Subtype.ext (Prod.ext (hb z) rfl)))⟩

open P202.Topology.DiskBoundaryFilling
variable {Y : Type u} [TopologicalSpace Y]

def sphereCube (q : CubeSpherePresentation m) (k : C(↥(Sphere (m+2)),Y)) :
    CubeMap (m+1) (k q.pole) :=
  ⟨k.comp q.map,fun z hz => congrArg k (q.boundary z hz)⟩

theorem bounds_iff (q : CubeSpherePresentation m) (k : C(↥(Sphere (m+2)),Y)) :
    Bounds k ↔ cubeClass (sphereCube q k) = 1 := by
  constructor
  · rintro ⟨l,hl⟩
    let b : C(↥(Sphere (m+2)),Disk (m+2)) :=
      ⟨boundaryInclusion _,continuous_subtype_val.subtype_mk _⟩
    let H : k.Homotopy (ContinuousMap.const _ (l (center _))) :=
      { toFun := fun z => l (shrink _ (b z.2,z.1))
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by
          have h : shrink _ (b z,0) = b z := by ext1; simp [shrink]
          rw [h]; exact hl z
        map_one_left := fun z => by
          have h : shrink _ (b z,1) = center _ := by ext1; simp [shrink,center]
          rw [h]; rfl }
    apply cubeClass_eq_one_of_moving (H.evalAt q.pole)
    exact { toFun := fun z => H (z.1,q.map z.2)
            continuous_toFun := H.continuous.comp
              (continuous_fst.prodMk (q.map.continuous.comp continuous_snd))
            map_zero_left := fun z => H.apply_zero _
            map_one_left := fun z => H.apply_one _
            boundary := fun t z hz => congrArg (fun x => H (t,x)) (q.boundary z hz) }
  · intro h
    obtain ⟨H⟩ := (P202.Topology.higherClassEquality _ _ _ (sphereCube q k) GenLoop.const).mp h
    obtain ⟨g,hg⟩ := sphere_filling_of_nullhomotopic q.pole k
      (sphere_null_of_cube_null q k _ (fun _ => rfl) H)
    let j : C(Disk (m+2),ClosedDisk (m+2)) :=
      ⟨fun z => ⟨z.val,mem_closedBall_zero_iff.mp z.property⟩,continuous_subtype_val.subtype_mk _⟩
    exact ⟨g.comp j,hg⟩

lemma bounds_low (hc : ConnectedThrough Y (r+2)) (hm : m ≤ r+2)
    (k : C(↥(Sphere m),Y)) : Bounds k := by
  have := hc.1
  match m with
  | 0 =>
    refine ⟨ContinuousMap.const _ (Classical.arbitrary Y),fun t => ?_⟩
    have h := mem_sphere_zero_iff_norm.mp t.property
    rw [Subsingleton.elim t.val 0,norm_zero] at h
    exact (zero_ne_one h).elim
  | 1 =>
    obtain ⟨d,hd⟩ := HCubeSphere.disk 1
    let u : ↥(Sphere 1) := ⟨(d 0).val,(hd _).mpr ⟨0,.inl rfl⟩⟩
    let v : ↥(Sphere 1) := ⟨(d 1).val,(hd _).mpr ⟨0,.inr rfl⟩⟩
    let g := PathConnectedSpace.somePath (k u) (k v)
    refine ⟨⟨fun z => g (d.symm z 0),g.continuous.comp
      ((continuous_apply _).comp d.symm.continuous)⟩,fun t => ?_⟩
    let z := d.symm (boundaryInclusion 1 t)
    have hz : z ∈ CubeBoundary 1 := (hd z).mp (by simp [z,boundaryInclusion])
    change g (z 0) = k t
    obtain ⟨i,hi⟩ := hz
    rcases hi with h|h
    · have e : z = 0 := funext fun j => (congrArg z (Subsingleton.elim j i)).trans h
      have he := d.apply_symm_apply (boundaryInclusion 1 t)
      change d z = _ at he
      rw [e] at he
      rw [e]
      exact g.source.trans (congrArg k (Subtype.ext (congrArg (Subtype.val : Disk 1 → _) he)))
    · have e : z = 1 := funext fun j => (congrArg z (Subsingleton.elim j i)).trans h
      have he := d.apply_symm_apply (boundaryInclusion 1 t)
      change d z = _ at he
      rw [e] at he
      rw [e]
      exact g.target.trans (congrArg k (Subtype.ext (congrArg (Subtype.val : Disk 1 → _) he)))
  | n+2 =>
    rw [bounds_iff (cubeSpherePresentation n)]
    have := hc.2 n (by omega) (k (cubeSpherePresentation n).pole)
    exact Subsingleton.elim _ _

variable [HCG.Spec.Generated E] [HCG.Spec.Generated B] {A : Subcomplex X}

lemma cellCriterion (hp : IsHurewiczFibration.{u,v,u} p)
    (s : LiftOn f p (stage A m)) (c : RelCell A m) :
    let d := characteristic X m c.val
    ∃ k : C(↥(Sphere m),Fib p (f (d (center m)))),
      Transported (f.comp d) (attaching s c.val) k ∧
      (Fills p (f.comp d) (attaching s c.val) ↔ Bounds k) :=
  diskCriterion hp (f.comp (characteristic X m c.val)) (attaching s c.val) (fun z => s.over ⟨_,Or.inr (attachingMap m c.val z).property⟩)

theorem through (hp : IsHurewiczFibration.{u,v,u} p)
    (hc : ∀ y, ConnectedThrough (Fib p y) (r+2)) (s : LiftOn f p A.carrier)
    (m : ℕ) (hm : m ≤ r+3) : ∃ t : LiftOn f p (stage A m), Extends s t := by
  induction m with
  | zero =>
    have e : stage A 0 = A.carrier := by simp [stage,skeletonLT]
    rw [e]
    exact ⟨s,fun x y h => congrArg s.map (Subtype.ext h)⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih (by omega)
    have h : ∃ u : LiftOn f p (stage A (m+1)), Extends t u := by
      apply (step t).mpr
      intro c
      obtain ⟨k,_,hk⟩ := cellCriterion hp t c
      exact hk.mpr (bounds_low (hc _) (by omega) k)
    obtain ⟨u,hu⟩ := h
    exact ⟨u,fun x y e => (ht x ⟨x.val,Or.inl x.property⟩ rfl).trans (hu _ y e)⟩

omit [CWStructure X] in
lemma pathOfPoint {b x : X} (z : HCover.Spec.Total b) (hz : endpoint ⊥ z = x) :
    ∃ g : PathClass b x, z = mkClass ⊥ g := by
  obtain ⟨⟨y,g⟩,rfl⟩ := (HCover.identification b).2 z
  change y = x at hz
  subst x
  exact ⟨g,rfl⟩

theorem obstruction [ConnectedSpace X] (hp : IsHurewiczFibration.{u,v,u} p)
    (L : System f p r) (b : X) (a : Fib p (f b)) (q : CubeSpherePresentation (r+1))
    (s : LiftOn f p (stage A (r+3))) : Obstruction L b a q.map s := by
  let d (c : RelCell A (r+3)) := characteristic X (r+3) c.val
  let x (c : RelCell A (r+3)) := d c (center _)
  choose k tr fill using cellCriterion hp s
  let y (c : RelCell A (r+3)) := k c q.pole
  let v (c : RelCell A (r+3)) : M r (y c) := Additive.ofMul (cubeClass (sphereCube q (k c)))
  have paths (c : RelCell A (r+3)) (l : Sheet b c.val) :
      ∃ g : PathClass b (x c), l.val (center _) = mkClass ⊥ g :=
    pathOfPoint _ (l.property _)
  choose path he using paths
  let o (c : RelCell A (r+3)) (l : Sheet b c.val) : M r a :=
    (L.T (path c l) a (y c)).symm (v c)
  refine ⟨o,?_,?_,?_⟩
  · intro c l l' g h
    have e : path c l' = (pathClass g).trans (path c l) := by
      apply HCover.class_injective
      rw [← he, h,he,HCover.prependClass]
    unfold o
    rw [e,L.comp _ _ a a (y c)]
    rfl
  · intro c
    refine ⟨k c,y c,sphereCube q (k c),tr c,rfl,?_⟩
    intro l g hg
    have e : path c l = g := HCover.class_injective ((he c l).symm.trans hg)
    rw [← e]
    exact (L.T (path c l) a (y c)).apply_symm_apply (v c)
  · rw [step]
    have zero (c : RelCell A (r+3)) (l : Sheet b c.val) :
        o c l = 0 ↔ Fills p (f.comp (d c)) (attaching s c.val) := by
      rw [fill c,bounds_iff q]
      exact (L.T (path c l) a (y c)).symm.map_eq_zero_iff
    constructor
    · exact fun h c l => (zero c l).mpr (h c)
    · intro h c
      obtain ⟨l,hl⟩ := ((HCellCover.deckOrbit b).2 _ c.val).1
      exact (zero c ⟨l,hl⟩).mp (h c _)

theorem primary : Spec.primary.{u,v,w} := by
  intro X _ _ _ E B _ _ _ _ f p hp r hc
  obtain ⟨L⟩ := system f hp hc
  refine ⟨L,fun A b a => ⟨fun s => through hp hc s _ le_rfl,?_,?_⟩⟩
  · intro c
    obtain ⟨l,hl⟩ := ((HCellCover.deckOrbit b).2 _ c.val).1
    exact ⟨⟨l,hl⟩⟩
  · intro q pole hq he hf s
    let Q : CubeSpherePresentation (r+1) :=
      { map := q
        pole := pole
        surjective := hq.surjective
        boundary := fun z => (he z).mpr
        fibers := fun z t h => (hf z t h).imp_right fun hz =>
          ⟨(he z).mp hz,(he t).mp (h.symm.trans hz)⟩ }
    exact obstruction hp L b a Q s

omit [HCG.Spec.Generated E] [HCG.Spec.Generated B] in
/-- The cover need not admit a preferred lift of each cell. Any independent
choice gives the same test for vanishing, by the deck orbit theorem. -/
theorem testChosen [ConnectedSpace X] (L : System f p r) (b : X) (a : Fib p (f b))
    (o : ∀ c : RelCell A m, Sheet b c.val → M r a)
    (equivariant : ∀ c l l' g, (∀ z, l'.val z = HCover.Spec.prepend g (l.val z)) →
      o c l' = (L.T (pathClass g) a a).symm (o c l))
    (chosen : ∀ c : RelCell A m, Sheet b c.val) :
    (∀ c l, o c l = 0) ↔ ∀ c, o c (chosen c) = 0 := by
  refine ⟨fun h c => h c _,fun h c l => ?_⟩
  obtain ⟨g,hg,_⟩ := ((HCellCover.deckOrbit b).2 m c.val).2
    (chosen c).val l.val (chosen c).property l.property
  rw [equivariant c (chosen c) l g (fun z => (hg z).symm),h,map_zero]

/-- Specialize to the cube orientation of HCubeSphere, with independent
choices over the relative cells. -/
theorem orientedObstruction [ConnectedSpace X] (hp : IsHurewiczFibration.{u,v,u} p)
    (L : System f p r) (b : X) (a : Fib p (f b)) (s : LiftOn f p (stage A (r+3))) :
    Nonempty (∀ c : RelCell A (r+3), Sheet b c.val) ∧
    ∃ q : C(UnitCube (r+2),↥(Sphere (r+3))), Topology.IsQuotientMap q ∧ Obstruction L b a q s := by
  constructor
  · have ex (c : RelCell A (r+3)) : Nonempty (Sheet b c.val) := by
      obtain ⟨l,hl⟩ := ((HCellCover.deckOrbit b).2 _ c.val).1
      exact ⟨⟨l,hl⟩⟩
    exact ⟨fun c => Classical.choice (ex c)⟩
  obtain ⟨e,_,q,hq,he,hf,_⟩ := HCubeSphere.oriented (r+1)
  let Q : CubeSpherePresentation (r+1) :=
    { map := q
      pole := e OnePoint.infty
      surjective := hq.surjective
      boundary := fun z => (he z).mpr
      fibers := fun z t h => (hf z t h).imp_right fun hz =>
        ⟨(he z).mp hz,(he t).mp (h.symm.trans hz)⟩ }
  exact ⟨q,hq,obstruction hp L b a Q s⟩

end JointTopology.Homotopy.HObCo
