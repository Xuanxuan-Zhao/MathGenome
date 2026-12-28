import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObClosed
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObClosed
open P202.Cellular P202Specs.Topology SubgroupCover HCG.Spec HTransport.Spec C1_5.Spec
open JointTopology.Incidence HObCo.Spec Spec Set
open P202.Topology.CellularApproximation

variable {X : Type w} [TopologicalSpace X] [CWStructure X]

theorem restrictComplex (Y B : Subcomplex X) [CWStructure Y]
    (e : ∀ n, Y.cells n ≃ Cell Y n)
    (he : ∀ n c z, (characteristic Y n (e n c) z).val = characteristic X n c.val z)
    (sub : ∀ n, B.cells n ⊆ Y.cells n) :
    ∃ L : Subcomplex Y, (∀ n c, c ∈ L.cells n ↔ ((e n).symm c).val ∈ B.cells n) ∧
      ∀ x : Y, x ∈ L.carrier ↔ x.val ∈ B.carrier := by
  let S (n : ℕ) := {c : Cell Y n | ((e n).symm c).val ∈ B.cells n}
  have lift (x : Y) : x ∈ ⋃ n, ⋃ c : S n, openCell Y n c.val ↔ x.val ∈ B.carrier := by
    constructor
    · intro hx
      obtain ⟨n,⟨c,hc⟩,z,hz⟩ := mem_iUnion₂.mp hx
      refine mem_iUnion₂.mpr ⟨n,⟨((e n).symm c).val,hc⟩,z,?_⟩
      change characteristic X n ((e n).symm c).val (interiorInclusion n z) = x.val
      rw [← he,Equiv.apply_symm_apply]
      exact congrArg Subtype.val hz
    · intro hx
      obtain ⟨n,⟨c,hc⟩,z,hz⟩ := mem_iUnion₂.mp hx
      let a : Y.cells n := ⟨c,sub n hc⟩
      refine mem_iUnion₂.mpr ⟨n,⟨e n a,?_⟩,z,Subtype.ext ((he n a _).trans hz)⟩
      change ((e n).symm (e n a)).val ∈ B.cells n
      rw [Equiv.symm_apply_apply]
      exact hc
  refine ⟨⟨S,?_⟩,fun _ _ => Iff.rfl,lift⟩
  intro n c hc x hx
  rw [P202.Topology.closureOpenCell] at hx
  obtain ⟨z,rfl⟩ := hx
  apply (lift _).mpr
  have h := selected_disk_mem B ((e n).symm c).val hc z
  rw [← he,Equiv.apply_symm_apply] at h
  exact h

set_option maxHeartbeats 800000 in
/-- Normalize in the induced CW structure on the relative stage. Lifting the entire homotopy
determines the sheets of all incidence disks at once. -/
theorem normalization : Spec.normalization.{u,w} := by
  intro X _ _ _ A b m hm d l
  let Y := withSkeletonLT A (m+1)
  let B := withSkeletonLT A m
  obtain ⟨T,e,he⟩ := CWTopology.induced Y
  have sub (n) : B.cells n ⊆ Y.cells n := fun _ h =>
    Or.imp_right (fun k => Nat.lt_succ_of_lt k) h
  obtain ⟨L,sel,mem⟩ := restrictComplex Y B e he sub
  have dim (n) (c : Cell Y n) (hc : c ∉ L.cells n) : n = m := by
    rw [sel] at hc
    have h : ((e n).symm c).val ∈ A.cells n ∨ n < m+1 := ((e n).symm c).property
    change ¬ (_ ∈ A.cells n ∨ n < m) at hc
    exact le_antisymm (Nat.le_of_lt_succ (h.resolve_left (fun h => hc (.inl h))))
      (le_of_not_gt (fun h => hc (.inr h)))
  let g : C((spherePair m).space,HCover.Spec.Total b) :=
    ⟨fun x => l.val (boundaryInclusion (m+1) x),
      l.val.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have land (x : (spherePair m).space) : boundaryMap X (m+1) d.val x ∈ Y.carrier := by
    rw [withSkeletonLT_carrier]
    exact Or.inr (attachingMap _ d.val x).property
  let a : C((spherePair m).space,Y) :=
    ⟨fun x => ⟨_,land x⟩,
      (continuous_subtype_val.comp (attachingMap _ d.val).continuous).subtype_mk _⟩
  obtain ⟨F,n,D,c,start,_,rest,cell⟩ := Incidence.normalization m hm Y L dim
    (spherePair m) (.inl rfl) a (fun _ h => False.elim h)
  obtain ⟨s,unit,oc,ofib⟩ := sourceSigns.{w,u} m hm (spherePair m) (.inl rfl) n D
  let H : C((spherePair m).space × I,X) := ⟨fun z => (F z).val,continuous_subtype_val.comp F.continuous⟩
  obtain ⟨G,⟨proj,init⟩,_⟩ := HCover.homotopyLifting (HCover.Spec.Total b) X (spherePair m).space
    (endpoint ⊥) (HCellCover.deckOrbit b).1 H g
    (fun x => (l.property _).trans (congrArg Subtype.val (start x).symm))
  have out (i) : ((e m).symm (c i)).val ∉ A.cells m :=
    fun h => (cell i).1 ((sel _ _).mpr (.inl h))
  let C' (i) : RelCell A m := ⟨_,out i⟩
  let sheet (i) : Sheet b (C' i).val :=
    ⟨⟨fun z => G (D.param i z,1), G.continuous.comp ((D.param i).continuous.prodMk continuous_const)⟩,
     fun z => (proj _).trans ((congrArg Subtype.val ((cell i).2 z)).trans (by
       change (characteristic Y m (c i) z).val = characteristic X m ((e m).symm (c i)).val z
       rw [← he,Equiv.apply_symm_apply]))⟩
  refine ⟨⟨n,D,C',sheet,s,unit,oc,ofib,G,init,?_,?_,fun _ _ => rfl⟩⟩
  · intro z
    rw [proj]
    exact (show Y.carrier = stage A (m+1) from withSkeletonLT_carrier A _).symm ▸
      (show H z ∈ Y.carrier from (F z).property)
  · intro x hx
    rw [proj]
    have h := (mem _).mp (rest x hx)
    rw [withSkeletonLT_carrier] at h
    exact h

open JointTopology.Incidence P202.Cellular
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202.Homology.CellularDegrees.ConnectingBridge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
abbrev absH (n : ℕ) := P202Specs.SingularChains.homologyFunctor.{0,0,u} ℤ ℤ (n : ℤ)

lemma naturalBoundary {P Q : Pair.{u}} (f : P ⟶ Q) (n : ℕ)
    (x : (H (n+1)).obj P) :
    pairConnecting ℤ ℤ Q n ((H (n+1)).map f x) =
    (absH n).map f.restrict (pairConnecting ℤ ℤ P n x) :=
  congrArg (fun g => g x) (P202.Homology.pairConnecting_natural ℤ ℤ f n).symm

lemma emptyBoundary (P : Pair.{u}) [IsEmpty P.sub] (n : ℕ) : pairConnecting ℤ ℤ P n = 0 := by
  let p := projection (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) P
  have hi : IsIso p := P202.Homology.emptySubspace_projection_isIso ℤ ℤ _
  apply (cancel_epi (homologyMap p ((n+1 : ℕ) : ℤ))).mp
  rw [Limits.comp_zero]
  exact projection_pairConnecting ℤ ℤ P n

/-- Apply the connecting homomorphism of the sphere relative to the complement. The original
class comes from the sphere relative to the empty set. The connecting isomorphism of the
reference disk lets us prescribe any common sphere class. -/
lemma boundarySum {n k : ℕ} (hn : 0 < n) {D : Family (spherePair (n+1)) (n+1) k}
    {s : Fin k → ℤ} {o} (orient : Oriented.{u} D s o)
    (Y : TopCat.{u}) (g : (Splitting.restPair.{u} D).sub ⟶ Y)
    (a : Fin k → (TopCat.of (ULift.{u} (Sphere (n+1))) ⟶ Y))
    (ha : ∀ i (x : (referenceDiskPair.{u} (n+1)).sub),
      ∀ h : D.param i x.val.down ∈ D.rest,
      g ⟨ULift.up (D.param i x.val.down),h⟩ = a i (referenceBoundarySphereHomeomorph n x))
    (z : (absH n).obj (TopCat.of (ULift.{u} (Sphere (n+1))))) :
    ∑ i, s i • (absH n).map (a i) z = 0 := by
  let S := upPair.{u} (spherePair (n+1))
  let N := Splitting.restPair.{u} D
  let : IsEmpty S.sub := ⟨fun x => x.property⟩
  obtain ⟨hf,hd,eq⟩ := orient
  let j : S ⟶ N := fromSmall (P := spherePair (n+1)) _ hf
  let b (i : Fin k) : referenceDiskPair.{u} (n+1) ⟶ N := fromDisk _ (hd i)
  let e : (referenceDiskPair.{u} (n+1)).sub ≅ TopCat.of (ULift.{u} (Sphere (n+1))) := TopCat.isoOfHomeo (referenceBoundarySphereHomeomorph.{u} n)
  let t := (absH n).map e.inv z
  let v := (referenceDiskConnectingIso ℤ ℤ n hn).inv t
  have h := eq (o.symm v)
  change (H (n+1)).map j (o.symm v) =
    ∑ i, s i • (H (n+1)).map (b i) (o (o.symm v)) at h
  rw [LinearEquiv.apply_symm_apply] at h
  have h' := congrArg (fun x => pairConnecting ℤ ℤ N n x) h
  dsimp only at h'
  rw [naturalBoundary,emptyBoundary,map_sum] at h'
  change (absH n).map j.restrict 0 = _ at h'
  rw [map_zero] at h'
  have h'' := congrArg (fun x => (absH n).map g x) h'.symm
  dsimp only at h''
  rw [map_sum,map_zero] at h''
  refine Eq.trans (Finset.sum_congr rfl ?_) h''
  intro i _
  have comp : (b i).restrict ≫ g = e.hom ≫ a i := by
    ext x
    exact ha i x (hd i _ x.property)
  have hv : pairConnecting ℤ ℤ (referenceDiskPair (n+1)) n v = t :=
    (referenceDiskConnectingIso ℤ ℤ n hn).inv_hom_id_apply t
  rw [map_zsmul,map_zsmul,naturalBoundary,hv,← ModuleCat.comp_apply,
    ← Functor.map_comp,comp,Functor.map_comp,ModuleCat.comp_apply]
  simp [t,← ModuleCat.comp_apply,← Functor.map_comp]
end JointTopology.Homotopy.HObClosed

namespace JointTopology.Homotopy.HObClosed
open P202.Cellular P202Specs.Topology SubgroupCover HCG.Spec HTransport.Spec C1_5.Spec
open JointTopology.Incidence HObCo.Spec Spec Set
open P202.Topology P202.Topology.SubgroupCoverConstruction HCG HCGMaps
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X : Type w} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
  {A : Subcomplex X} {b : X} {m : ℕ}
  {d : RelCell A (m+1)} {l : Sheet b d.val}

set_option synthInstance.maxHeartbeats 160000 in
/-- Reverse the normalization, contract in the lifted characteristic disk, then follow one
fixed path to the basepoint of the cover. -/
theorem pathsToBase (N : Normalized.{u,w} d l) :
    ∃ R : C((spherePair m).space × I,HCover.Spec.Total b),
      (∀ x, R (x,0) = N.G (x,1)) ∧ ∀ x, R (x,1) = basepoint ⊥ := by
  obtain ⟨hl,hc,hs⟩ := HCellCover.localConditions X
  let := SubgroupCoverConstruction.pathConnected X hs b ⊥
  let P := PathConnectedSpace.somePath (l.val (center _)) (basepoint ⊥)
  let S := (spherePair m).space
  let V (x : S) : Path (N.G (x,1)) (l.val (boundaryInclusion _ x)) :=
    ⟨⟨fun t => N.G (x,σ t),by fun_prop⟩,by simp,by simp [N.start]⟩
  let shrink : C(↥(Sphere (m+1)) × I,Disk (m+1)) :=
    ⟨fun z => ⟨(σ z.2 : ℝ) • z.1.val,by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (σ z.2).property.1,mem_sphere_zero_iff_norm.mp z.1.property,mul_one]
      exact (σ z.2).property.2⟩, by fun_prop⟩
  let W (x : S) : Path (l.val (boundaryInclusion _ x)) (l.val (center _)) :=
    ⟨⟨fun t => l.val (shrink (x,t)),by fun_prop⟩,
      congrArg l.val (by ext1; simp [shrink,boundaryInclusion]),
      congrArg l.val (by ext1; simp [shrink,HObCo.Spec.center])⟩
  have cw : Continuous (fun z : S × I => W z.1 z.2) := l.val.continuous.comp shrink.continuous
  let U (x : S) := (V x).trans ((W x).trans P)
  refine ⟨⟨fun z => U z.1 z.2,?_⟩,fun x => (U x).source,fun x => (U x).target⟩
  exact Path.trans_continuous_family V (N.G.continuous.comp
    (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))
    _ (Path.trans_continuous_family W cw (fun _ => P) (P.continuous.comp continuous_snd))

theorem classOfReverse {x : X} (R : C(I,HCover.Spec.Total b)) (y : HCover.Spec.Total b)
    (h0 : R 0 = y) (h1 : R 1 = basepoint ⊥) (g : Path x b)
    (hg : ∀ t, endpoint ⊥ (R t) = g t) :
    y = mkClass ⊥ (Path.Homotopic.Quotient.mk g.symm) := by
  obtain ⟨hl,hc,hs⟩ := HCellCover.localConditions X
  have hp := covering_to_library (HCellCover.deckOrbit b).1
  have h := hp.eq_of_comp_eq (R.continuous.comp unitInterval.continuous_symm)
    (prefixClasses_continuous ⊥ hs g.symm) (funext fun t => hg (σ t)) 0
    (by simpa using h1)
  have e := congrFun h 1
  change y = mk ⊥ g.symm
  simpa [h0] using e

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(X,B)} {p : C(E,B)} {r : ℕ}
local notation "Fib" => HTransport.Spec.Fiber

/-- A family of maps to one fiber, continuous on compactly generated test spaces. -/
structure ReturnMap {S : Type} [TopologicalSpace S] (p : C(E,B)) (a : C(S,B)) (z : B) where
  send : ∀ x : S, ∀ e : E, p e = a x → Fib p z
  cont : ∀ {U : Type} [TopologicalSpace U] [HCG.Spec.Generated U] (x : C(U,S)) (e : C(U,E))
    (h : ∀ y, p (e y) = a (x y)), Continuous fun y => send (x y) (e y) (h y)

/-- Lift once on the compactly generated pullback. Each pointwise restriction computes
transport along its assigned path. -/
theorem familyTransport [HCG.Spec.Generated E] [HCG.Spec.Generated B] (hp : IsHurewiczFibration.{u,v,u} p)
    {S : Type} [TopologicalSpace S] (a : C(S,B)) (z : B) (R : C(S × I,B))
    (h0 : ∀ x, R (x,0) = a x) (h1 : ∀ x, R (x,1) = z) :
    ∃ K' : ReturnMap p a z, ∀ (x : S) {w : B} (γ : Path w z),
      (∀ t, γ t = R (x,t)) → ∃ k, Along p γ k ∧
        ∀ y : Fib p w, ∀ h, k y = K'.send x (val y) h := by
  let T := K {q : E × S // p q.1 = a q.2}
  let e : C(T,E) := ⟨fun q => (forgetK q).val.1,(continuous_subtype_val.comp forgetContinuous).fst⟩
  let x : C(T,S) := ⟨fun q => (forgetK q).val.2,(continuous_subtype_val.comp forgetContinuous).snd⟩
  let b' : C(T × I,B) := ⟨fun q => R (x q.1,q.2),by fun_prop⟩
  obtain ⟨L,hL,proj⟩ := hp T ⟨_,b'.continuous.comp forgetContinuous⟩ e
    (fun q => (forgetK q).property.trans (h0 _).symm)
  let F : C(T × I,E) := ⟨_,L.continuous.comp (product T I)⟩
  have pr (q : T) (t : I) : p (F (q,t)) = R (x q,t) := proj q t
  have hz (q : T) : p (F (q,1)) = z := (pr q 1).trans (h1 _)
  let J : C(T,Fib p z) := ⟨fun q => forgetK.symm ⟨_,hz q⟩,
    liftContinuous ((F.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk hz)⟩
  refine ⟨⟨fun s y h => J (forgetK.symm ⟨(y,s),h⟩),?_⟩,?_⟩
  · intro U _ _ i j h
    let := raiseProbes.{0,u} U
    exact J.continuous.comp (liftContinuous ((j.continuous.prodMk i.continuous).subtype_mk h))
  · intro s w γ hγ
    have hw : w = a s := γ.source.symm.trans ((hγ 0).trans (h0 s))
    have hy (y : Fib p w) : p (val y) = a s := (forgetK y).property.trans hw
    let i : C(Fib p w,T) := ⟨fun y => forgetK.symm ⟨(val y,s),hy y⟩,
      liftContinuous (((continuous_subtype_val.comp forgetContinuous).prodMk continuous_const).subtype_mk hy)⟩
    exact ⟨J.comp i,⟨⟨fun q => F (i q.1,q.2),by fun_prop⟩,fun y => hL (i y),
      fun y t => (pr (i y) t).trans (hγ t).symm,fun _ => rfl⟩,fun _ _ => rfl⟩

/-- Descend the moving cube homotopy through the quotient to change the basepoint without
changing the free homotopy class of the sphere map. -/
lemma moveSphere {Y : Type u} [TopologicalSpace Y] {x y : Y}
    (q : C(UnitCube (r+2),↥(Sphere (r+3)))) (pole : ↥(Sphere (r+3)))
    (hq : Topology.IsQuotientMap q) (hb : ∀ z, q z = pole ↔ z ∈ CubeBoundary (r+2))
    (hf : ∀ z t, q z = q t → z = t ∨ q z = pole)
    (g : C(↥(Sphere (r+3)),Y)) (i : CubeMap (r+2) x) (hi : i.val = g.comp q)
    (δ : Path x y) :
    ∃ (k : PointedMap _ Y pole y) (j : CubeMap (r+2) y),
      j.val = k.map.comp q ∧ Nonempty (MovingCubeHomotopy δ i j) ∧ g.Homotopic k.map := by
  let J := P202.Topology.CubeCollar.lift δ i
  let Q : C(I × UnitCube (r+2), I × ↥(Sphere (r+3))) :=
    ⟨fun z => (z.1,q z.2),continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hQ : Topology.IsQuotientMap Q := by
    refine .of_surjective_continuous ?_ Q.continuous
    rintro ⟨t,z⟩
    obtain ⟨a,rfl⟩ := hq.surjective z
    exact ⟨(t,a),rfl⟩
  let F : C(I × UnitCube (r+2),Y) := J.toHomotopy.toContinuousMap
  have fac : Function.FactorsThrough F Q := by
    rintro ⟨t,z⟩ ⟨s,w⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj (show (t,q z) = (s,q w) from h)
    rcases hf z w e with rfl | k
    · rfl
    exact (J.boundary t z ((hb z).mp k)).trans (J.boundary t w ((hb w).mp (e.symm.trans k))).symm
  let K' := hQ.lift F fac
  have eq (t : I) (z) : K' (t,q z) = J.toHomotopy (t,z) :=
    ContinuousMap.congr_fun (hQ.lift_comp F fac) (t,z)
  let j : C(↥(Sphere (r+3)),Y) := ⟨fun z => K' (1,z),by fun_prop⟩
  have hj : j pole = y := by
    obtain ⟨z,hz⟩ := hq.surjective pole
    exact (congrArg j hz.symm).trans ((eq 1 z).trans
      ((J.boundary 1 z ((hb z).mp hz)).trans δ.target))
  refine ⟨⟨j,hj⟩,_,?_,⟨J⟩,⟨⟨K',?_,fun _ => rfl⟩⟩⟩
  · ext z
    exact (J.toHomotopy.apply_one z).symm.trans (eq 1 z).symm
  · intro z
    obtain ⟨t,rfl⟩ := hq.surjective z
    exact (eq 0 t).trans ((J.toHomotopy.apply_zero t).trans (ContinuousMap.congr_fun hi t))

def atEnd (N : Normalized.{u,w} d l) : C((spherePair m).space,X) :=
  ⟨fun x => endpoint ⊥ (N.G (x,1)),(covering_to_library (HCellCover.deckOrbit b).1).continuous.comp
    (N.G.continuous.comp (continuous_id.prodMk continuous_const))⟩

/-- Evaluate the family of return maps along the disk contraction witnessing Transported.
This compares the boundary value of the section with transport from the center of the
incidence disk. -/
lemma compareDisk {d : RelCell A (r+4)} {l : Sheet b d.val}
    (N : Normalized.{u,w} d l)
    (K' : ReturnMap p (f.comp (atEnd N)) (f b))
    (s : LiftOn f p (stage A (r+3))) (i : Fin N.count)
    (c : C(Disk (r+3),X))
    (hc : ∀ z, atEnd N (N.D.param i z) = c z)
    (k : C(↥(Sphere (r+3)),Fib p (f (c (center _)))))
    (tr : Transported (f.comp c) (attaching s (N.c i).val) k)
    (j : C(Fib p (f (c (center _))),Fib p (f b)))
    (hj : ∀ y h, j y = K'.send (N.D.param i (center _)) (val y) h) :
    ∃ a : C(↥(Sphere (r+3)),Fib p (f b)), a.Homotopic (j.comp k) ∧
      ∀ z h, a z = K'.send (N.D.param i (boundaryInclusion _ z)) (attaching s (N.c i).val z) h := by
  obtain ⟨D,H,d0,d1,h0,h1,hOver⟩ := tr
  let V : C(I × ↥(Sphere (r+3)),Disk (r+3)) :=
    ⟨fun z => D (boundaryInclusion _ z.2,z.1),D.continuous.comp
      (((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk continuous_fst)⟩
  let W : C(I × ↥(Sphere (r+3)),E) := ⟨fun z => H z.swap,H.continuous.comp continuous_swap⟩
  have proj (z) : p (W z) = f (atEnd N (N.D.param i (V z))) := by
    rw [hc]
    exact hOver z.2 z.1
  let U : C(I × ↥(Sphere (r+3)),Fib p (f b)) :=
    ⟨_,K'.cont ((N.D.param i).comp V) W proj⟩
  refine ⟨⟨fun z => U (0,z),by fun_prop⟩,⟨⟨U,fun _ => rfl,?_⟩⟩,?_⟩
  · intro z
    have h := (proj (1,z))
    change p (H (z,1)) = f (atEnd N (N.D.param i (D (_,1)))) at h
    rw [h1,d1] at h
    refine Eq.trans ?_ (hj (k z) h).symm
    change K'.send (N.D.param i (D (_,1))) (H (z,1)) _ = _
    congr 1
    · rw [d1]
    · rw [h1]; rfl
  · intro z h
    change K'.send (N.D.param i (D (_,0))) (H (z,0)) _ = _
    congr 1
    · rw [d0]
    · rw [h0]

/-- The reverse path from the basepoint represents the chosen sheet. Composition in the
local system therefore cancels the transport in Computes. -/
lemma summand {d : RelCell A (r+4)} {l : Sheet b d.val}
    (N : Normalized.{u,w} d l)
    (R : C((spherePair (r+3)).space × I,HCover.Spec.Total b))
    (h0 : ∀ x, R (x,0) = N.G (x,1)) (h1 : ∀ x, R (x,1) = basepoint ⊥)
    (K' : ReturnMap p (f.comp (atEnd N)) (f b))
    (along : ∀ x {w : B} (γ : Path w (f b)), (∀ t, γ t = f (endpoint ⊥ (R (x,t)))) →
      ∃ k, Along p γ k ∧ ∀ y : Fib p w, ∀ h, k y = K'.send x (val y) h)
    (L : System f p r) (a : Fib p (f b)) [PathConnectedSpace (Fib p (f b))]
    (q : C(UnitCube (r+2),↥(Sphere (r+3)))) (pole : ↥(Sphere (r+3)))
    (hq : Topology.IsQuotientMap q) (hb : ∀ z, q z = pole ↔ z ∈ CubeBoundary (r+2))
    (hf : ∀ z t, q z = q t → z = t ∨ q z = pole)
    (s : LiftOn f p (stage A (r+3))) (o) (ho : Computes L a q s o) (i : Fin N.count) :
    ∃ (k : PointedMap _ _ pole a) (j : CubeMap (r+2) a) (v : C(↥(Sphere (r+3)),Fib p (f b))),
      j.val = k.map.comp q ∧ o (N.c i) (N.sheet i) = Additive.ofMul (cubeClass j) ∧
      v.Homotopic k.map ∧ ∀ z h, v z =
        K'.send (N.D.param i (boundaryInclusion _ z)) (attaching s (N.c i).val z) h := by
  let c := characteristic X (r+3) (N.c i).val
  let z := N.D.param i (center _)
  have hc (t) : atEnd N (N.D.param i t) = c t :=
    (congrArg (endpoint ⊥) (N.piece i t)).trans ((N.sheet i).property t)
  let U : C(I,HCover.Spec.Total b) := ⟨fun t => R (z,t),by fun_prop⟩
  have start : U 0 = (N.sheet i).val (center _) := (h0 z).trans (N.piece i _)
  let γ : Path (c (center _)) b :=
    ⟨⟨fun t => endpoint ⊥ (U t),(covering_to_library (HCellCover.deckOrbit b).1).continuous.comp U.continuous⟩,
      (congrArg (endpoint ⊥) start).trans ((N.sheet i).property _),
      congrArg (endpoint ⊥) (h1 z)⟩
  have path := classOfReverse U _ start (h1 z) γ (fun _ => rfl)
  obtain ⟨k,y,j,tr,eq,calcO⟩ := ho (N.c i)
  obtain ⟨t,ht,et⟩ := along z (γ.map f.continuous) (fun _ => rfl)
  obtain ⟨v,hv,ev⟩ := compareDisk N K' s i c hc k tr t et
  let δ := PathConnectedSpace.somePath (t y) a
  obtain ⟨k',j',hj',hm,hom⟩ := moveSphere q pole hq hb hf (t.comp k)
    (cubeMap ⟨t,rfl⟩ j) (by change t.comp j.val = _; rw [eq]; rfl) δ
  refine ⟨k',j',v,hj',?_,hv.trans hom,ev⟩
  have e := L.computes γ t ht y a δ j j' hm
  rw [← calcO (N.sheet i) _ path] at e
  have comp := L.comp (Path.Homotopic.Quotient.mk γ).symm (Path.Homotopic.Quotient.mk γ) a y a
  rw [Path.Homotopic.Quotient.symm_trans,L.unit] at comp
  exact (congrArg (fun h : M r a ≃+ M r a => h (o (N.c i) (N.sheet i))) comp).trans e
end JointTopology.Homotopy.HObClosed

namespace JointTopology.Homotopy.HObClosed
open P202.Cellular P202Specs.Topology SubgroupCover HCG.Spec HTransport.Spec C1_5.Spec
open JointTopology.Incidence HObCo.Spec Spec Set CategoryTheory P202.Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def upMap {Y : Type u} [TopologicalSpace Y] {S : Type} [TopologicalSpace S] (k : C(S,Y)) :
    TopCat.of (ULift.{u} S) ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun z => k z.down,k.continuous.comp continuous_uliftDown⟩

lemma upHomology {Y : Type u} [TopologicalSpace Y] {S : Type} [TopologicalSpace S]
    {v k : C(S,Y)} (h : v.Homotopic k) (n : ℕ) :
    (absH n).map (upMap v) = (absH n).map (upMap k) := by
  obtain ⟨H⟩ := h
  have hh : TopCat.Homotopy (upMap v) (upMap k) :=
    ⟨⟨fun z => H (z.1,z.2.down),H.continuous.comp
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))⟩,
      fun z => H.apply_zero z.down, fun z => H.apply_one z.down⟩
  exact (JointTopology.Singular.homology ℤ ℤ hh n).1

/-- The cochain coboundary on any lifted cell is its signed incidence sum. Evaluate every
term in the basepoint fiber and apply injectivity of the first Hurewicz map. -/
theorem closed : Spec.closed.{u,v,w} := by
  intro X _ _ _ E B _ _ _ _ f p hp r hc L A b a q pole hq hb hf s o ho d l N
  let Y := HTransport.Spec.Fiber p (f b)
  let pc : PathConnectedSpace Y := (hc (f b)).1
  obtain ⟨R,h0,h1⟩ := pathsToBase N
  let F : C((spherePair (r+3)).space × I,B) :=
    ⟨fun z => f (endpoint ⊥ (R z)),f.continuous.comp
      ((covering_to_library (HCellCover.deckOrbit b).1).continuous.comp R.continuous)⟩
  obtain ⟨K',al⟩ := familyTransport hp (f.comp (atEnd N)) (f b) F
    (fun x => congrArg (fun y => f (endpoint ⊥ y)) (h0 x))
    (fun x => congrArg (fun y => f (endpoint ⊥ y)) (h1 x))
  choose k j v' eq rep hom ev using summand N R h0 h1 K' al L a q pole hq hb hf s o ho
  let x : C(↥N.D.rest,(spherePair (r+3)).space) := ⟨Subtype.val,continuous_subtype_val⟩
  let i : C(↥N.D.rest,↥(stage A (r+3))) :=
    ⟨fun z => ⟨_,N.rest z.val z.property⟩,
      ((atEnd N).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have cs : CompactSpace (spherePair (r+3)).space := inferInstanceAs (CompactSpace ↥(Sphere (r+4)))
  have ts : T2Space (spherePair (r+3)).space := inferInstanceAs (T2Space ↥(Sphere (r+4)))
  have cr : CompactSpace ↥N.D.rest := isCompact_iff_compactSpace.mp
    (isOpen_iUnion N.D.opened).isClosed_compl.isCompact
  let g : C(↥N.D.rest,Y) := ⟨_,K'.cont x (s.map.comp i) (fun z => s.over (i z))⟩
  let G : (Splitting.restPair.{u} N.D).sub ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨fun z => g ⟨z.val.down,z.property⟩, g.continuous.comp
      ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨_,_,h,_,_,_,_,_,spec,sph,_,ab,_⟩ := C2_8.hurewicz.{u}
  let Q : CubeMap (r+2) pole := ⟨q,fun z hz => (hb z).mpr hz⟩
  obtain ⟨e,formula⟩ := sph r pole Q hq hb hf
  let h' : M r a →+ (absH (r+2)).obj (TopCat.of Y) :=
    AddMonoidHom.mk' (fun a' => h r Y a a'.toMul) (fun x y => (spec r Y a).2.1 x.toMul y.toMul)
  have inj : Function.Injective h' := by
    intro x y ex
    exact congrArg Additive.ofMul ((ab r Y a (fun y => PathConnectedSpace.joined y a)
      (fun n hn => (hc (f b)).2 n (by omega))).1.1 ex)
  apply inj
  rw [map_zero,map_sum]
  obtain ⟨ornt,hOr⟩ := N.fiberOrientation
  refine Eq.trans (Finset.sum_congr rfl ?_) (boundarySum (n := r+2) (by omega) hOr
    (TopCat.of Y) G (fun t => upMap (v' t)) ?_ (e.symm 1))
  · intro t _
    rw [map_zsmul,rep t,upHomology (hom t)]
    exact congrArg (fun z => N.sign t • z) (formula Y a (k t) (j t) (eq t))
  · intro t z hz
    let w := P202.Homology.CellularDegrees.ConnectingBridge.referenceBoundarySphereHomeomorph
      (r+2) z
    have h : (s.map (i ⟨N.D.param t z.val.down,hz⟩)) = attaching s (N.c t).val w.down := by
      apply congrArg s.map
      apply Subtype.ext
      exact (congrArg (endpoint ⊥) (N.piece t z.val.down)).trans ((N.sheet t).property _)
    have pr := s.over (i ⟨N.D.param t z.val.down,hz⟩)
    rw [h] at pr
    refine Eq.trans ?_ (ev t w.down pr).symm
    change K'.send (N.D.param t z.val.down) (s.map _) _ = _
    congr 1
end JointTopology.Homotopy.HObClosed
