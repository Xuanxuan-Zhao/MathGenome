import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEquivLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_21
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPathFib
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
open scoped unitInterval
namespace JointTopology.Homotopy.HEquivLift
open Equivariant HCG HReplacements P202.Cellular P202Specs.Topology P202.Topology
open Equivariant.Spec (rawMap rawFixed)
open HTransport.Spec (bd Fiber)
open HPrism.Spec (Cube)
open private serre sectionMap from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport
open private rep rep_base evaluate from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_20

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

open DiskBoundaryFilling in
private theorem fillCube (hw : WeaklyContractible X) {n : ℕ} (b : C(↥(bd n),X)) :
    ∃ l : C(Cube n,X), ∀ z : bd n, l z.val = b z := by
  match n with
  | 0 =>
    obtain ⟨x⟩ := hw.1
    refine ⟨ContinuousMap.const _ x,fun z => ?_⟩
    obtain ⟨i,_⟩ := z.property
    exact Fin.elim0 i
  | 1 =>
    let a : bd 1 := ⟨fun _ => 0,0,Or.inl rfl⟩
    let c : bd 1 := ⟨fun _ => 1,0,Or.inr rfl⟩
    have j : Joined (b a) (b c) :=
      Quotient.exact (hw.2.1.elim (ZerothHomotopy.mk (b a)) (ZerothHomotopy.mk (b c)))
    obtain ⟨p⟩ := j
    refine ⟨⟨fun x => p (x 0),p.continuous.comp (continuous_apply 0)⟩,fun z => ?_⟩
    obtain ⟨i,h|h⟩ := z.property
    · have hz : z = a := Subtype.ext (funext fun k => (congrArg z.val
        (Subsingleton.elim k i)).trans h)
      subst z
      exact p.source
    · have hz : z = c := Subtype.ext (funext fun k => (congrArg z.val
        (Subsingleton.elim k i)).trans h)
      subst z
      exact p.target
  | n+2 =>
    let e := DiskCylinder.cube (n+2)
    let d : C(Sphere (n+2),↥(bd (n+2))) :=
      ⟨fun s => ⟨e (boundaryInclusion _ s), (DiskCylinder.cube_boundary _ _).mpr
        (mem_sphere_zero_iff_norm.mp s.property)⟩,
        (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
    let m := b.comp d
    let q := cubeSpherePresentation n
    let a : CubeMap (n+1) (m q.pole) :=
      ⟨m.comp q.map, fun z hz => congrArg m (q.boundary z hz)⟩
    have he := (hw.2.2 n (m q.pole)).elim (cubeClass a)
      (cubeClass (GenLoop.const : CubeMap (n+1) (m q.pole)))
    obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp he
    obtain ⟨g,hg⟩ := sphere_filling_of_nullhomotopic q.pole m
      (sphere_null_of_cube_null q m a (fun _ => rfl) H)
    refine ⟨g.comp ⟨_, (cellularDiskHomeomorph _).continuous.comp e.symm.continuous⟩,
      fun z => ?_⟩
    have hz : ‖(e.symm z.val).val‖ = 1 := (DiskCylinder.cube_boundary _ _).mp
      (show e (e.symm z.val) ∈ CubeBoundary _ by rw [e.apply_symm_apply]; exact z.property)
    let s : Sphere (n+2) := ⟨_,mem_sphere_zero_iff_norm.mpr hz⟩
    exact (hg s).trans (congrArg b (Subtype.ext (e.apply_symm_apply z.val)))

variable [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y]

private theorem endpointWeak (f : C(X,Y)) (hf : IsWeakHomotopyEquivalence f) :
    IsWeakHomotopyEquivalence (⟨pathProj f,continuous_pathProj f⟩ : C(mappingPath f,Y)) := by
  obtain ⟨ci,cr,hr,H,h0,h1,_⟩ := HPathFib.shrink f
  let r : C(mappingPath f,X) := ⟨_,cr⟩
  let i : C(X,mappingPath f) := ⟨_,ci⟩
  let J : (i.comp r).Homotopy (ContinuousMap.id _) :=
    { toFun := fun z => H (forgetK.symm (z.2,z.1))
      continuous_toFun := H.continuous.comp ((HCGMaps.product _ I).comp continuous_swap)
      map_zero_left := h0
      map_one_left := h1 }
  have w := weakHomotopyEquivalence_of_deformation r i hr J.symm
  let p : C(mappingPath f,Y) := ⟨_,continuous_pathProj f⟩
  apply weakHomotopyEquivalence_of_homotopic (f := f.comp r) _ (weakHomotopyEquivalence_comp r f w hf)
  exact (ContinuousMap.Homotopic.refl p).comp (show (i.comp r).Homotopic _ from ⟨J⟩)

open C1_8.Spec C1_4.Spec in
private theorem weakFiber (p : C(X,Y)) (hp : C1_5.IsHurewiczFibration.{u,u,u} p)
    (hw : IsWeakHomotopyEquivalence p) (b : Y) : WeaklyContractible (Fiber p b) := by
  obtain ⟨c,hc⟩ := hw.1.2 (ZerothHomotopy.mk b)
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective c
  have j : Joined (p x) b := Quotient.exact hc
  obtain ⟨γ⟩ := j
  obtain ⟨t,L,_,_,_⟩ := (HTransport.transport p hp).1 γ
  let y := t (forgetK.symm ⟨x,rfl⟩)
  obtain ⟨e,he⟩ := forgetK y
  subst b
  obtain ⟨D,_,_,_,_,_,hδ,hi,hp',hl,hc',_⟩ := C1_8.sequence p (serre hp) e
  have ss : Subsingleton (PathComponents (F p e)) := by
    have all (a : PathComponents (F p e)) : a = ZerothHomotopy.mk (pt p e) := by
      have eq : componentMap (incl (pt p e)).map a = ZerothHomotopy.mk e := by
        apply hw.1.1
        obtain ⟨z,rfl⟩ := ZerothHomotopy.mk_surjective a
        exact congrArg ZerothHomotopy.mk z.property
      obtain ⟨v,rfl⟩ := (hc' a).mpr eq
      exact (hl v).mp ((hw.2 0 e).2 v)
    exact ⟨fun a b => (all a).trans (all b).symm⟩
  obtain ⟨h,w⟩ := HCGMaps.weak (F p e)
  refine ⟨⟨y⟩,⟨fun a b => w.1.1 (ss.elim _ _)⟩,fun n z => ?_⟩
  let d := (forgetK z).val
  have hd : p d = p e := (forgetK z).property
  have triv (x : X) : Subsingleton (HigherPi (n+1) (F p x) (pt p x)) := by
    obtain ⟨M,_,_,_,_,_,a,i,r,_⟩ := C1_8.sequence p (serre hp) x
    have all (v : HigherPi (n+1) (F p x) (pt p x)) : v = 1 := by
      have eq : higherInduced n (incl (pt p x)) v = 1 := by
        apply (hw.2 n x).1
        exact ((i n _).mp ⟨v,rfl⟩).trans (map_one (higherInduced n (proj p x))).symm
      obtain ⟨u,rfl⟩ := (a n v).mpr eq
      exact (r n u).mp ((hw.2 (n+1) x).2 u)
    exact ⟨fun a b => (all a).trans (all b).symm⟩
  have aux (b : Y) (h : p d = b) :
      Subsingleton (HigherPi (n+1) {x : X // p x = b} ⟨d,h⟩) := by
    subst b
    exact triv d
  exact ⟨fun a b => (w.2 n z).1 ((aux _ hd).elim _ _)⟩

private theorem diskLift (p : C(X,Y)) (hp : C1_5.IsHurewiczFibration.{u,u,u} p)
    (hw : IsWeakHomotopyEquivalence p) (n : ℕ) (b : C(Disk n,Y))
    (a : C(Sphere n,X)) (ha : ∀ s, p (a s) = b (boundaryInclusion n s)) :
    ∃ l : C(Disk n,X), (∀ x, p (l x) = b x) ∧ ∀ s, l (boundaryInclusion n s) = a s := by
  let e := DiskCylinder.cube n
  let B := b.comp ⟨_, e.symm.continuous⟩
  let d : C(↥(bd n),Sphere n) :=
    ⟨fun z => ⟨(e.symm z.val).val,mem_sphere_zero_iff_norm.mpr
      ((DiskCylinder.cube_boundary _ _).mp (show e (e.symm z.val) ∈ CubeBoundary n by
        rw [e.apply_symm_apply]; exact z.property))⟩,
      (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let c : Cube n := fun _ => 0
  obtain ⟨f,hf⟩ := HTransport.disk p hp B c
  have hs (z : bd n) : p ((a.comp d) z) = B z.val := ha (d z)
  let := HCGMaps.raiseProbes.{0,u} ↥(bd n)
  let s := sectionMap (p := p) (a := B) (a.comp d) ⟨Subtype.val,continuous_subtype_val⟩ hs
  obtain ⟨l,hl,he⟩ := (HTransport.extension p hp B c f hf (a.comp d) hs).mpr
    (fillCube (weakFiber p hp hw (B c)) (f.comp s))
  refine ⟨l.comp ⟨_,e.continuous⟩,fun x => (hl (e x)).trans
    (congrArg b (e.symm_apply_apply x)),fun x => ?_⟩
  let z : bd n := ⟨e (boundaryInclusion _ x),(DiskCylinder.cube_boundary _ _).mpr
    (mem_sphere_zero_iff_norm.mp x.property)⟩
  exact (he z).trans (congrArg a (Subtype.ext (congrArg (fun u : Disk n => u.val)
    (e.symm_apply_apply (boundaryInclusion n x)))))

section Fixed
variable {A : Type u} [TopologicalSpace A] [CompactlyGeneratedSpace A]
private theorem contPath {p : C(X,Y)} (z : A → mappingPath p)
    (hs : Continuous fun a => pathSource p (z a))
    (ht : Continuous fun a : A × I => run (z a.1) a.2) : Continuous z := by
  apply (HCGMaps.liftMap z).mpr
  exact (hs.prodMk ((HCGMaps.paths (fun a => (forgetK (z a)).val.2)).mpr ht)).subtype_mk _

private theorem contRun (p : C(X,Y)) :
    Continuous (fun z : mappingPath p × I => run z.1 z.2) :=
  (HCGMaps.eval Y).comp
    (((continuous_subtype_val.comp (continuous_forgetK.comp continuous_fst)).snd).prodMk continuous_snd)

variable {G : Type u} [Group G] [MulAction G X] [MulAction G Y]
  [ContinuousConstSMul G X] [ContinuousConstSMul G Y] (f : rawMap G X Y)

private theorem contAction : letI := action f
    ContinuousConstSMul G (mappingPath f.val) := by
  letI := action f
  exact ⟨fun g => contPath (act f g) ((continuous_pathSource _).const_smul g)
    ((contRun _).const_smul g)⟩

private theorem fixedPath (H : Subgroup G) : letI := action f
    ∃ e : fixed (mappingPath f.val) H ≃ₜ mappingPath (restrictFixed f H),
      ∀ z, (forgetK (pathSource _ (e z))).val = pathSource f.val (forgetK z).val ∧
        ∀ t, (forgetK (run (e z) t)).val = run (forgetK z).val t := by
  letI := action f
  let P := fixed (mappingPath f.val) H
  let m := restrictFixed f H
  let v : P → mappingPath f.val := fun z => (forgetK z).val
  have cv : Continuous v := continuous_subtype_val.comp continuous_forgetK
  let x : P → fixed X H := fun z => forgetK.symm ⟨pathSource f.val (v z),
    fun g hg => congrArg (pathSource f.val) ((forgetK z).property g hg)⟩
  have cx : Continuous x := continuous_toK (((continuous_pathSource _).comp cv).subtype_mk _)
  let y : P × I → fixed Y H := fun z => forgetK.symm ⟨run (v z.1) z.2,
    fun g hg => congrArg (fun w : mappingPath f.val => run w z.2)
      ((forgetK z.1).property g hg)⟩
  let := HCGMaps.generatedProduct P I
  have cy : Continuous y := continuous_toK
    (((contRun _).comp ((cv.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)
  let toFix : P → mappingPath m := fun z => forgetK.symm
    ⟨(x z, forgetK.symm (⟨fun t => y (z,t), cy.comp
      (continuous_const.prodMk continuous_id)⟩ : C(I,fixed Y H))),
      forgetK.injective (Subtype.ext (forgetK (v z)).property)⟩
  let j : fixed Y H → Y := fun a => (forgetK a).val
  have cj : Continuous j := continuous_subtype_val.comp continuous_forgetK
  let w : mappingPath m → mappingPath f.val := fun z => forgetK.symm
    ⟨((forgetK (pathSource m z)).val, forgetK.symm
      (⟨fun t => j (run z t), cj.comp (run z).continuous⟩ : C(I,Y))),
      congrArg j (forgetK z).property⟩
  have cw : Continuous w := contPath w
    (continuous_subtype_val.comp (continuous_forgetK.comp (continuous_pathSource m)))
    (cj.comp (contRun m))
  let back : mappingPath m → P := fun z => forgetK.symm ⟨w z,fun g hg =>
    extPath ((forgetK (pathSource m z)).property g hg) fun t =>
      (forgetK (run z t)).property g hg⟩
  refine ⟨{ toFun := toFix, invFun := back
            left_inv := fun z => forgetK.injective (Subtype.ext (extPath rfl (fun _ => rfl)))
            right_inv := fun z => extPath (forgetK.injective (Subtype.ext rfl))
              (fun _ => forgetK.injective (Subtype.ext rfl))
            continuous_toFun := contPath toFix cx cy
            continuous_invFun := continuous_toK (cw.subtype_mk _) }, fun _ => ⟨rfl,fun _ => rfl⟩⟩
end Fixed

section Glue
variable {W E B G : Type u} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B]
  {U V : Set W} {n : ℕ}
private theorem paste (D : CellAttachment U V n) (a : C(U,E))
    (l : ∀ _ : D.Index, C(Disk n,E))
    (h : ∀ i s, l i (boundaryInclusion n s) = a (D.attach i s)) :
    ∃ L : C(V,E), (∀ x, L (Set.inclusion D.le x) = a x) ∧
      ∀ i z, L (D.disk i z) = l i z := by
  let q : U ⊕ (Σ _ : D.Index, Disk n) → V :=
    Sum.elim (Set.inclusion D.le) (fun p => D.disk p.1 p.2)
  let w : U ⊕ (Σ _ : D.Index, Disk n) → E :=
    Sum.elim a (fun p => l p.1 p.2)
  let r : U ⊕ (D.Index × OpenDisk n) → V :=
    Sum.elim (Set.inclusion D.le) (fun p => D.disk p.1 (interiorInclusion _ p.2))
  let k : U ⊕ (D.Index × OpenDisk n) → E :=
    Sum.elim a (fun p => l p.1 (interiorInclusion _ p.2))
  have inj : Function.Injective r := by
    have ne (x : U) (y : D.Index × OpenDisk n) : r (.inr y) ≠ r (.inl x) := by
      intro e
      apply D.interior_new y.1 y.2
      change (r (.inr y)).val ∈ U
      rw [e]
      exact x.property
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : V => z.val) e))
    · exact (ne x y e.symm).elim
    · exact (ne y x e).elim
    · exact congrArg Sum.inr (D.interior_distinct e)
  have norm (x) : ∃ y, q x = r y ∧ w x = k y := by
    rcases x with x|⟨i,z⟩
    · exact ⟨.inl x,rfl,rfl⟩
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp z.property) with hz|hz
    · exact ⟨.inr (i,⟨z.val,Metric.mem_ball.mpr hz⟩),rfl,rfl⟩
    let s : Sphere n := ⟨z.val,Metric.mem_sphere.mpr hz⟩
    exact ⟨.inl (D.attach i s),D.boundary i s,h i s⟩
  have fib (x y) (e : q x = q y) : w x = w y := by
    obtain ⟨i,hi,ai⟩ := norm x
    obtain ⟨j,hj,aj⟩ := norm y
    exact ai.trans ((congrArg k (inj (hi.symm.trans (e.trans hj)))).trans aj.symm)
  have cw : Continuous w := continuous_sumElim.mpr
    ⟨a.continuous,continuous_sigma fun i => (l i).continuous⟩
  obtain ⟨L,⟨c,e⟩,_⟩ := D10Topology.Ch03.quotient_descent q
    ((D10Topology.Ch03.quotientMap_iff_mathlib q).mpr D.quotient_map) w cw fib
  exact ⟨⟨L,c⟩,fun x => congrFun e (.inl x),fun i z => congrFun e (.inr ⟨i,z⟩)⟩

variable [Group G] [Finite G] [MulAction G E] [ContinuousConstSMul G E]
  [CompactlyGeneratedSpace E] [MulAction G B] [MulAction G W]

private def DiskProperty (p : rawMap G E B) : Prop :=
  ∀ (H : Subgroup G) (n : ℕ) (b : C(Disk n,fixed B H)) (a : C(Sphere n,fixed E H)),
    (∀ s, restrictFixed p H (a s) = b (boundaryInclusion n s)) →
    ∃ l : C(Disk n,fixed E H), (∀ z, restrictFixed p H (l z) = b z) ∧
      ∀ s, l (boundaryInclusion n s) = a s

private theorem orbitLift (p : rawMap G E B) (hp : DiskProperty p)
    (H : Subgroup G) (b : C(Coset H × Disk n,B))
    (hb : ∀ (g : G) q z, b (g • q,z) = g • b (q,z))
    (a : Equivariant.Spec.OrbitBoundary E H n)
    (ha : ∀ q s, p.val (a.val (q,s)) = b (q,boundaryInclusion n s)) :
    ∃ l : Equivariant.Spec.OrbitExtension a, ∀ q z, p.val (l.val (q,z)) = b (q,z) := by
  let := HCGMaps.raiseProbes.{0,u} (Disk n)
  let := HCGMaps.raiseProbes.{0,u} (Sphere n)
  let d : C(Disk n,fixed B H) :=
    ⟨fun z => forgetK.symm (evaluate H (X := B)
      ⟨⟨fun q => b (q,z),continuous_of_discreteTopology⟩,fun g q => hb g q z⟩),
      HCGMaps.liftContinuous ((b.continuous.comp
        (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
  let c : C(Sphere n,fixed E H) :=
    ⟨fun z => forgetK.symm (evaluate H (X := E)
      ⟨⟨fun q => a.val (q,z),continuous_of_discreteTopology⟩,fun g q => a.property g q z⟩),
      HCGMaps.liftContinuous ((a.val.continuous.comp
        (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
  obtain ⟨l,hl,he⟩ := hp H n d c (fun s => forgetK.injective (Subtype.ext (ha (base H) s)))
  obtain ⟨e,eval⟩ := orbitExtension G E H n a
  let m : Equivariant.Spec.FixedExtension a :=
    ⟨l,fun s => congrArg (fun x : fixed E H => (forgetK x).val) (he s)⟩
  obtain ⟨L,hL⟩ := e.surjective m
  have eq (z) : p.val (L.val (base H,z)) = b (base H,z) := by
    rw [← eval L z,hL]
    exact congrArg (fun x : fixed B H => (forgetK x).val) (hl z)
  refine ⟨L,fun q z => ?_⟩
  have h := L.property.1 (rep H q) (base H) z
  rw [rep_base] at h
  rw [h,p.property,eq,← hb,rep_base]

private def Stage (p : rawMap G E B) (b : rawMap G W B) (U : Set W) :=
  {a : C(U,E) // (∀ g : G, ∀ x y : U, y.val = g • x.val → a y = g • a x) ∧
    ∀ x, p.val (a x) = b.val x.val}

variable {A : Set W} {R : RelativeCWAttachment W A}
private theorem step (p : rawMap G E B) (hp : DiskProperty p) (b : rawMap G W B)
    (O : RelativeOrbits R G) (n : ℕ) (a : Stage p b (R.stage n)) :
    ∃ l : Stage p b (R.stage (n+1)), ∀ x, l.val (Set.inclusion (R.layer n).le x) = a.val x := by
  let D := R.layer n
  let φ (i : O.Index n) (q : Coset (O.stab n i)) := D.disk (O.label n ⟨i,q⟩)
  let β (i : O.Index n) (q : Coset (O.stab n i)) := D.attach (O.label n ⟨i,q⟩)
  have edge (i) (q) (s) : (φ i q (boundaryInclusion n s)).val = (β i q s).val :=
    congrArg Subtype.val (D.boundary (O.label n ⟨i,q⟩) s)
  let c (i) : Equivariant.Spec.OrbitBoundary E (O.stab n i) n :=
    ⟨⟨fun z => a.val (β i z.1 z.2),continuous_prod_of_discrete_left.mpr fun q =>
      a.val.continuous.comp (β i q).continuous⟩,fun g q s => a.property.1 g _ _ (by
        rw [← edge,← edge]; exact O.action n i q g _)⟩
  let d (i) : C(Coset (O.stab n i) × Disk n,B) :=
    ⟨fun z => b.val (φ i z.1 z.2).val,continuous_prod_of_discrete_left.mpr fun q =>
      b.val.continuous.comp (continuous_subtype_val.comp (φ i q).continuous)⟩
  have hd (i) (g : G) q z : d i (g • q,z) = g • d i (q,z) :=
    (congrArg b.val (O.action n i q g z)).trans (b.property g _)
  choose L hL using fun i => orbitLift p hp (O.stab n i) (d i) (hd i) (c i)
    (fun q s => (a.property.2 _).trans (congrArg b.val (edge i q s).symm))
  let l (j : D.Index) : C(Disk n,E) :=
    let t := (O.label n).symm j
    ⟨fun z => (L t.1).val (t.2,z),(L t.1).val.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
  have el (i q z) : l (O.label n ⟨i,q⟩) z = (L i).val (q,z) := by
    exact congrArg (fun t : Σ i, Coset (O.stab n i) => (L t.1).val (t.2,z))
      ((O.label n).symm_apply_apply ⟨i,q⟩)
  obtain ⟨k,hk,hφ⟩ := paste D a.val l (by
    intro j s
    obtain ⟨⟨i,q⟩,rfl⟩ := (O.label n).surjective j
    rw [el]
    exact (L i).property.2 q s)
  have ek (i q z) : k (φ i q z) = (L i).val (q,z) :=
    (hφ _ _).trans (el i q z)
  refine ⟨⟨k,?_,?_⟩,hk⟩
  · intro g x y hy
    obtain ⟨x|⟨j,z⟩,rfl⟩ := D.quotient_map.surjective x
    · let w : R.stage n := ⟨g • x.val,O.stable n g _ x.property⟩
      have e : y = Set.inclusion D.le w := Subtype.ext hy
      rw [e,hk]
      exact (a.property.1 g x w rfl).trans (congrArg (g • ·) (hk x).symm)
    · obtain ⟨⟨i,q⟩,rfl⟩ := (O.label n).surjective j
      have e : y = φ i (g • q) z := Subtype.ext (hy.trans (O.action n i q g z).symm)
      change k y = g • k (φ i q z)
      rw [e,ek,ek]
      exact (L i).property.1 g q z
  · intro x
    obtain ⟨x|⟨j,z⟩,rfl⟩ := D.quotient_map.surjective x
    · exact (congrArg p.val (hk x)).trans (a.property.2 x)
    · obtain ⟨⟨i,q⟩,rfl⟩ := (O.label n).surjective j
      exact (congrArg p.val (ek i q z)).trans (hL i q z)

private theorem assemble (p : rawMap G E B) (hp : DiskProperty p) (b : rawMap G W B)
    (O : RelativeOrbits R G) (a : Stage p b A) :
    ∃ l : rawMap G W E, (∀ x : A, l.val x.val = a.val x) ∧
      ∀ x, p.val (l.val x) = b.val x := by
  classical
  have init (U : Set W) (e : U = A) : ∃ l : Stage p b U,
      ∀ (x : U) (y : A), x.val = y.val → l.val x = a.val y := by
    subst U
    exact ⟨a,fun x y h => congrArg a.val (Subtype.ext h)⟩
  obtain ⟨a₀,ha₀⟩ := init _ R.initial
  let L : ∀ n, Stage p b (R.stage n) :=
    Nat.rec (motive := fun n => Stage p b (R.stage n)) a₀
      (fun n l => (step p hp b O n l).choose)
  have nextL (n) (x : R.stage n) :
      (L (n+1)).val (Set.inclusion (R.layer n).le x) = (L n).val x :=
    (step p hp b O n (L n)).choose_spec x
  have mono : Monotone R.stage := monotone_nat_of_le_succ fun n => (R.layer n).le
  have compat {n m : ℕ} (h : n ≤ m) (x : R.stage n) :
      (L m).val (Set.inclusion (mono h) x) = (L n).val x := by
    induction h with
    | refl => rfl
    | @step m h ih => exact (nextL m (Set.inclusion (mono h) x)).trans ih
  have mem (x : W) : ∃ n, x ∈ R.stage n := Set.mem_iUnion.mp (by
    rw [R.exhaustive]; exact Set.mem_univ _)
  choose N hN using mem
  let f (x : W) := (L (N x)).val ⟨x,hN x⟩
  have ef (n) (x : R.stage n) : f x.val = (L n).val x := by
    exact (compat (le_max_left (N x.val) n) ⟨x.val,hN x.val⟩).symm.trans
      (compat (le_max_right (N x.val) n) x)
  have cf : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro S hS
    apply (R.final_topology _).mpr
    intro n
    rw [← Set.preimage_comp,show f ∘ (Subtype.val : R.stage n → W) = (L n).val from
      funext (ef n)]
    exact hS.preimage (L n).val.continuous
  refine ⟨⟨⟨f,cf⟩,?_⟩,?_,fun x => (L (N x)).property.2 ⟨x,hN x⟩⟩
  · intro g x
    let y : R.stage (N x) := ⟨g • x,O.stable _ g x (hN x)⟩
    exact (ef _ y).trans ((L (N x)).property.1 g ⟨x,hN x⟩ y rfl)
  · intro x
    let y : R.stage 0 := ⟨x.val,by rw [R.initial]; exact x.property⟩
    exact (ef 0 y).trans (ha₀ y x rfl)
end Glue

theorem lifting : Spec.result.{u} := by
  intro G X Y _ _ _ _ _ _ _ _ _ _ f _ _ hw
  letI := action f
  letI := contAction f
  let p : rawMap G (mappingPath f.val) Y :=
    ⟨⟨_,continuous_pathProj f.val⟩,fun _ _ => rfl⟩
  refine ⟨contAction f,fun _ _ => rfl,?_,?_⟩
  · intro H
    let m := restrictFixed f H
    obtain ⟨hg,hc,hp⟩ := HPathFib.endpoint m
    refine ⟨fixedPath f H,⟨hg,inferInstance,hc,hp⟩,fun b => ?_⟩
    exact weakFiber ⟨pathProj m,hc⟩ hp (endpointWeak m (hw H)) b
  · have prop : DiskProperty p := by
      intro H n b a h
      let m := restrictFixed f H
      obtain ⟨hg,hc,hp⟩ := HPathFib.endpoint m
      let q : C(mappingPath m,fixed Y H) := ⟨_,hc⟩
      obtain ⟨e,he⟩ := fixedPath f H
      have proj (x) : q (e x) = restrictFixed p H x :=
        forgetK.injective (Subtype.ext ((he x).2 1))
      obtain ⟨l,hl,hs⟩ := diskLift q hp (endpointWeak m (hw H)) n b
        (⟨_,e.continuous.comp a.continuous⟩) (fun s => (proj (a s)).trans (h s))
      refine ⟨⟨_,e.symm.continuous.comp l.continuous⟩,fun z => ?_,fun s => ?_⟩
      · exact (proj (e.symm (l z))).symm.trans
          ((congrArg q (e.apply_symm_apply (l z))).trans (hl z))
      · exact (congrArg e.symm (hs s)).trans (e.symm_apply_apply _)
    intro W _ _ _ A R O b a ha hb
    exact assemble p prop b O ⟨a,ha,hb⟩

/-- In particular the relative test applies to any invariant subcomplex of
a G-CW complex. The complementary cells form whole orbits. -/
theorem relativeOfSubcomplex {G W : Type u} [Group G] [Finite G]
    [TopologicalSpace W] [CompactlyGeneratedSpace W] [MulAction G W]
    [ContinuousConstSMul G W] [CWStructure W] (O : CellOrbits G W)
    (A : Subcomplex W) (hA : ∀ (g : G) x, x ∈ A.carrier → g • x ∈ A.carrier) :
    ∃ R : RelativeCWAttachment W A.carrier, Nonempty (RelativeOrbits R G) := by
  obtain ⟨R,hr,hd⟩ := CWTopology.relativeStages A
  choose e he using hd
  have sel (n) (i : O.Index n) (q : Coset (O.stabilizer n i)) (g : G)
      (h : O.label n ⟨i,q⟩ ∈ A.cells n) : O.label n ⟨i,g • q⟩ ∈ A.cells n := by
    let z : OpenDisk n := ⟨0, by simp⟩
    have hx : interiorMap W n (O.label n ⟨i,q⟩) z ∈ A.carrier :=
      Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨_,h⟩,⟨z,rfl⟩⟩⟩
    apply selected_of_mem_openCell A (x := interiorMap W n (O.label n ⟨i,g • q⟩) z)
      ⟨z,rfl⟩
    unfold interiorMap
    rw [Function.comp_apply,O.action]
    exact hA g _ hx
  let new (n) (i : O.Index n) := O.label n ⟨i,base (O.stabilizer n i)⟩ ∉ A.cells n
  have iffNew (n) (t : Σ i, Coset (O.stabilizer n i)) :
      new n t.1 ↔ O.label n t ∉ A.cells n := by
    obtain ⟨i,q⟩ := t
    let H := O.stabilizer n i
    apply not_congr
    constructor
    · intro h
      have h' := sel n i (base H) (rep H q) h
      rwa [rep_base] at h'
    · intro h
      have h' := sel n i q (rep H q)⁻¹ h
      have hq : (rep H q)⁻¹ • q = base H := by
        exact (congrArg ((rep H q)⁻¹ • ·) (rep_base H q).symm).trans (inv_smul_smul _ _)
      rwa [hq] at h'
  let label (n) := ((Equiv.subtypeSigmaEquiv
    (fun i => Coset (O.stabilizer n i)) (new n)).symm.trans
      ((O.label n).subtypeEquiv (iffNew n))).trans (e n)
  refine ⟨R,⟨⟨?_,fun n => Subtype (new n),fun n i => O.stabilizer n i.val,label,?_⟩⟩⟩
  · intro n g x hx
    rw [hr] at hx ⊢
    rcases hx with h|h
    · exact Or.inl (hA _ _ h)
    right
    obtain ⟨m,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hm,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨c,z,rfl⟩ := Set.mem_iUnion.mp h
    obtain ⟨⟨i,q⟩,rfl⟩ := (O.label m).surjective c
    exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨hm,Set.mem_iUnion.mpr
      ⟨O.label m ⟨i,g • q⟩,z,O.action m i q g _⟩⟩⟩
  · intro n i q g d
    exact (he n (⟨O.label n ⟨i.val,g • q⟩,(iffNew n _).mp i.property⟩) d).trans
      ((O.action n i.val q g d).trans (congrArg (g • ·)
        (he n ⟨O.label n ⟨i.val,q⟩,(iffNew n _).mp i.property⟩ d).symm))
end JointTopology.Homotopy.HEquivLift
