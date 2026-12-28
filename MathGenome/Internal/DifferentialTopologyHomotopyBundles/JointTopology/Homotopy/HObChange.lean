import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObChange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObFiberClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObPiece
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObReturn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HIncSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HDiskClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HDiffDisk
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObCo
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObFiberClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObPiece
noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObChange
open P202.Cellular P202Specs.Topology SubgroupCover HCG HCGMaps C1_5.Spec
open HObCo.Spec HDiffDisk.Spec Spec HTransport.Spec HPrism.Spec
open private layer from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
open private lift roundTrip cp ce into sectionMap ve from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport
set_option backward.isDefEq.respectTransparency false

variable {X : Type w} [TopologicalSpace X] [CWStructure X]
  {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {f : C(X,B)} {p : C(E,B)} {A : Subcomplex X} {b : X}
  {a : HTransport.Spec.Fiber p (f b)} {r m : ℕ}

lemma cochain (L : System f p r) (A : Subcomplex X) (b : X)
    (a : HTransport.Spec.Fiber p (f b))
    (y : ∀ c : RelCell A m, HTransport.Spec.Fiber p (f (characteristic X m c.val (HObCo.Spec.center m))))
    (i : ∀ c, CubeMap (r+2) (y c)) :
    ∃ v : Values A b a r m, Equivariant L v ∧ ∀ c, RepresentsAt L v c (i c) := by
  have paths (c : RelCell A m) (l : Sheet b c.val) :
      ∃ g : PathClass b (characteristic X m c.val (HObCo.Spec.center m)),
        l.val (HObCo.Spec.center m) = mkClass ⊥ g :=
    HObCo.pathOfPoint _ (l.property _)
  choose path he using paths
  refine ⟨fun c l => (L.T (path c l) a (y c)).symm (Additive.ofMul (cubeClass (i c))),?_,?_⟩
  · intro c l l' g h
    have e : path c l' = (pathClass g).trans (path c l) := by
      apply HCover.class_injective
      rw [← he,h,he,HCover.prependClass]
    dsimp only
    rw [e,L.comp _ _ a a (y c)]
    rfl
  · intro c l g hg
    have e : path c l = g := HCover.class_injective ((he c l).symm.trans hg)
    rw [← e]
    exact AddEquiv.apply_symm_apply _ _


private def join {Z : Type*} [TopologicalSpace Z] {Y : Type*} [TopologicalSpace Y]
    (F G : C(Z × I,Y)) (h : ∀ z, F (z,1) = G (z,0)) : C(Z × I,Y) :=
  let u (z : Z) : Path (F (z,0)) (F (z,1)) :=
    ⟨⟨fun j => F (z,j),by fun_prop⟩,rfl,rfl⟩
  let v (z : Z) : Path (F (z,1)) (G (z,1)) :=
    ⟨⟨fun j => G (z,j),by fun_prop⟩,(h z).symm,rfl⟩
  ⟨fun z => ((u z.1).trans (v z.1)) z.2,
    Path.trans_continuous_family u F.continuous v G.continuous⟩

private lemma join_zero {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (F G : C(Z × I,Y)) (h) (z : Z) : join F G h (z,0) = F (z,0) :=
  by simp [join]

private lemma join_one {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (F G : C(Z × I,Y)) (h) (z : Z) : join F G h (z,1) = G (z,1) :=
  by simp [join]

lemma vertical_symm {s t : LiftOn f p (stage A m)} (h : Vertical s t) : Vertical t s := by
  obtain ⟨F,h0,h1,hp,hA⟩ := h
  refine ⟨⟨fun z => F (z.1,σ z.2),by fun_prop⟩,?_,?_,fun x j => hp x _,?_⟩
  · intro x
    simpa using h1 x
  · intro x
    simpa using h0 x
  · intro x hx j
    exact (hA x hx _).trans ((hA x hx 1).symm.trans (h1 x))

lemma transported_vertical {s t : LiftOn f p (stage A m)} (h : Vertical t s)
    (c : Cell X m) {k} (hk : Transported (p := p) (f.comp (characteristic X m c)) (attaching s c) k) :
    Transported (p := p) (f.comp (characteristic X m c)) (attaching t c) k := by
  obtain ⟨F,h0,h1,hp,_⟩ := h
  obtain ⟨D,H,d0,d1,u0,u1,pr⟩ := hk
  let j : C(↥(Sphere m),↥(stage A m)) :=
    ⟨fun z => ⟨boundaryMap X m c z,Or.inr (attachingMap m c z).property⟩,
      (continuous_subtype_val.comp (attachingMap m c).continuous).subtype_mk _⟩
  let J : C(↥(Sphere m) × I,E) := ⟨fun z => F (j z.1,z.2),by fun_prop⟩
  let R : C(Disk m × I,Disk m) := ⟨Prod.fst,continuous_fst⟩
  have hJ (z) : J (z,1) = H (z,0) := (h1 (j z)).trans (u0 z).symm
  refine ⟨join R D (fun z => (d0 z).symm),join J H hJ,join_zero _ _ _,
    fun z => (join_one _ _ _ z).trans (d1 z),
    fun z => (join_zero _ _ _ z).trans (h0 (j z)),
    fun z => (join_one _ _ _ z).trans (u1 z),?_⟩
  intro z t
  simp only [join,ContinuousMap.coe_mk,Path.trans_apply]
  split
  · exact hp (j z) _
  · exact pr z _

theorem vertical_invariance {s t : LiftOn f p (stage A (r+3))} (h : Vertical s t)
    (L : System f p r) (Q : Orientation (r+2)) (o : Values A b a r (r+3)) :
    IsObstruction L Q s o ↔ IsObstruction L Q t o := by
  suffices ∀ {s t : LiftOn f p (stage A (r+3))}, Vertical t s →
      IsObstruction L Q s o → IsObstruction L Q t o from
    ⟨this (vertical_symm h),this h⟩
  rintro s t h ⟨eq,ho⟩
  refine ⟨eq,fun c => ?_⟩
  obtain ⟨k,y,i,hk,hi,he⟩ := ho c
  exact ⟨k,y,i,transported_vertical h _ hk,hi,he⟩


open private shrink from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HObCo
local notation "Fib" => HTransport.Spec.Fiber
local notation "ctr" => HObCo.Spec.center
variable [HCG.Spec.Generated E] [HCG.Spec.Generated B]

theorem exists_difference (hp : IsHurewiczFibration.{u,v,u} p)
    (L : System f p r) (a : Fib p (f b)) (Q : Orientation (r+2))
    {t s : LiftOn f p (stage A (r+3))} (h : Agree t s) :
    ∃ v : Values A b a r (r+2), Difference L Q t s v := by
  let d (c : RelCell A (r+2)) := characteristic X (r+2) c.val
  let D := shrink (r+2)
  have d0 (z) : D (z,0) = z := by ext1; simp [D,shrink]
  have d1 (z) : D (z,1) = ctr (r+2) := by ext1; simp [D,shrink,HObCo.Spec.center]
  let x (c : RelCell A (r+2)) : C(ClosedDisk (r+2),↥(stage A (r+3))) :=
    ((layer A (r+2)).disk c).comp ⟨diskId _,(diskId _).continuous⟩
  let : CompactSpace (ClosedDisk (r+2)) := (diskId (r+2)).symm.compactSpace
  let : UCompactlyGeneratedSpace.{0} (ClosedDisk (r+2)) := by
    apply uCompactlyGeneratedSpace_of_continuous_maps
    intro Y _ g hg
    exact hg (CompHaus.of (ClosedDisk (r+2))) (ContinuousMap.id _)
  have pairwise_transport (c : RelCell A (r+2)) :
      ∃ U V : C(ClosedDisk (r+2) × I,E),
        (∀ z, U (z,0) = t.map (x c z) ∧ V (z,0) = s.map (x c z)) ∧
        (∀ z j, p (U (z,j)) = f (d c (D (diskId _ z,j))) ∧
          p (V (z,j)) = f (d c (D (diskId _ z,j)))) ∧
        ∀ z ∈ DiskBoundary _, ∀ j, U (z,j) = V (z,j) := by
    let T := K {q : ClosedDisk (r+2) × E // p q.2 = f (d c (diskId _ q.1))}
    let z : C(T,ClosedDisk (r+2)) := ⟨fun q => (forgetK q).val.1,
      (continuous_subtype_val.comp forgetContinuous).fst⟩
    let e : C(T,E) := ⟨fun q => (forgetK q).val.2,
      (continuous_subtype_val.comp forgetContinuous).snd⟩
    let base : C(T × I,B) := ⟨fun q => f (d c (D (diskId _ (z q.1),q.2))),by fun_prop⟩
    obtain ⟨H,h0,hH⟩ := lift hp base e (fun q =>
      (forgetK q).property.trans (congrArg (f.comp (d c)) (d0 _).symm))
    let := raiseProbes.{0,u} (ClosedDisk (r+2))
    let i (s : LiftOn f p (stage A (r+3))) : C(ClosedDisk (r+2),T) :=
      ⟨fun w => forgetK.symm ⟨(w,s.map (x c w)),s.over _⟩,
        liftContinuous ((continuous_id.prodMk (s.map.continuous.comp (x c).continuous)).subtype_mk _)⟩
    refine ⟨⟨fun q => H (i t q.1,q.2),by fun_prop⟩,⟨fun q => H (i s q.1,q.2),by fun_prop⟩,
      fun w => ⟨h0 _,h0 _⟩,fun w j => ⟨hH _ _,hH _ _⟩,?_⟩
    intro w hw j
    have hw' : w.val ∈ Sphere (r+2) := by
      rw [Metric.mem_sphere,dist_zero_right]; exact hw
    have eq : i t w = i s w := forgetK.injective (Subtype.ext (Prod.ext rfl
      (h (x c w) (Or.inr (attachingMap (r+2) c.val ⟨w.val,hw'⟩).property))))
    exact congrArg (fun q => H (q,j)) eq
  choose U V init proj seam using pairwise_transport
  let := raiseProbes.{0,u} (ClosedDisk (r+2))
  let endMap (c : RelCell A (r+2)) (W : C(ClosedDisk (r+2) × I,E))
      (hw : ∀ z, p (W (z,1)) = f (d c (D (diskId _ z,1)))) :
      C(ClosedDisk (r+2),Fib p (f (d c (ctr _)))) :=
    ⟨fun z => forgetK.symm ⟨W (z,1),(hw z).trans (congrArg (f.comp (d c)) (d1 _))⟩,
      liftContinuous ((W.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)⟩
  let k c := endMap c (U c) (fun z => (proj c z 1).1)
  let l c := endMap c (V c) (fun z => (proj c z 1).2)
  have same (c) : Same (k c) (l c) := fun z hz => ve (seam c z hz 1)
  obtain ⟨v,he,hv⟩ := cochain L A b a _ (fun c => glued Q.frame (k c) (l c) (same c))
  exact ⟨v,h,he,fun c => ⟨D,U c,V c,k c,l c,same c,d0,d1,
    fun z => ⟨x c z,rfl,init c z⟩,proj c,seam c,fun _ => ⟨rfl,rfl⟩,hv c⟩⟩

open Set hiding diagonal
open P202.Topology CellularApproximation.Cylinder
open private skeletonPair from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
open private serre from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport

lemma stage_pair (A : Subcomplex X) (m : ℕ) : CWSpec.pair X (stage A m) := by
  obtain ⟨S,hS⟩ := skeletonPair X m
  unfold stage
  rw [← hS]
  apply exists_subcomplex_of_closed_cellUnion _ ((CWTopology.closed A).union (CWTopology.closed S))
  intro x hx
  obtain ⟨⟨n,c⟩,hc⟩ := HCells.selectCell x
  refine ⟨n,c,hc,?_⟩
  rcases hx with h|h
  · exact (HCells.whole A hc h).trans subset_union_left
  · exact (HCells.whole S hc h).trans subset_union_right

omit [HCG.Spec.Generated E] [HCG.Spec.Generated B] in
private lemma prism_data (A : Subcomplex X) (s t : C(X,E))
    (hs : ∀ x, p (s x) = f x) (ht : ∀ x, p (t x) = f x)
    (h : ∀ x ∈ A.carrier, s x = t x)
    (P : Set (I × X)) (hP : P = {z | z.1 ∈ ({0,1} : Set I) ∨ z.2 ∈ A.carrier}) :
    ∃ g : LiftOn (f.comp ⟨Prod.snd,continuous_snd⟩ : C(I × X,B)) p P,
      (∀ x : P, x.val.1 = 0 → g.map x = s x.val.2) ∧
      (∀ x : P, x.val.1 = 1 → g.map x = t x.val.2) ∧
      ∀ x : P, x.val.2 ∈ A.carrier → g.map x = s x.val.2 := by
  classical
  let g (x : P) := if x.val.1 = 1 then t x.val.2 else s x.val.2
  have ga (x : P) (hx : x.val.2 ∈ A.carrier) : g x = s x.val.2 := by simp [g,h _ hx]
  have g0 (x : P) (hx : x.val.1 = 0) : g x = s x.val.2 := by simp [g,hx]
  have g1 (x : P) (hx : x.val.1 = 1) : g x = t x.val.2 := by simp [g,hx]
  have cg : Continuous g := by
    let S := {x : P | x.val.1 = 0} ∪ {x : P | x.val.2 ∈ A.carrier}
    let T := {x : P | x.val.1 = 1}
    have union : S ∪ T = univ := eq_univ_of_forall fun x => by
      have hx := hP.le x.property
      rcases hx with (hz|ho)|ha
      · exact Or.inl (Or.inl hz)
      · exact Or.inr ho
      · exact Or.inl (Or.inr ha)
    have cs : IsClosed S := (isClosed_eq continuous_subtype_val.fst continuous_const).union
      ((CWTopology.closed A).preimage continuous_subtype_val.snd)
    have ct : IsClosed T := isClosed_eq continuous_subtype_val.fst continuous_const
    rw [← continuousOn_univ,← union,continuousOn_union_iff_of_isClosed cs ct]
    exact ⟨(s.continuous.comp continuous_subtype_val.snd).continuousOn.congr
      (fun x hx => hx.elim (g0 x) (ga x)),
      (t.continuous.comp continuous_subtype_val.snd).continuousOn.congr (fun x => g1 x)⟩
  refine ⟨⟨⟨g,cg⟩,?_⟩,g0,g1,ga⟩
  intro x
  change p (g x) = f x.val.2
  unfold g
  split
  · exact ht _
  · exact hs _

private lemma lower_prism (hp : IsHurewiczFibration.{u,v,u} p)
    (hc : ∀ y, ConnectedThrough (Fib p y) (r+2))
    (A : Subcomplex X) (s t : C(X,E))
    (hs : ∀ x, p (s x) = f x) (ht : ∀ x, p (t x) = f x)
    (h : ∀ x ∈ A.carrier, s x = t x) :
    ∃ H : C(↥(stage A (r+2)) × I,E), (∀ x, H (x,0) = s x.val) ∧
      (∀ x, H (x,1) = t x.val) ∧ (∀ x j, p (H (x,j)) = f x.val) ∧
      ∀ x, x.val ∈ A.carrier → ∀ j, H (x,j) = s x.val := by
  obtain ⟨cw,sk,pair⟩ := HCells.prism X
  obtain ⟨P,hP⟩ := pair A {0,1} Subset.rfl
  obtain ⟨g,g0,g1,ga⟩ := prism_data A s t hs ht h P.carrier hP
  obtain ⟨G,hG⟩ := HObCo.through hp hc g (r+3) le_rfl
  have mem (x : stage A (r+2)) (j : I) : (j,x.val) ∈ stage P (r+3) := by
    rcases x.property with ha|hx
    · exact Or.inl (hP.symm ▸ (show (j,x.val) ∈ {z : I × X | z.1 ∈ ({0,1} : Set I) ∨
        z.2 ∈ A.carrier} from Or.inr ha))
    right
    rw [← CWTopology.stages.2.2.1 (r+2),sk]
    right
    refine ⟨trivial,?_⟩
    rw [show ((↑(r+2 : ℕ) : ℤ)-1) = ↑(r+1 : ℕ) by omega,CWTopology.stages.2.2.1]
    exact hx
  let i : C(↥(stage A (r+2)) × I,↥(stage P (r+3))) :=
    ⟨fun z => ⟨(z.2,z.1.val),mem z.1 z.2⟩,
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩
  refine ⟨G.map.comp i,?_,?_,fun x j => G.over (i (x,j)),?_⟩
  · intro x
    have ex : (0,x.val) ∈ P.carrier := by rw [hP]; exact Or.inl (Or.inl rfl)
    exact (hG ⟨_,ex⟩ (i (x,0)) rfl).symm.trans (g0 _ rfl)
  · intro x
    have ex : (1,x.val) ∈ P.carrier := by rw [hP]; exact Or.inl (Or.inr rfl)
    exact (hG ⟨_,ex⟩ (i (x,1)) rfl).symm.trans (g1 _ rfl)
  · intro x hx j
    have ex : (j,x.val) ∈ P.carrier := by rw [hP]; exact Or.inr hx
    exact (hG ⟨_,ex⟩ (i (x,j)) rfl).symm.trans (ga _ hx)



private lemma deform_global (hp : IsHurewiczFibration.{u,v,u} p)
    (hc : ∀ y, ConnectedThrough (Fib p y) (r+2))
    (A : Subcomplex X) (s t : C(X,E))
    (hs : ∀ x, p (s x) = f x) (ht : ∀ x, p (t x) = f x)
    (h : ∀ x ∈ A.carrier, s x = t x) :
    ∃ H : C(X × I,E), (∀ x, H (x,0) = s x) ∧
      (∀ x ∈ stage A (r+2), H (x,1) = t x) ∧ (∀ x j, p (H (x,j)) = f x) ∧
      ∀ x ∈ A.carrier, ∀ j, H (x,j) = s x := by
  obtain ⟨K,h0,h1,hpK,hA⟩ := lower_prism hp hc A s t hs ht h
  obtain ⟨D,hD⟩ := stage_pair A (r+2)
  let i : C(D,↥(stage A (r+2))) := ⟨inclusion hD.le,continuous_inclusion _⟩
  obtain ⟨_,R,hR⟩ := cwHomotopyExtension X E D s (t.comp ⟨Subtype.val,continuous_subtype_val⟩)
    { toFun := fun z => K (i z.2,z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => h0 (i x)
      map_one_left := fun x => h1 (i x) }
  let g : C(↥(C1_6.Spec.faces D),E) :=
    ⟨fun z => R (z.val.2,z.val.1), R.continuous.comp (continuous_swap.comp continuous_subtype_val)⟩
  let base : C(X × I,B) := ⟨fun z => f z.1,by fun_prop⟩
  have hg (z : C1_6.Spec.faces D) : p (g z) = base z.val := by
    rcases z with ⟨⟨x,j⟩,hj⟩
    change p (R (j,x)) = f x
    rcases hj with hz|hx
    · change j = 0 at hz
      rw [hz,R.apply_zero,hs]
    · rw [show R (j,x) = K (i ⟨x,hx⟩,j) from hR j ⟨x,hx⟩]
      exact hpK _ _
  obtain ⟨F,hF,hpF⟩ := C1_6.relativeCWLift p (serre hp) X D base g hg
  have side (x) (hx : x ∈ stage A (r+2)) j : F (x,j) = K (⟨x,hx⟩,j) :=
    (hF ⟨(x,j),Or.inr (hD.ge hx)⟩).trans (hR j ⟨x,hD.ge hx⟩)
  exact ⟨F,fun x => (hF ⟨(x,0),Or.inl rfl⟩).trans (R.apply_zero x),
    fun x hx => (side x hx 1).trans (h1 _),fun x j => hpF (x,j),
    fun x hx j => (side x (Or.inl hx) j).trans (hA _ hx j)⟩

private lemma restrict_stage (Y : Subcomplex X) (A : Subcomplex X) (m : ℕ) :
    ∃ (_ : CWStructure Y) (D : Subcomplex Y),
      (∀ y : Y, y.val ∈ A.carrier ↔ y ∈ D.carrier) ∧
      ∀ y : Y, y.val ∈ stage A m → y ∈ stage D m := by
  obtain ⟨cw,e,he⟩ := CWTopology.induced Y
  have proj {n} (c : Y.cells n) (y : Y) (hy : y ∈ openCell Y n (e n c)) :
      y.val ∈ openCell X n c.val := by
    obtain ⟨z,rfl⟩ := hy
    exact ⟨z,(he n c _).symm⟩
  have pull : CWSpec.pair Y (Subtype.val ⁻¹' A.carrier) := by
    apply exists_subcomplex_of_closed_cellUnion _ ((CWTopology.closed A).preimage continuous_subtype_val)
    intro y hy
    obtain ⟨⟨n,c⟩,hc⟩ := HCells.selectCell y
    obtain ⟨d,rfl⟩ := (e n).surjective c
    exact ⟨n,_,hc,fun z hz => HCells.whole A (proj d y hc) hy (proj d z hz)⟩
  obtain ⟨D,hD⟩ := pull
  refine ⟨cw,D,fun y => ⟨fun h => hD.ge h,fun h => hD.le h⟩,?_⟩
  rintro y (hy|hy)
  · exact Or.inl (hD.ge hy)
  right
  simp only [skeletonLT,mem_iUnion] at hy ⊢
  obtain ⟨n,hn,c,hc⟩ := hy
  obtain ⟨⟨k,d⟩,hd⟩ := HCells.selectCell y
  obtain ⟨a,rfl⟩ := (e k).surjective d
  have eq : (⟨k,a.val⟩ : Σ j, Cell X j) = ⟨n,c⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
      (proj a y hd) hc
  have kn : k = n := congrArg Sigma.fst eq
  exact ⟨k,kn.symm ▸ hn,_,hd⟩



theorem deform (hp : IsHurewiczFibration.{u,v,u} p)
    (hc : ∀ y, ConnectedThrough (Fib p y) (r+2))
    {s t : LiftOn f p (stage A (r+3))}
    (h : ∀ x, x.val ∈ A.carrier → s.map x = t.map x) :
    ∃ s', Vertical s s' ∧ Agree s' t ∧
      ∀ (L : System f p r) (Q : Orientation (r+2)) (o : Values A b a r (r+3)),
        IsObstruction L Q s o ↔ IsObstruction L Q s' o := by
  obtain ⟨Y,hY⟩ := stage_pair A (r+3)
  obtain ⟨cw,D,hD,low⟩ := restrict_stage Y A (r+2)
  let i : C(Y,↥(stage A (r+3))) := ⟨inclusion hY.le,continuous_inclusion _⟩
  let j : C(↥(stage A (r+3)),Y) := ⟨inclusion hY.ge,continuous_inclusion _⟩
  let base : C(Y,B) := ⟨fun y => f y.val,f.continuous.comp continuous_subtype_val⟩
  obtain ⟨F,h0,h1,hpF,hA⟩ := deform_global (f := base) hp hc D (s.map.comp i)
    (t.map.comp i) (fun y => s.over _) (fun y => t.over _) (fun y hy => h _ ((hD y).mpr hy))
  let s' : LiftOn f p (stage A (r+3)) :=
    ⟨⟨fun x => F (j x,1),by fun_prop⟩,fun x => hpF (j x) 1⟩
  have hv : Vertical s s' :=
    ⟨⟨fun z => F (j z.1,z.2),by fun_prop⟩,fun x => h0 (j x),fun _ => rfl,
      fun x u => hpF (j x) u,fun x hx => hA (j x) ((hD _).mp hx)⟩
  exact ⟨s',hv,fun x hx => h1 (j x) (low _ hx),vertical_invariance hv⟩

open private liftBall from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
open private cv from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport

omit [HCG.Spec.Generated E] [HCG.Spec.Generated B] in
lemma represent_cube [ConnectedSpace X] {L : System f p r} {v : Values A b a r m}
    (hv : Equivariant L v) (c : RelCell A m)
    (y : Fib p (f (characteristic X m c.val (ctr m)))) :
    ∃ i : CubeMap (r+2) y, RepresentsAt L v c i := by
  obtain ⟨l,hl⟩ := ((HCellCover.deckOrbit b).2 m c.val).1
  obtain ⟨g,hg⟩ := HObCo.pathOfPoint _ (hl (ctr m))
  let s : Sheet b c.val := ⟨l,hl⟩
  obtain ⟨i,hi⟩ := cubeClass_surjective (L.T g a y (v c s)).toMul
  refine ⟨i,fun t k hk => ?_⟩
  obtain ⟨u,hu,_⟩ := ((HCellCover.deckOrbit b).2 m c.val).2 l t.val hl t.property
  have e : k = (pathClass u).trans g := by
    apply HCover.class_injective
    rw [← hk,← hu,hg,HCover.prependClass]
  rw [e,L.comp _ _ a a y,hv c s t u (fun z => (hu z).symm),hi,
    AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rfl

/-- Lift the contraction forward on the old filling. -/
private lemma forward (hp : IsHurewiczFibration.{u,v,u} p)
    (d : C(Disk m,B)) (s : C(Disk m,E)) (hs : ∀ z, p (s z) = d z) :
    ∃ (V : C(Disk m × I,E)) (l : C(ClosedDisk m,Fib p (d (ctr m)))),
      (∀ z, V (z,0) = s z) ∧ (∀ z j, p (V (z,j)) = d (shrink m (z,j))) ∧
      ∀ z, V (diskId m z,1) = val (l z) := by
  have h0 (z) : shrink m (z,0) = z := by ext1; simp [shrink]
  have h1 (z) : shrink m (z,1) = ctr m := by ext1; simp [shrink,HObCo.Spec.center]
  let D := d.comp (shrink m)
  obtain ⟨U,u0,up⟩ := lift hp (A := ULift.{u} ↥(Disk m))
    ⟨fun z => D (z.1.down,z.2),by fun_prop⟩
    ⟨fun z => s z.down,by fun_prop⟩ (fun z => (hs _).trans (congrArg d (h0 _).symm))
  let V : C(Disk m × I,E) := ⟨fun z => U (ULift.up z.1,z.2),by fun_prop⟩
  have pr (z j) : p (V (z,j)) = d (shrink m (z,j)) := up (ULift.up z) j
  let := raiseProbes.{0,u} ↥(Disk m)
  have top (z) : p (V (z,1)) = d (ctr m) := (pr z 1).trans (congrArg d (h1 z))
  let l : C(Disk m,Fib p (d (ctr m))) :=
    ⟨fun z => forgetK.symm ⟨_,top z⟩,
      liftContinuous ((V.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk top)⟩
  exact ⟨V,l.comp ⟨diskId m,(diskId m).continuous⟩,fun z => u0 (ULift.up z),pr,fun _ => rfl⟩

/-- Lift backwards after inserting the new class in the center fiber. The sides of the
prism are prescribed by the old filling, so the two tracks coincide there. -/
private lemma backward (hp : IsHurewiczFibration.{u,v,u} p)
    (d : C(Disk m,B)) (V : C(Disk m × I,E))
    (pr : ∀ z j, p (V (z,j)) = d (shrink m (z,j)))
    (k : C(ClosedDisk m,Fib p (d (ctr m))))
    (rim : ∀ z ∈ DiskBoundary m, V (diskId m z,1) = val (k z)) :
    ∃ U : C(Disk m × I,E), (∀ z j, p (U (z,j)) = d (shrink m (z,j))) ∧
      (∀ z j, U (boundaryInclusion m z,j) = V (boundaryInclusion m z,j)) ∧
      ∀ z, U (diskId m z,1) = val (k z) := by
  let b : C(Disk m × I,B) := ⟨fun z => d (shrink m (z.1,σ z.2)),by fun_prop⟩
  let top : C(Disk m,E) := ⟨fun z => val (k ((diskId m).symm z)),
    cv.comp (k.continuous.comp (diskId m).symm.continuous)⟩
  let side : C(↥(Sphere m) × I,E) := ⟨fun z => V (boundaryInclusion m z.1,σ z.2),
    V.continuous.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      (unitInterval.continuous_symm.comp continuous_snd))⟩
  have seam (z) : side (z,0) = top (boundaryInclusion m z) := by
    change V (_,σ 0) = _
    rw [unitInterval.symm_zero]
    apply rim ((diskId m).symm (boundaryInclusion m z))
    change ‖z.val‖ = 1
    simpa only [Metric.mem_sphere,dist_zero_right] using z.property
  have init (z) : p (top z) = b (z,0) := by
    have e : shrink m (z,σ 0) = ctr m := by ext1; simp [shrink,HObCo.Spec.center]
    exact (forgetK (k ((diskId m).symm z))).property.trans (congrArg d e.symm)
  obtain ⟨R,r0,rs,rp⟩ := liftBall (serre hp) m b top side seam init (fun z j => pr _ _)
  refine ⟨⟨fun z => R (z.1,σ z.2),by fun_prop⟩,?_,?_,?_⟩
  · intro z j
    simpa only [b,ContinuousMap.coe_mk,unitInterval.symm_symm] using rp (z,σ j)
  · intro z j
    simpa only [side,ContinuousMap.coe_mk,unitInterval.symm_symm] using rs z (σ j)
  · intro z
    change R (_,σ 1) = _
    rw [unitInterval.symm_one,r0]
    rfl

omit [HCG.Spec.Generated E] [HCG.Spec.Generated B] [CWStructure X] in
private lemma replace_interiors {U V : Set X} (D : CellAttachment U V m)
    (s : LiftOn f p V) (k : D.Index → C(Disk m,E))
    (pr : ∀ c z, p (k c z) = f (D.disk c z).val)
    (rim : ∀ c z, k c (boundaryInclusion m z) = s.map (D.disk c (boundaryInclusion m z))) :
    ∃ t : LiftOn f p V, (∀ x, x.val ∈ U → t.map x = s.map x) ∧
      ∀ c z, t.map (D.disk c z) = k c z := by
  let j (z : D.Index × OpenDisk m) := D.disk z.1 (interiorInclusion m z.2)
  let g (z : D.Index × OpenDisk m) := k z.1 (interiorInclusion m z.2)
  let t := Function.extend j g s.map
  have old (x : V) (hx : x.val ∈ U) : t x = s.map x := by
    apply Function.extend_apply'
    rintro ⟨⟨c,z⟩,rfl⟩
    exact D.interior_new c z hx
  have cell (c) (z) : t (D.disk c z) = k c z := by
    rcases HomotopyExtension.disk_point_alternative z with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact (old _ (by rw [D.boundary]; exact (D.attach c y).property)).trans (rim c y).symm
    · exact D.interior_distinct.extend_apply g s.map (c,y)
  have ct : Continuous t := by
    apply D.quotient_map.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    constructor
    · exact (s.map.continuous.comp (continuous_inclusion D.le)).congr
        (fun x => (old _ x.property).symm)
    · exact continuous_sigma fun c => (k c).continuous.congr (fun z => (cell c z).symm)
  refine ⟨⟨⟨t,ct⟩,?_⟩,old,cell⟩
  intro x
  change p (t x) = _
  by_cases h : ∃ z, j z = x
  · obtain ⟨⟨c,z⟩,rfl⟩ := h
    exact (congrArg p (cell c (interiorInclusion m z))).trans (pr c _)
  · exact (congrArg p (Function.extend_apply' g s.map x h)).trans (s.over x)

private lemma realize_cell [ConnectedSpace X] (hp : IsHurewiczFibration.{u,v,u} p)
    {L : System f p r} (Q : Orientation (r+2)) (s : LiftOn f p (stage A (r+3)))
    {v : Values A b a r (r+2)} (hv : Equivariant L v) (c : RelCell A (r+2)) :
    let d := characteristic X (r+2) c.val
    let F := Fib p (f (d (ctr _)))
    ∃ (U V : C(Disk (r+2) × I,E)) (k l : C(ClosedDisk (r+2),F)) (h : Same k l),
      (∀ z, V (z,0) = s.map ((layer A (r+2)).disk c z)) ∧
      (∀ z j, p (U (z,j)) = f (d (shrink _ (z,j)))) ∧
      (∀ z j, p (V (z,j)) = f (d (shrink _ (z,j)))) ∧
      (∀ z j, U (boundaryInclusion _ z,j) = V (boundaryInclusion _ z,j)) ∧
      (∀ z, U (diskId _ z,1) = val (k z) ∧ V (diskId _ z,1) = val (l z)) ∧
      RepresentsAt L v c (glued Q.frame k l h) := by
  let d := f.comp (characteristic X (r+2) c.val)
  obtain ⟨V,l,h0,hpV,hl⟩ := forward hp d (s.map.comp ((layer A (r+2)).disk c))
    (fun z => s.over _)
  obtain ⟨i,hi⟩ := represent_cube hv c (l (P202.Topology.DiskCollar.center _))
  let k := put Q.frame l i
  have same : Same k l := HDiffDisk.put_same Q.frame l i
  obtain ⟨U,hpU,hs,hk⟩ := backward hp d V hpV k
    (fun z hz => (hl z).trans (congrArg val (same z hz).symm))
  refine ⟨U,V,k,l,same,h0,hpU,hpV,hs,fun z => ⟨hk z,hl z⟩,?_⟩
  intro w g hw
  exact (hi w g hw).trans (congrArg Additive.ofMul (HDiffDisk.class_put Q.frame l i).symm)

theorem realize [ConnectedSpace X] (hp : IsHurewiczFibration.{u,v,u} p)
    {L : System f p r} (Q : Orientation (r+2)) (s : LiftOn f p (stage A (r+3)))
    {v : Values A b a r (r+2)} (hv : Equivariant L v) :
    ∃ t, Difference L Q t s v := by
  choose U V k l h init prU prV seam top rep using realize_cell hp Q s hv
  let a (c : RelCell A (r+2)) : C(Disk (r+2),E) := ⟨fun z => U c (z,0),by fun_prop⟩
  have start (z) : shrink (r+2) (z,0) = z := by ext1; simp [shrink]
  have finish (z) : shrink (r+2) (z,1) = ctr _ := by ext1; simp [shrink,HObCo.Spec.center]
  obtain ⟨t,old,new⟩ := replace_interiors (layer A (r+2)) s a
    (fun c z => (prU c z 0).trans (congrArg (f.comp (characteristic X _ c.val)) (start z)))
    (fun c z => (seam c z 0).trans (init c _))
  refine ⟨t,old,hv,fun c => ⟨shrink _,⟨fun z => U c (diskId _ z.1,z.2),by fun_prop⟩,
    ⟨fun z => V c (diskId _ z.1,z.2),by fun_prop⟩,k c,l c,h c,start,finish,
    fun z => ⟨(layer A (r+2)).disk c (diskId _ z),rfl,(new c _).symm,init c _⟩,
    fun z j => ⟨prU c _ j,prV c _ j⟩,?_,top c,rep c⟩⟩
  intro z hz j
  have hz' : z.val ∈ Sphere (r+2) := by rw [Metric.mem_sphere,dist_zero_right]; exact hz
  exact seam c ⟨z.val,hz'⟩ j

open JointTopology.Incidence

private lemma dimension_at {x : X} (hx : x ∈ stage A m)
    {k : ℕ} {c : Cell X k} (h : x ∈ openCell X k c) : c ∈ A.cells k ∨ k < m := by
  rcases hx with ha|hx
  · exact Or.inl (HomotopyExtension.selected_of_openCell_mem A c h ha)
  simp only [skeletonLT,mem_iUnion] at hx
  obtain ⟨j,hj,d,hd⟩ := hx
  have eq : (⟨k,c⟩ : Σ i, Cell X i) = ⟨j,d⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x h hd
  have kj : k = j := congrArg Sigma.fst eq
  exact Or.inr (kj.symm ▸ hj)

private lemma induced_layer (A : Subcomplex X) (m : ℕ) (Y : Subcomplex X)
    (hy : Y.carrier = stage A (m+1)) :
    ∃ (_ : CWStructure Y) (S : Subcomplex Y),
      (∀ y : Y, y ∈ S.carrier ↔ y.val ∈ stage A m) ∧
      (∀ k, ∀ c : Cell Y k, c ∉ S.cells k → k = m) ∧
      ∀ c : Cell Y m, c ∉ S.cells m → ∃ e : RelCell A m, ∀ z,
        (characteristic Y m c z).val = characteristic X m e.val z := by
  obtain ⟨cw,e,he⟩ := CWTopology.induced Y
  have proj {n} (c : Y.cells n) (y : Y) (h : y ∈ openCell Y n (e n c)) :
      y.val ∈ openCell X n c.val := by
    obtain ⟨z,rfl⟩ := h
    exact ⟨z,(he n c _).symm⟩
  obtain ⟨W,hW⟩ := stage_pair A m
  have pair : CWSpec.pair Y (Subtype.val ⁻¹' W.carrier) := by
    apply exists_subcomplex_of_closed_cellUnion _ ((CWTopology.closed W).preimage continuous_subtype_val)
    intro y h
    obtain ⟨⟨n,c⟩,hc⟩ := HCells.selectCell y
    obtain ⟨d,rfl⟩ := (e n).surjective c
    exact ⟨n,_,hc,fun z hz => HCells.whole W (proj d y hc) h (proj d z hz)⟩
  obtain ⟨S,hS⟩ := pair
  have mem (y : Y) : y ∈ S.carrier ↔ y.val ∈ stage A m := by
    rw [hS,hW]; rfl
  have dim (k) (c : Y.cells k) (hn : e k c ∉ S.cells k) : c.val ∉ A.cells k ∧ k = m := by
    let z : OpenDisk k := ⟨0,Metric.mem_ball_self one_pos⟩
    let y := interiorMap Y k (e k c) z
    have hc : y ∈ openCell Y k (e k c) := ⟨z,rfl⟩
    have out : y.val ∉ stage A m := fun h =>
      hn (HomotopyExtension.selected_of_openCell_mem S _ hc ((mem y).mpr h))
    have notA : c.val ∉ A.cells k := fun ha =>
      out (Or.inl (mem_iUnion₂.mpr ⟨k,⟨c.val,ha⟩,proj c y hc⟩))
    have lt := (dimension_at (hy.le y.property) (proj c y hc)).resolve_left notA
    have ge : ¬ k < m := fun h => out (Or.inr
      (mem_iUnion.mpr ⟨k,mem_iUnion₂.mpr ⟨h,c.val,proj c y hc⟩⟩))
    exact ⟨notA,by omega⟩
  refine ⟨cw,S,mem,?_,?_⟩
  · intro k c
    obtain ⟨d,rfl⟩ := (e k).surjective c
    exact fun h => (dim k d h).2
  · intro c
    obtain ⟨d,rfl⟩ := (e m).surjective c
    exact fun h => ⟨⟨d.val,(dim m d h).1⟩,he m d⟩

theorem lifted_normalization [ConnectedSpace X]
    (hm : 1 ≤ m) (c : RelCell A (m+1)) (l : Sheet b c.val) :
    ∃ (G : C(↥(Sphere (m+1)) × I,HCover.Spec.Total b)) (n : ℕ)
      (D : Family (spherePair m) m n)
      (e : Fin n → RelCell A m) (h : ∀ i, Sheet b (e i).val),
      (∀ z, G (z,0) = l.val (boundaryInclusion _ z)) ∧
      (∀ z, endpoint ⊥ (G z) ∈ stage A (m+1)) ∧
      (∀ z ∈ D.rest, endpoint ⊥ (G (z,1)) ∈ stage A m) ∧
      (∀ i z, G (D.param i z,1) = (h i).val z) := by
  obtain ⟨Y,hy⟩ := stage_pair A (m+1)
  obtain ⟨cw,S,mem,dim,chart⟩ := induced_layer A m Y hy
  let j : C(↥(Sphere (m+1)),Y) := ⟨fun z =>
    ⟨boundaryMap X _ c.val z,hy.ge (Or.inr (attachingMap _ c.val z).property)⟩,
    (continuous_subtype_val.comp (attachingMap _ c.val).continuous).subtype_mk _⟩
  obtain ⟨K,n,D,d,_,start,_,rest,cells,_⟩ := degreeDisks.{w,0} m hm Y S dim (spherePair m)
    (Or.inl rfl) j (fun _ h => False.elim h)
  choose e eq using fun i => chart (d i) (cells i).1
  let k : C(↥(Sphere (m+1)) × I,X) := ⟨fun z => (K z).val,continuous_subtype_val.comp K.continuous⟩
  let g : C(↥(Sphere (m+1)),HCover.Spec.Total b) :=
    ⟨fun z => l.val (boundaryInclusion _ z),l.val.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  obtain ⟨G,⟨proj,init⟩,_⟩ := HCover.homotopyLifting (HCover.Spec.Total b) X
    ↥(Sphere (m+1)) (endpoint ⊥) (HCellCover.deckOrbit b).1 k g
    (fun z => (l.property _).trans (congrArg Subtype.val (start z)).symm)
  have cell (i z) : endpoint ⊥ (G (D.param i z,1)) = characteristic X m (e i).val z :=
    (proj _).trans ((congrArg Subtype.val ((cells i).2.2 z)).trans (eq i z))
  let h (i) : Sheet b (e i).val :=
    ⟨⟨fun z => G (D.param i z,1),G.continuous.comp ((D.param i).continuous.prodMk continuous_const)⟩,
      cell i⟩
  refine ⟨G,n,D,e,h,init,?_,?_,fun _ _ => rfl⟩
  · intro z
    rw [proj]; exact hy.le (K z).property
  · intro z hz
    rw [proj]; exact (mem _).mp (rest z hz)

section Signs
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.SpheresDisks (diskPair)
open P202Specs.CellularChains (referenceDiskPair referenceDiskHomeomorph)
open P202Specs.SingularChains (ordinaryFunctor)
set_option maxHeartbeats 600000

def marked (Q : Orientation m) : Pair.{0} := ⟨(spherePair m).space,{Q.pole}⟩

lemma collapse_pre (Q : Orientation m) (z : Disk m) :
    collapse Q z = Q.pole ↔ ‖z.val‖ = 1 := by
  change Q.q (Q.frame.d.symm ((diskId _).symm z)) = Q.pole ↔ _
  rw [Q.boundary,Q.frame.bd,Q.frame.d.apply_symm_apply]
  rfl

def collapseMap (Q : Orientation m) : diskPair m ⟶ marked Q :=
  ⟨TopCat.ofHom (collapse Q),fun z h => (collapse_pre Q z).mpr h⟩

def marking (Q : Orientation m) : spherePair m ⟶ marked Q :=
  ⟨𝟙 _,fun _ h => False.elim h⟩

lemma collapse_iso (Q : Orientation (r+2)) : IsIso ((H (r+2)).map (collapseMap Q)) := by
  let e := P202.GoodPairQuotient.pairIsoOfHomeomorph (referenceDiskPair.{0} (r+2))
    (diskPair (r+2)) (referenceDiskHomeomorph _) (fun _ => Iff.rfl)
  let F := e.hom ≫ collapseMap Q
  have iso : IsIso ((H (r+2)).map F) := by
    apply HDiskClass.collapseIso (n := r+1) Q.pole F
    · intro y
      obtain ⟨x,rfl⟩ := Q.quotient.surjective y
      refine ⟨ULift.up (diskId _ (Q.frame.d x)),?_⟩
      exact congrArg Q.q (Q.frame.d.symm_apply_apply x)
    · intro z
      exact collapse_pre Q z.down
    · intro x z h
      rcases Q.injective _ _ (show Q.q (Q.frame.d.symm ((diskId _).symm x.down)) =
        Q.q (Q.frame.d.symm ((diskId _).symm z.down)) from h) with eq|eq
      · exact Or.inl (ULift.ext ((diskId _).symm.injective (Q.frame.d.symm.injective eq)))
      · exact Or.inr eq
  unfold F at iso
  rw [Functor.map_comp] at iso
  exact IsIso.of_isIso_comp_left ((H (r+2)).map e.hom) _

lemma marking_iso (Q : Orientation (r+2)) : IsIso ((H (r+2)).map (marking Q)) := by
  let F := ordinaryFunctor.{0,0,0} ℤ ℤ
  let S := spherePair (r+2)
  let : IsEmpty S.sub := ⟨fun z => z.property⟩
  let : Unique (marked Q).sub :=
    ⟨⟨⟨Q.pole,rfl⟩⟩,fun z => Subtype.ext z.property⟩
  have : IsIso (projection F S) := P202.Homology.emptySubspace_projection_isIso ℤ ℤ _
  let a := homologyMap (projection F S) ((r+2 : ℕ) : ℤ)
  have ha : IsIso a := by unfold a; infer_instance
  have h : IsIso (a ≫ (H (r+2)).map (marking Q)) := by
    change IsIso (homologyMap (projection F S) _ ≫ homologyMap (relativeMap F (marking Q)) _)
    rw [← HomologicalComplex.homologyMap_comp,projection_map]
    change IsIso (homologyMap (F.map (𝟙 _) ≫ projection F (marked Q)) ((r+2 : ℕ) : ℤ))
    rw [F.map_id,Category.id_comp]
    exact JointTopology.Incidence.Local.projection_iso _ (by omega)
  exact IsIso.of_isIso_comp_left a _

/-- Orient the relative disk by the quotient used for the two homotopy classes. -/
def orientedVolume (Q : Orientation (r+2)) :
    (H (r+2)).obj (spherePair (r+2)) ≃ₗ[ℤ] (H (r+2)).obj (diskPair (r+2)) :=
  letI := collapse_iso Q
  letI := marking_iso Q
  (asIso ((H _).map (marking Q))).toLinearEquiv.trans
    (asIso ((H _).map (collapseMap Q))).toLinearEquiv.symm

def liftedVolume (Q : Orientation (r+2)) :
    (H.{u} (r+2)).obj (upPair (spherePair (r+2))) ≃ₗ[ℤ]
      (H (r+2)).obj (referenceDiskPair (r+2)) :=
  (Raise.equiv _ _).symm.trans ((orientedVolume Q).trans (Raise.equiv _ _))

lemma lifted_collapse (Q : Orientation (r+2))
    (z : (H.{u} (r+2)).obj (upPair (spherePair (r+2)))) :
    (H (r+2)).map (Raise.liftMap (collapseMap Q)) (liftedVolume Q z) =
      (H (r+2)).map (Raise.liftMap (marking Q)) z := by
  obtain ⟨x,rfl⟩ := (Raise.equiv.{u} (spherePair (r+2)) (r+2)).surjective z
  have h : (H (r+2)).map (collapseMap Q) (orientedVolume Q x) =
      (H (r+2)).map (marking Q) x := by
    let := collapse_iso Q
    exact (asIso ((H _).map (collapseMap Q))).toLinearEquiv.apply_symm_apply _
  unfold liftedVolume
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply]
  exact (Raise.natural (collapseMap Q) _ _).symm.trans
    ((congrArg (Raise.equiv _ _) h).trans (Raise.natural (marking Q) _ _))

private lemma lift_signed (Q : Orientation (r+2)) {n}
    (D : Family (spherePair (r+2)) (r+2) n) (w : Fin n → ℤ)
    (hs : ∀ x, (H (r+2)).map D.inc x =
      ∑ i, w i • (H (r+2)).map (D.piece i) (orientedVolume Q x)) :
    Oriented.{v} D w (liftedVolume Q) := by
    let S := spherePair (r+2)
    let m := r+2
    refine ⟨fun _ h => D.sub h,D.bd,?_⟩
    intro z
    obtain ⟨x,rfl⟩ := (Raise.equiv.{v} S m).surjective z
    change (H m).map (Raise.liftMap D.inc) (Raise.equiv S m x) =
      ∑ i, w i • (H m).map (Raise.liftMap (D.piece i)) (liftedVolume Q (Raise.equiv S m x))
    have e : liftedVolume.{v} Q (Raise.equiv S m x) =
        Raise.equiv (diskPair m) m (orientedVolume Q x) := by simp [liftedVolume,S,m]; rfl
    rw [e,← Raise.natural,hs]
    simp only [map_sum,map_zsmul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun y => w i • y) (Raise.natural.{v} (D.piece i) m (orientedVolume Q x))

lemma prescribed_signs (Q : Orientation (r+2)) {n}
    (D : Family (spherePair (r+2)) (r+2) n) :
    ∃ s : Fin n → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧
      Signs Q D s ∧ Oriented.{u} D s (liftedVolume Q) := by
  let S := spherePair (r+2)
  let m := r+2
  have hm : 1 ≤ r+2 := by omega
  let : T2Space S.space := inferInstanceAs (T2Space ↥(Sphere (r+3)))
  obtain ⟨s,o,unit,sum⟩ := D.signed_sum hm (Or.inl rfl)
  obtain ⟨a⟩ := Family.rank_source (P := S) hm (Or.inl rfl)
  obtain ⟨t,ht,flip⟩ := Family.sign_change a o (orientedVolume Q)
  let w i := s i * t
  have val (i) : w i = 1 ∨ w i = -1 := by
    unfold w
    rcases unit i with h|h <;> rcases ht with e|e <;> simp [h,e]
  have hs (x) : (H (r+2)).map D.inc x =
      ∑ i, w i • (H (r+2)).map (D.piece i) (orientedVolume Q x) := by
    rw [sum,flip]
    simp only [w,map_zsmul,mul_smul]; rfl
  refine ⟨w,val,⟨liftedVolume Q,?_,fun x h => (collapse_pre Q x).mpr h,?_⟩,?_⟩
  · exact lift_signed Q D w hs
  · intro z
    let down : upPair.{0} (marked Q) ⟶ marked Q :=
      ⟨TopCat.ofHom ⟨ULift.down,continuous_uliftDown⟩,fun _ h => h⟩
    have eq := congrArg ((H (r+2)).map down) (lifted_collapse Q z)
    rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,← Functor.map_comp] at eq
    exact eq
  · exact lift_signed Q D w hs
end Signs

section Motion
set_option maxHeartbeats 450000
open P202.Topology.DiskCollar
variable {Z : Type u} [TopologicalSpace Z]

/-- Simultaneously put a collar on both disks. At each intermediate time
their new boundaries both follow the old negative disk. -/
private lemma normalize_motion (k l : C(ClosedDisk m,Z)) (h : Same k l) :
    ∃ U : C(ClosedDisk m × I,Z), (∀ z, U (z,0) = k z) ∧
      (∀ z, U (z,1) = normalize k l h z) ∧
      ∀ z ∈ DiskBoundary m, ∀ j, U (z,j) = l (ray (1-j.val) z) := by
  let a (z : ClosedDisk m × I) := 1 + z.2.val
  let r (z : ClosedDisk m × I) := a z * ‖z.1.val‖
  let U (z : ClosedDisk m × I) :=
    if r z ≤ 1 then k (dilate (a z) z.1) else l (ray (2-r z) z.1)
  have ca : Continuous a := by unfold a; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  have cu : Continuous U := by
    unfold U
    refine Continuous.if_le ?_ ?_ cr continuous_const ?_
    · exact k.continuous.comp ((continuous_dilate (n := m)).comp (f := fun z => (a z,z.1)) (ca.prodMk continuous_fst))
    · exact l.continuous.comp ((continuous_ray (n := m)).comp (f := fun z => (2-r z,z.1)) (((continuous_const (y := (2:ℝ))).sub cr).prodMk continuous_fst))
    intro z hz
    have a0 : 0 < a z := by unfold a; linarith [z.2.property.1]
    have a2 : a z ≤ 2 := by unfold a; linarith [z.2.property.2]
    change a z * ‖z.1.val‖ = 1 at hz
    have hn : 1 / 4 ≤ ‖z.1.val‖ := by nlinarith [norm_nonneg z.1.val]
    have eq : (2-r z) / ‖z.1.val‖ = a z :=
      (div_eq_iff (by linarith : ‖z.1.val‖ ≠ 0)).mpr (by unfold r; linarith)
    change k (dilate (a z) z.1) = l (ray (2-r z) z.1)
    rw [ray_eq_dilate _ _ hn,eq]
    exact h _ (dilate_boundary a0.le hz)
  refine ⟨⟨U,cu⟩,?_,?_,?_⟩
  · intro z
    simp [U,r,a,z.property]
  · intro z
    change U (z,1) = _
    have e : a (z,1) = 2 := by norm_num [a]
    simp only [U,r,e,P202.Topology.DiskCollar.normalize,ContinuousMap.coe_mk]
    split <;> split <;> first | rfl | linarith
  · intro z hz j
    change ‖z.val‖ = 1 at hz
    change U (z,j) = _
    by_cases hj : j = 0
    · subst j
      have hb : z ∈ DiskBoundary m := hz
      simp [U,r,a,hz,h z hb,ray_boundary hb]
    · have pos : 0 < j.val := lt_of_le_of_ne j.property.1 (fun e => hj (Subtype.ext e.symm))
      have gt : 1 < r (z,j) := by simp [r,a,hz,pos]
      have eq : 2-r (z,j) = 1-j.val := by simp [r,a,hz]; ring
      simp only [U,ite_eq_right gt.not_ge,eq]

end Motion
section HomologyMotion
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open JointTopology.Incidence.Splitting
set_option maxHeartbeats 400000

private lemma motion_cycle {P : Pair.{u}} {Y : TopCat.{u}} {j : ℤ}
    (x : Splitting.C P.space j) (hx : ∃ b, Splitting.bd P.space j x = Splitting.inc P _ b)
    (U V : C(P.space × I,Y)) (h : ∀ a : P.sub, ∀ t, U (a.val,t) = V (a.val,t))
    (y : (Splitting.K.obj Y).cycles j)
    (hy : (Splitting.K.obj Y).iCycles j y =
      (Splitting.K.map (TopCat.ofHom ⟨fun z => U (z,0),by fun_prop⟩)).f j x -
      (Splitting.K.map (TopCat.ofHom ⟨fun z => V (z,0),by fun_prop⟩)).f j x) :
    ∃ y' : (Splitting.K.obj Y).cycles j, (Splitting.K.obj Y).homologyπ j y = (Splitting.K.obj Y).homologyπ j y' ∧
      (Splitting.K.obj Y).iCycles j y' =
      (Splitting.K.map (TopCat.ofHom ⟨fun z => U (z,1),by fun_prop⟩)).f j x -
      (Splitting.K.map (TopCat.ofHom ⟨fun z => V (z,1),by fun_prop⟩)).f j x := by
  let Z := TopCat.of C(I,Y)
  let f : P.space ⟶ Z := TopCat.ofHom U.curry
  let g : P.space ⟶ Z := TopCat.ofHom V.curry
  have he : P.inclusion ≫ f = P.inclusion ≫ g := by
    ext a t
    exact h a t
  obtain ⟨b,hb⟩ := hx
  have closed : Splitting.bd Z j ((Splitting.K.map f).f j x - (Splitting.K.map g).f j x) = 0 := by
    rw [map_sub,Splitting.natural,Splitting.natural,hb,Splitting.vanish f g he b,sub_self]
  obtain ⟨a,ha⟩ := Splitting.cycle _ closed
  let e (t : I) : Z ⟶ Y := TopCat.ofHom ⟨fun z => z t,continuous_eval_const t⟩
  let v (t : I) := cyclesMap (Splitting.K.map (e t)) j a
  have ev (t) : (Splitting.K.obj Y).iCycles j (v t) =
      (Splitting.K.map (f ≫ e t)).f j x - (Splitting.K.map (g ≫ e t)).f j x := by
    unfold v
    rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,ha,map_sub,
      Splitting.K.map_comp,Splitting.K.map_comp,HomologicalComplex.comp_f,HomologicalComplex.comp_f]
    rfl
  have eq : y = v 0 := by
    apply (ModuleCat.mono_iff_injective ((Splitting.K.obj Y).iCycles j)).mp inferInstance
    exact hy.trans (ev 0).symm
  refine ⟨v 1,?_,ev 1⟩
  have H : (e 0).hom.Homotopy (e 1).hom :=
    { toFun := fun z => z.2 z.1
      continuous_toFun := continuous_eval.comp continuous_swap
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  have eh := (P202.PrismHomotopy.homology ℤ ℤ (f := e 0) (g := e 1) H j).1
  rw [eq]
  unfold v
  rw [← ModuleCat.comp_apply,← homologyπ_naturality,← ModuleCat.comp_apply (cyclesMap _ _),
    ← homologyπ_naturality]
  exact congrArg (fun t => ((Splitting.K.obj Z).homologyπ j ≫ t) a) eh

end HomologyMotion
section Projection
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open JointTopology.Incidence.Splitting
set_option maxHeartbeats 300000

lemma projected_rep {P : Pair.{u}} {j : ℤ} (z : (ordinary ℤ ℤ P).homology j)
    (a : (Splitting.K.obj P.space).cycles j)
    (h : Represents P j ((Splitting.K.obj P.space).iCycles j a) z) :
    homologyMap (projection Splitting.K P) j ((Splitting.K.obj P.space).homologyπ j a) = z := by
  obtain ⟨b,hb,hz⟩ := h
  have eq : cyclesMap (projection Splitting.K P) j a = b := by
    apply (ModuleCat.mono_iff_injective ((ordinary ℤ ℤ P).iCycles j)).mp inferInstance
    rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply,hb]
  rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply,eq,hz]

lemma project_difference {P Q : Pair.{u}} {j : ℤ} {x : Splitting.C P.space j}
    {z : relativeHomology ℤ ℤ P j} (hx : Represents P j x z)
    (f g : P ⟶ Q) (a : (Splitting.K.obj Q.space).cycles j)
    (ha : (Splitting.K.obj Q.space).iCycles j a =
      (Splitting.K.map f.map).f j x - (Splitting.K.map g.map).f j x) :
    homologyMap (projection Splitting.K Q) j ((Splitting.K.obj Q.space).homologyπ j a) =
      homologyMap (relativeMap Splitting.K f) j z - homologyMap (relativeMap Splitting.K g) j z := by
  apply projected_rep
  obtain ⟨b,hb,eb⟩ := hx.push f
  obtain ⟨c,hc,ec⟩ := hx.push g
  refine ⟨b-c,?_,?_⟩
  · rw [ha,map_sub,hb,hc,map_sub]
  · rw [map_sub,eb,ec]
end Projection

section DiskCycle
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.RelativeFundamentalClass (boundaryPair)
open P202.Topology.DiskCollar
open JointTopology.Incidence.Splitting
set_option maxHeartbeats 220000
variable {Y : Type u} [TopologicalSpace Y]

abbrev sphereSpace (m : ℕ) := (upPair.{u} (spherePair m)).space

def onSphere (g : C(↥(Sphere (m+1)),Y)) : sphereSpace.{u} m ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun z => g z.down,g.continuous.comp continuous_uliftDown⟩

def onDisk (k : C(ClosedDisk m,Y)) : (Splitting.disk.{u} m).space ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun z => k ((diskId m).symm z.down),
    k.continuous.comp ((diskId m).symm.continuous.comp continuous_uliftDown)⟩

def normalPair (k l : C(ClosedDisk m,Y)) (h : Same k l) :
    Splitting.disk.{u} m ⟶ boundaryPair Y {l (DiskCollar.center m)} :=
  ⟨onDisk (DiskCollar.normalize k l h),fun _ hz => normalize_boundary k l h hz⟩

lemma disk_motion (k l : C(ClosedDisk m,Y)) (h : Same k l) :
    let P := Splitting.disk.{u} m
    ∃ U V : C(P.space × I,Y),
      (∀ z, U (z,0) = onDisk k z) ∧ (∀ z, V (z,0) = onDisk l z) ∧
      (∀ z, U (z,1) = (normalPair k l h).map z) ∧
      (∀ z, V (z,1) = (normalPair l l (fun _ _ => rfl)).map z) ∧
      ∀ z : P.sub, ∀ t, U (z.val,t) = V (z.val,t) := by
  obtain ⟨U,u0,u1,ub⟩ := normalize_motion k l h
  obtain ⟨V,v0,v1,vb⟩ := normalize_motion l l (fun _ _ => rfl)
  let d : C((Splitting.disk.{u} m).space,ClosedDisk m) :=
    ⟨fun z => (diskId m).symm z.down,(diskId m).symm.continuous.comp continuous_uliftDown⟩
  let J : C((Splitting.disk.{u} m).space × I,ClosedDisk m × I) :=
    ⟨fun z => (d z.1,z.2),(d.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨U.comp J,V.comp J,?_,?_,?_,?_,?_⟩
  · intro z; exact u0 (d z)
  · intro z; exact v0 (d z)
  · intro z; exact u1 (d z)
  · intro z; exact v1 (d z)
  · intro z t
    have hz : d z.val ∈ DiskBoundary m := z.property
    exact (ub _ hz t).trans (vb _ hz t).symm

lemma normalized_difference (k l : C(ClosedDisk m,Y)) (h : Same k l)
    {x : Splitting.C (Splitting.disk.{u} m).space m}
    {z : (H.{u} m).obj (Splitting.disk m)} (hx : Represents (Splitting.disk m) m x z)
    (a : (Splitting.K.obj (TopCat.of Y)).cycles m)
    (ha : (Splitting.K.obj (TopCat.of Y)).iCycles m a =
      (Splitting.K.map (onDisk k)).f m x - (Splitting.K.map (onDisk l)).f m x) :
    homologyMap (projection Splitting.K (boundaryPair Y {l (DiskCollar.center _)})) m
      ((Splitting.K.obj (TopCat.of Y)).homologyπ m a) =
      (H m).map (normalPair k l h) z - (H m).map (normalPair l l (fun _ _ => rfl)) z := by
  obtain ⟨U,V,u0,v0,u1,v1,side⟩ := disk_motion k l h
  let ev (W : C((Splitting.disk.{u} m).space × I,Y)) (t : I) :
      (Splitting.disk.{u} m).space ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨fun z => W (z,t),by fun_prop⟩
  have eu : ev U 0 = onDisk k := by ext z; exact u0 z
  have ev0 : ev V 0 = onDisk l := by ext z; exact v0 z
  have eu1 : ev U 1 = (normalPair k l h).map := by ext z; exact u1 z
  have ev1 : ev V 1 = (normalPair l l (fun _ _ => rfl)).map := by ext z; exact v1 z
  rw [← eu,← ev0] at ha
  obtain ⟨b,e,hb⟩ := motion_cycle (P := Splitting.disk m) (Y := TopCat.of Y)
    x hx.boundary U V side a ha
  rw [e]
  refine project_difference hx (normalPair k l h) (normalPair l l (fun _ _ => rfl)) b ?_
  rw [← eu1,← ev1]
  exact hb

lemma normalized_sphere (Q : Orientation (r+2))
    (k l : C(ClosedDisk (r+2),Y)) (h : Same k l)
    (g : PointedMap _ Y Q.pole (l (DiskCollar.center _)))
    (hg : (glued Q.frame k l h).val = g.map.comp Q.q)
    (z : (Splitting.K.obj (sphereSpace.{u} (r+2))).homology (r+2 : ℕ)) :
    (H (r+2)).map (normalPair k l h)
      (liftedVolume Q (homologyMap (projection Splitting.K (upPair (spherePair (r+2)))) (r+2 : ℕ) z)) =
    homologyMap (projection Splitting.K (boundaryPair Y {l (DiskCollar.center _)})) (r+2 : ℕ)
      (homologyMap (Splitting.K.map (onSphere g.map)) (r+2 : ℕ) z) := by
  let B := boundaryPair Y {l (DiskCollar.center _)}
  let G : upPair.{u} (marked Q) ⟶ B :=
    ⟨onSphere g.map,fun x hx => (congrArg g.map (show x.down = Q.pole from hx)).trans g.point⟩
  have factor : normalPair k l h = Raise.liftMap (collapseMap Q) ≫ G := by
    apply PairMap.ext
    ext z
    let w := (diskId _).symm z.down
    have e := DFunLike.congr_fun hg (Q.frame.d.symm w)
    change DiskCollar.normalize k l h (Q.frame.d (Q.frame.d.symm w)) = _ at e
    rw [Q.frame.d.apply_symm_apply] at e
    exact e
  rw [factor,Functor.map_comp,ModuleCat.comp_apply]
  erw [lifted_collapse Q,
    ← ModuleCat.comp_apply,← Functor.map_comp]
  let G' : upPair.{u} (spherePair (r+2)) ⟶ B := Raise.liftMap (marking Q) ≫ G
  let j : ℤ := (r+2 : ℕ)
  change homologyMap (relativeMap Splitting.K G') j
    (homologyMap (projection Splitting.K (upPair (spherePair (r+2)))) j z) =
    homologyMap (projection Splitting.K B) j (homologyMap (Splitting.K.map G'.map) j z)
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,
    ← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,projection_map]

end DiskCycle

section Evaluation
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.RelativeFundamentalClass (boundaryPair)
open JointTopology.Incidence.Splitting
open private diagonal from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HDiffDisk
set_option maxHeartbeats 400000

abbrev AbsH (Z : TopCat.{u}) (m : ℕ) := (Splitting.K.obj Z).homology (m : ℤ)

def Evaluates (Q : Orientation (r+2)) (F : HDiskClass.Spec.Absolute.{u})
    (z : AbsH (sphereSpace.{u} (r+2)) (r+2)) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (y : Y) (g : PointedMap _ Y Q.pole y)
    (i : CubeMap (r+2) y), i.val = g.map.comp Q.q →
    F r Y y (cubeClass i) = homologyMap (Splitting.K.map (onSphere g.map)) ((r+2 : ℕ) : ℤ) z

lemma evaluates_exists (Q : Orientation (r+2)) (F : HDiskClass.Spec.Absolute.{u})
    (hf : HDiskClass.Spec.sphereFormula F) : ∃ z, Evaluates Q F z := by
  let q : CubeMap (r+2) Q.pole := ⟨Q.q,fun z hz => (Q.boundary z).mpr hz⟩
  obtain ⟨e,he⟩ := hf r Q.pole q Q.quotient Q.boundary Q.injective
  exact ⟨e.symm 1,he⟩

variable {Y : Type u} [TopologicalSpace Y] {Q : Orientation (r+2)}
  {F : HDiskClass.Spec.Absolute.{u}} {z : AbsH (sphereSpace.{u} (r+2)) (r+2)}

lemma normalized_eval (he : Evaluates Q F z)
    (k l : C(ClosedDisk (r+2),Y)) (h : Same k l) :
    (H (r+2)).map (normalPair k l h)
      (liftedVolume Q (homologyMap (projection Splitting.K (upPair (spherePair (r+2)))) (r+2 : ℕ) z)) =
    homologyMap (projection Splitting.K (boundaryPair Y {l (DiskCollar.center _)})) (r+2 : ℕ)
      (F r Y _ (cubeClass (glued Q.frame k l h))) := by
  obtain ⟨G,hG,surj,_⟩ := HCubeSphere.descent (r+1) Q.pole Q.q Q.quotient Q.boundary Q.injective
    Y (l (DiskCollar.center _))
  obtain ⟨g,hg⟩ := surj (glued Q.frame k l h)
  have hu := (congrArg Subtype.val hg).symm.trans (hG g)
  rw [he _ _ g _ hu]
  exact normalized_sphere Q k l h g hu z

lemma glued_eval (he : Evaluates Q F z) {R : HDiskClass.Spec.Family.{u}}
    (hs : HDiskClass.Spec.specializes R F)
    (k l : C(ClosedDisk (r+2),Y)) (h : Same k l)
    {x : Splitting.C (Splitting.disk.{u} (r+2)).space (r+2 : ℕ)}
    (hx : Represents (Splitting.disk (r+2)) (r+2 : ℕ) x
      (liftedVolume Q (homologyMap (projection Splitting.K (upPair (spherePair (r+2)))) (r+2 : ℕ) z)))
    (a : (Splitting.K.obj (TopCat.of Y)).cycles (r+2 : ℕ))
    (ha : (Splitting.K.obj (TopCat.of Y)).iCycles (r+2 : ℕ) a =
      (Splitting.K.map (onDisk k)).f (r+2 : ℕ) x - (Splitting.K.map (onDisk l)).f (r+2 : ℕ) x) :
    (Splitting.K.obj (TopCat.of Y)).homologyπ (r+2 : ℕ) a =
      F r Y _ (cubeClass (glued Q.frame k l h)) := by
  obtain ⟨iso,add,_⟩ := hs r Y (l (DiskCollar.center _))
  have zero := add 1 1
  rw [one_mul] at zero
  have hz := add_left_cancel (zero.symm.trans (add_zero _).symm)
  have eq := normalized_difference k l h hx a ha
  rw [normalized_eval he,normalized_eval he,diagonal,hz,map_zero,sub_zero] at eq
  exact (asIso (homologyMap (projection Splitting.K (boundaryPair Y {l (DiskCollar.center _)})) (r+2 : ℕ))).toLinearEquiv.injective eq
end Evaluation
section Sum
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open JointTopology.Incidence.Splitting
set_option maxHeartbeats 400000
variable {Y : Type u} [TopologicalSpace Y] {Q : Orientation (r+2)}
  {F : HDiskClass.Spec.Absolute.{u}} {z : AbsH (sphereSpace.{u} (r+2)) (r+2)}

def piece (D : Family (spherePair m) m n) (i : Fin n) (k : C(↥(Sphere (m+1)),Y)) :
    C(ClosedDisk m,Y) :=
  (k.comp (D.param i)).comp ⟨diskId _,(diskId _).continuous⟩

lemma signed_glue (he : Evaluates Q F z) {R : HDiskClass.Spec.Family.{u}}
    (hs : HDiskClass.Spec.specializes R F)
    (D : Family (spherePair (r+2)) (r+2) n) (s : Fin n → ℤ)
    (ho : Oriented.{u} D s (liftedVolume Q))
    (k l : C(↥(Sphere (r+3)),Y)) (h : ∀ x ∈ D.rest, k x = l x) :
    ∃ same : ∀ i, Same (piece D i k) (piece D i l),
      homologyMap (Splitting.K.map (onSphere k)) (r+2 : ℕ) z -
        homologyMap (Splitting.K.map (onSphere l)) (r+2 : ℕ) z =
      ∑ i, s i • F r Y _ (cubeClass (glued Q.frame (piece D i k) (piece D i l) (same i))) := by
  let P := upPair.{u} (spherePair (r+2))
  let j : ℤ := (r+2 : ℕ)
  let p := projection Splitting.K P
  let : IsEmpty P.sub := ⟨fun x => x.property⟩
  have ip : IsIso p := P202.Homology.emptySubspace_projection_isIso ℤ ℤ P
  obtain ⟨x,a,_,hx,ha,_,_,diff⟩ := Splitting.sphere D s _ ho (homologyMap p j z)
  have ea : (Splitting.K.obj P.space).homologyπ j a = z :=
    (ModuleCat.mono_iff_injective (homologyMap p j)).mp inferInstance (projected_rep _ a ha)
  have eq : (restPair D).inclusion ≫ onSphere k = (restPair D).inclusion ≫ onSphere l := by
    ext x
    exact h x.val.down x.property
  obtain ⟨g,hg,hd⟩ := diff (TopCat.of Y) (onSphere k) (onSphere l) eq
  have same (i) : Same (piece D i k) (piece D i l) :=
    fun t ht => h _ (D.bd i (diskId _ t) ht)
  refine ⟨same,?_⟩
  rw [ea] at hd
  refine hd.trans (Finset.sum_congr rfl fun i _ => congrArg (fun y => s i • y) ?_)
  apply glued_eval he hs _ _ (same i) hx
  have hk : onDisk (piece D i k) = enter D i ≫ onSphere k := rfl
  have hl : onDisk (piece D i l) = enter D i ≫ onSphere l := rfl
  rw [hk,hl,Splitting.K.map_comp,Splitting.K.map_comp,
    HomologicalComplex.comp_f,HomologicalComplex.comp_f,ModuleCat.comp_apply,ModuleCat.comp_apply]
  exact hg i

end Sum

section Change
open HomologicalComplex HObReturn.Spec

set_option maxHeartbeats 600000 in
/-- The change formula uses one return transport for both lifts and one
injective comparison for all basepoints in the center fiber. -/
theorem change_conditional
    (hComparison : HObFiberClass.Spec.comparison.{u,v,w})
    (hPiece : HObPiece.Spec.pieceTransport.{u,v,w}) :
    Spec.change.{u,v,w} := by
  intro X _ _ _ E B _ _ _ _ f p hp r hc L A b a Q s
  refine ⟨fun _ h => exists_difference hp L a Q h, ?_, fun _ hv => realize hp Q s hv, ?_⟩
  · intro t v hv o' o ho' ho c l
    obtain ⟨G,n,D,e,h,h0,hs,rest,cells⟩ := lifted_normalization (m := r+2) (by omega) c l
    obtain ⟨sign,units,signs,orient⟩ := prescribed_signs.{u} Q D
    refine ⟨G,n,D,sign,e,h,h0,hs,rest,cells,units,signs,?_⟩
    let x := characteristic X (r+3) c.val (ctr _)
    obtain ⟨g,hg⟩ := HObCo.pathOfPoint _ (l.property (ctr _))
    obtain ⟨R,compute⟩ := HObReturn.returnTransport f p hp r hc L A b a Q c l g hg G h0 hs
    -- Off the open disks both lifts are evaluated at the same lower-skeleton point.
    let k := eval R hs t
    let q := eval R hs s
    have agree (z) (hz : z ∈ D.rest) : k z = q z := by
      unfold k q
      rw [eval_apply, eval_apply]
      congr 1
      exact hv.1 ⟨_,hs (z,1)⟩ (rest z hz)
    obtain ⟨P,F,hF,hSphere,compare⟩ := hComparison f p hp r hc L b a
    obtain ⟨J,inj,hJ⟩ := compare x g
    obtain ⟨z,hz⟩ := evaluates_exists Q F hSphere
    obtain ⟨same,diff⟩ := signed_glue hz hF D sign orient k q agree
    -- Use the basepoint given by each individual cube.
    have image (d : M r a) {y : Fib p (f x)} (i : CubeMap (r+2) y)
        (hi : L.T g a y d = Additive.ofMul (cubeClass i)) :
        J d = F r _ y (cubeClass i) :=
      (hJ y d).trans (congrArg (fun w : M r y => F r _ y w.toMul) hi)
    have sphere (u : LiftOn f p (stage A (r+3))) (w : Values A b a r (r+3))
        (hw : IsObstruction L Q u w) :
        J (w c l) = homologyMap (Splitting.K.map (onSphere (eval R hs u))) (r+2 : ℕ) z := by
      let m := eval R hs u
      let i : CubeMap (r+2) (m Q.pole) :=
        ⟨m.comp Q.q, fun z hz => congrArg m ((Q.boundary z).2 hz)⟩
      exact (image _ i (compute u w hw)).trans (hz _ _ ⟨m,rfl⟩ i rfl)
    -- Cancel the common comparison after identifying each signed disk class.
    change o' c l - o c l = _
    apply inj
    rw [map_sub, sphere t o' ho', sphere s o ho, map_sum]
    refine diff.trans (Finset.sum_congr rfl fun i _ => ?_)
    have part := hPiece f p hp r hc L A b a Q c l g hg G h0 hs R t s v hv
      (e i) (h i) (D.param i) (cells i)
    rw [map_zsmul]
    exact congrArg (fun w => sign i • w)
      (image (v (e i) (h i)) (glued Q.frame (piece D i k) (piece D i q) (same i))
        (part.2 (same i))).symm
  · intro t h
    obtain ⟨s',hs',ha,hi⟩ := deform (a := a) hp hc h
    exact ⟨s',hs',ha,hi L Q⟩

end Change

end JointTopology.Homotopy.HObChange

universe v8_closure_af0055b487d2797c_u0 v8_closure_af0055b487d2797c_u1 v8_closure_af0055b487d2797c_u2
theorem _root_.«JointTopology».«Homotopy».«HObChange».«change» : _root_.«JointTopology».«Homotopy».«HObChange».«Spec».«change».{v8_closure_af0055b487d2797c_u0, v8_closure_af0055b487d2797c_u1, v8_closure_af0055b487d2797c_u2} :=
  @_root_.«JointTopology».«Homotopy».«HObChange».«change_conditional».{v8_closure_af0055b487d2797c_u0, v8_closure_af0055b487d2797c_u1, v8_closure_af0055b487d2797c_u2} (@_root_.«JointTopology».«Homotopy».«HObFiberClass».«comparison».{v8_closure_af0055b487d2797c_u0, v8_closure_af0055b487d2797c_u1, v8_closure_af0055b487d2797c_u2}) (@_root_.«JointTopology».«Homotopy».«HObPiece».«pieceTransport».{v8_closure_af0055b487d2797c_u0, v8_closure_af0055b487d2797c_u1, v8_closure_af0055b487d2797c_u2})
