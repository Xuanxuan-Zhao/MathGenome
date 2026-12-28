import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HObNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_8

noncomputable section
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.HObNatural
open Spec P202.Cellular P202.Topology P202.Topology.HomotopyExtension Set
open P202Specs.SpheresDisks (diskPair)
open JointTopology.Incidence HObCo.Spec
set_option backward.isDefEq.respectTransparency false

open P202.Homology.CellLocalization

/-- Absorb a possible reversal of the reference generator into every sign. -/
lemma diskSigns {m n : ℕ} (hm : 1 ≤ m) (D : Family (diskPair m) m n) :
    ∃ s : Fin n → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧
      Oriented.{u} D s (LinearEquiv.refl ℤ _) := by
  let : T2Space (diskPair m).space := inferInstanceAs (T2Space (Disk m))
  obtain ⟨s,o,hs,eq⟩ := D.signed_sum hm (.inr rfl)
  obtain ⟨a⟩ := Family.rank_disk m
  obtain ⟨t,ht,et⟩ := Family.sign_change a o (LinearEquiv.refl ℤ _)
  refine ⟨fun i => s i * t,fun i => ?_,fun _ h => D.sub h,D.bd,?_⟩
  · rcases hs i with hi|hi <;> rcases ht with rfl|rfl <;> simp [hi]
  intro z
  let b := Raise.equiv.{u} (diskPair m) m
  obtain ⟨x,rfl⟩ := b.surjective z
  change (H m).map (Raise.liftMap D.inc) (b x) =
    ∑ i, (s i * t) • (H m).map (Raise.liftMap (D.piece i)) (b x)
  have ht' := congrArg (Raise.equiv.{u} D.relative m) (eq x)
  simpa only [et, LinearEquiv.refl_apply, map_sum, map_zsmul, Raise.natural,
    mul_smul, b] using ht'

theorem columns : Spec.columns.{u,w} := by
  intro X Y _ _ _ _ D g r c
  let m := r+3
  let V := skeletalSubcomplex Y (m+1)
  obtain ⟨inst,e,he⟩ := JointTopology.CWTopology.induced V
  let := inst
  let j (k) (a : Cell V k) : Cell Y k := ((e k).symm a).val
  have hj (k) (a : Cell V k) (z) :
      (characteristic V k a z).val = characteristic Y k (j k a) z := by
    simpa only [Equiv.apply_symm_apply,j] using he k ((e k).symm a) z
  let S (k : ℕ) : Set (Cell V k) := {a | j k a ∈ D.cells k ∨ k < m}
  have mem (x : V) : x ∈ ⋃ k, ⋃ a : S k, openCell V k a.val ↔ x.val ∈ stage D m := by
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k,⟨a,ha⟩,z,hz⟩
      have hy : x.val ∈ openCell Y k (j k a) :=
        ⟨z,(hj k a _).symm.trans (congrArg Subtype.val hz)⟩
      rcases ha with h|h
      · exact Or.inl (mem_iUnion₂.mpr ⟨k,⟨_,h⟩,hy⟩)
      exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion₂.mpr ⟨h,_,hy⟩⟩)
    · intro hx
      have ex : ∃ k, ∃ a : Cell V k, x ∈ openCell V k a := by
        apply mem_iUnion₂.mp
        rw [CWStructure.cover]
        trivial
      obtain ⟨k,a,z,hz⟩ := ex
      have hy : x.val ∈ openCell Y k (j k a) :=
        ⟨z,(hj k a _).symm.trans (congrArg Subtype.val hz)⟩
      refine ⟨k,⟨a,?_⟩,z,hz⟩
      rcases hx with h|h
      · exact Or.inl (selected_of_openCell_mem D _ hy h)
      exact Or.inr (selected_of_openCell_mem (skeletalSubcomplex Y m) _ hy
        (by rwa [skeletalSubcomplex_carrier]))
  have closed : ∀ k (a : Cell V k), a ∈ S k →
      closure (openCell V k a) ⊆ ⋃ l, ⋃ b : S l, openCell V l b.val := by
    intro k a ha
    rw [closureOpenCell]
    rintro _ ⟨z,rfl⟩
    rw [mem,hj]
    rcases ha with h|h
    · exact Or.inl (selected_disk_mem closureOpenCell D _ h _)
    exact Or.inr (HomotopyExtension.skeletonLT_mono h
      (diskToSkeleton Y CWStructure.boundary_lands k (j k a) z).property)
  let L : Subcomplex V := ⟨S,closed⟩
  have dim (k) (a : Cell V k) (ha : a ∉ L.cells k) : k = m := by
    have hk : k < m+1 := ((e k).symm a).property
    have hn : ¬ k < m := fun h => ha (Or.inr h)
    omega
  let d := g.map.comp (characteristic X m c)
  have hd (x) : d x ∈ V.carrier := by
    unfold V
    rw [skeletalSubcomplex_carrier]
    exact g.skeletal _ (diskToSkeleton X CWStructure.boundary_lands m c x).property
  let d' : C(Disk m,V) := ⟨fun x => ⟨d x,hd x⟩,d.continuous.subtype_mk _⟩
  have hb : MapsTo d' (diskPair m).subspace L.carrier := by
    intro x hx
    let z : ↥(Sphere m) := ⟨x.val,by rw [Metric.mem_sphere,dist_zero_right]; exact hx⟩
    exact (mem _).mpr (Or.inr (g.skeletal m (attachingMap m c z).property))
  obtain ⟨G,n,F,a,h0,hfix,hr,ha⟩ := normalization m (by unfold m; omega) V L dim
    (diskPair m) (.inr rfl) d' hb
  obtain ⟨s,hs,ho⟩ := diskSigns.{u} (by unfold m; omega) F
  refine ⟨⟨⟨fun z => (G z).val,continuous_subtype_val.comp G.continuous⟩,n,F,
    fun i => ⟨j m (a i),fun h => (ha i).1 (Or.inl h)⟩,s,
    fun x => congrArg Subtype.val (h0 x),fun x hx t => congrArg Subtype.val (hfix x hx t),
    fun z => Or.inr ?_,fun x hx => (mem _).mp (hr x hx),
    fun i z => (congrArg Subtype.val ((ha i).2 z)).trans (hj _ _ z),hs,ho⟩⟩
  exact (Set.ext_iff.mp (skeletalSubcomplex_carrier Y (m+1)) _).mp (G z).property

open CategoryTheory P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202.Homology.CellularDegrees.ConnectingBridge
abbrev HH (n : ℕ) := P202Specs.SingularChains.homologyFunctor.{0,0,u} ℤ ℤ (n : ℤ)

/-- Apply the connecting map to the oriented relative disk equality. -/
lemma boundarySum {n k : ℕ} (hn : 0 < n) (F : Family (diskPair (n+1)) (n+1) k)
    (s : Fin k → ℤ) (hs : Oriented.{u} F s (LinearEquiv.refl ℤ _))
    (x : (HH.{u} n).obj (referenceDiskPair (n+1)).sub) :
    (HH n).map (Raise.liftMap F.inc).restrict x =
      ∑ i, s i • (HH n).map (Raise.liftMap (F.piece i)).restrict x := by
  obtain ⟨z,rfl⟩ := (referenceDiskConnectingIso.{0,0,u} ℤ ℤ n hn).toLinearEquiv.surjective x
  obtain ⟨_,_,eq⟩ := hs
  have e := eq z
  change (H (n+1)).map (Raise.liftMap F.inc) z =
    ∑ i, s i • (H (n+1)).map (Raise.liftMap (F.piece i)) z at e
  have nat (f : diskPair (n+1) ⟶ F.relative) :
      (HH n).map (Raise.liftMap f).restrict
        ((referenceDiskConnectingIso.{0,0,u} ℤ ℤ n hn).toLinearEquiv z) =
      pairConnecting ℤ ℤ (upPair F.relative) n ((H (n+1)).map (Raise.liftMap f) z) := by
    have h := P202.Homology.pairConnecting_natural ℤ ℤ (Raise.liftMap.{u} f) n
    exact congrArg (fun l => l z) h
  simp only [nat,e,map_sum,map_zsmul]

variable {n k : ℕ}
abbrev Sph (n : ℕ) := ↥(Sphere (n+1))
def raiseMap {X : Type} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]
    (g : C(X,Y)) : TopCat.of (ULift.{u} X) ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun x => g x.down,g.continuous.comp continuous_uliftDown⟩

variable (F : Family (diskPair (n+1)) (n+1) k)
abbrev Rest := ↥F.rest
def outer : C(Sph n,Rest F) :=
  ⟨fun x => ⟨boundaryInclusion _ x,F.sub (show ‖x.val‖ = 1 by
    simpa only [Metric.mem_sphere,dist_zero_right] using x.property)⟩,
   (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
def inner (i : Fin k) : C(Sph n,Rest F) :=
  ⟨fun x => ⟨F.param i (boundaryInclusion _ x),F.bd i _ (show ‖x.val‖ = 1 by
    simpa only [Metric.mem_sphere,dist_zero_right] using x.property)⟩,
   ((F.param i).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

lemma complementSum (hn : 0 < n) (s : Fin k → ℤ)
    (hs : Oriented.{u} F s (LinearEquiv.refl ℤ _))
    {Y : Type u} [TopologicalSpace Y] (f : C(Rest F,Y))
    (x : (HH.{u} n).obj (TopCat.of (ULift.{u} (Sph n)))) :
    (HH n).map (raiseMap (f.comp (outer F))) x =
      ∑ i, s i • (HH n).map (raiseMap (f.comp (inner F i))) x := by
  let a : TopCat.of (ULift.{u} (Sph n)) ⟶ (referenceDiskPair (n+1)).sub :=
    TopCat.ofHom ⟨(referenceBoundarySphereHomeomorph n).symm,(referenceBoundarySphereHomeomorph n).symm.continuous⟩
  let b : (upPair.{u} F.relative).sub ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨fun p => f ⟨p.val.down,p.property⟩,
      f.continuous.comp ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _)⟩
  have eq := congrArg (fun y => (HH n).map b y) (boundarySum hn F s hs ((HH n).map a x))
  simp only [map_sum,map_zsmul,← ModuleCat.comp_apply,← Functor.map_comp] at eq
  change (HH n).map (a ≫ (Raise.liftMap F.inc).restrict ≫ b) x =
    ∑ i, s i • (HH n).map (a ≫ (Raise.liftMap (F.piece i)).restrict ≫ b) x
  simp only [Functor.map_comp,ModuleCat.comp_apply] at eq ⊢
  exact eq

open P202Specs.Topology P202.Topology.CubeCollar
variable {r : ℕ} {Y : Type u} [TopologicalSpace Y]
/-- Descend the collar homotopy, allowing the pole to move along the given path. -/
lemma moveSphere (q : C(UnitCube (r+2),Sph (r+2))) (pole : Sph (r+2))
    (hq : Topology.IsQuotientMap q) (hb : ∀ t, q t = pole ↔ t ∈ CubeBoundary (r+2))
    (hf : ∀ t z, q t = q z → t = z ∨ q t = pole)
    (g : C(Sph (r+2),Y)) {y a : Y} (i : CubeMap (r+2) y)
    (hi : i.val = g.comp q) (d : Path y a) :
    ∃ j : PointedMap _ Y pole a, ContinuousMap.Homotopic g j.map ∧
      (cube d i).val = j.map.comp q := by
  let L := CubeCollar.lift d i
  let Q : C(I × UnitCube (r+2),I × Sph (r+2)) :=
    ⟨fun z => (z.1,q z.2),continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hQ : Topology.IsQuotientMap Q := by
    refine .of_surjective_continuous ?_ Q.continuous
    rintro ⟨u,x⟩
    obtain ⟨z,rfl⟩ := hq.surjective x
    exact ⟨(u,z),rfl⟩
  let A : C(I × UnitCube (r+2),Y) := L.toHomotopy.toContinuousMap
  have hA : Function.FactorsThrough A Q := by
    rintro ⟨u,s⟩ ⟨v,t⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj (show (u,q s) = (v,q t) from h)
    rcases hf s t e with rfl|k
    · rfl
    exact (L.boundary u s ((hb s).mp k)).trans (L.boundary u t ((hb t).mp (e.symm.trans k))).symm
  let B := hQ.lift A hA
  have eq (t) (z) : B (t,q z) = L.toHomotopy (t,z) := ContinuousMap.congr_fun (hQ.lift_comp A hA) (t,z)
  let j : C(Sph (r+2),Y) := ⟨fun x => B (1,x),by fun_prop⟩
  have ej (z) : j (q z) = (cube d i).val z := (eq 1 z).trans (L.toHomotopy.apply_one z)
  have ep : j pole = a := by
    obtain ⟨z,hz⟩ := hq.surjective pole
    rw [← hz,ej]
    exact GenLoop.boundary _ _ ((hb z).mp hz)
  refine ⟨⟨j,ep⟩,⟨⟨B,?_,fun _ => rfl⟩⟩,ContinuousMap.ext fun z => (ej z).symm⟩
  intro x
  obtain ⟨z,rfl⟩ := hq.surjective x
  exact (eq 0 z).trans ((L.toHomotopy.apply_zero z).trans (ContinuousMap.congr_fun hi z))

lemma raiseHom {X : Type} [TopologicalSpace X] {g h : C(X,Y)}
    (e : ContinuousMap.Homotopic g h) (n : ℕ) :
    (HH n).map (raiseMap g) = (HH n).map (raiseMap h) := by
  obtain ⟨L⟩ := e
  apply (JointTopology.Singular.homology ℤ ℤ _ (n : ℤ)).1
  exact { toFun := fun z => L (z.1,z.2.down)
          continuous_toFun := L.continuous.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
          map_zero_left := fun x => L.apply_zero x.down
          map_one_left := fun x => L.apply_one x.down }

open HCG.Spec HCG HCGMaps C1_5.Spec
open HTransport.Spec (Along val)
local notation "Fib" => HTransport.Spec.Fiber
variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  {p : C(E,B)} {Z : Type w} [TopologicalSpace Z] {f : C(Z,B)}

/-- The Hurewicz map at a fixed fiber point, evaluated on transported spheres. -/
def Detect (q : C(UnitCube (r+2),Sph (r+2))) (L : System f p r)
    {x : Z} (a : Fib p (f x)) : Prop :=
  ∃ (D : M r a →+ (HH (r+2)).obj (TopCat.of (Fib p (f x))))
    (ω : (HH.{u} (r+2)).obj (TopCat.of (ULift.{u} (Sph (r+2))))),
    Function.Injective D ∧
    ∀ {y : Z} (γ : Path y x) (t : C(Fib p (f y), Fib p (f x))),
      Along p (γ.map f.continuous) t →
    ∀ (g : C(Sph (r+2),Fib p (f y))) (b : Fib p (f y)) (i : CubeMap (r+2) b),
      i.val = g.comp q →
      D (L.T (Path.Homotopic.Quotient.mk γ) b a (Additive.ofMul (cubeClass i))) =
        (HH _).map (raiseMap (t.comp g)) ω

lemma detectOf (hure : C2_8.Spec.hurewicz.{u})
    (q : C(UnitCube (r+2),Sph (r+2))) (pole : Sph (r+2))
    (hq : Topology.IsQuotientMap q) (hb : ∀ t, q t = pole ↔ t ∈ CubeBoundary (r+2))
    (hf : ∀ t z, q t = q z → t = z ∨ q t = pole)
    (L : System f p r) {x : Z} (a : Fib p (f x))
    (hc : ConnectedThrough (Fib p (f x)) (r+2)) : Detect q L a := by
  obtain ⟨_,h,H,_,_,_,_,_,sp,sf,_,ab,_⟩ := hure
  let W := Fib p (f x)
  let : PathConnectedSpace W := hc.1
  let Q : CubeMap (r+2) pole := ⟨q,fun z hz => (hb z).mpr hz⟩
  obtain ⟨e,he⟩ := sf r pole Q hq hb hf
  have add (b c : M r a) : H r W a (b+c).toMul = H r W a b.toMul + H r W a c.toMul :=
    (sp r W a).2.1 _ _
  let D : M r a →+ (HH (r+2)).obj (TopCat.of W) := AddMonoidHom.mk' (fun b => H r W a b.toMul) add
  have inj := (ab r W a (fun y => PathConnectedSpace.joined y a)
    (fun i hi => hc.2 i (by omega))).1.1
  refine ⟨D,e.symm 1,fun b c eq => Additive.toMul.injective (inj eq),?_⟩
  intro y γ t ht g b i hi
  let d := PathConnectedSpace.somePath (t b) a
  let j := cubeMap (show PointedMap _ _ b (t b) from ⟨t,rfl⟩) i
  have hj : j.val = (t.comp g).comp q := by
    ext z
    exact congrArg t (ContinuousMap.congr_fun hi z)
  obtain ⟨k,hk,ek⟩ := moveSphere q pole hq hb hf _ j hj d
  rw [L.computes γ t ht b a d i (cube d j) ⟨CubeCollar.lift d j⟩,raiseHom hk]
  exact he W a k _ ek


section Columns
variable {m : ℕ} [CWStructure Z] {D : Subcomplex Z} {d : C(Disk m,Z)}
  (C₀ : Column.{u,w} D d)

lemma centerPaths : ∃ γ : ∀ i, Path (characteristic Z _ (C₀.cell i).val (center _)) (d (center _)),
    ∀ i, ∃ δ : Path (C₀.disks.param i (center _),(1 : I)) (center m,(0 : I)),
      ∀ t, γ i t = C₀.G (δ t) := by
  let : ContractibleSpace (diskPair m).space :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).contractibleSpace
      (Metric.nonempty_closedBall.mpr zero_le_one)
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  let : PathConnectedSpace ((diskPair m).space × I) := inferInstance
  let δ (i : Fin C₀.n) := PathConnectedSpace.somePath ((C₀.disks.param i (center _) : Disk m),(1 : I))
    (center m,(0 : I))
  exact ⟨fun i => ⟨⟨_,C₀.G.continuous.comp (δ i).continuous⟩,
    (congrArg C₀.G (δ i).source).trans (C₀.onDisk i _),
    (congrArg C₀.G (δ i).target).trans (C₀.start _)⟩,fun i => ⟨δ i,fun _ => rfl⟩⟩

include C₀ in
lemma changeUniverse : Oriented.{v} C₀.disks C₀.sign (LinearEquiv.refl ℤ _) := by
  let F := C₀.disks
  let a := Raise.equiv.{u} (diskPair m) m
  let b := Raise.equiv.{v} (diskPair m) m
  obtain ⟨_,_,eq⟩ := C₀.oriented
  refine ⟨fun _ h => F.sub h,F.bd,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := b.surjective z
  have h := eq (a x)
  change (H m).map (Raise.liftMap F.inc) (a x) =
    ∑ i, C₀.sign i • (H m).map (Raise.liftMap (F.piece i)) (a x) at h
  change (H m).map (Raise.liftMap F.inc) (b x) =
    ∑ i, C₀.sign i • (H m).map (Raise.liftMap (F.piece i)) (b x)
  have h0 : (H m).map F.inc x = ∑ i, C₀.sign i • (H m).map (F.piece i) x := by
    apply (Raise.equiv.{u} F.relative m).injective
    simpa only [map_sum,map_zsmul,Raise.natural,a] using h
  simpa only [map_sum,map_zsmul,Raise.natural,b] using congrArg (Raise.equiv.{v} F.relative m) h0

/-- The same signed disk family computes the column after lifting to any cover. -/
lemma liftedColumn {W : Type v} [TopologicalSpace W] (π : W → Z)
    (hp : Covering π) (a : C(Disk m,W)) (ha : ∀ z, π (a z) = d z) :
    ∃ K : C(Disk m × I,W), (∀ q, π (K q) = C₀.G q) ∧ (∀ z, K (z,0) = a z) ∧
      Signed C₀.disks C₀.sign (Q := ⟨TopCat.of W,π ⁻¹' stage D m⟩) a
        (fun i => ⟨fun z => K (C₀.disks.param i z,1),
          K.continuous.comp ((C₀.disks.param i).continuous.prodMk continuous_const)⟩) := by
  obtain ⟨K,⟨proj,init⟩,_⟩ := HCover.homotopyLifting W Z (Disk m) π hp C₀.G a
    (fun z => (ha z).trans (C₀.start z).symm)
  refine ⟨K,proj,init,(changeUniverse C₀).signed _ _ _ K init ?_ ?_ (fun _ _ => rfl)⟩
  · intro z hz t
    let path : C(I,W) := ⟨fun u => K (z,u),by fun_prop⟩
    exact (P202.Topology.constantLift W Z π hp (d z) path
      (fun u => (proj _).trans (C₀.fixed z hz u)) t).trans (init z)
  · intro z hz
    change π (K (z,1)) ∈ stage D m
    rw [proj]
    exact C₀.rest z hz

end Columns

section Prism
variable {P : Type} [TopologicalSpace P] (G : C(P,Z)) (f : C(Z,B)) (p : C(E,B))
abbrev Bundle := K {z : E × P // p z.1 = f (G z.2)}

def pack {A : Type*} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    (s : C(A,E)) (j : C(A,P)) (hs : ∀ z, p (s z) = f (G (j z))) : C(A,Bundle G f p) :=
  ⟨fun z => forgetK.symm ⟨(s z,j z),hs z⟩,
    liftContinuous ((s.continuous.prodMk j.continuous).subtype_mk hs)⟩

variable {G f p}
def atPoint {y : Z} {z : P} (hy : G z = y) :
    C(Fib p (f y),Bundle G f p) :=
  pack G f p ⟨HTransport.Spec.val,(continuous_subtype_val.comp forgetContinuous)⟩
    (.const _ z) (fun a => (forgetK a).property.trans (congrArg f hy.symm))

/-- Lift one contraction on the whole pullback. Its restriction at any point
computes transport along the projection of any path to the chosen center. -/
lemma prismTransport [ContractibleSpace P] [HCG.Spec.Generated E] [HCG.Spec.Generated B]
    (hp : IsHurewiczFibration.{u,v,u} p) (f : C(Z,B)) (G : C(P,Z))
    {x : Z} {c : P} (hx : G c = x) :
    ∃ T : C(Bundle G f p,Fib p (f x)),
    ∀ {y : Z} {z : P} (hy : G z = y) (γ : Path y x) (δ : Path z c),
      (∀ t, γ t = G (δ t)) →
      ∃ η : Path y x, Path.Homotopic.Quotient.mk η = Path.Homotopic.Quotient.mk γ ∧
        Along p (η.map f.continuous) (T.comp (atPoint hy)) := by
  obtain ⟨w,⟨H⟩⟩ := id_nullhomotopic P
  let d := PathConnectedSpace.somePath w c
  let J : (ContinuousMap.const P w).Homotopy (.const P c) :=
    ⟨⟨fun z => d z.1,d.continuous.comp continuous_fst⟩,fun _ => d.source,fun _ => d.target⟩
  let R := H.trans J
  let V := Bundle G f p
  let e : C(V,E) := ⟨fun z => (forgetK z).val.1,(continuous_subtype_val.comp forgetContinuous).fst⟩
  let j : C(V,P) := ⟨fun z => (forgetK z).val.2,(continuous_subtype_val.comp forgetContinuous).snd⟩
  let b : C(V × I,B) := ⟨fun z => f (G (R (z.2,j z.1))),by fun_prop⟩
  have init (z : V) : p (e z) = b (z,0) :=
    (forgetK z).property.trans (congrArg (f.comp G) (R.apply_zero (j z)).symm)
  obtain ⟨U,h0,hU⟩ := hp V ⟨_,b.continuous.comp forgetContinuous⟩ e init
  let L : C(V × I,E) := ⟨_,U.continuous.comp (product V I)⟩
  have fin (z : V) : p (L (z,1)) = f x :=
    (hU z 1).trans (congrArg f ((congrArg G (R.apply_one (j z))).trans hx))
  let T : C(V,Fib p (f x)) := ⟨fun z => forgetK.symm ⟨_,fin z⟩,
    liftContinuous ((L.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk fin)⟩
  refine ⟨T,?_⟩
  intro y z hy γ δ hδ
  subst y x
  let η := (R.evalAt z).map G.continuous
  have eq : γ = δ.map G.continuous := Path.ext (funext hδ)
  refine ⟨η,?_,⟨fun q => L (atPoint (p := p) (f := f) (G := G) (z := z) rfl q.1,q.2),
    by fun_prop⟩,fun a => h0 _,fun a t => hU _ t,fun _ => rfl⟩
  rw [eq]
  exact Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic (R.evalAt z) δ).map G)

lemma compareDisk {m : ℕ} (j : C(Disk (m+1),P)) (b : C(Disk (m+1),B))
    (hb : ∀ z, f (G (j z)) = b z) (s : C(Sph m,E))
    (k : C(Sph m,Fib p (b (center _)))) (hk : Transported b s k)
    (φ ψ : C(Sph m,Bundle G f p))
    (hφ : ∀ z, (forgetK (φ z)).val = (s z,j (boundaryInclusion _ z)))
    (hψ : ∀ z, (forgetK (ψ z)).val = (HTransport.Spec.val (k z),j (center _))) :
    ContinuousMap.Homotopic φ ψ := by
  obtain ⟨D,H,d0,d1,h0,h1,proj⟩ := hk
  let := raiseProbes.{0,u} (I × Sph m)
  let R : C(I × Sph m,Disk (m+1)) :=
    ⟨fun z => D (boundaryInclusion _ z.2,z.1),D.continuous.comp
      (((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk continuous_fst)⟩
  let L := pack G f p (H.comp ⟨Prod.swap,continuous_swap⟩) (j.comp R)
    (fun z => (proj z.2 z.1).trans (hb _).symm)
  refine ⟨⟨L,fun z => forgetK.injective (Subtype.ext ?_),fun z => forgetK.injective (Subtype.ext ?_)⟩⟩
  · exact (Prod.ext (h0 z) (congrArg j (d0 _))).trans (hφ z).symm
  exact (Prod.ext (h1 z) (congrArg j (d1 _))).trans (hψ z).symm

end Prism

section Assembly
variable {X : Type w} [TopologicalSpace X] [CWStructure X] [CWStructure Z]
  {A : Subcomplex X} {D : Subcomplex Z}
  {d : C(Disk (r+3),Z)}

def onRest (C₀ : Column.{u,w} D d) (s : LiftOn f p (stage D (r+3))) :
    C(Rest (n := r+2) C₀.disks,Bundle C₀.G f p) := by
  let : CompactSpace (diskPair (r+3)).space := inferInstanceAs (CompactSpace (Disk (r+3)))
  let : T2Space (diskPair (r+3)).space := inferInstanceAs (T2Space (Disk (r+3)))
  have hr : IsClosed C₀.disks.rest := (isOpen_iUnion C₀.disks.opened).isClosed_compl
  let : CompactSpace (Rest (n := r+2) C₀.disks) := isCompact_iff_compactSpace.mp hr.isCompact
  let := raiseProbes.{0,u} (Rest (n := r+2) C₀.disks)
  let j : C(Rest (n := r+2) C₀.disks, Disk (r+3) × I) :=
    ⟨fun x => (x.val,1),continuous_subtype_val.prodMk continuous_const⟩
  let a : C(Rest (n := r+2) C₀.disks,↥(stage D (r+3))) :=
    ⟨fun x => ⟨_,C₀.rest _ x.property⟩,(C₀.G.continuous.comp j.continuous).subtype_mk _⟩
  exact pack C₀.G f p (s.map.comp a) j (fun x => s.over (a x))

lemma innerHom (C₀ : Column.{u,w} D d) (s : LiftOn f p (stage D (r+3)))
    (i : Fin C₀.n)
    (k : C(Sph (r+2),Fib p (f (characteristic Z _ (C₀.cell i).val (center _)))))
    (hk : Transported (f.comp (characteristic Z _ (C₀.cell i).val))
      (attaching s (C₀.cell i).val) k) :
    ContinuousMap.Homotopic ((onRest C₀ s).comp (inner C₀.disks i))
      ((atPoint (p := p) (f := f) (C₀.onDisk i (center _))).comp k) := by
  let j : C(Disk (r+3),Disk (r+3) × I) :=
    ⟨fun x => (C₀.disks.param i x,1),(C₀.disks.param i).continuous.prodMk continuous_const⟩
  refine compareDisk (G := C₀.G) (f := f) (p := p) j (f.comp (characteristic Z _ (C₀.cell i).val)) (fun z => congrArg f (C₀.onDisk i z)) _ k hk _ _ ?_ ?_
  case refine_2 => intro; rfl
  intro z
  exact Prod.ext (congrArg s.map (Subtype.ext (C₀.onDisk i (boundaryInclusion _ z)))) rfl
set_option synthInstance.maxHeartbeats 80000

/-- Follow the fixed attaching lift across the prism before applying the
original contraction. Both homotopies live in the same pullback. -/
lemma outerHom (C₀ : Column.{u,w} D d) (s : LiftOn f p (stage D (r+3)))
    (l : C(Sph (r+2),E))
    (e : ∀ z (h : d (boundaryInclusion _ z) ∈ stage D (r+3)),
      l z = s.map ⟨_,h⟩)
    (k : C(Sph (r+2),Fib p (f (d (center _)))))
    (hk : Transported (f.comp d) l k) :
    ContinuousMap.Homotopic ((onRest C₀ s).comp (outer C₀.disks))
      ((atPoint (p := p) (f := f) (C₀.start (center _))).comp k) := by
  let : UCompactlyGeneratedSpace.{u} (I × Sph (r+2)) := raiseProbes.{0,u} (I × Sph (r+2))
  let j : C(Disk (r+3),Disk (r+3) × I) :=
    ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
  let a : C(I × Sph (r+2), Disk (r+3) × I) :=
    ⟨fun z => (boundaryInclusion _ z.2,z.1),
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk continuous_fst⟩
  have fix (z : I × Sph (r+2)) : C₀.G (a z) = d (boundaryInclusion _ z.2) :=
    C₀.fixed _ (by simpa only [boundaryInclusion,Metric.mem_sphere,dist_zero_right] using z.2.property) _
  have mem (z : Sph (r+2)) : d (boundaryInclusion _ z) ∈ stage D (r+3) :=
    fix (1,z) ▸ C₀.rest _ (outer C₀.disks z).property
  let L := pack C₀.G f p (l.comp ⟨Prod.snd,continuous_snd⟩) a
    (fun z => (congrArg p (e _ (mem z.2))).trans ((s.over _).trans (congrArg f (fix z).symm)))
  let φ : C(Sph (r+2),Bundle C₀.G f p) :=
    ⟨fun z => L (0,z),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h : ContinuousMap.Homotopic φ ((onRest C₀ s).comp (outer C₀.disks)) := by
    refine ⟨⟨L,fun _ => rfl,fun z => forgetK.injective (Subtype.ext (Prod.ext ?_ rfl))⟩⟩
    exact (e z (mem z)).trans (congrArg s.map (Subtype.ext (fix (1,z)).symm))
  refine h.symm.trans (compareDisk (G := C₀.G) (f := f) (p := p) j (f.comp d)
    (fun z => congrArg f (C₀.start z)) l k hk φ _ ?_ ?_)
  all_goals intro; rfl

end Assembly

set_option maxHeartbeats 1000000 in
lemma assemble (hure : C2_8.Spec.hurewicz.{u}) : Spec.natural.{u,v,w} := by
  intro X Z _ _ _ _ _ _ E B _ _ _ _ f p hp r hc L A D g h s q pole hq hb hf c d C₀ a v hv b z hz γ hγ
  let : ContractibleSpace (Disk (r+3)) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin (r+3))) 1).contractibleSpace
      (Metric.nonempty_closedBall.mpr zero_le_one)
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  obtain ⟨T,ht⟩ := prismTransport hp f C₀.G (C₀.start (center _))
  obtain ⟨U,ω,inj,hu⟩ := detectOf hure q pole hq hb hf L (x := d (center _)) a (hc _)
  let R := T.comp (onRest C₀ s)
  have outerEq : U v = (HH (r+2)).map (raiseMap (R.comp (outer C₀.disks))) ω := by
    obtain ⟨k,hk,i,hi,rfl⟩ := hv
    obtain ⟨η,e,hη⟩ := ht (C₀.start (center _)) (Path.refl _) (Path.refl _)
      (fun t => (C₀.start _).symm)
    have eq := hu η _ hη k a i hi
    change Path.Homotopic.Quotient.mk η = Path.Homotopic.Quotient.refl _ at e
    rw [e,L.unit] at eq
    have hom := outerHom C₀ s (attaching (pull g h s) c.val) (fun _ _ => rfl) k hk
    exact eq.trans (congrArg (fun l => l ω)
      (raiseHom ((ContinuousMap.Homotopic.refl T).comp hom.symm) (r+2)))
  apply inj
  rw [outerEq,complementSum _ (by omega) _ C₀.oriented,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul]
  apply congrArg (fun y => C₀.sign i • y)
  obtain ⟨k,hk,j,hj,ej⟩ := hz i
  obtain ⟨δ,hδ⟩ := hγ i
  obtain ⟨η,e,hη⟩ := ht (C₀.onDisk i (center _)) (γ i) δ hδ
  have eq := hu η _ hη k (b i) j hj
  rw [e,← ej] at eq
  have hom := innerHom C₀ s i k hk
  exact (congrArg (fun l => l ω) (raiseHom ((ContinuousMap.Homotopic.refl T).comp hom) (r+2))).trans eq.symm

theorem natural : Spec.natural.{u,v,w} := assemble C2_8.hurewicz

end JointTopology.Homotopy.HObNatural
