import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCoverClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAxes
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHigherCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLie
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_6
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
namespace JointTopology.Bundles.BCoverClass
open P202.Cellular P202Specs.Topology P202Specs.UniversalCoefficientsCohomology
open JointTopology.Homotopy HUniversal.Spec HPi.Spec C3_6.Spec Spec Function
open Specs.Geo0702.Core.Principal
open private twoBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAxes
open private vertices start from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
  {h : Hure.{u}}

lemma naturalValue (hn : normalized h) : natural h := by
  intro X Y _ _ _ _ x y k a t
  have he := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ F.{u} F.{u}
    (chain k) LinearMap.id 2 a (h 1 X x t)
  rw [P202.UniversalCoefficientsCohomology.dualMap_id, LinearMap.id_apply] at he
  unfold value
  rw [hn.1]
  exact he

lemma hureTwo (hn : normalized h) [PathConnectedSpace X] (x : X)
    (hx : BAxes.Spec.TrivialLoops X) :
    Bijective (h 1 X x) ∧ ∀ a b, h 1 X x (a*b) = h 1 X x a + h 1 X x b := by
  obtain ⟨z,g,f,hz,hg,_,_,_,hs,hf,_,ha,hnat⟩ := C2_8.hurewicz.{u}
  let k : Hure.{u} := fun r Z _ _ t => match r with
    | 0 => h 0 Z t
    | n+1 => fun a => project (n+1) t (f n Z t a)
  have hk : normalized k := by
    refine ⟨?_,hn.2.1,z,g,f,hz,hg,hs,hf,fun _ _ _ _ _ _ => rfl⟩
    intro r A B _ _ _ _ a b p t
    cases r with
    | zero => exact hn.1 0 A B a b p t
    | succ n =>
      exact (congrArg (project (n+1) b) (hnat n A B a b p t)).trans
        (HUniversal.projectNat (n+1) p _)
  have bk : Bijective (k 1 X x) :=
    (HUniversal.projectBij 1 x).comp (twoBij ha hnat x hx)
  refine ⟨C3_6.scaleBij hn hk 1 x bk,?_⟩
  obtain ⟨m,hm⟩ := C3_6.scale hn hk 1 x
  intro a b
  have eq : k 1 X x (a*b) = k 1 X x a + k 1 X x b :=
    (congrArg (project 1 x) ((hs 0 X x).2.1 a b)).trans (map_add (project 1 x).hom _ _)
  rw [hm,hm,hm,eq]
  exact (show ∀ {A : Type u} [AddCommGroup A] (n : ℤ) (a b : A),
    n • (a+b) = n • a + n • b from fun n a b => smul_add n a b) m _ _

lemma evalTwo [PathConnectedSpace X] (x : X) (hx : BAxes.Spec.TrivialLoops X) :
    Bijective (evaluation ℤ F.{u} (red x) 2) := by
  obtain ⟨e,_⟩ := HHureOne.hurewiczOne.{u}
  have := hx x
  have : Subsingleton (Additive (Abelianization (positivePi 0 X x))) := by
    constructor
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (fun z => Additive.ofMul (Abelianization.of z)) (Subsingleton.elim a b)
  have : Subsingleton ((HDiskClass.Spec.H 1).obj (TopCat.of X)) :=
    (e (TopCat.of X) x).surjective.subsingleton
  have : Subsingleton ((red x).homology (1 : ℤ)) :=
    ⟨fun a b => by
      obtain ⟨s,rfl⟩ := (HUniversal.projectBij 0 x).surjective a
      obtain ⟨t,rfl⟩ := (HUniversal.projectBij 0 x).surjective b
      exact congrArg (project 0 x) (Subsingleton.elim (α := (HDiskClass.Spec.H 1).obj (TopCat.of X)) s t)⟩
  exact HUniversal.evalBij F.{u} 1 x

lemma realizeCharacter (hn : normalized h) [PathConnectedSpace X] (x : X)
    (hx : BAxes.Spec.TrivialLoops X) (s : positivePi 1 X x →* Multiplicative (ZMod 2)) :
    ∃ a : cohom F.{u} 1 x, ∀ t, value h x a t = ULift.up (s t).toAdd := by
  obtain ⟨hb,hm⟩ := hureTwo hn x hx
  let e := Equiv.ofBijective _ hb
  let w (a : (red x).homology 2) : F.{u} := ULift.up (s (e.symm a)).toAdd
  have hw (a) : w (h 1 X x a) = ULift.up (s a).toAdd :=
    congrArg (fun z => ULift.up (s z).toAdd) (e.symm_apply_apply a)
  have add (a b) : w (a+b) = w a + w b := by
    obtain ⟨a,rfl⟩ := hb.surjective a
    obtain ⟨b,rfl⟩ := hb.surjective b
    rw [← hm,hw,hw,hw,map_mul]
    rfl
  let l : (red x).homology 2 →ₗ[ℤ] F.{u} :=
    { toFun := w, map_add' := add, map_smul' := by
        intro n a
        exact (congrArg w (int_smul_eq_zsmul _ n a)).trans (map_zsmul (AddMonoidHom.mk' w add) n a) }
  obtain ⟨c,hc⟩ := (evalTwo x hx).surjective l
  refine ⟨c,fun a => ?_⟩
  unfold value
  rw [hc]
  exact hw a

lemma components [PathConnectedSpace X] : Subsingleton (PathComponents X) := by
  constructor
  intro a b
  obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨b,rfl⟩ := ZerothHomotopy.mk_surjective b
  exact Quotient.sound (PathConnectedSpace.joined a b)

lemma approximation [PathConnectedSpace X] (x : X) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : CWStructure W) (w : W)
      (i : PointedMap W X w x), w ∈ skeleton W 0 ∧ weakEquivalence i.map ∧
      ∃ A : Subcomplex W, A.carrier = {w} := by
  obtain ⟨hc,hw⟩ := HCGMaps.weak X
  let p : C(HCG.K X,X) := ⟨_,hc⟩
  let a := HCG.forgetK.symm x
  let U := PUnit.{u+1}
  let : TopologicalSpace U := ⊥
  let : DiscreteTopology U := ⟨rfl⟩
  obtain ⟨cw,sk⟩ := vertices U
  let z : U := PUnit.unit
  let f := ContinuousMap.const U a
  have := components (X := X)
  have bij : Bijective (fun t => ZerothHomotopy.mk (f t)) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun b => ⟨z,hw.1.1 (Subsingleton.elim _ _)⟩⟩
  obtain ⟨W,_,_,i,g,⟨_,A,hA,e,he⟩,_,hg,hg'⟩ :=
    C2_2.relative U _ f 1 le_rfl (start f bij 1 (.inl rfl))
  have eq : g (i z) = a := DFunLike.congr_fun hg z
  refine ⟨W,_,_,i z,⟨p.comp g,congrArg p eq⟩,?_,(HWeakLaws.twoOfThree g p).1 hg' hw,
    A,hA.trans ?_⟩
  · have hz : z ∈ skeleton U 0 := sk.symm ▸ Set.mem_univ z
    simp only [skeleton,Set.mem_iUnion,openCell,Set.mem_range] at hz ⊢
    obtain ⟨m,hm,c,b,hb⟩ := hz
    refine ⟨m,hm,(e m c).val,b,?_⟩
    unfold interiorMap
    rw [he]
    exact congrArg i hb
  · ext t
    constructor
    · rintro ⟨s,rfl⟩
      exact congrArg i (Subsingleton.elim s z)
    · rintro (rfl : t = i z)
      exact ⟨z,rfl⟩

lemma pullZero (p : PointedMap X Y x y) : pull p (0 : cohom F.{u} 1 y) = 0 :=
  map_zero (HomologicalComplex.homologyMap (BCellCoh.pull F.{u} (chain p)) 2).hom

lemma makeDiagram [PathConnectedSpace X] [PathConnectedSpace Y]
    (p : PointedMap X Y x y) (a : cohom F.{u} 1 y) (ha : pull p a = 0)
    {T : Type u} [TopologicalSpace T] [CWStructure T]
    (M : Model F.{u} 1 T) (b : cohom F.{u} 1 M.point)
    (hb : realizes h M b) (hr : represents b) : diagram h p a := by
  obtain ⟨W,_,_,w,i,hw,hi,A,hA⟩ := approximation x
  obtain ⟨V,_,_,v,j,hv,hj,_⟩ := approximation y
  have ha' (t : A) : t.val = w := by
    have inc : A.carrier ⊆ {w} := hA.le
    exact inc t.property

  obtain ⟨l,hl,H⟩ := HWeakLift.lift j.map hj W A (p.map.comp i.map)
    (ContinuousMap.const A v) (fun t => j.point.trans
      ((congrArg (p.map.comp i.map) (ha' t)).trans (p.comp i).point).symm)
  let k : PointedMap W V w v := ⟨l,hl ⟨w,by rw [hA]; rfl⟩⟩
  rw [hA] at H
  obtain ⟨f,hf⟩ := (hr.1 V v hv).1.1 (pull j a)
  refine ⟨W,V,_,_,_,_,w,v,i,j,k,hw,hv,hi,hj,H,T,_,_,M,b,f,hb,hr,hf,?_⟩
  obtain ⟨g,hg⟩ := (hr.1 W w hw).1.1 0
  change pull f b = pull j a at hf
  change pull g b = 0 at hg
  let c : PointedMap W W w w := ⟨ContinuousMap.const W w,rfl⟩
  have null := ((hr.1 W w hw).1.2 (f.comp k) (g.comp c)).mp (by
    change pull (f.comp k) b = pull (g.comp c) b
    rw [C3_6.pull_comp, hf, ← C3_6.pull_comp, ← C3_6.invariant
      (f := p.comp i) (g := j.comp k) H, C3_6.pull_comp, ha, pullZero,
      C3_6.pull_comp,hg,pullZero])
  rw [show (g.comp c).map = ContinuousMap.const W M.point from
    ContinuousMap.ext fun _ => g.point] at null
  exact null

lemma classOfSurjection [PathConnectedSpace X] [PathConnectedSpace Y]
    (hx : BAxes.Spec.TrivialLoops X) (hy : BAxes.Spec.TrivialLoops Y)
    (q : PointedMap X Y x y) (s : positivePi 1 Y y →* Multiplicative (ZMod 2))
    (hs : Surjective s) (hk : ∀ t, s (induced 1 q t) = 1) :
    ∃ (h : Hure.{u}) (a : cohom F.{u} 1 y), normalized h ∧ natural h ∧
      (∀ t, value h y a t = ULift.up (s t).toAdd) ∧ a ≠ 0 ∧ pull q a = 0 ∧ diagram h q a := by
  obtain ⟨h,hn,rep⟩ := C3_6.representability.{u}
  obtain ⟨a,ha⟩ := realizeCharacter hn y hy s
  have hz : pull q a = 0 := by
    apply (evalTwo x hx).injective
    rw [map_zero]
    apply LinearMap.ext
    intro z
    obtain ⟨t,rfl⟩ := (hureTwo hn x hx).1.surjective z
    change value h x (pull q a) t = 0
    rw [naturalValue hn X Y x y q a t,ha,hk]
    rfl
  refine ⟨h,a,hn,naturalValue hn,ha,?_,hz,?_⟩
  · obtain ⟨t,ht⟩ := hs (Multiplicative.ofAdd 1)
    have eq := ha t
    intro h0
    unfold value at eq
    rw [h0,map_zero,ht] at eq
    exact zero_ne_one (α := ZMod 2) (congrArg ULift.down eq)
  · obtain ⟨T,_,_,M,_⟩ := (C3_5.existence.{u}).1 F.{u} 1
    obtain ⟨_,⟨b,hb,_,hr⟩,_⟩ := rep F.{u} 1 T M
    exact makeDiagram q a hz M b hb hr

variable {E G : Type u} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]

lemma universalBoundary [ConnectedSpace G] {n : ℕ} (S : Manifold n .euclidean G)
    (L : LieStructure S) (e : EG G) :
    ∃ (P : PrincipalBundle G (BG G) (EG G)) (D : BFibration.Boundary P e),
      P.proj = EG.proj ∧ P.action = EG.action G ∧ PathConnectedSpace (BG G) ∧
      BAxes.Spec.TrivialLoops (BG G) ∧ ∀ n, Bijective (D.high n) := by
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  let : PathConnectedSpace G := PathConnectedSpace.of_locallyPathConnectedSpace
  have := components (X := G)
  obtain ⟨_,_,⟨P,hp,ha,hn⟩,hE,_⟩ := milnor.{u,u} G S L
  have hw := BFibration.weak_of_contractible (EG G)
  obtain ⟨D,hD⟩ := BFibration.boundary P hn e
  obtain ⟨hp',hi,_⟩ := hD hw
  refine ⟨P,D,hp,ha,hp',?_,hi⟩
  intro b
  obtain ⟨t,rfl⟩ := Classification.surj P b
  obtain ⟨R,hR⟩ := BFibration.boundary P hn t
  exact (hR hw).2.2.injective.subsingleton

theorem coverClass : Spec.result.{u} := by
  intro m n E G _ _ _ _ _ _ S R LS LR p hp hcard e
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace R.topologicalManifold
  obtain ⟨χ,hs,hk⟩ := BHigherCover.sign (pointed p) hp hcard
  obtain ⟨P,D,hP,aP,cP,lP,bP⟩ := universalBoundary S LS e
  obtain ⟨Q,L,hQ,aQ,cQ,lQ,bQ⟩ := universalBoundary R LR (EG.map p e)
  have baseComm (z : EG E) : Q.proj (EG.map p z) = BG.map p (P.proj z) := by
    rw [hQ,hP]
    rfl
  let q : PointedMap (BG E) (BG G) (P.proj e) (Q.proj (EG.map p e)) :=
    ⟨BG.map p,(baseComm e).symm⟩
  have hn := (BFibration.natural P Q e (EG.map p e) D L ⟨EG.map p,rfl⟩ q
    p.toMonoidHom p.continuous baseComm (by
      intro z t
      rw [aP,aQ]
      exact EG.map_act p z t)).1
  let s := χ.comp ((oneEquiv (1 : G)).toMonoidHom.comp (L.high 0))
  have sur : Surjective s := hs.comp ((oneEquiv (1 : G)).surjective.comp (bQ 0).2)
  have ker (t) : s (induced 1 q t) = 1 := by
    change χ (higherPiOneEquiv (1 : G) (L.high 0 (higherInduced (0+1) q t))) = 1
    rw [hn 0]
    change χ (higherPiOneEquiv (1 : G) (higherInduced 0 (pointed p) (D.high 0 t))) = 1
    rw [P202.Topology.higherPiOneNaturality E G 1 1 (pointed p)]
    apply MonoidHom.mem_ker.mp
    rw [hk]
    exact ⟨_,rfl⟩
  obtain ⟨h,a,ha⟩ := classOfSurjection lP lQ q s sur ker
  exact ⟨P,Q,D,L,q,χ,h,cP,cQ,a,hP,aP,hQ,aQ,rfl,lP,lQ,
    fun j => ⟨bP j,bQ j,hn j⟩,hs,hk,ha⟩

end JointTopology.Bundles.BCoverClass
