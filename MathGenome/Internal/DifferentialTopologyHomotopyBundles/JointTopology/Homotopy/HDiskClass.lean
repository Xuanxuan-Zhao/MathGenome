import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HDiskClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202Specs.Topology
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.RelativeFundamentalClass P202Specs.RelativeFundamentalClass.Triple
open P202Specs.ChainLES
open scoped unitInterval
namespace JointTopology.Homotopy.HDiskClass
open Spec HRel.Spec HMarkedDisk.Spec C1_2.Spec C1_1.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {x : A} {B : Set Y} {y : B} {n : ℕ}

theorem rep_eq {a b : relativeCube n A x} (h : cls a = cls b) (i : ℕ) :
    (R i).map (rep a) = (R i).map (rep b) := by
  obtain ⟨F⟩ := Quotient.exact h
  apply (JointTopology.Singular.relativeHomology_conditional ℤ ℤ
    (f := rep a) (g := rep b) ?_ (i : ℤ)).1
  refine ⟨{ toFun := fun p => F (p.1,p.2.down)
            continuous_toFun := F.continuous.comp
              (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
            map_zero_left := fun z => F.apply_zero z.down
            map_one_left := fun z => F.apply_one z.down }, ?_⟩
  intro t z
  change F (t,z.val.down) ∈ A
  rcases z.property with hj | ht
  · exact ((F.prop t).1 _ hj).symm ▸ x.property
  · exact (F.prop t).2 ht

def hurewicz (z : ∀ n, Volume.{u} (n+1)) : Family.{u} :=
  fun n X _ A x => Quotient.lift (fun a => (R (n+2)).map (rep a) (z n))
    (fun _ _ h => by rw [rep_eq (Quotient.sound h) (n+2)])

theorem onCube (z : ∀ n, Volume.{u} (n+1)) : formula z (hurewicz z) :=
  fun _ _ _ _ _ _ => rfl

theorem naturality (z : ∀ n, Volume.{u} (n+1)) : natural (hurewicz z) := by
  intro n X Y _ _ A B x y k s e a
  refine Quotient.inductionOn a ?_
  intro b
  let f : boundaryPair X A ⟶ boundaryPair Y B := ⟨TopCat.ofHom k, s⟩
  change (R (n+2)).map (rep b ≫ f) (z n) = _
  rw [Functor.map_comp]
  rfl

theorem degreeOfAbsolute {f : Absolute.{0}} (hf : sphereFormula f)
    (ha : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (x : X) g k,
      f n X x (g * k) = f n X x g + f n X x k) : Spec.degree := by
  intro n p q hq hb hi
  obtain ⟨e,he⟩ := hf n p q hq hb hi
  let S := Sphere (n+2)
  let down : TopCat.of (ULift S) ≅ TopCat.of S :=
    ⟨TopCat.ofHom ⟨ULift.down, continuous_uliftDown⟩,
     TopCat.ofHom ⟨ULift.up, continuous_uliftUp⟩, by rfl, by rfl⟩
  let E := ((H (n+2)).mapIso down).symm.toLinearEquiv.trans e
  let d : HPi.Spec.additivePi (n+1) _ p →+ ℤ := AddMonoidHom.mk'
    (fun a => E (f n S p a.toMul)) (by
      intro a b
      change E (f n S p (a.toMul * b.toMul)) = _
      rw [ha, map_add])
  have hd : ∀ (g : PointedMap _ _ p p) (a : CubeMap (n+2) p), a.val = g.map.comp q.val →
      d (Additive.ofMul (cubeClass a)) = E ((H (n+2)).map (TopCat.ofHom g.map) (E.symm 1)) := by
    intro g a h
    change E (f n S p (cubeClass a)) = _
    rw [he S p g a h]
    change E ((H (n+2)).map (down.hom ≫ TopCat.ofHom g.map) (e.symm 1)) = _
    rw [Functor.map_comp]
    rfl
  refine ⟨E,d,?_,hd⟩
  rw [hd ⟨ContinuousMap.id _,rfl⟩ q rfl]
  change E ((H (n+2)).map (𝟙 (TopCat.of S)) (E.symm 1)) = 1
  rw [(H (n+2)).map_id]
  exact E.apply_symm_apply _


abbrev proj (n : ℕ) (x : X) :=
  homologyMap (projection K (boundaryPair X {x})) ((n+2 : ℕ) : ℤ)

instance projIso (n : ℕ) (x : X) : IsIso (proj n x) := by
  let P := boundaryPair X {x}
  let i := ((n+2 : ℕ) : ℤ)
  let hs := shortExact_of_degreewise_shortExact (sequence K P)
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  haveI : Subsingleton P.sub := ⟨fun a b => Subtype.ext
    ((show a.val = x from a.property).trans (show b.val = x from b.property).symm)⟩
  have hz := P202.SingularDegreeZero.totallyDisconnectedHomology ℤ ℤ P.sub
  haveI : Mono (proj n x) :=
    (hs.homology_exact₂ i).mono_g ((hz i (by unfold i; omega)).eq_of_src _ _)
  haveI : Epi (proj n x) :=
    (hs.homology_exact₃ i (i-1) (by change i-1+1 = i; omega)).epi_f
      ((hz (i-1) (by unfold i; omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

def pt (x : X) : ({x} : Set X) := ⟨x,rfl⟩

def absolute (h : Family.{u}) : Absolute.{u} :=
  fun n X _ x a => inv (proj n x) (h n X {x} (pt x) (C1_2.inc (n+1) _ (pt x) a))

theorem specialization {h : Family.{u}} (ha : additive h) : specializes h (absolute h) := by
  intro n X _ x
  refine ⟨projIso n x, ?_, ?_⟩
  · obtain ⟨G,hl,_⟩ := C1_2.groups X {x} (pt x) n
    letI := G
    obtain ⟨j,hj⟩ := (C1_2.inclusion X {x} (pt x)).2 n G hl
    intro g k
    unfold absolute
    rw [← C1_2.incUnique hj, map_mul, ha n X _ _ G hl, map_add]
  · intro g
    refine ⟨C1_2.restrictCube (pt x) g, fun _ => rfl, ?_⟩
    let v := h n X _ (pt x) (cls (C1_2.restrictCube (pt x) g))
    change proj n x (inv (proj n x) v) = v
    rw [← ModuleCat.comp_apply, IsIso.inv_hom_id]
    rfl

open P202Specs.SmallChainHomology CategoryTheory.Limits Opposite
open scoped Simplicial
abbrev L := chainFunctor.{0,0,u} ℤ ℤ

variable {P Q : Pair.{u}} (U : OpenCover P.space Bool) (a b c d : P ⟶ Q)

def localSum : Prop :=
  ∀ i, (Set.EqOn a.map c.map (U.sets i) ∧ Set.EqOn b.map d.map (U.sets i)) ∨
    (Set.EqOn a.map d.map (U.sets i) ∧ Set.EqOn b.map c.map (U.sets i))

theorem smallSum (h : localSum U a b c d) :
    smallInclusion ℤ U ≫ (chainMap ℤ ℤ a.map + chainMap ℤ ℤ b.map) =
    smallInclusion ℤ U ≫ (chainMap ℤ ℤ c.map + chainMap ℤ ℤ d.map) := by
  ext k v
  let m := fun f : P ⟶ Q => (TopCat.toSSet.map f.map).app (op ⦋k⦌)
  change Finsupp.mapDomain (m a) v.val + Finsupp.mapDomain (m b) v.val =
    Finsupp.mapDomain (m c) v.val + Finsupp.mapDomain (m d) v.val
  simp only [Finsupp.mapDomain, Finsupp.sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨i,hi⟩ := (mem_smallModule ℤ U k v.val).mp v.property s hs
  have eq : ∀ f g : P ⟶ Q, Set.EqOn f.map g.map (U.sets i) → m f s = m g s := by
    intro f g e
    apply (simplexEquiv Q.space k).injective
    unfold m
    rw [P202.SingularChains.simplexEquiv_postcomp, P202.SingularChains.simplexEquiv_postcomp]
    exact ContinuousMap.ext fun x => e (hi ⟨x,rfl⟩)
  rcases h i with ⟨e,f⟩|⟨e,f⟩
  · rw [eq _ _ e,eq _ _ f]
  · rw [eq _ _ e,eq _ _ f,add_comm]

theorem smallRelativeSum (h : localSum U a b c d) :
    smallRelativeInclusion ℤ U P.subspace ≫ (relativeMap L a + relativeMap L b) =
    smallRelativeInclusion ℤ U P.subspace ≫ (relativeMap L c + relativeMap L d) := by
  apply (cancel_epi (cokernel.π (smallSubspaceInclusion ℤ U P.subspace))).mp
  have e : cokernel.π (smallSubspaceInclusion ℤ U P.subspace) ≫
      smallRelativeInclusion ℤ U P.subspace = smallInclusion ℤ U ≫ projection L P :=
    cokernel.π_desc _ _ _
  rw [← Category.assoc, e, ← Category.assoc _ (smallRelativeInclusion ..), e]
  simp only [Preadditive.comp_add, Category.assoc, projection_map]
  simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc] using
    congrArg (fun f => f ≫ projection L Q) (smallSum U a b c d h)

theorem homologySum (h : localSum U a b c d) (n : ℕ) :
    (R n).map a + (R n).map b = (R n).map c + (R n).map d := by
  let D := degreeEmbedding 0
  let e := P202.MayerVietoris.ordinaryRelativeExtensionNatIso.{0,u} ℤ
  let B := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) (n : ℤ)
  let t := smallRelativeInclusion ℤ U P.subspace
  haveI : QuasiIso t := by
    rw [quasiIso_iff]
    intro j
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (JointTopology.Singular.relativeEquivalence_conditional ℤ P.space Bool U P.subspace).2 j
  let ee := CategoryTheory.Functor.isoWhiskerRight e B
  apply (cancel_mono (ee.hom.app Q)).mp
  simp only [Preadditive.add_comp]
  erw [ee.hom.naturality a, ee.hom.naturality b, ee.hom.naturality c, ee.hom.naturality d]
  rw [← Preadditive.comp_add, ← Preadditive.comp_add]
  apply congrArg
  apply (cancel_epi (homologyMap (extendMap t D) (n : ℤ))).mp
  change homologyMap _ _ ≫ (homologyMap (extendMap (relativeMap L a) D) _ +
    homologyMap (extendMap (relativeMap L b) D) _) =
    homologyMap _ _ ≫ (homologyMap (extendMap (relativeMap L c) D) _ +
    homologyMap (extendMap (relativeMap L d) D) _)
  erw [← homologyMap_add, ← homologyMap_add, ← homologyMap_comp, ← homologyMap_comp, ← extendMap_add, ← extendMap_add, ← extendMap_comp, ← extendMap_comp]
  exact congrArg (fun f => homologyMap (extendMap f D) (n : ℤ)) (smallRelativeSum U a b c d h)


def baseCube (n : ℕ) (x : A) : relativeCube n A x :=
  ⟨ContinuousMap.const _ x.val, fun _ _ => rfl, fun _ _ => x.property⟩

theorem baseZero (n : ℕ) (x : A) (k : ℕ) :
    (R k).map (rep (baseCube n x)) = 0 := by
  let f := rep (baseCube n x)
  let g : (disk.{u} n).space ⟶ (boundaryPair X A).sub :=
    TopCat.ofHom (ContinuousMap.const _ x)
  have e : relativeMap K f = 0 := by
    apply (cancel_epi (projection K (disk n))).mp
    rw [projection_map, Limits.comp_zero]
    change K.map (g ≫ (boundaryPair X A).inclusion) ≫ _ = _
    rw [K.map_comp, Category.assoc, cokernel.condition, Limits.comp_zero]
  change homologyMap (relativeMap K f) (k : ℤ) = 0
  rw [e, homologyMap_zero]

def strips (i : Fin n) : OpenCover (disk.{u} n).space Bool where
  sets j := if j then {p | (p.down.1 i : ℝ) < 3/4} else {p | 1/4 < (p.down.1 i : ℝ)}
  isOpen j := by
    cases j
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt (by fun_prop) continuous_const
  covers p := by
    by_cases h : (p.down.1 i : ℝ) < 3/4
    · exact ⟨true,h⟩
    · exact ⟨false,show 1/4 < (p.down.1 i : ℝ) by linarith⟩

theorem pinch {i : Fin n} {f g l r w u v : relativeCube n A x}
    (hl : product i f (baseCube n x) l) (hr : product i (baseCube n x) g r)
    (hw : product i l r w) (hu : product i l (baseCube n x) u)
    (hv : product i (baseCube n x) r v) :
    localSum (strips i) (rep w) (rep (baseCube n x)) (rep u) (rep v) := by
  have left (z : UnitCube n) (t : I) (hz : (z i : ℝ) < 3/4) :
      w.val (z,t) = u.val (z,t) ∧ x.val = v.val (z,t) := by
    rw [hw,hu,hv]
    split_ifs with h
    · exact ⟨rfl,rfl⟩
    rw [hr]
    simp only [Function.update_self, Set.coe_projIcc]
    rw [if_pos (by change max (0:ℝ) (min 1 (2 * (z i : ℝ) - 1)) ≤ 1/2
                   exact max_le (by norm_num) (min_le_of_right_le (by linarith)))]
    exact ⟨rfl,rfl⟩
  have right (z : UnitCube n) (t : I) (hz : 1/4 < (z i : ℝ)) :
      w.val (z,t) = v.val (z,t) ∧ x.val = u.val (z,t) := by
    rw [hw,hu,hv]
    split_ifs with h
    · rw [hl]
      simp only [Function.update_self, Set.coe_projIcc]
      rw [if_neg (by change ¬max (0:ℝ) (min 1 (2 * (z i : ℝ))) ≤ 1/2
                     exact not_le.mpr (lt_max_of_lt_right (lt_min (by norm_num) (by linarith))))]
      exact ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  intro j
  cases j
  · exact Or.inr ⟨fun p hp => (right p.down.1 p.down.2 hp).1,
      fun p hp => (right p.down.1 p.down.2 hp).2⟩
  · exact Or.inl ⟨fun p hp => (left p.down.1 p.down.2 hp).1,
      fun p hp => (left p.down.1 p.down.2 hp).2⟩

theorem additivity (z : ∀ n, Volume.{u} (n+1)) : additive (hurewicz z) := by
  intro n X _ A x G
  letI := G
  intro law a b
  refine Quotient.inductionOn₂ a b ?_
  intro f g
  let o := baseCube (n+1) x
  have ho : cls o = 1 := by
    have he : product 0 o o o := by
      intro y t
      split <;> rfl
    have hh := C1_2.mulOfProduct law he
    exact mul_left_cancel (a := cls o) (hh.symm.trans (mul_one _).symm)
  obtain ⟨l,hl,el⟩ := law 0 f o
  obtain ⟨r,hr,er⟩ := law 0 o g
  obtain ⟨w,hw,ew⟩ := law 0 l r
  obtain ⟨u,hu,eu⟩ := law 0 l o
  obtain ⟨v,hv,ev⟩ := law 0 o r
  have e := homologySum _ _ _ _ _ (pinch hl hr hw hu hv) (n+2)
  rw [baseZero, add_zero] at e
  have ee : hurewicz z n X A x (cls w) =
      hurewicz z n X A x (cls u) + hurewicz z n X A x (cls v) :=
    congrArg (fun k => k (z n)) e
  rw [ew,eu,ev,el,er,ho,mul_one,one_mul,mul_one,one_mul] at ee
  exact ee

open P202Specs.CellularChains P202Specs.GoodPairQuotient Topology
open P202.Homology.CellularDegrees

def diskIso (n : ℕ) : disk.{u} n ≅ referenceDiskPair (n+1) := by
  let d := (HMarkedDisk.charts n).choose
  let e : ULift.{u} (Box n) ≃ₜ ULift.{u} (D n) :=
    Homeomorph.ulift.trans (d.trans Homeomorph.ulift.symm)
  refine P202.GoodPairQuotient.pairIsoOfHomeomorph _ _ e ?_
  intro z
  change z.down ∈ J n ∨ z.down ∈ T n ↔ ‖(d z.down).val‖ = 1
  rw [← (HMarkedDisk.charts n).choose_spec]
  simp only [rim, Set.mem_setOf_eq, P202.Cellular.Sphere, Metric.mem_sphere, dist_zero_right]
  rfl

theorem volumeEquiv (n : ℕ) : Nonempty (Volume.{u} n ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := (P202.Homology.DiskBridge.referenceDiskHomology.{0,0,u} ℤ ℤ
    (n+1) (n+1)).1 rfl
  exact ⟨((R (n+1)).mapIso (diskIso n)).toLinearEquiv.trans e⟩

theorem collapseIso {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    (y : Y) (f : referenceDiskPair (n+1) ⟶ boundaryPair Y {y})
    (s : Function.Surjective f.map)
    (pre : ∀ x, f.map x = y ↔ x ∈ (referenceDiskPair (n+1)).subspace)
    (fib : ∀ x z, f.map x = f.map z → x = z ∨ f.map x = y) :
    IsIso ((R (n+1)).map f) := by
  let P := referenceDiskPair.{u} (n+1)
  let Q := boundaryPair Y {y}
  let F : quotientSpace P → Y := Quotient.lift (s := collapseSetoid P) f.map (by
    intro x z h
    rcases h with rfl|⟨hx,hz⟩
    · rfl
    exact ((pre x).mpr hx).trans ((pre z).mpr hz).symm)
  have bij : Function.Bijective F := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x z h
      apply Quotient.sound
      rcases fib x z h with e|e
      · exact Or.inl e
      · exact Or.inr ⟨(pre x).mp e,(pre z).mp ((show f.map x = f.map z from h).symm.trans e)⟩
    · intro a
      obtain ⟨x,rfl⟩ := s a
      exact ⟨Quotient.mk _ x,rfl⟩
  letI : CompactSpace P.space := by
    change CompactSpace (ULift.{u} (P202.Cellular.Disk (n+1)))
    infer_instance
  letI : CompactSpace (quotientSpace P) :=
    (isQuotientMap_quotient_mk' (s := collapseSetoid P)).surjective.compactSpace continuous_quotient_mk'
  have hc : Continuous (Equiv.ofBijective F bij) :=
    continuous_quot_lift _ f.map.hom.continuous
  let E := hc.homeoOfEquivCompactToT2
  have he : ∀ x, x ∈ (quotientPair P).subspace ↔ E x ∈ Q.subspace := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    change quotientProjection P a ∈ quotientProjection P '' P.subspace ↔ f.map a = y
    refine ⟨?_,fun h => ⟨a,(pre a).mp h,rfl⟩⟩
    rintro ⟨b,hb,h⟩
    exact (congrArg F h).symm.trans ((pre b).mpr hb)
  let i := P202.GoodPairQuotient.pairIsoOfHomeomorph (quotientPair P) Q E he
  obtain ⟨x,hx⟩ := s y
  let b : P.sub := ⟨x,(pre x).mp hx⟩
  haveI : IsIso ((R (n+1)).map (quotientPairMap P)) :=
    (AttachingCalculation.diskQuotientRelativeIso ℤ ℤ (n+1) b).isIso_hom
  change IsIso ((R (n+1)).map (quotientPairMap P ≫ i.hom))
  rw [Functor.map_comp]
  infer_instance


open private joinCube joined from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk

def quotientRep {p : Sphere (n+2)} (q : CubeMap (n+2) p) :
    disk (n+1) ⟶ boundaryPair (ULift.{u} (Sphere (n+2))) {ULift.up p} :=
  ⟨TopCat.ofHom ⟨fun z => ULift.up (q.val (snoc z.down)),
    continuous_uliftUp.comp (q.val.continuous.comp (C1_2.snocContinuous.comp continuous_uliftDown))⟩,
    fun z hz => congrArg ULift.up (q.property _ (C1_2.snocBoundary z.down hz))⟩

theorem quotientRepIso {p : Sphere (n+2)} (q : CubeMap (n+2) p)
    (hq : IsQuotientMap q.val) (hb : ∀ z, q.val z = p ↔ z ∈ CubeBoundary (n+2))
    (hi : ∀ s t, q.val s = q.val t → s = t ∨ q.val s = p) :
    IsIso ((R (n+2)).map (quotientRep.{u} q)) := by
  let i := diskIso.{u} (n+1)
  let f := quotientRep.{u} q
  have inv (x : (disk.{u} (n+1)).space) : i.inv.map (i.hom.map x) = x :=
    congrArg (fun k : disk (n+1) ⟶ disk (n+1) => k.map x) i.hom_inv_id
  have back (x : (referenceDiskPair.{u} (n+2)).space) : i.hom.map (i.inv.map x) = x :=
    congrArg (fun k : referenceDiskPair (n+2) ⟶ referenceDiskPair (n+2) => k.map x) i.inv_hom_id
  haveI : IsIso ((R (n+2)).map (i.inv ≫ f)) := by
    apply collapseIso
    · intro y
      obtain ⟨z,hz⟩ := hq.surjective y.down
      obtain ⟨w,rfl⟩ := (joinCube (n+1)).surjective z
      refine ⟨i.hom.map (ULift.up w), ?_⟩
      change f.map (i.inv.map (i.hom.map _)) = y
      rw [inv]
      exact ULift.ext hz
    · intro x
      change ULift.up (q.val (snoc (i.inv.map x).down)) = ULift.up p ↔ _
      rw [ULift.up_inj, hb]
      refine (joined _).trans ⟨fun h => ?_,fun h => i.inv.mapsTo h⟩
      have h' := i.hom.mapsTo (show i.inv.map x ∈ (disk (n+1)).subspace from h)
      rwa [back] at h'
    · intro x y e
      rcases hi _ _ (congrArg ULift.down e) with h|h
      · left
        rw [← back x, ← back y]
        exact congrArg i.hom.map (ULift.ext ((joinCube (n+1)).injective h))
      · exact Or.inr (congrArg ULift.up h)
  have e : f = i.hom ≫ (i.inv ≫ f) := by simp
  change IsIso ((R (n+2)).map f)
  rw [e,Functor.map_comp]
  infer_instance

def volumes (n : ℕ) := Volume.{u} (n+1) ≃ₗ[ℤ] ℤ

def classes (e : ∀ n, volumes.{u} n) (n : ℕ) : Volume.{u} (n+1) :=
  (show Volume.{u} (n+1) ≃ₗ[ℤ] ℤ from e n).symm 1

theorem sphere (E : ∀ n, volumes.{u} n) :
    sphereFormula (absolute (hurewicz (classes E))) := by
  intro n p q hq hb hi
  let S := ULift.{u} (Sphere (n+2))
  let y : S := ULift.up p
  let Q := quotientRep.{u} q
  haveI := quotientRepIso.{u} q hq hb hi
  let e : (H (n+2)).obj (TopCat.of S) ≃ₗ[ℤ] ℤ :=
    (asIso (proj n y)).toLinearEquiv.trans
      ((asIso ((R (n+2)).map Q)).symm.toLinearEquiv.trans (E n))
  refine ⟨e, ?_⟩
  intro X _ x g a ha
  let k : C(S,X) := ⟨fun z => g.map z.down, g.map.continuous.comp continuous_uliftDown⟩
  let r : boundaryPair S {y} ⟶ boundaryPair X {x} :=
    ⟨TopCat.ofHom k, by rintro z (rfl : z = y); exact g.point⟩
  have eq : rep (C1_2.restrictCube (pt x) a) = Q ≫ r := by
    apply PairMap.ext
    ext z
    exact DFunLike.congr_fun ha (snoc z.down)
  have sq : (H (n+2)).map (TopCat.ofHom k) ≫ proj n x = proj n y ≫ (R (n+2)).map r := by
    exact (by
      have h := congrArg (fun w => homologyMap w ((n+2 : ℕ) : ℤ)) (projection_map K r)
      rw [homologyMap_comp, homologyMap_comp] at h
      exact h.symm)
  let z := classes E n
  change inv (proj n x) ((R (n+2)).map (rep (C1_2.restrictCube (pt x) a)) z) =
    (H (n+2)).map (TopCat.ofHom k) (inv (proj n y) ((R (n+2)).map Q z))
  rw [eq,Functor.map_comp,ModuleCat.comp_apply]
  have ee : (R (n+2)).map r ≫ inv (proj n x) = inv (proj n y) ≫ (H (n+2)).map (TopCat.ofHom k) := by
    apply (cancel_mono (proj n x)).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, sq,
      IsIso.inv_hom_id_assoc]
  exact congrArg (fun m => m ((R (n+2)).map Q z)) ee

abbrev sides (n : ℕ) : Set (ULift.{u} (Box n)) := ULift.down ⁻¹' J n
abbrev shell (n : ℕ) : Set (ULift.{u} (Box n)) := (disk n).subspace
abbrev wall (n : ℕ) := subspacePair (sides.{u} n) (shell n)
theorem subsetShell (n : ℕ) : sides.{u} n ⊆ shell n := fun _ h => Or.inl h

def cut (n : ℕ) : P202Specs.Excision.Data.{u} where
  pair := wall n
  removed := {p | p.val.down.2 = 0}
  subset := fun _ h => Or.inr h
  closure_subset := by
    have hc : Continuous (fun p : (wall.{u} n).space => p.val.down.2) := by fun_prop
    rw [(isClosed_eq hc (continuous_const (y := (0 : I)))).closure_eq]
    intro p hp
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_ne_fun hc (continuous_const (y := (1 : I)))).mem_nhds
        (show p.val.down.2 ≠ 1 by rw [show p.val.down.2 = 0 from hp]; exact zero_ne_one)) ?_)
    intro q h
    exact Or.resolve_right q.property h

def liftFace (n : ℕ) : disk n ⟶ (cut.{u} (n+1)).excised :=
  ⟨TopCat.ofHom ⟨fun z => ⟨⟨ULift.up (snoc z.down,1), Or.inr rfl⟩, one_ne_zero⟩,
    ((continuous_uliftUp.comp ((C1_2.snocContinuous.comp continuous_uliftDown).prodMk
      continuous_const)).subtype_mk _).subtype_mk _⟩,
    fun z hz => Or.inl (C1_2.snocBoundary z.down hz)⟩

def lowerFace (n : ℕ) : (cut.{u} (n+1)).excised ⟶ disk n :=
  ⟨TopCat.ofHom ⟨fun z => ULift.up ((joinCube n).symm z.val.val.down.1), by fun_prop⟩, by
    intro z hz
    apply (joined _).mp
    erw [Homeomorph.apply_symm_apply]
    exact Or.resolve_right hz z.property⟩

def face (n : ℕ) : disk n ⟶ wall.{u} (n+1) :=
  liftFace n ≫ (cut (n+1)).inclusion

theorem faceInv (n : ℕ) : liftFace.{u} n ≫ lowerFace n = 𝟙 _ := by
  apply PairMap.ext
  ext z
  exact ULift.ext ((joinCube n).symm_apply_apply z.down)

def raisePoint (n : ℕ) (t : I) (z : (cut.{u} n).excised.space) :
    (cut.{u} n).excised.space :=
  ⟨⟨ULift.up (z.val.val.down.1,max z.val.val.down.2 t), by
      rcases z.val.property with (h|h)|h
      · exact Or.inl (Or.inl h)
      · exact (z.property h).elim
      · right
        change max z.val.val.down.2 t = 1
        rw [show z.val.val.down.2 = 1 from h,max_eq_left unitInterval.le_one']⟩, by
    intro e
    apply z.property
    exact le_antisymm ((le_max_left _ _).trans (le_of_eq e)) (unitInterval.nonneg _)⟩

theorem faceIso (n k : ℕ) : IsIso ((R k).map (face.{u} n)) := by
  have h : P202Specs.PrismHomotopy.PairHomotopy
      (𝟙 (cut.{u} (n+1)).excised) (lowerFace n ≫ liftFace n) := by
    refine ⟨{ toFun := fun p => raisePoint (n+1) p.1 p.2
              continuous_toFun := by unfold raisePoint; fun_prop
              map_zero_left := ?_
              map_one_left := ?_ }, ?_⟩
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      apply ULift.ext
      exact Prod.ext rfl (max_eq_left (unitInterval.nonneg _))
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      apply ULift.ext
      exact Prod.ext ((joinCube n).apply_symm_apply z.val.val.down.1).symm
        (max_eq_right (unitInterval.le_one _))
    · intro t z
      exact Or.inl (Or.resolve_right z.property z.val.property)
  haveI : IsIso ((R k).map (liftFace.{u} n)) := by
    refine ⟨(R k).map (lowerFace n), ?_, ?_⟩
    · rw [← Functor.map_comp,faceInv,(R k).map_id]
    · rw [← Functor.map_comp, ← (R k).map_id]
      exact (JointTopology.Singular.relativeHomology_conditional ℤ ℤ h (k : ℤ)).1.symm
  haveI := JointTopology.Singular.ordinaryExcision_conditional ℤ (cut.{u} (n+1))
  haveI : IsIso ((R k).map (cut.{u} (n+1)).inclusion) := by
    change IsIso (homologyMap (relativeMap K (cut.{u} (n+1)).inclusion) (k : ℤ))
    infer_instance
  unfold face
  rw [Functor.map_comp]
  infer_instance

abbrev sidePair (n : ℕ) := boundaryPair _ (sides.{u} n)

theorem sideZero (n k : ℕ) : IsZero ((R.{u} k).obj (sidePair n)) := by
  let P := sidePair.{u} n
  let g : P.space ⟶ P.sub := TopCat.ofHom
    ⟨fun z => ⟨ULift.up (z.down.1,0),Or.inr rfl⟩, by fun_prop⟩
  let f : P ⟶ P := ⟨g ≫ P.inclusion,fun z _ => (g z).property⟩
  have e : relativeMap K f = 0 := by
    apply (cancel_epi (projection K P)).mp
    rw [projection_map, Limits.comp_zero]
    change K.map (g ≫ P.inclusion) ≫ _ = _
    rw [K.map_comp, Category.assoc, cokernel.condition, Limits.comp_zero]
  have h : P202Specs.PrismHomotopy.PairHomotopy (𝟙 P) f := by
    refine ⟨{ toFun := fun p => ULift.up (p.2.down.1,min p.2.down.2 (unitInterval.symm p.1))
              continuous_toFun := by change Continuous (fun p : I × ULift.{u} (Box n) => ULift.up.{u} (p.2.down.1,min p.2.down.2 (unitInterval.symm p.1))); fun_prop
              map_zero_left := fun z => ULift.ext (Prod.ext rfl (by
                change min z.down.2 (unitInterval.symm 0) = z.down.2
                rw [unitInterval.symm_zero,min_eq_left unitInterval.le_one']))
              map_one_left := fun z => ULift.ext (Prod.ext rfl (by
                change min z.down.2 (unitInterval.symm 1) = 0
                rw [unitInterval.symm_one,min_eq_right unitInterval.nonneg'])) }, ?_⟩
    intro t z
    rcases z.property with hz|hz
    · exact Or.inl hz
    · right
      change min z.val.down.2 (unitInterval.symm t) = 0
      rw [hz,min_eq_left unitInterval.nonneg']
  rw [IsZero.iff_id_eq_zero]
  rw [← (R k).map_id]
  refine (JointTopology.Singular.relativeHomology_conditional ℤ ℤ h (k : ℤ)).1.trans ?_
  change homologyMap (relativeMap K f) (k : ℤ) = 0
  rw [e,homologyMap_zero]

open P202.RelativeFundamentalClass.Triple

def delta (n : ℕ) : Volume.{u} (n+1) ⟶ (R (n+1)).obj (wall (n+1)) :=
  connecting (triple_degreewiseShortExact K (subsetShell (n+1)))
    ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (by simp; omega)

instance deltaIso (n : ℕ) : IsIso (delta.{u} n) :=
  triple_connecting_isIso K (subsetShell (n+1)) _ _ (by simp; omega)
    (sideZero (n+1) (n+2)) (sideZero (n+1) (n+1))

def orientation : ∀ n, Volume.{u} n ≃ₗ[ℤ] ℤ :=
  Nat.rec (motive := fun n => Volume.{u} n ≃ₗ[ℤ] ℤ) (Classical.choice (volumeEquiv 0))
    (fun n prev => by
      haveI := faceIso.{u} n (n+1)
      exact (asIso (delta n)).toLinearEquiv.trans
        ((asIso ((R (n+1)).map (face n))).symm.toLinearEquiv.trans prev))

def ordered (n : ℕ) : volumes.{u} n := orientation (n+1)

theorem orientedBoundary (n : ℕ) :
    delta (n+1) (classes ordered.{u} (n+1)) =
      (R (n+2)).map (face (n+1)) (classes ordered n) := by
  haveI := faceIso.{u} (n+1) (n+2)
  let v := (R (n+2)).map (face (n+1)) (classes ordered.{u} n)
  change delta (n+1) ((orientation (n+2)).symm 1) = v
  change delta (n+1) (inv (delta (n+1)) v) = v
  rw [← ModuleCat.comp_apply, IsIso.inv_hom_id]
  rfl

open P202Specs.RelativeFundamentalClass.CollarLocalization

theorem boundaryFormula : compatible (hurewicz (classes ordered.{u})) := by
  intro n X _ A B s x b c
  refine ⟨triple_degreewiseShortExact K s, ?_⟩
  intro a
  let t := C1_2.restrictCube c (topFace a)
  refine ⟨t, fun _ => rfl, ?_⟩
  let f : C(ULift.{u} (Box (n+2)),X) := (rep a).map.hom
  have hs : Set.MapsTo f (sides (n+2)) A := by
    intro p hp
    change a.val p.down ∈ A
    rw [a.property.1 p.down hp]
    exact x.property
  have hb : Set.MapsTo f (shell (n+2)) B := (rep a).mapsTo
  let r := subspacePairMap f hs hb
  have h := P202.RelativeFundamentalClass.CollarLocalization.tripleSequenceMap_connecting
    K f (subsetShell (n+2)) s hs hb ((n+3 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ) (by simp; omega)
  let z := classes ordered.{u} (n+1)
  have eq : (R (n+2)).map r (delta (n+1) z) =
      connecting (triple_degreewiseShortExact K s) ((n+3 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ)
        (by simp; omega) ((R (n+3)).map (rep a) z) :=
    congrArg (fun k => k z) h
  refine eq.symm.trans ?_
  unfold z
  rw [orientedBoundary, ← ModuleCat.comp_apply, ← Functor.map_comp]
  rfl

theorem construction : Spec.construction.{u} := by
  let z := classes ordered.{u}
  refine ⟨z, hurewicz z, absolute (hurewicz z), ?_, onCube z, naturality z,
    additivity z, boundaryFormula, specialization (additivity z), sphere ordered⟩
  exact fun n => ⟨orientation (n+1), (orientation (n+1)).apply_symm_apply 1⟩

theorem degree : Spec.degree := by
  obtain ⟨_,_,_,_,_,_,_,_,hs,hf⟩ := construction.{0}
  exact degreeOfAbsolute hf (fun n X _ x => (hs n X x).2.1)
end JointTopology.Homotopy.HDiskClass
