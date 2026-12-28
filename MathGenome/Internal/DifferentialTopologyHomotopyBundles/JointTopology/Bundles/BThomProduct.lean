import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BThomProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLocalEZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFreeSplit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_1
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleBoundary
noncomputable section
open CategoryTheory HomologicalComplex
open P202Specs.LocalOrientation
open P202Specs.SingularChains (Simplex)
open P202Specs.AlexanderWhitney
open P202Specs.ThomClass (modelPair)
open Top03Specs.LocalSingular (postcompose)
open JointTopology.LocalSystems
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JointTopology.ThomProduct
open ThomProductSpec
open Bundles.BFreeSplit ThomSpec BundleOrientationSpec BOrientationSpec LinearSignSpec
universe u v w
set_option backward.defeqAttrib.useBackward true

theorem overlap : overlapType.{w} := by
  intro B _ V O i j x hi hj a b ha ga hb gb s
  have h : a = s • b := BOrientation.transition V x _ _ a b ha hb
  refine ⟨by rw [h, map_zsmul], ?_⟩
  intro f g hf hg
  have ss : s * s = 1 := by
    unfold s sign
    split <;> norm_num
  constructor
  · apply BundleOrientation.ext_gen ga
    rw [hf, LinearMap.smul_apply, h, map_zsmul, hg, smul_smul, ss, one_smul]
  · intro z
    constructor
    · obtain ⟨t,ht⟩ := ga.2 z
      have ht' : t • a = z := (int_smul_eq_zsmul (H V x).isModule t a).symm.trans ht
      rw [← ht',map_zsmul,hf,smul_eq_mul,mul_one,map_zsmul]
    · obtain ⟨t,ht⟩ := gb.2 z
      have ht' : t • b = z := (int_smul_eq_zsmul (H V x).isModule t b).symm.trans ht
      rw [← ht',map_zsmul,hg,smul_eq_mul,mul_one,map_zsmul]

theorem identity : ThomProductSpec.identityType.{w} := by
  intro r e C g
  let E := (singleObjHomologySelfIso (.down ℤ) (r : ℤ) integers.{w}).symm ≪≫
    e.toHomologyIso (r : ℤ)
  refine ⟨E.isIso_hom, ?_⟩
  intro z
  have h : C.homologyπ r ≫ E.inv =
      C.iCycles r ≫ e.inv.f r ≫ (singleObjXSelf (.down ℤ) (r : ℤ) integers).hom := by
    change C.homologyπ r ≫ homologyMap e.inv r ≫
      (singleObjHomologySelfIso (.down ℤ) (r : ℤ) integers).hom = _
    rw [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
      singleObjCyclesSelfIso_hom, cyclesMap_i_assoc]
  have hv := ConcreteCategory.congr_hom h z
  change E.inv (C.homologyπ r z) = (singleObjXSelf (.down ℤ) (r : ℤ) integers).hom (e.inv.f r (C.iCycles r z)) at hv
  rw [← hv, ← map_zsmul]
  have hx (t : integers.{w}) : t.down • (ULift.up 1 : integers.{w}) = t := by
    apply ULift.ext
    change t.down • (1 : ℤ) = t.down
    simp
  rw [hx]
  exact E.inv_hom_id_apply _

theorem unit : unitType.{w} := by
  intro r e X L
  let a : RelativeCochain (base X) L 0 := ⟨fun _ => (1 : ℤ), by
    intro s hs
    exact (hs (Top03Specs.LocalSingular.initial _)).elim⟩
  have ha : a ∈ cycles ℤ (base X) L 0 := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext s
    change coboundary L 0 a.val s = 0
    rw [Compare.coboundary_eval, Fin.sum_univ_two]
    change (1 : ℤ) • (1 : ℤ) + (-1 : ℤ) • (1 : ℤ) = 0
    norm_num
  refine ⟨⟨a,ha⟩, fun _ => rfl, ?_⟩
  intro s
  unfold right
  rw [Int.cast_id]
  exact mul_one (weight e _)

variable {r n p q : ℕ} (e : Split.{w} r)
abbrev K (r q : ℕ) := (fiberChains.{w} r).X q
abbrev bd (r q : ℕ) := (fiberChains.{w} r).d (q+1 : ℕ) q
abbrev h (q : ℕ) := e.homotopyInvHomId.hom q (q+1 : ℕ)
abbrev proj (q : ℕ) := e.inv.f q ≫ e.hom.f q
abbrev lineIso (r : ℕ) := singleObjXSelf (.down ℤ) (r : ℤ) integers.{w}
def z := e.hom.f r ((lineIso r).inv (ULift.up 1))
def val (x : K.{w} r r) := ((lineIso r).hom (e.inv.f r x)).down

lemma proj_ne (q : ℕ) (hq : q ≠ r) : proj e q = 0 := by
  have hh := (isZero_single_obj_X (.down ℤ) (r : ℤ) integers (q : ℤ)
    (by omega)).eq_of_tgt (e.inv.f q) 0
  unfold proj
  rw [hh, Limits.zero_comp]

lemma proj_self (x : K.{w} r r) : proj e r x = val e x • z e := by
  unfold z
  rw [← map_zsmul, ← map_zsmul]
  have hx : val e x • (ULift.up 1 : integers.{w}) = (lineIso r).hom (e.inv.f r x) := by
    apply ULift.ext
    change val e x • (1 : ℤ) = val e x
    simp
  rw [hx, Iso.hom_inv_id_apply]
  rfl

lemma val_bd (x : K.{w} r (r+1)) : val e (bd r r x) = 0 := by
  have hh : bd r r ≫ e.inv.f r = 0 := by
    rw [← e.inv.comm]
    exact Limits.comp_zero
  unfold val
  have hv : e.inv.f r (bd r r x) = 0 := ConcreteCategory.congr_hom hh x
  rw [hv]
  simp

lemma contract (q : ℕ) (x : K.{w} r (q+1)) :
    proj e (q+1) x = h e q (bd r q x) + bd r (q+1) (h e (q+1) x) + x := by
  have hh := e.homotopyInvHomId.comm (q+1 : ℕ)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (q+1 : ℕ) (q : ℤ) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (q+2 : ℕ) (q+1 : ℕ) by simp; omega)] at hh
  exact ConcreteCategory.congr_hom hh x

lemma contract_zero (x : K.{w} r 0) :
    proj e 0 x = bd r 0 (h e 0 x) + x := by
  have hh := e.homotopyInvHomId.comm 0
  have hn := (P202.RelativeSingularChains.ordinary_negative ℤ ℤ
    (modelPair.{w} r) (-1) (by omega)).1
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by simp),
    hn.eq_of_tgt ((fiberChains r).d 0 (-1)) 0, Limits.zero_comp, zero_add] at hh
  exact ConcreteCategory.congr_hom hh x

lemma z_bd (e : Split.{w} (r+1)) : bd (r+1) r (z e) = 0 := by
  have hh : e.hom.f (r+1 : ℕ) ≫ bd (r+1) r = 0 := by
    rw [e.hom.comm]
    exact Limits.zero_comp
  exact ConcreteCategory.congr_hom hh ((lineIso (r+1)).inv (ULift.up 1))

lemma val_z : val e (z e) = 1 := by
  have hh := e.homotopyHomInvId.comm (r : ℤ)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r-1 : ℤ) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (r+1 : ℤ) r by simp)] at hh
  change e.hom.f r ≫ e.inv.f r = (0 ≫ _) + (_ ≫ 0) + 𝟙 _ at hh
  rw [Limits.zero_comp, Limits.comp_zero, zero_add, zero_add] at hh
  have ht : e.inv.f r (z e) = (lineIso r).inv (ULift.up 1) :=
    ConcreteCategory.congr_hom hh _
  unfold val
  rw [ht, Iso.inv_hom_id_apply]

open BLocalEZ
open scoped TensorProduct
open P202Specs.SingularChains (Chains face)
variable {X : TopCat.{w}} {R : Type u} [CommRing R] (L : System.{u,v} R X)
abbrev TC (r n : ℕ) := Sec L (A.{w} r) (T n)
variable {L}
def read (c : TC L r n) (p q : ℕ) (hp : p+q=n) (x : K.{w} r q) : Cochain L p :=
  fun s => ((homIso L (A r) n).symm c ⟨(p,q),hp⟩ s) (coords (modelPair r) q x)

lemma read_gen (c : TC L r n) (p q : ℕ) (hp : p+q=n)
    (s : Simplex X p) (t : Simplex (Y r) q) :
    read c p q hp (BundleOrientation.project (modelPair r) (Finsupp.single t 1)) s =
      evalT L (A r) c ⟨(p,q),hp⟩ s t := by
  unfold read
  rw [BundleOrientation.coords_project]
  have hh := homSection_eval L (A r) ((homIso L (A r) n).symm c)
  change evalT L (A r) (homIso L (A r) n _) = _ at hh
  rw [LinearEquiv.apply_symm_apply] at hh
  rw [hh]
  rfl

lemma ext {c d : TC L r n}
    (hh : ∀ p q hp x, read c p q hp x = read d p q hp x) : c = d := by
  apply injT
  funext i s t
  obtain ⟨⟨p,q⟩,hp⟩ := i
  rw [← read_gen, ← read_gen, hh]

open BundleOrientation (project coords_project project_bd)
variable (d : Data.{w})
abbrev δ {n : ℕ} := dual L (A.{w} r) (d.dt n)

lemma repr (x : K.{w} r q) : ∃ a, project (modelPair r) (n := q) a = x := by
  obtain ⟨a,ha⟩ := (fiberSub (A r) q).mkQ_surjective (coords (modelPair r) q x)
  exact ⟨a,(coords (modelPair r) q).injective ((coords_project _ _ _).trans ha)⟩

abbrev raw (r q : ℕ) := P202Specs.SingularChains.Chains ℤ (Y.{w} r) q
abbrev atom {Z : TopCat.{w}} (s : Simplex Z p) := Finsupp.single s (1 : ℤ)
abbrev block {Z : TopCat.{w}} (hp : p+q=n) (s : Simplex Z p) (a : raw.{w} r q) :
    Total ℤ Z (Y r) n :=
  Pi.single (⟨(p,q),hp⟩ : Diagonal n) (atom s ⊗ₜ[ℤ] a)

lemma block_read (c : TC L r n) (hp : p+q=n) (s : Simplex X p) (a : raw.{w} r q) :
    c.val p s (block hp (unitS p) a) = read c p q hp (project (modelPair r) a) s := by
  let f : raw.{w} r q →ₗ[ℤ] Fiber L s :=
    (c.val p s).comp ((LinearMap.single ℤ
      (fun i : Diagonal n => Summand ℤ (D.{w} p) (Y r) i.val.1 i.val.2)
      ⟨(p,q),hp⟩).comp (TensorProduct.mk ℤ _ _ (atom (unitS p))))
  let g : raw.{w} r q →ₗ[ℤ] Fiber L s :=
    ((homIso L (A r) n).symm c ⟨(p,q),hp⟩ s).comp (fiberSub (A r) q).mkQ
  have hh : f = g := by
    apply (Finsupp.basisSingleOne : Module.Basis (Simplex (Y r) q) ℤ (raw.{w} r q)).ext
    intro t
    have he := read_gen c p q hp s t
    unfold read at he
    rw [coords_project] at he
    exact he.symm
  unfold read
  rw [coords_project]
  exact LinearMap.congr_fun hh a
lemma face_read (c : TC L r n) (hp : p+q=n) (s : Simplex X (p+1)) (i : Fin (p+2)) (a : raw.{w} r q) :
    c.val (p+1) s (block hp (face i (unitS (p+1))) a) = (faceTransport L i s).symm (read c p q hp (project (modelPair r) a) (face i s)) := by
  let f : raw.{w} r q →ₗ[ℤ] Fiber L s :=
    (c.val (p+1) s).comp ((LinearMap.single ℤ
      (fun i : Diagonal n => Summand ℤ (D.{w} (p+1)) (Y r) i.val.1 i.val.2)
      ⟨(p,q),hp⟩).comp (TensorProduct.mk ℤ _ _ (atom (face i (unitS (p+1))))))
  let g : raw.{w} r q →ₗ[ℤ] Fiber L s :=
    ((faceTransport L i s).symm.toLinearMap.restrictScalars ℤ).comp (((homIso L (A r) n).symm c ⟨(p,q),hp⟩ (face i s)).comp (fiberSub (A r) q).mkQ)
  have hh : f = g := by
    apply (Finsupp.basisSingleOne : Module.Basis (Simplex (Y r) q) ℤ (raw.{w} r q)).ext
    intro t
    have he := read_gen c p q hp (face i s) t
    unfold read at he
    rw [coords_project] at he
    exact (readT L (A r) c s ⟨(p,q),hp⟩ (face i (unitS (p+1))) t).trans (congrArg (faceTransport L i s).symm he.symm)
  unfold read
  rw [coords_project]
  exact LinearMap.congr_fun hh a

lemma horizontal (c : TC L r n) (hp : p+q=n) (s : Simplex X (p+1)) (a : raw.{w} r q) :
    c.val _ s (Pi.single (⟨(p,q),hp⟩ : Diagonal n)
      (leftBoundary ℤ (D (p+1)) (Y r) p q (atom (unitS (p+1)) ⊗ₜ[ℤ] a))) =
      coboundary L p (read c p q hp (project (modelPair r) a)) s := by
  let F := (c.val _ s).comp ((LinearMap.single ℤ
    (fun i : Diagonal n => Summand ℤ (D.{w} (p+1)) (Y r) i.val.1 i.val.2)
    ⟨(p,q),hp⟩).comp ((TensorProduct.mk ℤ _ _).flip a))
  change F (P202Specs.SingularChains.boundary ℤ ℤ _ p (atom (unitS (p+1)))) = _
  unfold atom
  rw [P202.SingularChains.boundary_single, map_sum, Compare.coboundary_eval]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun x : Fiber L s => (-1 : ℤ)^i.val • x) (face_read c hp s i a)

lemma vertical (c : TC L r n) (hp : p+q=n) (s : Simplex X p) (a : raw.{w} r (q+1)) :
    c.val _ s (Pi.single (⟨(p,q),hp⟩ : Diagonal n)
      (rightBoundary ℤ (D p) (Y r) p q (atom (unitS p) ⊗ₜ[ℤ] a))) =
      read c p q hp (bd r q (project (modelPair r) a)) s := by
  unfold bd Bundles.BFreeSplit.fiberChains
  rw [project_bd]
  exact block_read c hp s _

open P202.ShuffleBoundary
lemma δread (c : TC L r n) (hp : p+1+(q+1)=n+1) (x : K.{w} r (q+1)) :
    read (δ d c) (p+1) (q+1) hp x =
      coboundary L p (read c p (q+1) (by omega) x) +
        (-1 : ℤ)^(p+1) • read c (p+1) q (by omega) (bd r q x) := by
  obtain rfl : p+q+1=n := by omega
  obtain ⟨a,rfl⟩ := repr x
  funext s
  rw [← block_read]
  change c.val _ s ((d.dt _).app _ _ (block hp (unitS (p+1)) a)) = _
  unfold block
  erw [d.dt_eq, totalBoundary_single_positive, map_add, map_zsmul, horizontal, vertical]
  rfl

lemma δleft (c : TC L r n) (hp : 0+(q+1)=n+1) (x : K.{w} r (q+1)) :
    read (δ d c) 0 (q+1) hp x = read c 0 q (by omega) (bd r q x) := by
  obtain rfl : q=n := by omega
  obtain ⟨a,rfl⟩ := repr x
  funext s
  rw [← block_read]
  change c.val _ s ((d.dt _).app _ _ (block hp (unitS 0) a)) = _
  unfold block
  erw [d.dt_eq, totalBoundary_single_zero_left, vertical]

lemma δright (c : TC L r n) (hp : p+1+0=n+1) (x : K.{w} r 0) :
    read (δ d c) (p+1) 0 hp x = coboundary L p (read c p 0 (by omega) x) := by
  obtain rfl : p=n := by omega
  obtain ⟨a,rfl⟩ := repr x
  funext s
  rw [← block_read]
  change c.val _ s ((d.dt _).app _ _ (block hp (unitS (p+1)) a)) = _
  unfold block
  erw [d.dt_eq, totalBoundary_single_zero_right, horizontal]

@[simp] lemma read_zero (hp : p+q=n) (x : K.{w} r q) :
    read (0 : TC L r n) p q hp x = 0 := by
  funext s
  simp [read]

@[simp] lemma read_nil (c : TC L r n) (hp : p+q=n) :
    read c p q hp 0 = 0 := by
  funext s
  simp [read]

lemma read_plus (c : TC L r n) (hp : p+q=n) (x y : K.{w} r q) :
    read c p q hp (x+y) = read c p q hp x + read c p q hp y := by
  funext s
  simp [read]

lemma read_mul (c : TC L r n) (hp : p+q=n) (x : K.{w} r q) (t : ℤ) :
    read c p q hp (t • x) = t • read c p q hp x := by
  funext s
  simp only [read, map_zsmul, Pi.smul_apply]

lemma read_sub (c b : TC L r n) (hp : p+q=n) (x : K.{w} r q) :
    read (c-b) p q hp x = read c p q hp x - read b p q hp x := by
  funext s
  simp [read]

def liftH (q : ℕ) : BLocalEZ.fiberChains (A.{w} r) q →ₗ[ℤ]
    BLocalEZ.fiberChains (A.{w} r) (q+1) :=
  BundleOrientation.asLinear {
    toFun := fun x => coords (modelPair r) (q+1) (h e q ((coords (modelPair r) q).symm x))
    map_zero' := by erw [map_zero, map_zero, map_zero]
    map_add' := by intros; erw [map_add, map_add, map_add] }

lemma liftH_coords (x : K.{w} r q) :
    liftH e q (coords (modelPair r) q x) = coords (modelPair r) (q+1) (h e q x) :=
  congrArg (fun y => coords (modelPair r) (q+1) (h e q y))
    ((coords (modelPair r) q).symm_apply_apply x)

def Ht (c : TC L r (n+1)) : TC L r n :=
  homIso L (A r) n (fun i s =>
    (-1 : ℤ)^i.val.1 • (((homIso L (A r) _).symm c
      ⟨(i.val.1,i.val.2+1),by have := i.property; omega⟩ s).comp
      (liftH e i.val.2)))

set_option maxHeartbeats 180000 in
lemma read_Ht (c : TC L r (n+1)) (hp : p+q=n) (x : K.{w} r q) :
    read (Ht e c) p q hp x = (-1 : ℤ)^p • read c p (q+1) (by omega) (h e q x) := by
  funext s
  unfold read Ht
  rw [LinearEquiv.symm_apply_apply]
  dsimp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.smul_apply]
  rw [liftH_coords]

lemma twice {G : Type*} [AddCommGroup G] (p : ℕ) (x : G) :
    (-1 : ℤ)^p • (-1 : ℤ)^p • x = x := by
  rw [smul_smul, ← mul_pow]
  simp

lemma horiz_closed (c : TC L r n) (hc : δ d c = 0)
    (hp : p+1+q=n) (x : K.{w} r q) :
    (-1 : ℤ)^p • coboundary L p (read c p (q+1) (by omega) (h e q x)) =
      read c (p+1) q hp (bd r q (h e q x)) := by
  have hh := δread d c (p := p) (q := q) (by omega) (h e q x)
  rw [hc,read_zero, pow_succ, mul_neg_one, neg_smul, ← sub_eq_add_neg] at hh
  rw [sub_eq_zero.mp hh.symm, twice]

lemma vert_closed (c : TC L r n) (hc : δ d c = 0)
    (hp : 0+q=n) (x : K.{w} r q) :
    read c 0 q hp (bd r q (h e q x)) = 0 := by
  have hh := δleft d c (q := q) (by omega) (h e q x)
  rw [hc,read_zero] at hh
  exact hh.symm

lemma reduce (c : TC L r (n+1)) (hc : δ d c = 0)
    (hp : p+q=n+1) (x : K.{w} r q) :
    read (δ d (Ht e c)) p q hp x + read c p q hp x =
      read c p q hp (proj e q x) := by
  cases p <;> cases q
  · omega
  · rw [δleft, read_Ht, pow_zero, one_smul, contract, read_plus, read_plus,
      vert_closed e d c hc, add_zero]
  · rw [δright, read_Ht, map_zsmul, horiz_closed e d c hc, contract_zero, read_plus]
  · rw [δread,read_Ht,read_Ht,map_zsmul,twice,horiz_closed e d c hc,
      contract,read_plus,read_plus,add_comm (read c _ _ _ (bd _ _ _))]

open Classical
def insert (a : Cochain L p) : TC L r (p+r) :=
  homIso L (A r) _ (Pi.single (⟨(p,r),rfl⟩ : Diagonal (p+r))
    (fun s => BundleOrientation.asLinear {
      toFun := fun x => val e ((coords (modelPair r) r).symm x) • a s
      map_zero' := by simp [val]
      map_add' := by intros; simp [val,add_smul] }))

lemma read_insert (a : Cochain L p) (x : K.{w} r r) :
    read (insert e a) p r rfl x = val e x • a := by
  funext s
  unfold read insert
  rw [LinearEquiv.symm_apply_apply, Pi.single_eq_same]
  change val e ((coords (modelPair r) r).symm (coords (modelPair r) r x)) • a s = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma read_off (a : Cochain L p) {k : ℕ} (hp : k+q=p+r) (hq : q ≠ r) (x : K.{w} r q) :
    read (insert e a) k q hp x = 0 := by
  funext s
  unfold read insert
  rw [LinearEquiv.symm_apply_apply, Pi.single_eq_of_ne]
  · rfl
  · exact fun h => hq (congrArg (fun i : Diagonal (p+r) => i.val.2) h)

lemma read_insert_bd (a : Cochain L p) {k : ℕ} (hp : k+q=p+r) (x : K.{w} r (q+1)) :
    read (insert e a) k q hp (bd r q x) = 0 := by
  by_cases hq : q = r
  · subst q
    obtain rfl : k=p := by omega
    rw [read_insert,val_bd,zero_smul]
  exact read_off e a hp hq _

def ins (hp : p+r=n) (a : Cochain L p) : TC L r n := hp ▸ insert e a

lemma ins_same (hp : p+r=n) (a : Cochain L p) (x : K.{w} r r) :
    read (ins e hp a) p r hp x = val e x • a := by
  subst n
  exact read_insert e a x

lemma ins_off (hp : p+r=n) (a : Cochain L p) {k : ℕ} (hk : k+q=n)
    (hq : q ≠ r) (x : K.{w} r q) : read (ins e hp a) k q hk x = 0 := by
  subst n
  exact read_off e a hk hq x

lemma δinsert (a : Cochain L p) :
    δ d (insert e a) = ins e (show p+1+r=p+r+1 by omega) (coboundary L p a) := by
  apply ext
  intro k q hp x
  cases k with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [δleft,read_insert_bd,ins_off e _ _ _ (by omega)]
  | succ k =>
    have eq : read (δ d (insert e a)) (k+1) q hp x =
        coboundary L k (read (insert e a) k q (by omega) x) := by
      cases q with
      | zero => exact δright d _ hp _
      | succ q => rw [δread,read_insert_bd,smul_zero,add_zero]
    rw [eq]
    by_cases hq : q = r
    · subst q
      obtain rfl : k=p := by omega
      rw [read_insert,ins_same,map_zsmul]
    · rw [read_off e a _ hq,map_zero,ins_off e _ _ _ hq]

lemma insert_zero : insert e (0 : Cochain L p) = 0 := by
  apply ext
  intro k q hp x
  rw [read_zero]
  by_cases hq : q=r
  · subst q
    obtain rfl : k=p := by omega
    rw [read_insert,smul_zero]
  exact read_off e _ _ hq _

lemma δclosed (a : Cochain L p) (ha : coboundary L p a = 0) :
    δ d (insert e a) = 0 := by
  rw [δinsert, ha]
  suffices ∀ m (hp : p+1+r=m), ins e hp (0 : Cochain L (p+1)) = 0 from this _ _
  intro m hp
  subst m
  exact insert_zero e

lemma at_z (c : TC L r n) (hp : p+r=n) :
    read (δ d c) (p+1) r (by omega) (z e) =
      coboundary L p (read c p r hp (z e)) := by
  cases r with
  | zero => exact δright d _ _ _
  | succ r => rw [δread, z_bd, read_nil, smul_zero, add_zero]

lemma at_z_zero (c : TC L r n) (hp : 0+r=n+1) :
    read (δ d c) 0 r hp (z e) = 0 := by
  cases r with
  | zero => omega
  | succ r => rw [δleft,z_bd,read_nil]

section Quotients
universe t t'
variable {U : ℕ → Type t} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
  {V : ℕ → Type t'} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  (D : ∀ i, U i →ₗ[R] U (i+1)) (E : ∀ i, V i →ₗ[R] V (i+1))

def im : (n : ℕ) → Submodule R (U n)
  | 0 => ⊥
  | n+1 => LinearMap.range (D n)

lemma im_map (f : ∀ i, U i →ₗ[R] V i)
    (hf : ∀ i a, E i (f i a) = f (i+1) (D i a))
    (n : ℕ) (x : U n) (hx : x ∈ im D n) : f n x ∈ im E n := by
  cases n with
  | zero =>
    change x = 0 at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨f n a,hf n a⟩

end Quotients

abbrev BT (L : System.{u,v} R X) (r n : ℕ) :=
  im (U := TC L r) (fun _ => δ d) n

lemma project_exact (c b : TC L r n) (hc : δ d c = 0)
    (hb : ∀ p q hp x, read b p q hp x = read c p q hp (proj e q x)) :
    b - c ∈ BT d L r n := by
  cases n with
  | zero =>
    change b - c = 0
    apply sub_eq_zero.mpr
    apply ext
    intro p q hp x
    obtain rfl : p=0 := by omega
    obtain rfl : q=0 := by omega
    rw [hb,contract_zero,read_plus,vert_closed e d c hc,zero_add]
  | succ n =>
    refine ⟨Ht e c,?_⟩
    apply ext
    intro p q hp x
    rw [read_sub,hb,← reduce e d c hc,add_sub_cancel_right]

lemma below (hn : n < r) (c : TC L r n) (hc : δ d c = 0) :
    c ∈ BT d L r n := by
  obtain ⟨g⟩ := (Bundles.BFreeSplit.split.{w,0} r).1
  obtain ⟨e,_,_⟩ := (Bundles.BFreeSplit.split.{w,0} r).2 g
  have hh := project_exact e d c 0 hc (by
    intro p q hp x
    rw [proj_ne e q (by omega),read_zero]
    exact (read_nil c hp).symm)
  simpa only [zero_sub, neg_mem_iff] using hh

lemma spanning (c : TC L r (p+r)) (hc : δ d c = 0) :
    ∃ a : Cochain L p, coboundary L p a = 0 ∧ insert e a - c ∈ BT d L r (p+r) := by
  refine ⟨read c p r rfl (z e),?_,project_exact e d c _ hc ?_⟩
  · rw [← at_z e d,hc,read_zero]
  · intro k q hp x
    by_cases hq : q=r
    · subst q
      obtain rfl : k=p := by omega
      rw [proj_self,read_mul,read_insert]
    · rw [read_off e _ hp hq,proj_ne e q hq]
      exact (read_nil c hp).symm

lemma reflect (c : TC L r n) (hc : c ∈ BT d L r n) (hp : p+r=n) :
    read c p r hp (z e) ∈ im (coboundary L) p := by
  cases n with
  | zero =>
    change c = 0 at hc
    rw [hc, read_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨b,hb⟩ := hc
    change δ d b = c at hb
    subst c
    cases p with
    | zero => exact at_z_zero e d b hp
    | succ p => exact ⟨_,(at_z e d b (p := p) (by omega)).symm⟩

lemma preserve (a : Cochain L p) (ha : a ∈ im (coboundary L) p) :
    insert e a ∈ BT d L r (p+r) := by
  cases p with
  | zero =>
    change a = 0 at ha
    rw [ha, insert_zero]
    exact Submodule.zero_mem _
  | succ p =>
    obtain ⟨b,rfl⟩ := ha
    suffices ∀ n (hp : p+1+r=n), ins e hp (coboundary L p b) ∈ BT d L r n from this _ rfl
    intro n hp
    obtain rfl : p+r+1=n := by omega
    exact ⟨insert e b, δinsert e d b⟩

abbrev PC (L : System.{u,v} R X) (r n : ℕ) := Sec L (A.{w} r) (P n)
abbrev dp {n : ℕ} := dual L (A.{w} r) (d.dp n)
abbrev aw' {n : ℕ} := dual L (A.{w} r) (d.a n)
abbrev sh {n : ℕ} := dual L (A.{w} r) (d.b n)
abbrev BP (L : System.{u,v} R X) (r n : ℕ) :=
  im (U := PC L r) (fun _ => dp d) n

lemma homBound (M : ℕ → Model.{w}) (D : ∀ i, Op (M (i+1)) (M i))
    (H : ∀ i, Op (M i) (M (i+1))) (f : ∀ i, Sec L (A r) (M i) → Sec L (A r) (M i))
    (law : homLaw L (A r) M D H f) (c : Sec L (A r) (M n))
    (hc : dual L (A r) (D n) c = 0) :
    f n c - c ∈ im (U := fun i => Sec L (A r) (M i)) (fun i => dual L (A r) (D i)) n := by
  cases n with
  | zero =>
    rw [law.1,hc,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [law.2,hc,map_zero,zero_add]
    exact ⟨_,rfl⟩

lemma aw_bound (c : TC L r n) (hc : c ∈ BT d L r n) : aw' d c ∈ BP d L r n :=
  im_map (U := TC L r) (V := PC L r) (fun _ => δ d) (fun _ => dp d)
    (fun _ => aw' d) (identities L (A r) d).2.1 n c hc

lemma sh_bound (c : PC L r n) (hc : c ∈ BP d L r n) : sh d c ∈ BT d L r n :=
  im_map (U := PC L r) (V := TC L r) (fun _ => dp d) (fun _ => δ d)
    (fun _ => sh d) (identities L (A r) d).2.2.1 n c hc

lemma aw_reflect (c : TC L r n) (hc : δ d c = 0) (hb : aw' d c ∈ BP d L r n) :
    c ∈ BT d L r n := by
  have ht : sh d (aw' d c) - c ∈ BT d L r n :=
    homBound T d.dt d.ht (fun _ x => sh d (aw' d x)) (identities L (A r) d).2.2.2.2 c hc
  simpa using (BT d L r n).sub_mem (sh_bound d _ hb) ht

lemma pc_hom (c : PC L r n) (hc : dp d c = 0) :
    aw' d (sh d c) - c ∈ BP d L r n :=
  homBound P d.dp d.hp (fun _ x => aw' d (sh d x)) (identities L (A r) d).2.2.2.1 c hc

lemma sh_closed (c : PC L r n) (hc : dp d c = 0) : δ d (sh d c) = 0 :=
  ((identities L (A r) d).2.2.1 n c).trans ((congrArg (sh d) hc).trans (map_zero _))

abbrev RC (L : System.{u,v} R X) (r n : ℕ) := RelativeCochain (prod X r) (pulled L r) n
abbrev isoP (L : System.{u,v} R X) (r n : ℕ) : PC L r n ≃ₗ[R] RC L r n :=
  productIso L (A r) n
abbrev BR (L : System.{u,v} R X) (r n : ℕ) := boundaries R (prod X r) (pulled L r) n
abbrev dr {n : ℕ} := relativeCoboundary (prod X r) (pulled L r) n

lemma commute (c : PC L r n) : isoP L r _ (dp d c) = dr (isoP L r _ c) :=
  Subtype.ext (dP L (A r) d c)

lemma iso_bound (c : PC L r n) : isoP L r _ c ∈ BR L r n ↔ c ∈ BP d L r n := by
  cases n with
  | zero =>
    change isoP L r 0 c = 0 ↔ c = 0
    exact (isoP L r 0).map_eq_zero_iff
  | succ n =>
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := (isoP L r _).surjective x
      exact ⟨y,(isoP L r _).injective ((commute d y).trans hx)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨isoP L r _ y,(commute d y).symm⟩

lemma pc_closed (c : PC L r n) (hc : dr (isoP L r _ c) = 0) : dp d c = 0 :=
  (isoP L r _).injective ((commute d c).trans (hc.trans (map_zero _).symm))

theorem vanishing : vanishingType.{u,v,w} := by
  intro r R _ X L n hn
  obtain ⟨d⟩ := build.{w}
  have all : ∀ x : localH R (prod X r) (pulled L r) n, x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change a.val ∈ BR L r n
      have ha : dr a.val = 0 := a.property
      obtain ⟨c,hc⟩ := (isoP L r n).surjective a.val
      rw [← hc] at ha ⊢
      have h := pc_closed d c ha
      apply (iso_bound d c).mpr
      have hb := aw_bound d _ (below d hn _ (sh_closed d c h))
      simpa using (BP d L r n).sub_mem hb (pc_hom d c h)
  exact ⟨fun x y => (all x).trans (all y).symm⟩

abbrev send (a : Cochain L p) := isoP L r _ (aw' d (insert e a))

lemma send_closed (a : Cochain L p) (ha : coboundary L p a = 0) :
    dr (send e d a) = 0 := by
  have hh : dp d (aw' d (insert e a)) = aw' d (δ d (insert e a)) :=
    (identities L (A r) d).2.1 _ _
  unfold send
  rw [← commute d,hh,δclosed e d a ha,map_zero,map_zero]

lemma send_bound (a : Cochain L p) (ha : coboundary L p a = 0) :
    send e d a ∈ BR L r (p+r) ↔ a ∈ im (coboundary L) p := by
  unfold send
  rw [iso_bound d]
  constructor
  · intro hb
    have hh := reflect e d _ (aw_reflect d _ (δclosed e d a ha) hb) (p := p) rfl
    rw [read_insert,val_z,one_smul] at hh
    exact hh
  · exact fun hb => aw_bound d _ (preserve e d a hb)

lemma send_surj (x : RC L r (p+r)) (hx : dr x = 0) :
    ∃ a : Cochain L p, coboundary L p a = 0 ∧ send e d a - x ∈ BR L r (p+r) := by
  obtain ⟨c,rfl⟩ := (isoP L r _).surjective x
  have hc := pc_closed d c hx
  obtain ⟨a,ha,hb⟩ := spanning e d _ (sh_closed d c hc)
  refine ⟨a,ha,?_⟩
  unfold send
  rw [← map_sub,iso_bound d]
  have ht := aw_bound d _ hb
  rw [map_sub] at ht
  simpa using (BP d L r _).add_mem ht (pc_hom d c hc)

open BundleOrientation (project coords_project)
lemma weight_proj (t : Simplex (Y r) r) :
    val e (project (modelPair r) (atom t)) = weight e t := by
  have hh : (coords (modelPair r) r).symm (Submodule.Quotient.mk (atom t)) =
      project (modelPair r) (atom t) :=
    (coords (modelPair r) r).symm_apply_eq.mpr (coords_project _ _ _).symm
  unfold weight
  rw [show Finsupp.single t (1 : ℤ) = atom t from rfl,hh]
  rfl

lemma weight_rel (t : Simplex (Y r) r) (ht : inside ⟨Y r,A r⟩ t) : weight e t = 0 := by
  rw [← weight_proj]
  have hh : project (modelPair r) (atom t) = 0 := by
    apply (coords (modelPair r) r).injective
    rw [coords_project,map_zero]
    exact cls_zero (A r) t ht
  rw [hh]
  simp [val]

lemma eval_insert (a : Cochain L p) :
    evalT L (A r) (insert e a) = cross L p r a (fun t => (weight e t : R)) := by
  funext i
  obtain ⟨⟨k,q⟩,hp⟩ := i
  change k+q=p+r at hp
  unfold cross
  by_cases hq : q=r
  · subst q
    obtain rfl : k=p := by omega
    rw [Pi.single_eq_same]
    funext s t
    rw [← read_gen,read_insert,Pi.smul_apply,Int.cast_smul_eq_zsmul]
    exact congrArg (fun m : ℤ => m • a s) (weight_proj e t)
  · rw [Pi.single_eq_of_ne (show (⟨(k,q),hp⟩ : Diagonal (p+r)) ≠ ⟨(p,r),rfl⟩ from
      fun h => hq (congrArg (fun i : Diagonal (p+r) => i.val.2) h))]
    funext s t
    rw [← read_gen,read_off e a hp hq]
    rfl

lemma formula (a : Cochain L p) : (send e d a).val = right L e p a := by
  obtain ⟨c,hc,h⟩ := cup L (A r) d p r a (fun t => (weight e t : R))
    (fun t ht => by rw [weight_rel e t ht,Int.cast_zero])
  have hh : c = insert e a := injT L (A r) (hc.trans (eval_insert e a).symm)
  subst c
  exact funext h

abbrev ZB (L : System.{u,v} R X) (p : ℕ) := cycles R (base X) L p
abbrev ZR (L : System.{u,v} R X) (r n : ℕ) := cycles R (prod X r) (pulled L r) n

def onCycles (L : System.{u,v} R X) (p : ℕ) : ZB L p →ₗ[R] ZR L r (p+r) where
  toFun a := ⟨send e d a.val.val, send_closed e d a.val.val
    (congrArg Subtype.val (LinearMap.mem_ker.mp a.property))⟩
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    change (send e d (a.val.val+b.val.val)).val =
      (send e d a.val.val).val + (send e d b.val.val).val
    rw [formula,formula,formula]
    funext s
    simp only [right,CupCapSpec.readFace,Pi.add_apply,map_add,smul_add]
  map_smul' t a := by
    apply Subtype.ext
    apply Subtype.ext
    change (send e d (t • a.val.val)).val = t • (send e d a.val.val).val
    rw [formula,formula]
    funext s
    simp only [right,CupCapSpec.readFace,Pi.smul_apply,map_smul]
    rw [smul_comm]

lemma base_bound (a : RelativeCochain (base X) L p) :
    a ∈ boundaries R (base X) L p ↔ a.val ∈ im (coboundary L) p := by
  cases p with
  | zero =>
    change a = 0 ↔ a.val = 0
    exact ⟨fun h => by rw [h]; rfl,fun h => Subtype.ext h⟩
  | succ p =>
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨b.val,rfl⟩
    · rintro ⟨b,hb⟩
      exact ⟨⟨b,fun s hs => (hs (Top03Specs.LocalSingular.initial _)).elim⟩,Subtype.ext hb⟩

lemma cycle_bound (a : ZB L p) :
    (onCycles e d L p a).val ∈ BR L r (p+r) ↔ a.val ∈ boundaries R (base X) L p :=
  (send_bound e d a.val.val (congrArg Subtype.val (LinearMap.mem_ker.mp a.property))).trans
    (base_bound a.val).symm

theorem product : productType.{u,v,w} := by
  intro r e R _ X L p
  obtain ⟨d⟩ := build.{w}
  let f : localH R (base X) L p →ₗ[R] localH R (prod X r) (pulled L r) (p+r) :=
    Submodule.mapQ _ _ (onCycles e d L p) (fun a ha => (cycle_bound e d a).mpr ha)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      change Submodule.Quotient.mk (onCycles e d L p a) = (0 : localH R (prod X r) (pulled L r) (p+r)) → _
      rw [Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
      exact (cycle_bound e d a).mp
  have hs : Function.Surjective f := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ b =>
      obtain ⟨a,ha,hb⟩ := send_surj e d b.val b.property
      let c : ZB L p := ⟨⟨a,fun s h => (h (Top03Specs.LocalSingular.initial _)).elim⟩,
        LinearMap.mem_ker.mpr (Subtype.ext ha)⟩
      exact ⟨Submodule.Quotient.mk c,(Submodule.Quotient.eq _).mpr hb⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hs⟩,fun a => ⟨onCycles e d L p a,formula e d _,rfl⟩⟩


/-- Existence of a splitting, including rank zero. -/
lemma splitting (r : ℕ) : Nonempty (Split.{w} r) := by
  obtain ⟨g⟩ := (Bundles.BFreeSplit.split.{w,0} r).1
  obtain ⟨e,_,_⟩ := (Bundles.BFreeSplit.split.{w,0} r).2 g
  exact ⟨e⟩

/-- In degree r the full back face of a simplex in the product
is its fiber projection. This also applies when the base simplex is constant. -/
lemma whole_face {Z : TopCat.{w}} (r n : ℕ) (h : 0+r=n) (s : Simplex Z n) :
    interval s 0 r h.le = (h.symm.trans (Nat.zero_add r)) ▸ s := by
  have hn : n=r := h.symm.trans (Nat.zero_add r)
  cases hn
  exact P202.AlexanderWhitney.interval_self s

open scoped TensorProduct
open BundleOrientation (image_gen basisOf basis_one includeFiber)
section Chart
variable {B : Type w} [TopologicalSpace B] (V : VBundle ℝ B) (O : Orientation V)
  (i : Chart V) (f : X ⟶ TopCat.of B) (hf : ∀ x, f x ∈ i.val.baseSet)

def chartGen (x : X) := BOrientation.gen V (frame V i (f x) (hf x))

lemma chartGen_gen (x : X) : IsGenerator ℤ (chartGen V i f hf x) :=
  ((BOrientation.fiber V (f x)).1 (frame V i (f x) (hf x))).choose_spec.1.2

/-- The coefficient coordinates used in productType are natural along
every path in the chart. The parameter f may be any intersection inclusion. -/
lemma chartTensor (L : System.{u,v} R X) :
    let K := pullback f (line V O R)
    ∃ E : ∀ x, L.obj x ≃ₗ[R] (tensor L K).obj x,
      (∀ x a, E x a = a ⊗ₜ[R] image V O R (f x.as) (chartGen V i f hf x.as)) ∧
      ∀ x y (p : x ⟶ y) a, (tensor L K).map p (E x a) = E y (L.map p a) := by
  intro K
  let g (x : FundamentalGroupoid X) : K.obj x :=
    image V O R (f x.as) (chartGen V i f hf x.as)
  have hg (x) : IsGenerator R (g x) :=
    image_gen V O R _ _ (chartGen_gen V i f hf x.as)
  have ht : ∀ x y (p : x ⟶ y), K.map p (g x) = g y := by
    rintro ⟨x⟩ ⟨y⟩ ⟨p⟩
    have he := O.chart i (p.map f.hom.continuous) (hf x) (hf y) (fun t => hf (p t))
      _ _ (BOrientation.oriented V _) (BOrientation.oriented V _)
    exact congrArg (includeFiber R (O.system.obj ⟨f y⟩)) he
  let E := fun x => (TensorProduct.rid R (L.obj x)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R _) (basisOf (hg x)))
  have he : ∀ x a, E x a = a ⊗ₜ[R] g x := by
    intros
    simp [E,basis_one]
  refine ⟨E,he,?_⟩
  intro x y p a
  change (tensor L K).map p (E x a) = E y (L.map p a)
  rw [he,he]
  change TensorProduct.map (L.map p).hom (K.map p).hom _ = _
  rw [TensorProduct.map_tmul,ht]
end Chart
end JointTopology.ThomProduct
