import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFibration
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology Specs.Geo0702.Core.Principal
namespace JointTopology.Bundles.BFibration
open Homotopy Homotopy.HCG Homotopy.HRel.Spec Homotopy.C1_2.Spec Homotopy.C1_8.Spec
open HCGMaps
attribute [local instance] HPi.Spec.componentGroup
variable {B E G : Type u} [TopologicalSpace B] [TopologicalSpace E]
  [Group G] [TopologicalSpace G] (P : PrincipalBundle G B E) (e : E)

def kp : C(K E,K B) :=
  ⟨_,liftContinuous (P.continuous_proj.comp forgetContinuous)⟩

theorem serre (h : NumerablePrincipal P) : C1_5.Spec.IsSerreFibration (kp P) := by
  apply Covering.serre
  intro n H f hf
  obtain ⟨l,hl,pr,fix⟩ := (Covering.principal.{u,0} P h).1.2.2 n
    ⟨_,forgetContinuous.comp H.continuous⟩ ⟨_,forgetContinuous.comp f.continuous⟩
    (fun y => congrArg forgetK (hf y))
  exact ⟨⟨_,liftContinuous l.continuous⟩,fun y => congrArg forgetK.symm (hl y),
    fun z => congrArg forgetK.symm (pr z),fun y hy t =>
      congrArg forgetK.symm (fix y (fun s r => congrArg forgetK (hy s r)) t)⟩

theorem sequence : sequenceType.{u,v} := by
  refine ⟨disk,simplices,HCGMaps.weak,C1_8.sequence,C1_8.natural,?_⟩
  intro B E G _ _ _ _ P h
  exact ⟨inferInstance,inferInstance,kp P,fun _ => rfl,serre P h⟩

theorem natural : naturalType.{u,v} := by
  intro B E G _ _ _ _ Y T H _ _ _ _ P Q e t D R k l φ hφ over eqv
  let m : PointedMap G H 1 1 := ⟨⟨φ,hφ⟩,map_one φ⟩
  have send {n} (a : CubeMap (n+1) (P.proj e)) (g : CubeMap n (1 : G))
      (h : Lift P e a g) : Lift Q t (cubeMap l a) (cubeMap m g) := by
    obtain ⟨f,hf,pr,top⟩ := h
    refine ⟨k.map.comp f,fun z hz => (congrArg k.map (hf z hz)).trans k.point,
      fun z => (over _).trans (congrArg l.map (pr z)),fun z => ?_⟩
    rw [ContinuousMap.comp_apply,top,eqv,k.point]
    rfl
  constructor
  · intro n a
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨g,h⟩ := D.existsLift _ a
    rw [D.face n a g h]
    exact R.face n _ _ (send a g h)
  · intro a
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨g,h⟩ := D.existsLift _ a
    rw [D.endpoint a g h]
    exact (R.endpoint _ _ (send a g h)).trans (congrArg ZerothHomotopy.mk (map_inv φ _).symm)

abbrev ke {X : Type u} [TopologicalSpace X] (x : X) : K X := forgetK.symm x
abbrev Fib := F (kp P) (ke e)
abbrev base := pt (kp P) (ke e)

def orbit (g : G) : Fib P e := ⟨ke (P.action.act e g),congrArg ke (P.proj_act e g)⟩

theorem coords : ∃ c : PointedMap (Fib P e) G (base P e) 1,
    (∀ g, c.map (orbit P e g) = g) ∧ ∀ x, orbit P e (c.map x) = x := by
  let := P.group_topology
  obtain ⟨d,_,hd⟩ := P.covers (P.proj e)
  let j : Fib P e → P.proj ⁻¹' d.baseSet := fun x =>
    ⟨forgetK x.val,show P.proj (forgetK x.val) ∈ d.baseSet from
      (show P.proj (forgetK x.val) = P.proj e from congrArg forgetK x.property).symm ▸ hd⟩
  have hj : Continuous j := (forgetContinuous.comp continuous_subtype_val).subtype_mk _
  let a := (d.trivialization (j (base P e))).2
  let c : C(Fib P e,G) := ⟨fun x => a⁻¹ * (d.trivialization (j x)).2,
    continuous_const.mul (continuous_snd.comp (d.trivialization.continuous.comp hj))⟩
  have hc (g : G) : c (orbit P e g) = g := by
    exact (congrArg (a⁻¹ * ·) (d.equivariant (j (base P e)) g
      (j (orbit P e g)).property)).trans (inv_mul_cancel_left a g)
  refine ⟨⟨c,inv_mul_cancel a⟩,hc,fun x => ?_⟩
  obtain ⟨g,hg,_⟩ := API.uniqueAction P e (forgetK x.val) (congrArg forgetK x.property).symm
  have he : orbit P e g = x := Subtype.ext (congrArg ke hg)
  change orbit P e (c x) = x
  rw [← he,hc]

theorem orbitCont {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    {f : A → G} (h : Continuous f) : Continuous (orbit P e ∘ f) :=
  (liftContinuous (P.continuous_action.comp (continuous_const.prodMk h))).subtype_mk _

variable (c : PointedMap (Fib P e) G (base P e) 1)
  (left : ∀ g, c.map (orbit P e g) = g) (right : ∀ x, orbit P e (c.map x) = x)
include left right in
theorem coordBij :
    Function.Bijective (componentMap c.map) ∧ ∀ n, Function.Bijective (higherInduced n c) := by
  have one : orbit P e 1 = base P e := Subtype.ext (congrArg ke (P.action.act_one e))
  refine ⟨⟨?_,?_⟩,fun n => ⟨?_,?_⟩⟩
  · intro a b h
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective b
    have hj : Joined (c.map x) (c.map y) := Quotient.exact h
    obtain ⟨p⟩ := hj
    exact ZerothHomotopy.sound ⟨⟨_,orbitCont P e p.continuous⟩,
      (congrArg (orbit P e) p.source).trans (right x),
      (congrArg (orbit P e) p.target).trans (right y)⟩
  · intro a
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
    exact ⟨ZerothHomotopy.mk (orbit P e x),congrArg ZerothHomotopy.mk (left x)⟩
  · intro a b h
    obtain ⟨p,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨q,rfl⟩ := P202.Topology.cubeClass_surjective b
    obtain ⟨H⟩ := (C1_1.representatives.2 _ _ _ (cubeMap c p) (cubeMap c q)).mp h
    apply (C1_1.representatives.2 _ _ _ p q).mpr
    exact ⟨{
      toFun := orbit P e ∘ H
      continuous_toFun := orbitCont P e H.continuous
      map_zero_left := fun z => (congrArg (orbit P e) (H.apply_zero z)).trans (right _)
      map_one_left := fun z => (congrArg (orbit P e) (H.apply_one z)).trans (right _)
      prop' := fun t z hz => (congrArg (orbit P e) (H.prop' t z hz)).trans (right _) }⟩
  · intro a
    obtain ⟨p,rfl⟩ := P202.Topology.cubeClass_surjective a
    let q : CubeMap (n+1) (base P e) :=
      ⟨⟨_,orbitCont P e p.val.continuous⟩,fun z hz =>
        (congrArg (orbit P e) (p.property z hz)).trans one⟩
    exact ⟨cubeClass q,congrArg cubeClass (show cubeMap c q = p from
      Subtype.ext (ContinuousMap.ext fun z => left _))⟩

def down {X : Type u} [TopologicalSpace X] (x : X) : PointedMap (K X) X (ke x) x :=
  ⟨⟨forgetK,forgetContinuous⟩,rfl⟩

def raisePi {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ) : HigherPi (n+1) X x ≃* HigherPi (n+1) (K X) (ke x) :=
  (MulEquiv.ofBijective (higherInduced n (down x)) ((HCGMaps.weak X).choose_spec.2 n (ke x))).symm

def raiseCube {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}
    (a : CubeMap n x) : CubeMap n (ke x) :=
  ⟨⟨_,liftContinuous a.val.continuous⟩,fun z hz => congrArg ke (a.property z hz)⟩

theorem raised {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}
    (a : CubeMap (n+1) x) : raisePi x n (cubeClass a) = cubeClass (raiseCube a) :=
  (raisePi x n).symm.injective (by rw [MulEquiv.symm_apply_apply]; rfl)

variable (L : Comparison (kp P) (ke e)) (hL : lifts (kp P) (ke e) L)

include hL right in
theorem hasLift (n : ℕ) (a : CubeMap (n+1) (P.proj e)) : ∃ g, Lift P e a g := by
  obtain ⟨f,hf,_⟩ := hL n (raiseCube a)
  refine ⟨cubeMap c (topFace f),⟨_,forgetContinuous.comp f.val.continuous⟩,
    fun z hz => congrArg forgetK (f.property.1 z hz),fun z => congrArg forgetK (hf z),?_⟩
  exact fun z => congrArg (fun x : Fib P e => forgetK x.val) (right ((topFace f).val z)).symm

include hL left in
theorem liftFormula {n} (a : CubeMap (n+1) (P.proj e)) (g : CubeMap n (1 : G))
    (h : Lift P e a g) :
    ∃ f : C1_8.RC (kp P) (ke e) n,
      (L n).symm (raisePi (P.proj e) n (cubeClass a)) = cls f ∧ cubeMap c (topFace f) = g := by
  obtain ⟨b,hb,pr,top⟩ := h
  let f : C1_8.RC (kp P) (ke e) n :=
    ⟨⟨_,liftContinuous b.continuous⟩,fun z hz => congrArg ke (hb z hz),by
      rintro ⟨z,t⟩ (ht : t = 1)
      subst t
      exact congrArg ke ((congrArg P.proj (top z)).trans (P.proj_act _ _))⟩
  refine ⟨f,?_,Subtype.ext (ContinuousMap.ext fun z => ?_)⟩
  · rw [raised]
    exact C1_8.inverseFormula _ _ L hL (raiseCube a) f (fun z => congrArg ke (pr z))
  · have eq : (topFace f).val z = orbit P e (g.val z) := Subtype.ext (congrArg ke (top z))
    exact (congrArg c.map eq).trans (left _)

theorem joinLift (a b : CubeMap 1 (P.proj e)) (g h : CubeMap 0 (1 : G))
    (ha : Lift P e a g) (hb : Lift P e b h) :
    ∃ w, Lift P e (GenLoop.transAt 0 a b) w ∧ w.val 0 = h.val 0 * g.val 0 := by
  obtain ⟨f,hf,pf,tf⟩ := ha
  obtain ⟨r,hr,pr,tr⟩ := hb
  let u : Path e (P.action.act e (g.val 0)) :=
    ⟨⟨fun t => f (0,t),f.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      hf _ (Or.inr rfl),tf _⟩
  let v : Path (P.action.act e (g.val 0)) (P.action.act e (h.val 0 * g.val 0)) :=
    ⟨⟨fun t => P.action.act (r (0,t)) (g.val 0),P.continuous_action.comp
      ((r.continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩,
      congrArg (fun x => P.action.act x (g.val 0)) (hr _ (Or.inr rfl)),
      (congrArg (fun x => P.action.act x (g.val 0)) (tr 0)).trans (P.action.act_mul _ _ _)⟩
  let w : CubeMap 0 (1 : G) := ⟨ContinuousMap.const _ (h.val 0 * g.val 0),
    fun _ ⟨i,_⟩ => Fin.elim0 i⟩
  refine ⟨w,⟨⟨fun z => (u.trans v) z.2,(u.trans v).continuous.comp continuous_snd⟩,
    ?_,?_,fun _ => (u.trans v).target⟩,rfl⟩
  · rintro ⟨z,t⟩ (⟨i,_⟩|ht)
    · exact Fin.elim0 i
    · change t = 0 at ht
      subst t
      exact (u.trans v).source
  · rintro ⟨z,t⟩
    have hz : z = 0 := Subsingleton.elim _ _
    subst z
    change P.proj (if (t : ℝ) ≤ 1/2 then u.extend (2*t) else v.extend (2*t-1)) =
      if ((snoc (0,t) : UnitCube 1) (Fin.last 0) : ℝ) ≤ 1/2 then
        a.val (Function.update (snoc (0,t)) (Fin.last 0)
          (Set.projIcc 0 1 zero_le_one (2 * (snoc (0,t) : UnitCube 1) (Fin.last 0))))
      else b.val (Function.update (snoc (0,t)) (Fin.last 0)
          (Set.projIcc 0 1 zero_le_one (2 * (snoc (0,t) : UnitCube 1) (Fin.last 0) - 1)))
    simp only [snoc,Fin.snoc_last,Fin.update_snoc_last]
    split_ifs
    · exact pf (0,Set.projIcc 0 1 zero_le_one (2*t))
    · exact (P.proj_act _ _).trans (pr (0,Set.projIcc 0 1 zero_le_one (2*t-1)))

theorem weakK (h : weak E) : Subsingleton (PathComponents (K E)) ∧
    ∀ n, Subsingleton (HigherPi (n+1) (K E) (ke e)) := by
  obtain ⟨_,h₀,hpos⟩ := HCGMaps.weak E
  have := (pathConnectedSpace_iff_zerothHomotopy.mp h.1).2
  exact ⟨⟨fun a b => h₀.1 (Subsingleton.elim _ _)⟩,fun n =>
    ⟨fun a b => (hpos n (ke e)).1 (@Subsingleton.elim _ (h.2 n e) _ _)⟩⟩

theorem boundary : boundaryType.{u} := by
  intro B E G _ _ _ _ P h e
  let := P.group_topology
  obtain ⟨c,lc,rc⟩ := coords P e
  obtain ⟨bc,hc⟩ := coordBij P e c lc rc
  obtain ⟨L,hl,_,_,_,mul,onto,_,ker,ker₀,onto₀,_⟩ :=
    C1_8.sequence (kp P) (serre P h) (ke e)
  have ex := hasLift P e c rc L hl
  let d (n : ℕ) := MonoidHom.mk' (delta (kp P) (ke e) L n) (mul n)
  let high (n : ℕ) := (higherInduced n c).comp
    ((d n).comp (raisePi (P.proj e) (n+1)).toMonoidHom)
  let last := lastMap (kp P) (ke e) L
  let low := fun a => (componentMap c.map (last (raisePi (P.proj e) 0 a)))⁻¹
  have endpt (a : CubeMap 1 (P.proj e)) (g) (hg : Lift P e a g) :
      low (cubeClass a) = ZerothHomotopy.mk (g.val 0)⁻¹ := by
    obtain ⟨f,hf,rfl⟩ := liftFormula P e c lc L hl a g hg
    unfold low last lastMap
    erw [Function.comp_apply,hf]
    rfl
  have mult (a b) : low (a*b) = low a * low b := by
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective a
    obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective b
    obtain ⟨g,hg⟩ := ex 0 a
    obtain ⟨j,hj⟩ := ex 0 b
    obtain ⟨w,hw,we⟩ := joinLift P e a b g j hg hj
    erw [← (C1_1.operations.1 0 B (P.proj e)).1 0 a b,endpt _ w hw,
      endpt _ g hg,endpt _ j hj,we,mul_inv_rev]
    rfl
  let lo := MonoidHom.mk' low mult
  have face (n : ℕ) (a : CubeMap (n+2) (P.proj e)) (g) (hg : Lift P e a g) :
      high n (cubeClass a) = cubeClass g := by
    obtain ⟨f,hf,rfl⟩ := liftFormula P e c lc L hl a g hg
    change higherInduced n c (HRel.Spec.boundary n
      ((L (n+1)).symm (raisePi (P.proj e) (n+1) (cubeClass a)))) = _
    rw [hf]
    rfl
  refine ⟨⟨high,lo,ex,face,endpt⟩,fun hw => ?_⟩
  obtain ⟨z,hs⟩ := weakK e hw
  have van (n : ℕ) (a : HigherPi (n+1) B (P.proj e))
      (ha : raisePi (P.proj e) n a ∈ Set.range (higherInduced n (proj (kp P) (ke e)))) :
      a = 1 := by
    obtain ⟨x,hx⟩ := ha
    apply (raisePi (P.proj e) n).injective
    erw [← hx,@Subsingleton.elim _ (hs n) x 1,map_one,map_one]
    rfl
  refine ⟨?_,fun n => ?_,?_⟩
  · have := hw.1
    have surj : Function.Surjective P.proj := by
      intro b
      obtain ⟨t,_,ht⟩ := P.covers b
      exact ⟨t.section ⟨b,ht⟩,t.section_proj _⟩
    exact surj.pathConnectedSpace P.continuous_proj
  · have bij : Function.Bijective (d n) := by
      constructor
      · apply (injective_iff_map_eq_one _).mpr
        intro a ha
        obtain ⟨x,hx⟩ := (ker n a).mpr ha
        rw [← hx,@Subsingleton.elim _ (hs (n+1)) x 1,map_one]
      · intro a
        exact (onto n a).mpr (@Subsingleton.elim _ (hs n) _ _)
    exact (hc n).comp (bij.comp (raisePi (P.proj e) (n+1)).bijective)
  · change Function.Bijective lo
    constructor
    · apply (injective_iff_map_eq_one lo).mpr
      intro a ha
      apply van 0 a
      apply (ker₀ _).mpr
      apply bc.1
      change (componentMap c.map (last (raisePi (P.proj e) 0 a)))⁻¹ = 1 at ha
      exact (inv_eq_one.mp ha).trans (congrArg ZerothHomotopy.mk c.point.symm)
    · have ontoLast : Function.Surjective last := fun a =>
        (onto₀ a).mpr (@Subsingleton.elim _ z _ _)
      exact inv_bijective.2.comp (bc.2.comp (ontoLast.comp (raisePi (P.proj e) 0).surjective))

end JointTopology.Bundles.BFibration
