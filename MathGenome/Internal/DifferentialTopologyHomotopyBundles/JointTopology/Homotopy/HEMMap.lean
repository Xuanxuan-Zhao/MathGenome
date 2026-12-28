import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEMMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerre
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.UniversalCoefficientsCohomology
namespace JointTopology.Homotopy.HEMMap
open HUniversal.Spec Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem maps : Spec.maps.{u} := by
  obtain ⟨h, hn, rep⟩ := C3_6.representability.{u}
  refine ⟨h, hn, ?_⟩
  intro A D _ _ l s X Y _ _ _ _ M N
  obtain ⟨hx, ⟨c,hc,_,_⟩, _⟩ := rep A s X M
  obtain ⟨hy, ⟨d,hd,_,rd⟩, _⟩ := rep D s Y N
  obtain ⟨f,hf⟩ := (rd.1 X M.point M.vertex).1.1
    (homologyMap (coefficientMap ℤ A D (red M.point) l) ((s+1 : ℕ) : ℤ) c)
  refine ⟨f,c,d,hc,hd,rd,hf,?_⟩
  intro t
  have he := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ D D
    (chain f) LinearMap.id ((s+1 : ℕ) : ℤ) d (h s X M.point t)
  rw [P202.UniversalCoefficientsCohomology.dualMap_id, LinearMap.id_apply,
    ← hn.1 s X Y M.point N.point f t, hd] at he
  change evaluation ℤ D _ _ (C3_6.Spec.pull f d) _ = _ at he
  change C3_6.Spec.pull f d = _ at hf
  rw [hf, HUniversal.coeffEval, hc] at he
  exact he.symm

theorem imageMaps (A D : Type u) [AddCommGroup A] [AddCommGroup D] (l : A →ₗ[ℤ] D)
    (s : ℕ) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (M : Model A s X) (N : Model D s Y) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z)
      (I : Model (LinearMap.range l) s Z)
      (f : PointedMap X Z M.point I.point) (g : PointedMap Z Y I.point N.point),
      Label l.rangeRestrict M I f ∧ Label (LinearMap.range l).subtype I N g ∧
      Label l M N (g.comp f) := by
  obtain ⟨Z,_,_,I,_⟩ := C3_5.existence.1 (LinearMap.range l) s
  obtain ⟨_,_,construct⟩ := maps.{u}
  obtain ⟨f,_,_,_,_,_,_,hf⟩ := construct A _ l.rangeRestrict s X Z M I
  obtain ⟨g,_,_,_,_,_,_,hg⟩ := construct _ D (LinearMap.range l).subtype s Z Y I N
  refine ⟨Z,_,_,I,f,g,hf,hg,?_⟩
  intro a
  unfold Label HPi.Spec.induced at hf hg
  change (N.label (higherInduced s (g.comp f) a)).toAdd = _
  rw [P202.Topology.higherInduced_comp, MonoidHom.comp_apply, hg, hf]
  rfl

open HLocalData.Spec HReplacements.Spec HPi.Spec

lemma homologyComp (B : Type) [CommRing B] {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] [CWStructure Z] {x : X} {y : Y} {z : Z}
    (f : PointedMap X Y x y) (g : PointedMap Y Z y z)
    (hf : homologyEquivalence B f) (hg : homologyEquivalence B g) :
    homologyEquivalence B (g.comp f) := by
  intro n
  change IsIso ((Chains.singularHomologyFunctor_value B B n).map
    (TopCat.ofHom f.map ≫ TopCat.ofHom g.map))
  rw [Functor.map_comp]
  have := hf n
  have := hg n
  infer_instance

lemma fiberOfWeak {X Y W T : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] [CWStructure W] [AddCommGroup T] {x : X} {y : Y}
    (f : PointedMap X Y x y) (s : ℕ) (a : C(W,hofib f.map y))
    (ha : weakEquivalence a) (w : W) (hw : w ∈ skeleton W 0)
    (pc : PathConnectedSpace (hofib f.map y))
    (e : positivePi s _ (a w) ≃* Multiplicative T)
    (van : ∀ j, j ≠ s → Subsingleton (positivePi j _ (a w))) :
    FiberType T s f W := by
  have pw : PathConnectedSpace W := by
    refine ⟨⟨w⟩, fun p q => ?_⟩
    refine Quotient.exact (show ZerothHomotopy.mk p = ZerothHomotopy.mk q from ?_)
    apply ha.1.injective
    exact ZerothHomotopy.sound (pc.joined (a p) (a q)).somePath
  let K : Model T s W :=
    { point := w
      vertex := hw
      connected := inferInstance
      label := (MulEquiv.ofBijective _ (ha.2 s w)).trans e
      vanishes := fun j hj => ⟨fun b c => (ha.2 j w).injective ((van j hj).elim _ _)⟩
    }
  exact ⟨K,a w,⟨a,rfl⟩,ha⟩


section Algebra
variable {E B F : ℕ → Type u} [∀ j, Group (E j)] [∀ j, Group (B j)] [∀ j, Group (F j)]
/-- Three consecutive exactness statements. Index j denotes degree j+1. -/
structure ExactFiber (p : ∀ j, E j →* B j) (F : ℕ → Type u) [∀ j, Group (F j)] where
  i : ∀ j, F j →* E j
  d : ∀ j, B (j+1) →* F j
  atF : ∀ j a, a ∈ Set.range (d j) ↔ i j a = 1
  atE : ∀ j a, a ∈ Set.range (i j) ↔ p j a = 1
  atB : ∀ j a, a ∈ Set.range (p (j+1)) ↔ d j a = 1

namespace ExactFiber
variable {p : ∀ j, E j →* B j} (L : ExactFiber p F)
include L

lemma inject (j : ℕ) (hs : Function.Surjective (p (j+1))) :
    Function.Injective (L.i j) := by
  apply (injective_iff_map_eq_one _).2
  intro a ha
  obtain ⟨b,rfl⟩ := (L.atF j a).2 ha
  exact (L.atB j b).1 (hs b)

lemma onto (j : ℕ) (hi : Function.Injective (p j)) :
    Function.Surjective (L.d j) := by
  intro a
  apply (L.atF j a).2
  apply hi
  rw [map_one]
  exact (L.atE j _).1 ⟨a,rfl⟩

lemma trivial (j : ℕ) (hi : Function.Injective (p j))
    (hs : Function.Surjective (p (j+1))) : Subsingleton (F j) := by
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := L.onto j hi a
  obtain ⟨y,rfl⟩ := L.onto j hi b
  exact ((L.atB j x).1 (hs x)).trans ((L.atB j y).1 (hs y)).symm

variable {A D : Type u} [AddCommGroup A] [AddCommGroup D] (l : A →ₗ[ℤ] D)
  (r : ℕ)

lemma kernelLabel (e : E (r+1) ≃* Multiplicative A)
    (b : B (r+1) ≃* Multiplicative (LinearMap.range l))
    (lab : ∀ a, (b (p (r+1) a)).toAdd = l.rangeRestrict (e a).toAdd)
    (hs : Function.Surjective (p (r+1+1))) :
    Nonempty (F (r+1) ≃* Multiplicative (LinearMap.ker l)) := by
  have ker (a : E (r+1)) : (e a).toAdd ∈ LinearMap.ker l ↔ p (r+1) a = 1 := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      apply b.injective
      rw [map_one]
      apply Multiplicative.toAdd.injective
      rw [lab]
      exact Subtype.ext h
    · intro h
      have t := lab a
      rw [h,map_one] at t
      exact congrArg Subtype.val t.symm
  let k : F (r+1) →* Multiplicative (LinearMap.ker l) :=
    { toFun := fun a => Multiplicative.ofAdd ⟨(e (L.i _ a)).toAdd,
        (ker _).2 ((L.atE _ _).1 ⟨a,rfl⟩)⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change (e (L.i _ 1)).toAdd = 0
        rw [map_one,map_one]; rfl
      map_mul' := by
        intro a c
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change (e (L.i _ (a*c))).toAdd = (e (L.i _ a)).toAdd + (e (L.i _ c)).toAdd
        rw [map_mul,map_mul]; rfl }
  refine ⟨MulEquiv.ofBijective k ⟨fun a c h => L.inject _ hs (e.injective ?_), ?_⟩⟩
  · exact congrArg (fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).val) h
  · intro y
    obtain ⟨a,ha⟩ := e.surjective (Multiplicative.ofAdd y.toAdd.val)
    obtain ⟨x,hx⟩ := (L.atE _ a).2 ((ker a).1 (by rw [ha]; exact y.toAdd.property))
    refine ⟨x, Multiplicative.toAdd.injective (Subtype.ext ?_)⟩
    exact congrArg Multiplicative.toAdd ((congrArg e hx).trans ha)

/-- Additive notation here needs only a group, including when the fiber has degree one. -/
lemma cokernelLabel (e : E (r+1) ≃* Multiplicative (LinearMap.range l))
    (b : B (r+1) ≃* Multiplicative D)
    (lab : ∀ a, (b (p (r+1) a)).toAdd = (e a).toAdd.val)
    (hi : Function.Injective (p r)) :
    Nonempty (F r ≃* Multiplicative (D ⧸ LinearMap.range l)) := by
  let k : D →+ Additive (F r) :=
    { toFun := fun x => Additive.ofMul (L.d r (b.symm (Multiplicative.ofAdd x)))
      map_zero' := by change Additive.ofMul (L.d r (b.symm 1)) = 0; rw [map_one,map_one]; rfl
      map_add' := by intro x y; simp only [ofAdd_add, map_mul, ofMul_mul] }
  have sur : Function.Surjective k := by
    intro y
    obtain ⟨a,ha⟩ := L.onto r hi y.toMul
    refine ⟨(b a).toAdd, ?_⟩
    change Additive.ofMul (L.d r (b.symm (b a))) = y
    rw [b.symm_apply_apply,ha]; rfl
  have eq : (LinearMap.range l).toAddSubgroup = k.ker := by
    ext x
    change x ∈ LinearMap.range l ↔ L.d r (b.symm (Multiplicative.ofAdd x)) = 1
    rw [← L.atB]
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := e.surjective (Multiplicative.ofAdd ⟨x,hx⟩)
      refine ⟨a,b.injective ?_⟩
      rw [b.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      rw [lab,ha]; rfl
    · rintro ⟨a,ha⟩
      have t := lab a
      rw [ha,b.apply_symm_apply] at t
      change x = (e a).toAdd.val at t
      exact t.symm ▸ (e a).toAdd.property
  exact ⟨(QuotientAddGroup.liftEquiv _ sur eq).symm.toMultiplicative⟩
end ExactFiber
end Algebra

open C1_8.Spec C1_4.Spec HCG.Spec
section
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B]

lemma exactProjection (seq : C1_8.Spec.sequence.{u}) (p : C(E,B))
    (hp : C1_5.Spec.IsSerreFibration p) (e : E)
    (pc : PathConnectedSpace E) (sc : Subsingleton (positivePi 0 B (p e))) :
    PathConnectedSpace (F p e) ∧
    Nonempty (ExactFiber (E := fun j => positivePi j E e)
      (B := fun j => positivePi j B (p e))
      (fun j => higherInduced j (proj p e)) (fun j => positivePi j (F p e) (pt p e))) := by
  obtain ⟨L,_,_,_,_,mul,ef,ee,eb,ep,ec,_⟩ := seq p hp e
  have conn (a : F p e) : ZerothHomotopy.mk a = ZerothHomotopy.mk (pt p e) := by
    obtain ⟨b,hb⟩ := (ec (ZerothHomotopy.mk a)).2 (ZerothHomotopy.sound
      (pc.joined a.val e).somePath)
    exact hb.symm.trans ((ep b).1 ⟨1,sc.elim _ _⟩)
  refine ⟨⟨⟨pt p e⟩, fun a b => Quotient.exact ((conn a).trans (conn b).symm)⟩, ?_⟩
  let d (j : ℕ) : positivePi (j+1) B (p e) →* positivePi j (F p e) (pt p e) :=
    { toFun := delta p e L j
      map_one' := (eb j _).1 ⟨1,map_one _⟩
      map_mul' := mul j }
  exact ⟨⟨fun j => higherInduced j (incl (pt p e)),d,ef,ee,eb⟩⟩
end

def Concentrated (G : ℕ → Type u) [∀ j, Group (G j)] (T : Type u) [AddCommGroup T]
    (s : ℕ) : Prop :=
  Nonempty (G s ≃* Multiplicative T) ∧ ∀ j, j ≠ s → Subsingleton (G j)

section
variable {E B G : ℕ → Type u} [∀ j, Group (E j)] [∀ j, Group (B j)] [∀ j, Group (G j)]
  {A D : Type u} [AddCommGroup A] [AddCommGroup D] (l : A →ₗ[ℤ] D) (r : ℕ)
  (p : ∀ j, E j →* B j) (L : ExactFiber p G)
  (ev : ∀ j, j ≠ r+1 → Subsingleton (E j))
  (bv : ∀ j, j ≠ r+1 → Subsingleton (B j))
include L ev bv

lemma concentratedKernel (e : E (r+1) ≃* Multiplicative A)
    (b : B (r+1) ≃* Multiplicative (LinearMap.range l))
    (lab : ∀ a, (b (p (r+1) a)).toAdd = l.rangeRestrict (e a).toAdd) :
    Concentrated G (LinearMap.ker l) (r+1) := by
  have sur (j : ℕ) : Function.Surjective (p j) := by
    intro y
    by_cases h : j = r+1
    · subst j
      obtain ⟨x,hx⟩ := (b y).toAdd.property
      obtain ⟨a,ha⟩ := e.surjective (Multiplicative.ofAdd x)
      refine ⟨a,b.injective (Multiplicative.toAdd.injective ?_)⟩
      rw [lab,ha]
      exact Subtype.ext hx
    · exact ⟨1,(bv j h).elim _ _⟩
  exact ⟨L.kernelLabel l r e b lab (sur _),fun j hj =>
    L.trivial j (fun _ _ _ => (ev j hj).elim _ _) (sur _)⟩

lemma concentratedCokernel (e : E (r+1) ≃* Multiplicative (LinearMap.range l))
    (b : B (r+1) ≃* Multiplicative D)
    (lab : ∀ a, (b (p (r+1) a)).toAdd = (e a).toAdd.val) :
    Concentrated G (D ⧸ LinearMap.range l) r := by
  have inj (j : ℕ) : Function.Injective (p j) := by
    intro x y h
    by_cases hj : j = r+1
    · subst j
      apply e.injective
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      rw [← lab,← lab,h]
    · exact (ev j hj).elim _ _
  exact ⟨L.cokernelLabel l r e b lab (inj _), fun j hj =>
    L.trivial j (inj _) (fun _ => ⟨1,(bv _ (Nat.succ_ne_succ_iff.mpr hj)).elim _ _⟩)⟩
end

lemma transfer {E G : ℕ → Type u} [∀ j, Group (E j)] [∀ j, Group (G j)]
    {T : Type u} [AddCommGroup T] {s : ℕ}
    (e : ∀ j, G j ≃* E j) (h : Concentrated E T s) : Concentrated G T s :=
  ⟨⟨(e s).trans h.1.some⟩,fun j hj => ⟨fun _ _ => (e j).injective ((h.2 j hj).elim _ _)⟩⟩

abbrev groups {X : Type u} [TopologicalSpace X] (x : X) (j : ℕ) := positivePi j X x

/-- Choose a vertex of the approximation and transport the labels to its image. -/
lemma approximate (absCW : C2_2.Spec.absolute.{u}) (changePt : C1_3.Spec.existence.{u})
    {X Y T : Type u} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup T]
    {x : X} {y : Y} (f : PointedMap X Y x y) (s : ℕ)
    [Generated (hofib f.map y)] (z : hofib f.map y)
    (pc : PathConnectedSpace (hofib f.map y)) (h : Concentrated (groups z) T s) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : CWStructure W), FiberType T s f W := by
  obtain ⟨A,_,_,a,sk,bij,W,_,_,i,g,⟨_,_,_,e,he⟩,_,_,wg⟩ :=
    absCW (hofib f.map y) 1 (.inl rfl)
  obtain ⟨b,_⟩ := bij.2 (componentPoint z)
  have hv : i b ∈ skeleton W 0 := by
    have hb : b ∈ skeleton A 0 := by rw [sk]; trivial
    simp only [skeleton,Set.mem_iUnion,openCell,Set.mem_range] at hb ⊢
    obtain ⟨m,hm,c,d,rfl⟩ := hb
    refine ⟨m,hm,(e m c).val,d,?_⟩
    unfold interiorMap
    rw [he]
    rfl
  have move (j : ℕ) : Nonempty (groups (g (i b)) j ≃* groups z j) := by
    obtain ⟨k,_⟩ := (changePt.1 _ _ _ (pc.joined (g (i b)) z).somePath j).1
    exact ⟨k⟩
  have t := transfer (G := groups (g (i b))) (fun j => (move j).some) h
  exact ⟨W,_,_,fiberOfWeak f s g wg (i b) hv pc t.1.some t.2⟩

def ExactFiber.source {E B G X : ℕ → Type u} [∀ j, Group (E j)] [∀ j, Group (B j)]
    [∀ j, Group (G j)] [∀ j, Group (X j)] {p : ∀ j, E j →* B j}
    (L : ExactFiber p G) (f : ∀ j, X j →* B j) (k : ∀ j, X j ≃* E j)
    (hk : ∀ j a, p j (k j a) = f j a) : ExactFiber f G where
  i j := (k j).symm.toMonoidHom.comp (L.i j)
  d := L.d
  atF j a := by
    rw [L.atF]
    change _ ↔ (k j).symm (L.i j a) = 1
    rw [map_eq_one_iff _ (k j).symm.injective]
  atE j a := by
    rw [← hk,← L.atE]
    exact exists_congr (fun x => (k j).symm_apply_eq)
  atB j a := by
    rw [← L.atB]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,hk _ x⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := (k _).surjective x
      exact ⟨y,(hk _ y).symm⟩

open scoped unitInterval

structure PathTools : Prop where
  endpoint : HPathFib.Spec.endpointType.{u}
  shrink : HPathFib.Spec.shrinkType.{u}
  prod : HCGMaps.Spec.productType.{u,0}
  weak : HCGMaps.Spec.weakType.{u}
  inv : HWeakLaws.Spec.ofHomotopyInverse.{u,u}
  seq : C1_8.Spec.sequence.{u}
  serre : ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (p : C(E,B)), C1_5.Spec.IsHurewiczFibration.{u,u,u} p →
      C1_5.Spec.IsSerreFibration p

/-- Apply the ordinary fiber LES to the endpoint projection. The weak equivalence
from k-generation then recovers the homotopy fiber in the statement. -/
lemma pathReduction (t : PathTools.{u})
    {X Y T : Type u} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup T]
    [Generated X] [Generated Y] {x : X} {y : Y} (f : PointedMap X Y x y) (s : ℕ)
    (pc : PathConnectedSpace X) (sc : Subsingleton (groups y 0))
    (calcG : ∀ (G : ℕ → Type u) [∀ j, Group (G j)],
      ExactFiber (E := groups x) (B := groups y) (fun j => induced j f) G →
        Concentrated G T s) :
    PathConnectedSpace (hofib f.map y) ∧ ∃ z : hofib f.map y, Concentrated (groups z) T s := by
  rcases f with ⟨f,rfl⟩
  obtain ⟨gen,cp,hp⟩ := t.endpoint f
  obtain ⟨ck,cq,_,H,h0,h1,_⟩ := t.shrink f
  let p : C(mappingPath f,Y) := ⟨pathProj f,cp⟩
  let k : C(X,mappingPath f) := ⟨constantPath f,ck⟩
  let q : C(mappingPath f,X) := ⟨pathSource f,cq⟩
  have hom : (k.comp q).Homotopic (ContinuousMap.id _) :=
    ⟨⟨⟨fun z => H (HCG.forgetK.symm (z.2,z.1)),
      H.continuous.comp ((t.prod (mappingPath f) I).comp continuous_swap)⟩,h0,h1⟩⟩
  have wk : weakEquivalence k := t.inv ⟨q,ContinuousMap.Homotopic.refl _,hom⟩
  have paths (a b : mappingPath f) : Joined a b := by
    obtain ⟨J⟩ := hom
    exact ⟨((J.evalAt a).symm.trans ((pc.joined (q a) (q b)).somePath.map ck)).trans (J.evalAt b)⟩
  obtain ⟨pf,⟨L⟩⟩ := exactProjection t.seq p (t.serre p hp) (k x) ⟨⟨k x⟩,paths⟩ sc
  let e (j : ℕ) : groups x j ≃* groups (k x) j := MulEquiv.ofBijective _ (wk.2 j x)
  let f₀ : PointedMap X Y x (f x) := ⟨f,rfl⟩
  have comp (j : ℕ) (a : groups x j) :
      higherInduced j (proj p (k x)) (e j a) = induced j f₀ a := by
    change higherInduced j (proj p (k x))
      (higherInduced j (⟨k,rfl⟩ : PointedMap X _ x (k x)) a) = _
    rw [← MonoidHom.comp_apply, ← P202.Topology.higherInduced_comp]
    rfl
  have c := calcG _ (L.source (X := groups x) (fun j => induced j f₀) e comp)
  obtain ⟨ch,wh⟩ := t.weak (F p (k x))
  let z : hofib f (f x) := HCG.forgetK.symm (pt p (k x))
  refine ⟨⟨⟨z⟩,fun a b => ?_⟩,z,transfer (G := groups z)
    (fun j => MulEquiv.ofBijective _ (wh.2 j z)) c⟩
  refine Quotient.exact (show ZerothHomotopy.mk a = ZerothHomotopy.mk b from ?_)
  apply wh.1.injective
  exact ZerothHomotopy.sound (pf.joined (HCG.forgetK a) (HCG.forgetK b)).somePath

structure FiberTools : Prop extends PathTools.{u} where
  cw : ∀ (X : Type u) [TopologicalSpace X] [CWStructure X], Generated X
  paths : ∀ {X A : Type u} [TopologicalSpace X] [CWStructure X] [AddCommGroup A]
    {s : ℕ}, Model A s X → PathConnectedSpace X
  genK : HCG.Spec.generatedKType.{u}
  approx : C2_2.Spec.absolute.{u}
  changePt : C1_3.Spec.existence.{u}

section
variable (t : FiberTools.{u}) {A D X Y : Type u} [AddCommGroup A] [AddCommGroup D]
    [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    (l : A →ₗ[ℤ] D) (r : ℕ)
include t

lemma realizeFiber {T : Type u} [AddCommGroup T] (s : ℕ)
    (M : Model A (r+1) X) (N : Model D (r+1) Y)
    (f : PointedMap X Y M.point N.point)
    (calcG : ∀ (G : ℕ → Type u) [∀ j, Group (G j)],
      ExactFiber (E := groups M.point) (B := groups N.point) (fun j => induced j f) G →
        Concentrated G T s) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : CWStructure W), FiberType T s f W := by
  let := t.cw X
  let := t.cw Y
  let : Generated (hofib f.map N.point) := t.genK _
  obtain ⟨pc,z,hz⟩ := pathReduction t.toPathTools f s (t.paths M)
    (N.vanishes 0 (Nat.zero_ne_add_one r)) calcG
  exact approximate t.approx t.changePt f s z pc hz

lemma kernelFiber (M : Model A (r+1) X) (N : Model (LinearMap.range l) (r+1) Y)
    (f : PointedMap X Y M.point N.point) (hf : Label l.rangeRestrict M N f) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : CWStructure W),
      FiberType (LinearMap.ker l) (r+1) f W := by
  apply realizeFiber t r (r+1) M N f
  intro G _ L
  exact concentratedKernel l r _ L M.vanishes N.vanishes M.label N.label hf

lemma cokernelFiber (M : Model (LinearMap.range l) (r+1) X) (N : Model D (r+1) Y)
    (f : PointedMap X Y M.point N.point) (hf : Label (LinearMap.range l).subtype M N f) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : CWStructure W),
      FiberType (D ⧸ LinearMap.range l) r f W := by
  apply realizeFiber t r r M N f
  intro G _ L
  exact concentratedCokernel l r _ L M.vanishes N.vanishes M.label N.label hf
end
open P202Specs.SingularChains
namespace Coeff
variable (R : Type) [CommRing R]
abbrev res := ModuleCat.restrictScalars (Int.castRingHom R)

/-- Changing the scalar action leaves the underlying singular boundary unchanged. -/
def restrictIso (X : TopCat.{u}) :
    complex ℤ R X ≅ ((res R).mapHomologicalComplex (.down ℕ)).obj (complex R R X) :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    ((AddEquiv.refl (P202Specs.SingularChains.Chains R X n)).toIntLinearEquiv
      (modM := ((complex ℤ R X).X n).isModule)
      (modM₂ := ((res R).obj ((complex R R X).X n)).isModule)).toModuleIso) (by
    intro i j h
    change j+1 = i at h
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change boundary R R X j z = boundary ℤ R X j z
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add _ _ ha hb => rw [map_add,map_add,ha,hb]
    | single => rw [P202.SingularChains.boundary_single,P202.SingularChains.boundary_single])

lemma res_nat {X Y : TopCat.{u}} (f : X ⟶ Y) :
    chainMap ℤ R f ≫ (restrictIso R Y).hom =
      (restrictIso R X).hom ≫ ((res R).mapHomologicalComplex (.down ℕ)).map (chainMap R R f) := by
  ext n z
  rfl

lemma fromInteger {X Y : TopCat.{u}} (f : X ⟶ Y)
    (h : ∀ n : ℕ, IsIso ((P202Specs.SingularChains.homologyFunctor ℤ R n).map f)) :
    ∀ n : ℤ, IsIso ((Chains.singularHomologyFunctor_value R R n).map f) := by
  have q : QuasiIso (chainMap ℤ R f) := by
    rw [quasiIso_iff]
    intro n
    apply (quasiIsoAt_extendMap_iff _ (degreeEmbedding 0) (j := n) (j' := n) (by simp [degreeEmbedding])).mp
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact h n
  have qr : QuasiIso (chainMap R R f) := by
    apply (quasiIso_map_iff_of_preservesHomology _ (res R)).mp
    exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
      (restrictIso R X) (restrictIso R Y) (res_nat R f).symm)).mp q
  intro n
  exact (quasiIsoAt_iff_isIso_homologyMap (extendMap (chainMap R R f) (degreeEmbedding 0)) n).mp
    (by infer_instance)

lemma positive {X : Type u} [TopologicalSpace X] (h : Acyclic R X) (j : ℕ) :
    Limits.IsZero ((complex R R (TopCat.of X)).homology (j+1)) := by
  let Z := TopCat.of X
  have ex : (reducedComplex R R Z).ExactAt ((j+1 : ℕ) : ℤ) :=
    (exactAt_iff_isZero_homology _ _).mpr
      (@ModuleCat.isZero_of_subsingleton _ _ _ (h _))
  rw [exactAt_iff' _ (↑(j+1+1 : ℕ)) _ (j : ℤ) (by simp) (by simp)] at ex
  apply (exactAt_iff_isZero_homology _ _).mp
  rw [exactAt_iff' _ (j+1+1) _ j (by simp) (by simp)]
  refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
    (reducedNonnegativeIso R R Z (j+1+1)) (reducedNonnegativeIso R R Z (j+1))
    (reducedNonnegativeIso R R Z j) ?_ ?_)).mp ex
  · exact (Iso.eq_inv_comp _).mp (P202.SingularChains.reduced_boundary R R Z (j+1)).symm
  · exact (Iso.eq_inv_comp _).mp (P202.SingularChains.reduced_boundary R R Z j).symm

lemma positiveInt {X : Type u} [TopologicalSpace X] (h : Acyclic R X) (j : ℕ) :
    Limits.IsZero ((complex ℤ R (TopCat.of X)).homology (j+1)) := by
  let Z := TopCat.of X
  let e := (HomologicalComplex.homologyFunctor _ _ (j+1)).mapIso (restrictIso R Z) ≪≫
    ((complex R R Z).sc (j+1)).mapHomologyIso (res R)
  exact e.isZero_iff.mpr ((res R).map_isZero (positive R h j))
end Coeff

open HInfiniteSerre HSerreH HFiberSystem.Spec
open private tensorIso covZero ident proj offRow bottomMap from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerreBottom

structure SerreTools : Prop where
  cmp : comparisonType.{u,0}
  nat : naturalType.{u,0}
  result : HInfiniteSerre.result.{u,0}
  weakH : C2_4.Spec.weakHomology.{u,0}
  move : C4_2.Spec.transportType.{u}

/-- Compare with the identity fibration. The maps on row zero are bijections
by connectedness and both second pages vanish above this row. -/
lemma acyclicProjection (t : SerreTools.{u}) (B : Type) [CommRing B]
    (X : Fibration.{u}) (hc : ∀ b, PathConnectedSpace (HFiberWeak.Spec.Fiber X.s b))
    (hz : ∀ b (j : ℕ), Limits.IsZero ((H B (j+1)).obj
      (TopCat.of (HFiberWeak.Spec.Fiber X.s b)))) (n : ℕ) :
    IsIso ((P202Specs.SingularChains.homologyFunctor ℤ B n).map (TopCat.ofHom X.s)) := by
  obtain ⟨r,make⟩ := t.result
  obtain ⟨D,m,_,nat⟩ := make B
  obtain ⟨_,hn,comp⟩ := nat (proj X)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply comp _ n
  intro p q
  cases q with
  | zero =>
    rw [show (p : ℤ) + (↑(0 : ℕ) : ℤ) = p by omega]
    exact
      bottomMap t.cmp t.nat hc (D X) (D (ident X)) _ hn p
  | succ j =>
    have hzero (z : FundamentalGroupoid X.B) :
        Subsingleton ((system ((D X).act (j+1))).obj z) := by
      obtain ⟨k,_,hk⟩ := t.cmp _ X.serre z.as
      have := (hk B (j+1)).1
      exact ModuleCat.subsingleton_of_isZero
        ((asIso ((H B (j+1)).map (TopCat.ofHom k))).isZero_iff.mp (hz z.as j))
    have := covZero (B := X.B) r _ hzero p
    have src := ((D X).second p (j+1)).injective.subsingleton
    have tgt := offRow t.cmp X (D (ident X)) p ((p : ℤ) + ↑(j+1 : ℕ)) (by omega)
    exact ⟨fun _ _ _ => src.elim _ _,fun _ => ⟨0,tgt.elim _ _⟩⟩

lemma acyclicChange (t : FiberTools.{u}) (d : SerreTools.{u})
    {X Y W A D T : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [CWStructure X] [CWStructure Y] [CWStructure W]
    [AddCommGroup A] [AddCommGroup D] [AddCommGroup T] {r s : ℕ}
    (M : Model A r X) (N : Model D r Y) (f : PointedMap X Y M.point N.point)
    (h : FiberType T s f W) (B : Type) [CommRing B] (ha : Acyclic B W) :
    homologyEquivalence B f := by
  obtain ⟨K,z,a,wa⟩ := h
  let := t.cw X
  let := t.cw Y
  let := t.cw W
  let gen (b : Y) : Generated (hofib f.map b) := t.genK _
  obtain ⟨gm,cp,hp⟩ := t.endpoint f.map
  let P : Fibration.{u} :=
    { E := TopCat.of (mappingPath f.map)
      B := TopCat.of Y
      ge := gm
      gb := t.cw Y
      cw := inferInstanceAs (CWStructure Y)
      s := ⟨pathProj f.map,cp⟩
      serre := t.serre _ hp }
  have maps (b : Y) : ∃ g : C(W,hofib f.map b), weakEquivalence g := by
    obtain ⟨U,_,_,_,_,invU⟩ := d.move f.map
    let p := ((t.paths N).joined N.point b).somePath
    exact ⟨(U p).comp a.map,P202.Topology.weakHomotopyEquivalence_comp _ _ wa
      (t.inv ⟨U p.symm,invU p⟩)⟩
  have hc (b : Y) : PathConnectedSpace (hofib f.map b) := by
    obtain ⟨g,hg⟩ := maps b
    have join (x : hofib f.map b) : Joined (g K.point) x := by
      obtain ⟨c,hc⟩ := hg.1.surjective (ZerothHomotopy.mk x)
      obtain ⟨w,rfl⟩ := ZerothHomotopy.mk_surjective c
      refine Quotient.exact (show ZerothHomotopy.mk (g K.point) = ZerothHomotopy.mk x from ?_)
      exact (congrArg (componentMap g) (ZerothHomotopy.sound
        ((t.paths K).joined K.point w).somePath)).trans hc
    exact ⟨⟨g K.point⟩,fun x y => (join x).symm.trans (join y)⟩
  have hz (b : Y) (j : ℕ) : Limits.IsZero ((H B (j+1)).obj (TopCat.of (hofib f.map b))) := by
    obtain ⟨g,hg⟩ := maps b
    have hi : IsIso ((H B (j+1)).map (TopCat.ofHom g)) := ((d.weakH g hg).2 B (j+1)).1
    apply (asIso ((H B (j+1)).map (TopCat.ofHom g))).isZero_iff.mp
    exact ((HomologicalComplex.homologyFunctor _ _ (j+1)).mapIso
      (tensorIso B (TopCat.of W))).isZero_iff.mpr (Coeff.positiveInt B ha j)
  apply Coeff.fromInteger B (TopCat.ofHom f.map)
  intro n
  have hp' := acyclicProjection d B P hc hz n
  obtain ⟨ck,cq,_,J,h0,h1,_⟩ := t.shrink f.map
  let k : C(X,mappingPath f.map) := ⟨constantPath f.map,ck⟩
  let q : C(mappingPath f.map,X) := ⟨pathSource f.map,cq⟩
  let F := P202Specs.SingularChains.homologyFunctor ℤ B (n : ℤ)
  have hk : IsIso (F.map (TopCat.ofHom k)) := by
    refine ⟨⟨F.map (TopCat.ofHom q),?_,?_⟩⟩
    · rw [← F.map_comp,show TopCat.ofHom k ≫ TopCat.ofHom q = 𝟙 _ from rfl,F.map_id]
    · rw [← F.map_comp]
      let Hk : (k.comp q).Homotopy (ContinuousMap.id _) :=
        ⟨⟨fun z => J (HCG.forgetK.symm (z.2,z.1)),
          J.continuous.comp ((t.prod (mappingPath f.map) I).comp continuous_swap)⟩,h0,h1⟩
      exact (P202.PrismHomotopy.homology ℤ B Hk n).1.trans (F.map_id _)
  change IsIso (F.map (TopCat.ofHom k ≫ TopCat.ofHom P.s))
  rw [F.map_comp]
  have : IsIso (F.map (TopCat.ofHom P.s)) := hp'
  infer_instance

theorem factor : Spec.factor.{u} := by
  let t : FiberTools.{u} :=
    { endpoint := HPathFib.endpoint
      shrink := HPathFib.shrink
      prod := HCGMaps.product
      weak := HCGMaps.weak
      inv := HWeakLaws.ofHomotopyInverse
      seq := C1_8.sequence
      serre := HInfiniteSerre.General.serreOfHurewicz
      cw := C1_6.cwGenerated
      paths := fun M => HUniversal.paths M
      genK := HCG.generatedK
      approx := C2_2.absolute
      changePt := C1_3.existence }
  let d : SerreTools.{u} :=
    { cmp := HFiberSystem.comparison
      nat := HFiberSystem.natural
      result := HInfiniteSerre.infiniteSerre
      weakH := C2_4.weakHomology
      move := C4_2.transport }
  intro A D _ _ l r X Y _ _ _ _ M N
  obtain ⟨Z,_,_,Im,f,g,hf,hg,hfg⟩ := imageMaps A D l (r+1) X Y M N
  obtain ⟨W,_,_,hw⟩ := kernelFiber t l r M Im f hf
  obtain ⟨V,_,_,hv⟩ := cokernelFiber t l r Im N g hg
  refine ⟨Z,_,_,Im,f,g,W,V,_,_,_,_,hf,hg,hfg,hw,hv,?_⟩
  intro B _ hw' hv'
  exact homologyComp B f g (acyclicChange t d M Im f hw B hw')
    (acyclicChange t d Im N g hv B hv')

end JointTopology.Homotopy.HEMMap
