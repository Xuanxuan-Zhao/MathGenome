import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRelWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
import Mathlib.Algebra.FiveLemma

noncomputable section
universe u v
namespace JointTopology.Homotopy.HRelWeak
open HRel.Spec C1_2.Spec C1_4.Spec HPairLow HPairLow.Spec Spec
open P202Specs.Topology Function
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y}

private abbrev based (k : C(X,Y)) (x : X) : PointedMap X Y x (k x) := ⟨k,rfl⟩

private theorem loops (k : C(X,Y)) (hk : HPi.Spec.weakEquivalence k) (x : X) :
    Bijective (based k x).induced := by
  apply ((higherPiOneEquiv x).bijective.of_comp_iff _).mp
  have sq : (based k x).induced ∘ higherPiOneEquiv x =
      higherPiOneEquiv (k x) ∘ higherInduced 0 (based k x) :=
    funext fun a => (P202.Topology.higherPiOneNaturality X Y x _ (based k x) a).symm
  rw [sq]
  exact (higherPiOneEquiv _).bijective.comp (hk.2 0 x)

private theorem mapLoop (k : C(X,Y)) {x : X} (p : Path x x) :
    (based k x).induced (loopClass p) = loopClass (p.map k.continuous) :=
  P202.Topology.inducedFormula X Y x _ (based k x) p

variable (k : C(X,Y)) (h : Set.MapsTo k A B) (x : A)
private abbrev rel (n : ℕ) : relativePi n A x → relativePi n B (restriction k h x) :=
  induced n k h rfl

private theorem mapRep {a : A} (p : Path x.val a.val) :
    rel k h x 0 (rep x p) = rep (restriction k h x)
      (a := restriction k h a) (p.map k.continuous) := rfl

private theorem equivariant (g : Pi1 X x.val) (r : relativePi 0 A x) :
    rel k h x 0 (act g r) = act ((based k x.val).induced g) (rel k h x 0 r) := by
  obtain ⟨l,rfl⟩ := loop_rep g
  obtain ⟨a,p,rfl⟩ := represented r
  erw [act_rep,mapRep,mapLoop,mapRep,act_rep,Path.map_trans]
  rfl

private theorem reflectStabilizer (hk : HPi.Spec.weakEquivalence k)
    (hr : HPi.Spec.weakEquivalence (restriction k h)) (g : Pi1 X x.val)
    (r : relativePi 0 A x)
    (hg : act ((based k x.val).induced g) (rel k h x 0 r) = rel k h x 0 r) :
    act g r = r := by
  obtain ⟨a,p,rfl⟩ := represented r
  erw [mapRep,stabilizer] at hg
  obtain ⟨d,hd⟩ := hg
  obtain ⟨m,hm⟩ := (loops _ hr a).surjective (loopClass d)
  obtain ⟨l,rfl⟩ := loop_rep m
  rw [mapLoop] at hm
  have hl : (l.map (restriction k h).continuous).Homotopic d :=
    Path.Homotopic.Quotient.exact (congrArg pathClass hm)
  refine (stabilizer p g).mpr ⟨l,(loops k hk x.val).injective ?_⟩
  rw [hd,mapLoop,Path.map_trans,Path.map_trans]
  apply congrArg ofClass
  apply Path.Homotopic.Quotient.eq.mpr
  exact ((Path.Homotopic.refl _).hcomp (hl.symm.map (incl (restriction k h a)).map)).hcomp
    (Path.Homotopic.refl _)

private theorem low (hk : HPi.Spec.weakEquivalence k)
    (hr : HPi.Spec.weakEquivalence (restriction k h)) :
    Bijective (rel k h x 0) := by
  have ep (r : relativePi 0 A x) :
      endpoint (rel k h x 0 r) = componentMap (restriction k h) (endpoint r) :=
    Quotient.inductionOn r fun _ => rfl
  constructor
  · intro r s eq
    have e := congrArg endpoint eq
    rw [ep,ep] at e
    obtain ⟨g,rfl⟩ := (orbit r s).mp (hr.1.injective e)
    rw [equivariant] at eq
    exact (reflectStabilizer k h x hk hr g r eq.symm).symm
  · intro s
    obtain ⟨c,hc⟩ := hr.1.surjective (endpoint s)
    have he := ((tail Y B (restriction k h x)).2.1 _).mp ⟨s,rfl⟩
    rw [← hc] at he
    have hc' : componentMap (incl x).map c = ZerothHomotopy.mk x.val := by
      apply hk.1.injective
      rw [(C1_4.naturalIncl X Y A B x _ (based k x.val)
        (based (restriction k h) x) (fun _ => rfl)).2 c]
      exact he
    obtain ⟨r,er⟩ := ((tail X A x).2.1 c).mpr hc'
    obtain ⟨g,hg⟩ := (orbit (rel k h x 0 r) s).mp (by rw [ep,er,hc])
    obtain ⟨l,rfl⟩ := (loops k hk x.val).surjective g
    exact ⟨act l r,(equivariant k h x l r).trans hg⟩

private theorem high (hk : HPi.Spec.weakEquivalence k)
    (hr : HPi.Spec.weakEquivalence (restriction k h)) (n : ℕ) :
    Bijective (rel k h x (n+1)) := by
  let y := restriction k h x
  let f := based k x.val
  let r := based (restriction k h) x
  obtain ⟨G,hG,oneG,_,_,_,_,_,_,mulG⟩ := C1_2.groups X A x n
  obtain ⟨D,hD,oneD,_,_,_,_,_,_,mulD⟩ := C1_2.groups Y B y n
  let := G
  let := D
  obtain ⟨j,hj⟩ := (C1_2.inclusion X A x).2 n G hG
  obtain ⟨l,hl⟩ := (C1_2.inclusion Y B y).2 n D hD
  obtain ⟨_,_,_,_,_,comm,mul⟩ := C1_2.naturality X Y A B x y k h rfl
  have inclNat := (C1_4.naturalIncl X Y A B x y f r (fun _ => rfl)).1
  let b := MonoidHom.mk' (boundary (x := x) n) mulG
  let c := MonoidHom.mk' (boundary (x := y) n) mulD
  let m := MonoidHom.mk' (rel k h x (n+1)) (mul n G D hG hD)
  refine MonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (higherInduced (n+1) (incl x)) j b (higherInduced n (incl x))
    (higherInduced (n+1) (incl y)) l c (higherInduced n (incl y))
    (higherInduced (n+1) r) (higherInduced (n+1) f) m
    (higherInduced n r) (higherInduced n f)
    (MonoidHom.ext fun a => (inclNat _ a).symm)
    (MonoidHom.ext fun a => (comm _ j l hj hl a).symm)
    (MonoidHom.ext ?_) (MonoidHom.ext fun a => (inclNat _ a).symm)
    ?_ (fun a => ((C1_4.exactGroups X A x n).2.2 j hj a).symm)
    (fun a => (C1_4.atSubspace a).symm)
    ?_ (fun a => ((C1_4.exactGroups Y B y n).2.2 l hl a).symm)
    (fun a => (C1_4.atSubspace a).symm)
    (hr.2 _ x).surjective (hk.2 _ x.val) (hr.2 _ x) (hk.2 _ x.val).injective
  · intro a
    obtain ⟨a,rfl⟩ := Quotient.exists_rep a
    rfl
  · intro a
    rw [(C1_4.exactGroups X A x (n+1)).2.1 j hj a,oneG]
  · intro a
    rw [(C1_4.exactGroups Y B y (n+1)).2.1 l hl a,oneD]

theorem comparison : Spec.comparison.{u,v} := by
  intro X Y _ _ A B k h hk hr x y e n
  have eq : y = restriction k h x := Subtype.ext e.symm
  subst y
  cases n with
  | zero => exact low k h x hk hr
  | succ n => exact high k h x hk hr n

private theorem inRange
    (hw : HPi.Spec.weakEquivalence (incl x).map)
    (n : ℕ) (a : relativePi n A x) : a ∈ Set.range (C1_2.inc n A x) := by
  cases n with
  | zero =>
    apply (exact_relative _ C1_2.incFormula a).mpr
    apply hw.1.injective
    exact ((tail X A x).2.1 _).mp ⟨a,rfl⟩
  | succ n =>
    apply ((C1_4.exactGroups X A x n).2.2 _ C1_2.incFormula a).mpr
    apply (hw.2 n x).injective
    rw [map_one]
    exact (C1_4.atSubspace _).mp ⟨a,rfl⟩

theorem vanishing : Spec.vanishing.{u} := by
  intro X _ A
  constructor
  · intro hw
    constructor
    · intro z
      obtain ⟨c,hc⟩ := hw.1.surjective (ZerothHomotopy.mk z)
      obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective c
      exact ⟨a,Quotient.exact hc.symm⟩
    · intro n a
      have trivial (r : relativePi n A a) : r = constantClass n A a := by
        obtain ⟨b,rfl⟩ := inRange a hw n r
        exact ((C1_4.exactGroups X A a n).2.1 _ C1_2.incFormula b).mp
          ((hw.2 n a).surjective b)
      exact ⟨fun r s => (trivial r).trans (trivial s).symm⟩
  · rintro ⟨meet,van⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro c d eq
      obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective d
      obtain ⟨r,rfl⟩ := ((tail X A a).2.1 c).mpr eq
      rw [(van 0 a).elim r (constantClass 0 A a)]
      rfl
    · intro c
      obtain ⟨z,rfl⟩ := ZerothHomotopy.mk_surjective c
      obtain ⟨a,⟨p⟩⟩ := meet z
      exact ⟨ZerothHomotopy.mk a,ZerothHomotopy.sound p.symm⟩
    · intro n a
      change Bijective (higherInduced n (incl a))
      constructor
      · apply (injective_iff_map_eq_one _).mpr
        intro b hb
        obtain ⟨r,rfl⟩ := (C1_4.atSubspace b).mpr hb
        rw [(van (n+1) a).elim r (constantClass (n+1) A a)]
        rfl
      · intro b
        exact ((C1_4.exactGroups X A a n).2.1 _ C1_2.incFormula b).mpr
          ((van n a).elim _ _)

end JointTopology.Homotopy.HRelWeak
