import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Antipodal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EightGrading
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EightProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EightMiddle

noncomputable section
namespace IndexGeometry.TOP05.Eightfold
open RealSpec RealGluingSpec RealGluing RealGluing.Sequence
open AntipodalSpec EightfoldSpec
universe u
set_option maxHeartbeats 800000

lemma realClass (c : reduced D) : ∃ d, Realifies d c := by
  let j : Map (fixed S8) D.action :=
    ⟨⟨id,continuous_id⟩,by intro x; induction x using OnePoint.rec <;> rfl⟩
  obtain ⟨e,he,hr,_⟩ := (fixedCore (X := S8)).2.2.2
  let z := e.symm (pullKR j c.val)
  have hz : e z = pullKR j c.val := e.apply_symm_apply _
  have h : BundleKSpec.rankAt ℝ (OnePoint.infty : S8) z = 0 := by
    rw [← hr,hz]
    have hc : rankAt D.action D.base.point c.val = 0 := c.property
    let : CompactSpace D.base := inferInstanceAs (CompactSpace S8)
    let : T2Space D.base := inferInstanceAs (T2Space S8)
    obtain ⟨E,n,hE⟩ := normal c.val
    rw [hE,map_sub,pulls,pulls,map_sub,rank_of,rank_of]
    rw [hE,map_sub,rank_of,rank_of] at hc
    exact hc
  refine ⟨⟨z,h⟩,e,pullKR forgetAction,he,pulls _,?_⟩
  change pullKR forgetAction (e z) = _
  let : CompactSpace D.base := inferInstanceAs (CompactSpace S8)
  let : T2Space D.base := inferInstanceAs (T2Space S8)
  let k : Map D.action D.action := ⟨ContinuousMap.id _,fun _ => rfl⟩
  rw [hz,pull_comp forgetAction j k (fun _ => rfl)]
  exact Balanced.pull_id _

/-- Apply the same coefficient on each suspended space, then undo the
mixed suspension using the balanced product and coordinate maps. -/
theorem assemble (c : reduced D)
    (mul : ∀ P : RealSpec.Pointed.{u}, Good P → ∃ e, Product c P e) : EightfoldSpec.result.{u} := by
  obtain ⟨d,hd⟩ := realClass c
  have h (P : RealSpec.Pointed.{u}) (hp : Good P) (q : ℤ) : Periodic c P q := by
    obtain ⟨a,ha⟩ := EightGrading.result P hp q
    obtain ⟨e,r,m,hr,hm,hi,he⟩ := mul _ (Antipodal.suspendedGood q hp)
    refine ⟨e.trans a.symm,a,ha,r,m,hr,hm,hi,?_⟩
    intro z
    simp only [AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
    exact he z
  exact ⟨d,c,hd,h,fun A => h _ ⟨quotient_compact A,quotient_haus A⟩⟩

open Antipodal
variable {P : RealSpec.Pointed.{u}} {T : RealSpec.Pointed.{0}}
abbrev cover (P : RealSpec.Pointed.{u}) := smashSpace P A
lemma gc (hp : Good P) : Good (cover P) := goodSmash hp goodA

def proj (P : RealSpec.Pointed.{u}) : Arrow (cover P) P :=
  comp (Disk.project P) (tensorRight P Disk.attach)

lemma proj_val (x : P.base) (a : AntipodalSpec.rim.set) :
    (proj P).f (pt P A x ((ins _).f a)) = x := by
  change (Disk.project P).f (pt P Disk.D x (Disk.attach.f ((ins _).f a))) = x
  rw [Disk.attached]
  rfl

lemma proj_unique (p : Arrow (cover P) P)
    (h : ∀ x a, p.f (pt P A x ((ins _).f a)) = x) : p = proj P := by
  have he : p.toMap = (proj P).toMap := by
    apply map_eq
    rintro ⟨x,z⟩
    rcases Disk.casesA z with rfl|⟨a,rfl⟩
    · change p.f (pt P A x A.base.point) = (proj P).f (pt P A x A.base.point)
      rw [(atPt _ _ _ _).2 (Or.inr rfl),p.pt,(proj P).pt]
    exact (h x a).trans (proj_val x a).symm
  cases p
  generalize proj P = g at *
  cases g
  congr

lemma proj_inj (q : ℤ) (hp : Good P) : Function.Injective (pullAt q hp (proj P)) := by
  obtain ⟨d,h,_⟩ := Antipodal.short.{u} q
  obtain ⟨p,r,f,g,k,_⟩ := h P hp
  rw [proj_unique p f] at g
  rwa [← unique_pull (suspendedGood q hp) g (pullAt_spec q hp (proj P))]

lemma flip_proj (hp : Good P) (ht : Good T) (z : (cover (smashSpace P T)).base) :
    (extend T (proj P)).f ((flip hp ht goodA).f z) = (proj (smashSpace P T)).f z := by
  rcases z with ⟨⟨x,t⟩,a⟩
  change (extend T (proj P)).f ((flip hp ht goodA).f (swapPt P T A x t a)) =
    (proj _).f (pt _ A (pt P T x t) a)
  rcases Disk.casesA a with rfl|⟨s,rfl⟩
  · unfold swapPt
    rw [(atPt _ _ _ _).2 (Or.inr rfl),(flip hp ht goodA).pt,(extend T (proj P)).pt,
      (proj _).pt]
  rw [flip_val,proj_val]
  exact congrArg (fun y => pt P T y t) (proj_val x s)

lemma ext_inj (q : ℤ) (hp : Good P) (ht : Good T) :
    Function.Injective (pullAt q (goodSmash hp ht) (extend T (proj P))) := by
  intro x y e
  apply proj_inj q (goodSmash hp ht)
  have l := pullAt_comp q (gc (goodSmash hp ht)) (goodSmash (gc hp) ht)
    (goodSmash hp ht) (flip hp ht goodA) (extend T (proj P)) (proj _) (flip_proj hp ht)
  rw [← l x,← l y,e]

/-- A class on the antipodal cover descends if its two restrictions to
the double cover agree. Naturality takes its boundary to zero, and the
restriction on the boundary group is injective. -/
lemma descend (hp : Good P) (x : reduced (cover P))
    (hx : back (gc hp) (extend A (proj P)) x = back (gc hp) (proj (cover P)) x) :
    ∃ z, back hp (proj P) z = x := by
  obtain ⟨d,h,nat⟩ := Antipodal.short.{u} 0
  obtain ⟨p,r,f,g,_,ex,_⟩ := h P hp
  obtain ⟨p',r',f',g',_,ex',_⟩ := h _ (gc hp)
  rw [proj_unique p f] at g
  rw [proj_unique p' f'] at g'
  obtain ⟨a,b,ha,hb,comm⟩ := nat (gc hp) hp (proj P)
  rw [unique_pull hp g (back_spec hp (proj P))] at ex
  rw [unique_pull (gc hp) g' (back_spec (gc hp) (proj _))] at ex'
  rw [unique_pull (gc hp) ha (back_spec (gc hp) (extend A (proj P))),
    unique_pull (suspendedGood (0+1) (goodSmash hp goodB)) hb
      (pullAt_spec (0+1) (goodSmash hp goodB) (extend B (proj P)))] at comm
  apply (ex x).mp
  apply ext_inj (0+1) hp goodB
  rw [map_zero,← comm x]
  exact (ex' _).mpr ⟨x,hx.symm⟩

open EightProduct (goodD)

lemma same_proj (P : RealSpec.Pointed.{u}) (x : (cover (cover P)).base) :
    (proj P).f ((extend A (proj P)).f x) = (proj P).f ((proj (cover P)).f x) := by
  rcases x with ⟨y,a⟩
  rcases Disk.casesA a with rfl|⟨s,rfl⟩
  · have h : pt (cover P) A y A.base.point = (cover (cover P)).base.point :=
      (atPt _ _ _ _).2 (Or.inr rfl)
    change (proj P).f ((extend A (proj P)).f (pt (cover P) A y A.base.point)) =
      (proj P).f ((proj (cover P)).f (pt (cover P) A y A.base.point))
    rw [h,(extend A (proj P)).pt,(proj (cover P)).pt]
  exact (proj_val ((proj P).f y) s).trans (congrArg (proj P).f (proj_val y s)).symm

/-- Lift a target class over the cover. Injectivity over the repeated
cover forces the two pullbacks of this lift to agree. -/
theorem descend_bijective
    (m : ∀ X : RealSpec.Pointed.{u}, Good X → reduced X →+ reduced (smashSpace X D))
    (nat : ∀ {X Y : RealSpec.Pointed.{u}} (hx : Good X) (hy : Good Y) (i : Arrow X Y) z,
      m X hx (back hy i z) = back (goodSmash hy goodD) (extend D i) (m Y hy z))
    (iso : ∀ X (hx : Good X), Function.Bijective (m (cover X) (gc hx)))
    (hp : Good P) : Function.Bijective (m P hp) := by
  constructor
  · intro x y e
    apply proj_inj 0 hp
    apply (iso P hp).1
    exact (nat (gc hp) hp (proj P) x).trans
      ((congrArg (back _ (extend D (proj P))) e).trans (nat (gc hp) hp (proj P) y).symm)
  intro y
  obtain ⟨w,hw⟩ := (iso P hp).2 (back (goodSmash hp goodD) (extend D (proj P)) y)
  have h : back (gc hp) (extend A (proj P)) w = back (gc hp) (proj (cover P)) w := by
    apply (iso _ (gc hp)).1
    rw [nat (gc (gc hp)) (gc hp),nat (gc (gc hp)) (gc hp),hw]
    let i := extend D (extend A (proj P))
    let j := extend D (proj (cover P))
    let k := extend D (proj P)
    have a : ∀ x, k.f (j.f x) = (comp k i).f x := by
      rintro ⟨v,t⟩
      exact congrArg (fun u => pt P D u t) (same_proj P v).symm
    exact (back_comp (goodSmash (gc (gc hp)) goodD) (goodSmash (gc hp) goodD)
      (goodSmash hp goodD) i k y).symm.trans
      (pullAt_comp 0 (goodSmash (gc (gc hp)) goodD) (goodSmash (gc hp) goodD)
        (goodSmash hp goodD) j k (comp k i) a y).symm
  obtain ⟨z,hz⟩ := descend hp w h
  refine ⟨z,ext_inj 0 hp goodD ?_⟩
  exact (nat (gc hp) hp (proj P) z).symm.trans ((congrArg (m _ (gc hp)) hz).trans hw)

/-- TOP05-3.A4. The quaternionic comparison gives one coefficient for
all antipodal covers. Uniqueness of the reduced product identifies the
cover isomorphisms with the restriction of the natural exterior product. -/
theorem result : EightfoldSpec.result.{u} := by
  obtain ⟨c,hc⟩ := EightMiddle.result.{u}
  apply assemble c
  let m := fun (X : RealSpec.Pointed.{u}) (hx : Good X) => EightProduct.action hx goodD c
  have iso (X : RealSpec.Pointed.{u}) (hx : Good X) : Function.Bijective (m (cover X) (gc hx)) := by
    obtain ⟨e,he⟩ := hc X hx
    have eq : e.toAddMonoidHom = m (cover X) (gc hx) :=
      EightProduct.eq_action (gc hx) (c := c) (m := e.toAddMonoidHom) he
    rw [← eq]
    exact e.bijective
  intro P hp
  have bij := descend_bijective m
    (fun hx hy i z => EightProduct.action_left hx hy goodD i c z) iso hp
  exact ⟨AddEquiv.ofBijective _ bij, EightProduct.acts_action hp c⟩

end IndexGeometry.TOP05.Eightfold
