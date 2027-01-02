import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForceTruth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.ForcingSyntax PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open FormulaTruth (F Decided meet)
open private inclLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

universe u
namespace PC2D1.FND06.ForceTruth

theorem setCase : Expected.setCase.{u} := forcingTheorem

open Specs.JointFoundations.FND02 (Params inputs)
theorem definability : Expected.definability.{u} := by
  intro C α φ
  obtain ⟨f,h⟩ := forcingFormula.{u+1} C (parse φ) (β := Params α)
    (some none) (some (some none)) none ⊤ (fun i => some (some (some i))) Fin.elim0
  refine ⟨f,?_⟩
  intro B _ e a r p v
  let _ := Core.interpret e
  have k := h e (inputs a r p v)
  have g : {x | Core.satisfies e (⊤ : Form (Option (Params α)))
      (fun i => i.elim x (inputs a r p v))} = Set.univ := by
    ext; simp [Core.satisfies]
  rw [g,Subsingleton.elim (inputs a r p v ∘ (Fin.elim0 : Fin 0 → Params α))
    (Fin.elim0 : Fin 0 → B)] at k
  exact k

private theorem decision {A : Type (u+1)} [Nonempty A] {e : A → A → Prop}
    (H : modelsZF e) {P R : A} {D : A → Prop} (d : represented e P D) :
    Decided e P R D := by
  obtain ⟨a,ha⟩ := d
  let _ := Core.interpret e
  let t : Form (Option (Fin 3)) := Core.mem none (some 0) ⊔
    (Core.bex (some 1) (Core.eval (some (some 2)) none (some none) ⊓
      Core.mem none (some (some 0)))).not
  obtain ⟨b,hb⟩ := exactSubset e H t ![a,P,R] P |>.exists
  refine ⟨b,fun p => (hb p).trans (and_congr_right fun hp => ?_)⟩
  simp only [Core.satisfies,t,Formula.realize_sup,Formula.realize_not,Core.bex,
    existClause,Formula.realize_inf,memReal,realEval,Option.elim,not_exists,not_and]
  exact or_congr ((ha p).trans (and_iff_right hp)) (forall_congr' fun q =>
    imp_congr_right fun hq => imp_congr_right fun _ => not_congr ((ha q).trans (and_iff_right hq)))

theorem laws : Expected.laws.{u} := by
  intro A _ e H C hc P R ord α n v t b
  obtain ⟨_,_,h⟩ := hc
  obtain ⟨m,_,a⟩ := (h e H P R).2.2 ord
  let D : ClassCode A := ⟨0,⊤,Fin.elim0⟩
  have d : Core.classSet e D = Set.univ := by
    let _ := Core.interpret e
    ext; simp [Core.classSet,D,Core.satisfies]
  have s := forcingSets e H P R C D v t b
  rw [d] at s
  exact ⟨forcingLaws e P R ord C m a _ v t b,s.1,s.2.1,
    fun r => ⟨s.2.2 r,decision H (s.2.2 r),fun _ => Iff.rfl⟩⟩

variable {W : Set ZFSet.{u}} [Nonempty W] {P R : W} {o G : ZFSet.{u}}

private theorem internalGeneric (h : forcing W P.val R.val o) (gen : generic W P.val R.val G) :
    Core.Forcing.genericOver (rel W) P R {p | p.val ∈ G} := by
  have tr := (groundZF W h.1).1
  have l := inclLift tr
  have inside (p : ZFSet.{u}) (hp : p ∈ G) : p ∈ W := tr _ _ (gen.1.1 _ hp) P.property
  refine ⟨⟨fun p hp => gen.1.1 _ hp,?_,?_,?_⟩,?_⟩
  · obtain ⟨p,hp⟩ := gen.1.2.1
    exact ⟨⟨p,inside p hp⟩,hp⟩
  · intro p hp q hq k
    exact gen.1.2.2.1 _ hp _ hq ((Lift.graph l ..).mp k)
  · intro p hp q hq
    obtain ⟨r,hr,a,b⟩ := gen.1.2.2.2 _ hp _ hq
    exact ⟨⟨r,inside r hr⟩,hr,(Lift.graph l ..).mpr a,(Lift.graph l ..).mpr b⟩
  · intro D hd
    obtain ⟨p,hp,pd⟩ := gen.2 D.val D.property ⟨fun q hq =>
      hd.1 ⟨q,tr _ _ hq D.property⟩ hq,by
        intro q hq
        obtain ⟨r,hr,k⟩ := hd.2 ⟨q,tr _ _ hq P.property⟩ hq
        exact ⟨r.val,hr,(Lift.graph l ..).mp k⟩⟩
    exact ⟨⟨p,inside p hp⟩,hp,pd⟩

private theorem agree (h : ground W) (P x : W) :
    Names.isName (rel W) P x ↔ name P.val x.val := by
  obtain ⟨tr,H⟩ := groundZF W h
  obtain ⟨N,k⟩ := recognition.{u}
  have l := (k _ H).1
  exact (l.1 P x).symm.trans ((namesAgree (rel W) Subtype.val Subtype.val_injective
    (fun _ _ => Iff.rfl) (fun y z hz => ⟨⟨z,tr _ _ hz y.property⟩,rfl⟩) H N l).1 P x)

private def matchesValues {α : Type} (v : α → W) (w : α → extension W P.val G) :=
  ∀ i, name P.val (v i).val ∧ valuation G (v i).val (w i).val

private theorem treeTruth (h : forcing W P.val R.val o) (gen : generic W P.val R.val G)
    {C : Atomic.Codes} (hc : Programs.{u} C) {α : Type} {n : ℕ}
    (v : α → W) (w : α → extension W P.val G) (vw : matchesValues (P := P) v w)
    (t : Tree α n) (b : Fin n → W) (c : Fin n → extension W P.val G)
    (bc : matchesValues (P := P) b c) :
    ForcingSyntax.truth (rel (extension W P.val G)) w t c ↔
      ∃ p : W, p.val ∈ G ∧ F C (rel W) P R v t b p := by
  have H := (groundZF W h.1).2
  have ord := preorder W P R o h
  have g := internalGeneric (P := P) (R := R) h gen
  have d := g.1.2.2.2
  have m := g.1.1
  have law := fun {k} (s : Tree α k) (a : Fin k → W) => laws _ H C hc P R ord v s a
  have l := hc.choose_spec.choose_spec _ H P R
  have atom {k} (i j : α ⊕ Fin k) (a : Fin k → W) (z : Fin k → extension W P.val G)
      (az : matchesValues (P := P) a z) := by
    have u : matchesValues (P := P) (Sum.elim v a) (Sum.elim w z) := by
      rintro (x|x)
      · exact vw x
      · exact az x
    exact ForceAtomic.truth W P R o G h gen C l.2.1
      (Sum.elim v a i) (Sum.elim v a j) _ _ (u i).1 (u j).1 (u i).2 (u j).2
  induction t with
  | bot => exact ⟨False.elim,fun ⟨_,_,f⟩ => f⟩
  | equal i j => exact Subtype.ext_iff.trans (atom i j b c bc).2
  | member i j => exact (atom i j b c bc).1
  | neg t ih =>
    refine (not_congr (ih b c bc)).trans ⟨?_,?_⟩
    · intro no
      obtain ⟨p,hp,k⟩ := meet ord g (law t b).2.2.1
      exact ⟨p,hp,k.resolve_left fun f => no ⟨p,hp,f⟩⟩
    · rintro ⟨p,hp,k⟩ ⟨q,hq,f⟩
      obtain ⟨r,hr,rp,rq⟩ := d p hp q hq
      exact k r (m r hr) rp ((law t b).1.1 q r (m q hq) (m r hr) rq f)
  | conj t s it is =>
    refine (and_congr (it b c bc) (is b c bc)).trans ⟨?_,?_⟩
    · rintro ⟨⟨p,hp,f⟩,q,hq,k⟩
      obtain ⟨r,hr,rp,rq⟩ := d p hp q hq
      exact ⟨r,hr,(law t b).1.1 p r (m p hp) (m r hr) rp f,
        (law s b).1.1 q r (m q hq) (m r hr) rq k⟩
    · rintro ⟨p,hp,k⟩
      exact ⟨⟨p,hp,k.1⟩,p,hp,k.2⟩
  | ex t ih =>
    have step (x : W) (y : extension W P.val G) (nx : name P.val x.val)
        (vy : valuation G x.val y.val) :=
      ih (Fin.snoc b x) (Fin.snoc c y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using And.intro nx vy
        | cast i => simpa only [Fin.snoc_castSucc] using bc i)
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,nx,vy⟩ := y.property
      let a : W := ⟨x,hx⟩
      obtain ⟨p,hp,k⟩ := (step a y nx vy).mp hy
      exact ⟨p,hp,fun q hq qp => ⟨q,hq,ord.2.2.1 q hq,a,(agree h.1 P a).mpr nx,
        Set.mem_univ _,(law t (Fin.snoc b a)).1.1 p q (m p hp) hq qp k⟩⟩
    · rintro ⟨p,hp,k⟩
      obtain ⟨q,hq,e⟩ := meet ord g ((law (.ex t) b).2.2.2 t).2.1
      obtain ⟨r,hr,rp,rq⟩ := d p hp q hq
      obtain ⟨z,hz,zr,f⟩ := k r (m r hr) rp
      obtain ⟨x,hx,_,fx⟩ := e.resolve_right fun no =>
        no z hz (ord.2.2.2 z r q hz (m r hr) (m q hq) zr rq) f
      have nx := (agree h.1 P x).mp hx
      obtain ⟨y,vy,_⟩ := (API.nameLaws.2.2.2.2.1 G).1 x.val
      exact ⟨⟨y,x.val,x.property,nx,vy⟩,(step x ⟨y,x.val,x.property,nx,vy⟩ nx vy).mpr ⟨q,hq,fx⟩⟩

theorem truth : Expected.truth.{u} := by
  intro W _ P R o G h gen C hc α φ v w vw
  exact (parseCorrect _ φ w Fin.elim0).symm.trans
    (treeTruth (P := P) (R := R) h gen hc v w vw (parse φ) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))

private theorem pairEq {x y z : ZFSet.{u}} (h : kuratowski Vmem x y z) :
    z = ZFSet.pair x y := by
  obtain ⟨a,ha,b,hb,hz⟩ := h
  have ea : a = {x} := ZFSet.ext fun t => (ha t).trans (by simp)
  have eb : b = {x,y} := ZFSet.ext fun t => (hb t).trans (by simp)
  exact ZFSet.ext fun t => (hz t).trans (by simp [ea,eb,ZFSet.pair])

theorem cones : Expected.cones.{u} := by
  intro W P R o p h hp
  let _ : Nonempty W := ⟨⟨P,h.2.1⟩⟩
  obtain ⟨tr,H⟩ := groundZF W h.1
  have l := inclLift tr
  let a : W := ⟨P,h.2.1⟩
  let b : W := ⟨R,h.2.2.1⟩
  let i : W := ⟨p,tr _ _ hp a.property⟩
  let Q := cone P R p
  have qm : Q ∈ W := by
    obtain ⟨d,hd⟩ := cut H a (fun x => stronger R x.val p)
      (Core.eval (some 0) none (some 1)) ![b,i] (by
        intro x
        exact (realEval _ _ _ _).trans (Lift.graph l b x i))
    suffices d.val = Q by rw [← this]; exact d.property
    apply ZFSet.ext
    intro x
    rw [show Q = ZFSet.sep (fun q => stronger R q p) P from rfl,ZFSet.mem_sep]
    exact ⟨fun hx => (hd ⟨x,tr _ _ hx d.property⟩).mp hx,
      fun hx => (hd ⟨x,tr _ _ hx.1 a.property⟩).mpr hx⟩
  let S := restrictOrder R Q
  have sm : S ∈ W := by
    let q : W := ⟨Q,qm⟩
    obtain ⟨d,hd⟩ := cut H b (fun x => x.val ∈ ZFSet.prod Q Q)
      (productEntry (some 0) (some 0) none) ![q] (by
        intro x
        refine ((graphFormulas (rel W) (fun j : Option (Fin 1) => j.elim x ![q])
          (some 0) (some 0) none).2.2.2.1).trans ?_
        rw [ZFSet.mem_prod]
        constructor
        · rintro ⟨u,hu,v,hv,k⟩
          exact ⟨u.val,hu,v.val,hv,pairEq ((Lift.pair l ..).mp k)⟩
        · rintro ⟨u,hu,v,hv,e⟩
          refine ⟨⟨u,tr _ _ hu qm⟩,hu,⟨v,tr _ _ hv qm⟩,hv,(Lift.pair l ..).mpr ?_⟩
          change kuratowski Vmem u v x.val
          rw [e]
          exact ⟨{u},by simp [twoSet,Vmem],{u,v},by simp [twoSet,Vmem],
            by simp [twoSet,Vmem,ZFSet.pair]⟩)
    suffices d.val = S by rw [← this]; exact d.property
    apply ZFSet.ext
    intro x
    rw [show S = R ∩ ZFSet.prod Q Q from rfl,ZFSet.mem_inter]
    exact ⟨fun hx => (hd ⟨x,tr _ _ hx d.property⟩).mp hx,
      fun hx => (hd ⟨x,tr _ _ hx.1 b.property⟩).mpr hx⟩
  have pos := h.2.2.2.1
  have pq : p ∈ Q := ZFSet.mem_sep.mpr ⟨hp,pos.1.2.2.1 p hp⟩
  have sub : ∀ x ∈ Q, x ∈ P := fun _ hx => (ZFSet.mem_sep.mp hx).1
  have up {x y} : stronger S x y → stronger R x y := by
    rintro ⟨z,hz,k⟩
    exact ⟨z,(ZFSet.mem_inter.mp hz).1,k⟩
  have dn {x y} (hx : x ∈ Q) (hy : y ∈ Q) : stronger R x y → stronger S x y := by
    rintro ⟨z,hz,k⟩
    exact ⟨z,ZFSet.mem_inter.mpr ⟨hz,ZFSet.mem_prod.mpr ⟨x,hx,y,hy,pairEq k⟩⟩,k⟩
  refine ⟨h.1,qm,sm,⟨⟨⟨p,pq⟩,?_,fun x hx => dn hx hx (pos.1.2.2.1 x (sub x hx)),
    fun x y z hx hy hz a b => dn hx hz (pos.1.2.2.2 x y z (sub x hx) (sub y hy)
      (sub z hz) (up a) (up b))⟩,fun x y hx hy a b =>
      pos.2 x y (sub x hx) (sub y hy) (up a) (up b)⟩,pq,
    fun x hx => dn hx pq (ZFSet.mem_sep.mp hx).2⟩
  intro z hz
  obtain ⟨hr,hs⟩ := ZFSet.mem_inter.mp hz
  obtain ⟨x,_,y,_,k⟩ := pos.1.2.1 z hr
  rw [pairEq k,ZFSet.pair_mem_prod] at hs
  exact ⟨x,hs.1,y,hs.2,k⟩

open NameProof Core.ClassRec Core.Recursion
open private predCode predReal domain recurse pairReal unfoldName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

section Translation
variable {A : Type (u+1)} [Nonempty A] {E : A → A → Prop} {a : A}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
private def imageTest {β : Type} (x g f : β) : Form (Option β) :=
  let up : β → Option (Option (Option (Option (Option β)))) := fun i : β => some (some (some (some (some i))))
  Core.exist (Core.exist (Core.exist (Core.exist (Core.eval (up x) v3 v2 ⊓ Core.eval (up g) v3 v1 ⊓
    Core.eval (up f) v2 v0 ⊓ Core.pair v1 v0 v4))))

private def imageStep : Rule 1 := exactSet (imageTest v2 v1 (some (some (some 0)))) v0

private def Entry (E : A → A → Prop) (x g f z : A) :=
  ∃ i p j q, graphValue E x i p ∧ graphValue E g i j ∧
    graphValue E f p q ∧ kuratowski E j q z

private theorem stepReal (x g f y : A) :
    ruleValue E imageStep (fun _ => f) x g y ↔ ∀ z, E z y ↔ Entry E x g f z := by
  let _ := Core.interpret E
  simp only [ruleValue,Core.satisfies,imageStep,exactSet,imageTest,univClause,existClause,
    Formula.realize_iff,Formula.realize_inf,memReal,realEval,pairReal,Option.elim,Entry,and_assoc]

private theorem stepTotal (H : modelsZF E) (f x g : A) :
    ∃! y, ruleValue E imageStep (fun _ => f) x g y := by
  obtain ⟨a,ha,_⟩ := existsRange E H g
  obtain ⟨b,hb,_⟩ := existsRange E H f
  obtain ⟨d,hd,_⟩ := existsProduct E H a b
  obtain ⟨y,hy⟩ := cut H d (Entry E x g f) (imageTest 0 1 2) ![x,g,f] (by
    intro z
    let _ := Core.interpret E
    simp only [Core.satisfies,imageTest,existClause,Formula.realize_inf,realEval,pairReal,
      Option.elim,Entry,and_assoc]
    rfl)
  have k (z) : E z y ↔ Entry E x g f z := by
    refine (hy z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,p,j,q,_,u,v,w⟩ := h
    exact (hd z).mpr ⟨j,(ha j).mpr ⟨i,u⟩,q,(hb q).mpr ⟨p,v⟩,w⟩
  exact ⟨y,(stepReal ..).mpr k,fun t ht =>
    extSet H fun z => ((stepReal ..).mp ht z).trans (k z).symm⟩

private theorem child (H : modelsZF E) {x t s : A} (nx : Names.isName E a x)
    (k : graphValue E x t s) : Names.isName E a t ∧ E s a := by
  obtain ⟨z,hz,h⟩ := k
  obtain ⟨u,nu,p,hp,l⟩ := (unfoldName H a x).mp nx z hz
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ h l).mp rfl
  exact ⟨nu,hp⟩

private theorem translateRelation (H : modelsZF E) (f : A) :
    ∃ T : A → A, ∀ x z, E z (T x) ↔
      ∃ i p q, graphValue E x i p ∧ graphValue E f p q ∧ kuratowski E (T i) q z := by
  obtain ⟨c,hc⟩ := classRecursion.{u+1} ⊤ (predCode 1) imageStep
  have l := recurse (predCode 1) (Names.subname E) (fun _ => f) H (predReal _)
    (fun _ _ => Or.inr) (domain H) imageStep (stepTotal H f)
    (fun a b d => (hc E H (fun _ => f) a b d).1)
  let T := fun x => (l.1 x).exists.choose
  have ht (x) := (l.1 x).exists.choose_spec
  refine ⟨T,?_⟩
  intro x z
  obtain ⟨g,hg,k⟩ := l.2 x (T x) (ht x)
  rw [(stepReal ..).mp hg z]
  constructor
  · rintro ⟨i,p,j,q,u,v,w,r⟩
    have ej : j = T i := (l.1 i).unique ((k i j).mp v).2 (ht i)
    subst j
    exact ⟨i,p,q,u,w,r⟩
  · rintro ⟨i,p,q,u,w,r⟩
    exact ⟨i,p,T i,q,u,(k ..).mpr ⟨⟨p,u⟩,ht i⟩,w,r⟩

private theorem translate (H : modelsZF E) (π : A → A)
    (rep : ∃ f, ∀ p, E p a → ∀ q, graphValue E f p q ↔ q = π p) :
    ∃ T, Action E a π T := by
  obtain ⟨f,hf⟩ := rep
  obtain ⟨T,hT⟩ := translateRelation H f
  refine ⟨T,?_⟩
  intro x nx z
  rw [hT]
  constructor
  · rintro ⟨i,p,q,u,w,r⟩
    have eq := (hf p (child H nx u).2 q).mp w
    subst q
    exact ⟨i,p,u,r⟩
  · rintro ⟨i,p,u,r⟩
    exact ⟨i,p,π p,u,(hf p (child H nx u).2 _).mpr rfl,r⟩

private theorem inverseRep (H : modelsZF E) {π σ : A → A}
    (rep : ∃ f, ∀ p, E p a → ∀ q, graphValue E f p q ↔ q = π p)
    (m : ∀ p, E p a → E (σ p) a) (l : ∀ p, E p a → σ (π p) = p)
    (r : ∀ p, E p a → π (σ p) = p) :
    ∃ g, ∀ p, E p a → ∀ q, graphValue E g p q ↔ q = σ p := by
  obtain ⟨f,hf⟩ := rep
  let t : Rel 2 := Core.mem v0 (some (some 0)) ⊓ Core.eval (some (some 1)) v0 v1
  have k (p) (hp : E p a) (q) : instanceRel E t ![a,f] p q ↔ q = σ p := by
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,t,Formula.realize_inf,memReal,realEval,Option.elim]
    change E q a ∧ graphValue E f q p ↔ _
    constructor
    · rintro ⟨hq,h⟩
      rw [(hf q hq p).mp h,l q hq]
    · rintro rfl
      exact ⟨m p hp,(hf _ (m p hp) _).mpr (r p hp).symm⟩
  obtain ⟨g,⟨_,hg⟩,_⟩ := exactGraph E H t ![a,f] a (fun p hp =>
    ⟨σ p,(k p hp _).mpr rfl,fun q hq => (k p hp q).mp hq⟩)
  exact ⟨g,fun p hp q => (hg p q).trans ((and_iff_right hp).trans (k p hp q))⟩
end Translation

variable {π σ T U : W → W}
local notation "N" => Names.isName (rel W) P
local notation "E" => rel W
local notation "Gv" => Core.graphValue (rel W)

private theorem nameInduction (h : ground W) (D : W → Prop)
    (step : ∀ x, N x → (∀ t s, Gv x t s → D t) → D x) : ∀ x, N x → D x := by
  obtain ⟨tr,H⟩ := groundZF W h
  have wf := InvImage.wf (fun x : W => x.val.rank) wellFounded_lt
  intro x
  refine wf.induction (C := fun x => N x → D x) x ?_
  intro y ih ny
  exact step y ny fun t s k => ih t (Lift.smaller (inclLift tr) k) (child H ny k).1

private theorem moveGraph (H : modelsZF E) (act : Action E P π T) {x : W} (nx : N x)
    (u v : W) : Gv (T x) u v ↔ ∃ t s, Gv x t s ∧ T t = u ∧ π s = v := by
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨t,s,g,l⟩ := (act x nx z).mp hz
    exact ⟨t,s,g,(pairEquality E H _ _ _ _ _ _ l k).mp rfl⟩
  · rintro ⟨t,s,g,rfl,rfl⟩
    obtain ⟨z,k,_⟩ := pairExists E H (T t) (π s)
    exact ⟨z,(act x nx z).mpr ⟨t,s,g,k⟩,k⟩

private theorem mapNames (h : ground W) (act : Action E P π T)
    (m : ∀ p, E p P → E (π p) P) : ∀ x, N x → N (T x) := by
  have H := (groundZF W h).2
  apply nameInduction (P := P) h (fun x => N (T x))
  intro x nx ih
  apply (unfoldName H P (T x)).mpr
  intro z hz
  obtain ⟨t,s,g,k⟩ := (act x nx z).mp hz
  exact ⟨T t,ih t s g,π s,m s (child H nx g).2,k⟩

private theorem undo (h : ground W) (act : Action E P π T) (inv : Action E P σ U)
    (m : ∀ p, E p P → E (π p) P) (l : ∀ p, E p P → σ (π p) = p) :
    ∀ x, N x → U (T x) = x := by
  have H := (groundZF W h).2
  apply nameInduction (P := P) h (fun x => U (T x) = x)
  intro x nx ih
  apply extSet H
  intro z
  rw [inv _ (mapNames h act m x nx)]
  constructor
  · rintro ⟨u,v,k,g⟩
    obtain ⟨t,s,b,rfl,rfl⟩ := (moveGraph H act nx u v).mp k
    rw [ih t s b,l s (child H nx b).2] at g
    obtain ⟨w,hw,kw⟩ := b
    rwa [(pairExists E H t s).unique g kw]
  · intro hz
    obtain ⟨t,_,s,hs,k⟩ := (unfoldName H P x).mp nx z hz
    have b : Gv x t s := ⟨z,hz,k⟩
    refine ⟨T t,π s,(moveGraph H act nx ..).mpr ⟨t,s,b,rfl,rfl⟩,?_⟩
    rwa [ih t s b,l s hs]

private theorem fixed {i : W} (h : ground W) (hi : E i P)
    (act : Action E P π T) (fix : π i = i) :
    ∀ x y : W, checkName i.val x.val y.val → T y = y := by
  obtain ⟨tr,H⟩ := groundZF W h
  obtain ⟨D,k⟩ := recognition.{u}
  have l := (k _ H).1
  have abs := (namesAgree E Subtype.val Subtype.val_injective
    (fun _ _ => Iff.rfl) (fun y z hz => ⟨⟨z,tr _ _ hz y.property⟩,rfl⟩) H D l).2.1
  have eqn (x y : W) (hy : checkName i.val x.val y.val) :=
    (l.2.2.1 i).2 x y ((abs i x y).mpr hy)
  have aux : ∀ y, N y → ∀ x : W, checkName i.val x.val y.val → T y = y := by
    apply nameInduction (P := P) h
    intro y ny ih x hy
    apply extSet H
    intro z
    rw [act y ny]
    constructor
    · rintro ⟨t,s,⟨w,hw,g⟩,r⟩
      obtain ⟨u,_,v,hv,b⟩ := (eqn x y hy w).mp hw
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ b g).mp rfl
      rw [ih _ _ ⟨w,hw,g⟩ u ((abs ..).mp hv),fix] at r
      rwa [(pairExists E H _ _).unique r g]
    · intro hz
      obtain ⟨u,_,v,hv,b⟩ := (eqn x y hy z).mp hz
      refine ⟨v,i,⟨z,hz,b⟩,?_⟩
      rwa [ih v i ⟨z,hz,b⟩ u ((abs ..).mp hv),fix]
  intro x y hy
  exact aux y ((agree h P y).mpr ((API.nameLaws.1 ..).mp
    (evaluations.1 P.val i.val hi x.val y.val hy))) x hy

local notation "leR" => Core.Forcing.stronger (rel W) R
omit [Nonempty W] in
private theorem allMove (a : Automorphism E P R π) {D B : W → Prop}
    (k : ∀ q, E q P → (D (π q) ↔ B q)) :
    (∀ q, E q P → D q) ↔ ∀ q, E q P → B q := by
  refine ⟨fun f q hq => (k q hq).mp (f _ (a.1.mapsTo hq)),?_⟩
  intro f q hq
  obtain ⟨r,hr,rfl⟩ := a.1.surjOn hq
  exact (k r hr).mpr (f r hr)

omit [Nonempty W] in
private theorem denseMove (a : Automorphism E P R π) {D B : W → Prop}
    (k : ∀ q, E q P → (D (π q) ↔ B q)) (p : W) (hp : E p P) :
    Atomic.denseAt E P R D (π p) ↔ Atomic.denseAt E P R B p := by
  apply allMove a
  intro q hq
  refine imp_congr (a.2.1 q p hq hp) ⟨?_,?_⟩
  · rintro ⟨r,hr,t,f⟩
    obtain ⟨s,hs,rfl⟩ := a.1.surjOn hr
    exact ⟨s,hs,(a.2.1 s q hs hq).mp t,(k s hs).mp f⟩
  · rintro ⟨r,hr,t,f⟩
    exact ⟨π r,a.1.mapsTo hr,(a.2.1 r q hr hq).mpr t,(k r hr).mpr f⟩

section Atoms
open Core.Atomic
variable {C : Atomic.Codes}
private def Preserves (P R : W) (π T : W → W) (d : Test) (x y : W) :=
  ∀ p, E p P → (test E d P R (T x) (T y) (π p) ↔ test E d P R x y p)

private theorem memMove (H : modelsZF E) (a : Automorphism E P R π)
    (act : Action E P π T) (c : clauses E C P R) {x y : W} (ny : N y)
    (ih : ∀ t s, Gv y t s → Preserves P R π T C.equal x t) :
    Preserves P R π T C.member x y := by
  intro p hp
  rw [c.1,c.1]
  apply denseMove a _ p hp
  intro q hq
  constructor
  · rintro ⟨u,v,k,r,f⟩
    obtain ⟨t,s,b,rfl,rfl⟩ := (moveGraph H act ny u v).mp k
    exact ⟨t,s,b,(a.2.1 q s hq (child H ny b).2).mp r,(ih t s b q hq).mp f⟩
  · rintro ⟨t,s,b,r,f⟩
    exact ⟨T t,π s,(moveGraph H act ny ..).mpr ⟨t,s,b,rfl,rfl⟩,
      (a.2.1 q s hq (child H ny b).2).mpr r,(ih t s b q hq).mpr f⟩

private theorem subMove (H : modelsZF E) (a : Automorphism E P R π)
    (act : Action E P π T) (c : clauses E C P R) {x y : W} (nx : N x) (ny : N y)
    (ih : ∀ t s, Gv x t s → ∀ u v, Gv y u v → Preserves P R π T C.equal t u) :
    Preserves P R π T C.inclusion x y := by
  intro p hp
  rw [c.2.1,c.2.1]
  have step (t s : W) (b : Gv x t s) := memMove H a act c ny (ih t s b)
  constructor
  · intro h t s b q hq qp qs
    exact (step t s b q hq).mp (h (T t) (π s) ((moveGraph H act nx ..).mpr
      ⟨t,s,b,rfl,rfl⟩) (π q) (a.1.mapsTo hq) ((a.2.1 q p hq hp).mpr qp)
      ((a.2.1 q s hq (child H nx b).2).mpr qs))
  · intro h u v k
    obtain ⟨t,s,b,rfl,rfl⟩ := (moveGraph H act nx u v).mp k
    apply (allMove a (D := fun q => leR q (π p) → leR q (π s) → test E C.member P R (T t) (T y) q) (B := fun q => leR q p → leR q s → test E C.member P R t y q)
      (fun q hq => imp_congr (a.2.1 q p hq hp) (imp_congr
        (a.2.1 q s hq (child H nx b).2) (step t s b q hq)))).mpr
    exact h t s b

private theorem eqMove (h : ground W) (a : Automorphism E P R π)
    (act : Action E P π T) (c : clauses E C P R) :
    ∀ x, N x → ∀ y, N y → Preserves P R π T C.equal x y := by
  have H := (groundZF W h).2
  apply nameInduction (P := P) h
  intro x nx ih y ny p hp
  have aux (t s) (b : Gv x t s) (u v) (d : Gv y u v) :=
    ih t s b u (child H ny d).1
  rw [c.2.2 _ _ _ (a.1.mapsTo hp),c.2.2 _ _ _ hp]
  refine and_congr (subMove H a act c nx ny aux p hp) (subMove H a act c ny nx ?_ p hp)
  intro u v d t s b q hq
  have k := aux t s b u v d q hq
  rw [c.2.2 _ _ _ (a.1.mapsTo hq),c.2.2 _ _ _ hq] at k ⊢
  exact and_comm.trans (k.trans and_comm)
end Atoms

private theorem treeMove (h : ground W) (a : Automorphism E P R π)
    (act : Action E P π T) (bij : Set.BijOn T {x | N x} {x | N x})
    {C : Atomic.Codes} (c : Atomic.clauses E C P R)
    {α : Type} {n : ℕ} (v : α → W) (nv : ∀ i, N (v i)) (t : Tree α n)
    (b : Fin n → W) (nb : ∀ i, N (b i)) (p : W) (hp : E p P) :
    F C E P R (T ∘ v) t (T ∘ b) (π p) ↔ F C E P R v t b p := by
  have H := (groundZF W h).2
  have eq := eqMove h a act c
  have nm {k} (z : Fin k → W) (nz : ∀ i, N (z i)) : ∀ i, N (Sum.elim v z i) := by
    rintro (i|i)
    · exact nv i
    · exact nz i
  have comp {k} (z : Fin k → W) (i) :
      Sum.elim (T ∘ v) (T ∘ z) i = T (Sum.elim v z i) := by cases i <;> rfl
  unfold F
  induction t generalizing p with
  | bot => exact Iff.rfl
  | equal i j =>
    rw [forces,forces,comp,comp]
    exact eq _ (nm b nb i) _ (nm b nb j) p hp
  | member i j =>
    rw [forces,forces,comp,comp]
    exact memMove H a act c (nm b nb j)
      (fun t _ b' => eq _ (nm b nb i) t (child H (nm b nb j) b').1) p hp
  | neg t ih =>
    rw [forces,forces]
    apply allMove a
    intro q hq
    exact imp_congr (a.2.1 q p hq hp) (not_congr (ih b nb q hq))
  | conj t s it is => exact and_congr (it b nb p hp) (is b nb p hp)
  | ex t ih =>
    rw [forces,forces]
    apply denseMove a _ p hp
    intro q hq
    have step (x : W) (nx : N x) := by
      have n : ∀ i, N ((Fin.snoc b x : Fin (_+1) → W) i) := by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using nx
        | cast j => simpa only [Fin.snoc_castSucc] using nb j
      have e : T ∘ Fin.snoc b x = Fin.snoc (T ∘ b) (T x) := by
        funext i
        cases i using Fin.lastCases <;> simp
      have k := ih (Fin.snoc b x) n q hq
      rw [e] at k
      exact k
    constructor
    · rintro ⟨y,ny,_,f⟩
      obtain ⟨x,nx,rfl⟩ := bij.surjOn ny
      exact ⟨x,nx,Set.mem_univ _,(step x nx).mp f⟩
    · rintro ⟨x,nx,_,f⟩
      exact ⟨T x,bij.mapsTo nx,Set.mem_univ _,(step x nx).mpr f⟩

theorem symmetry : Expected.symmetry.{u} := by
  intro W _ P R o h π a
  obtain ⟨tr,H⟩ := groundZF W h.1
  obtain ⟨T,act⟩ := translate H π a.2.2
  let σ := Function.invFunOn π {p | rel W p P}
  have l : ∀ p, rel W p P → σ (π p) = p := fun _ hp => a.1.invOn_invFunOn.1 hp
  have r : ∀ p, rel W p P → π (σ p) = p := fun _ hp => a.1.invOn_invFunOn.2 hp
  have m : ∀ p, rel W p P → rel W (π p) P := fun _ hp => a.1.mapsTo hp
  have n : ∀ p, rel W p P → rel W (σ p) P :=
    fun _ hp => Function.invFunOn_mem (a.1.surjOn hp)
  obtain ⟨U,inv⟩ := translate H σ (inverseRep H a.2.2 n l r)
  have j := undo h.1 act inv m l
  have k := undo h.1 inv act n r
  have bij : Set.BijOn T {x | Names.isName (rel W) P x} {x | Names.isName (rel W) P x} := by
    refine ⟨fun x hx => mapNames h.1 act m x hx,?_,fun y hy =>
      ⟨U y,mapNames h.1 inv n y hy,k y hy⟩⟩
    intro x hx y hy e
    exact (j x hx).symm.trans ((congrArg U e).trans (j y hy))
  have top := h.2.2.2.2
  have ho : rel W o P := top.1
  have fix : π o = o := by
    have t := (a.2.1 (σ o) o (n o ho) ho).mpr
      ((Lift.graph (inclLift tr) ..).mpr (top.2 _ (n o ho)))
    rw [r o ho] at t
    apply Subtype.ext
    exact h.2.2.2.1.2 _ _ (m o ho) ho (top.2 _ (m o ho)) ((Lift.graph (inclLift tr) ..).mp t)
  refine ⟨T,act,bij,fixed h.1 ho act fix,?_⟩
  intro C hc α φ v nv p hp
  have c := (hc.choose_spec.choose_spec _ H P R).2.1
  have t := treeMove h.1 a act bij c v nv (parse φ) Fin.elim0 (fun i => Fin.elim0 i) p hp
  rwa [Subsingleton.elim (T ∘ (Fin.elim0 : Fin 0 → W)) (Fin.elim0 : Fin 0 → W)] at t

private theorem restrictGeneric (h : forcing W P.val R.val o) (g : generic W P.val R.val G)
    {p : W} (pg : p.val ∈ G) :
    let Q := cone P.val R.val p.val
    generic W Q (restrictOrder R.val Q) (restrictFilter G Q) := by
  obtain ⟨tr,H⟩ := groundZF W h.1
  have l := inclLift tr
  have ord := h.2.2.2.1.1
  let Q := cone P.val R.val p.val
  let S := restrictOrder R.val Q
  have pp := g.1.1 _ pg
  have pq : p.val ∈ Q := ZFSet.mem_sep.mpr ⟨pp,ord.2.2.1 _ pp⟩
  have up {x y} : stronger S x y → stronger R.val x y := by
    rintro ⟨z,hz,k⟩
    exact ⟨z,(ZFSet.mem_inter.mp hz).1,k⟩
  have dn {x y} (hx : x ∈ Q) (hy : y ∈ Q) : stronger R.val x y → stronger S x y := by
    rintro ⟨z,hz,k⟩
    exact ⟨z,ZFSet.mem_inter.mpr ⟨hz,ZFSet.mem_prod.mpr ⟨x,hx,y,hy,pairEq k⟩⟩,k⟩
  refine ⟨⟨fun x hx => (ZFSet.mem_inter.mp hx).2,
    ⟨p.val,ZFSet.mem_inter.mpr ⟨pg,pq⟩⟩,?_,?_⟩,?_⟩
  · intro x hx y hy xy
    exact ZFSet.mem_inter.mpr ⟨g.1.2.2.1 _ (ZFSet.mem_inter.mp hx).1 _
      (ZFSet.mem_sep.mp hy).1 (up xy),hy⟩
  · intro x hx y hy
    obtain ⟨xg,xq⟩ := ZFSet.mem_inter.mp hx
    obtain ⟨yg,yq⟩ := ZFSet.mem_inter.mp hy
    obtain ⟨z,zg,zx,zy⟩ := g.1.2.2.2 _ xg _ yg
    have zq : z ∈ Q := ZFSet.mem_sep.mpr ⟨g.1.1 _ zg,ord.2.2.2 z x _ (g.1.1 _ zg)
      (g.1.1 _ xg) pp zx (ZFSet.mem_sep.mp xq).2⟩
    exact ⟨z,ZFSet.mem_inter.mpr ⟨zg,zq⟩,dn zq xq zx,dn zq yq zy⟩
  · intro D dw hd
    have rep : represented E P (fun x => x.val ∈ D) :=
      ⟨⟨D,dw⟩,fun x => ⟨fun hx => ⟨(ZFSet.mem_sep.mp (hd.1 _ hx)).1,hx⟩,And.right⟩⟩
    obtain ⟨x,xg,k⟩ := meet (preorder W P R o h)
      (internalGeneric (P := P) (R := R) h g) (decision H rep)
    suffices xd : x.val ∈ D from ⟨x.val,ZFSet.mem_inter.mpr ⟨xg,hd.1 _ xd⟩,xd⟩
    apply k.resolve_right
    intro no
    obtain ⟨z,zg,zx,zp⟩ := g.1.2.2.2 _ xg _ pg
    obtain ⟨y,yd,yz⟩ := hd.2 z (ZFSet.mem_sep.mpr ⟨g.1.1 _ zg,zp⟩)
    have yp := (ZFSet.mem_sep.mp (hd.1 _ yd)).1
    exact no ⟨y,tr _ _ yd dw⟩ yp ((Lift.graph l ..).mpr
      (ord.2.2.2 y z _ yp (g.1.1 _ zg) (g.1.1 _ xg) (up yz) zx)) yd

-- Replace a condition by all its strengthenings in the target carrier.
private theorem extensionSubset (h : ground W) (A B R : W) (I J : ZFSet.{u})
    (compat : ∀ p : W, E p A → (p.val ∈ I ↔
      ∃ q : W, E q B ∧ Gv R q p ∧ q.val ∈ J)) :
    extension W A.val I ⊆ extension W B.val J := by
  obtain ⟨tr,H⟩ := groundZF W h
  have l := inclLift tr
  obtain ⟨d,hd,_⟩ := existsProduct E H A B
  obtain ⟨f,hf⟩ := cut H d (fun z => ∃ p q, kuratowski E p q z ∧ Gv R q p)
    (Core.exist (Core.exist (Core.pair (some none) none (some (some none)) ⊓
      Core.eval (some (some (some 0))) none (some none)))) ![R] (by
        intro z
        let _ := Core.interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,realEval,Option.elim]
        rfl)
  have graph (p q : W) : Gv f p q ↔ E p A ∧ E q B ∧ Gv R q p := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨zd,i,j,r,g⟩ := (hf z).mp hz
      obtain ⟨u,hu,v,hv,b⟩ := (hd z).mp zd
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k r).mp rfl
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k b).mp rfl
      exact ⟨hu,hv,g⟩
    · rintro ⟨hp,hq,g⟩
      obtain ⟨z,k,_⟩ := pairExists E H p q
      exact ⟨z,(hf z).mpr ⟨(hd z).mpr ⟨p,hp,q,hq,k⟩,p,q,k,g⟩,k⟩
  obtain ⟨T,ht⟩ := translateRelation H f
  have val (K : ZFSet.{u}) := API.nameLaws.2.2.2.2.1 K
  have aux : ∀ x : W, Names.isName E A x → Names.isName E B (T x) ∧
      ∀ y, valuation I x.val y → valuation J (T x).val y := by
    apply nameInduction (P := A) h
    intro x nx ih
    constructor
    · apply (unfoldName H B (T x)).mpr
      intro z hz
      obtain ⟨i,p,q,k,g,r⟩ := (ht x z).mp hz
      exact ⟨T i,(ih i p k).1,q,((graph p q).mp g).2.1,r⟩
    intro y hy
    obtain ⟨y',hy',_⟩ := (val J).1 (T x).val
    suffices y = y' by rwa [this]
    apply ZFSet.ext
    intro z
    change Vmem z y ↔ Vmem z y'
    rw [(val I).2 _ _ hy z,(val J).2 _ _ hy' z]
    constructor
    · rintro ⟨i,⟨p,hp,k⟩,v⟩
      obtain ⟨i,p,rfl,rfl,b⟩ := Lift.graphDown l (z := x) k
      have pa := (child H nx b).2
      obtain ⟨q,hq,g,qj⟩ := (compat p pa).mp hp
      obtain ⟨w,r,_⟩ := pairExists E H (T i) q
      exact ⟨(T i).val,⟨q.val,qj,(Lift.graph l ..).mp
        ⟨w,(ht x w).mpr ⟨i,p,q,b,(graph ..).mpr ⟨pa,hq,g⟩,r⟩,r⟩⟩,(ih i p b).2 z v⟩
    · rintro ⟨u,⟨q,hq,k⟩,v⟩
      obtain ⟨u,q,rfl,rfl,w,hw,r⟩ := Lift.graphDown l (z := T x) k
      obtain ⟨i,p,s,b,g,t⟩ := (ht x w).mp hw
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ t r).mp rfl
      obtain ⟨pa,qb,e⟩ := (graph ..).mp g
      obtain ⟨z',v',_⟩ := (val I).1 i.val
      have eq := ((val J).1 (T i).val).unique v ((ih i p b).2 z' v')
      exact ⟨i.val,⟨p.val,(compat p pa).mpr ⟨s,qb,e,hq⟩,(Lift.graph l ..).mp b⟩,eq.symm ▸ v'⟩
  rintro y ⟨x,hx,nx,v⟩
  have a := aux ⟨x,hx⟩ ((agree h A _).mpr nx)
  exact ⟨_,(T ⟨x,hx⟩).property,(agree h B _).mp a.1,a.2 y v⟩

theorem coneGeneric : Expected.coneGeneric.{u} := by
  intro W P R o G p h g pg
  let _ : Nonempty W := ⟨⟨P,h.2.1⟩⟩
  have tr := (groundZF W h.1).1
  have l := inclLift tr
  have pp := g.1.1 _ pg
  have ord := h.2.2.2.1.1
  let a : W := ⟨P,h.2.1⟩
  let b : W := ⟨cone P R p,(cones W P R o p h pp).2.1⟩
  let r : W := ⟨R,h.2.2.1⟩
  let i : W := ⟨p,tr _ _ pp a.property⟩
  refine ⟨restrictGeneric (P := a) (R := r) (p := i) h g pg,Set.Subset.antisymm
    (extensionSubset h.1 b a r _ _ ?_) (extensionSubset h.1 a b r _ _ ?_)⟩
  · intro x hx
    change x.val ∈ ZFSet.sep (fun q => stronger R q p) P at hx
    have xp := (ZFSet.mem_sep.mp hx).1
    constructor
    · intro xg
      exact ⟨x,xp,(Lift.graph l ..).mpr (ord.2.2.1 _ xp),(ZFSet.mem_inter.mp xg).1⟩
    · rintro ⟨q,_,k,qg⟩
      exact ZFSet.mem_inter.mpr ⟨g.1.2.2.1 _ qg _ xp ((Lift.graph l ..).mp k),hx⟩
  · intro x hx
    constructor
    · intro xg
      obtain ⟨q,qg,qx,qp⟩ := g.1.2.2.2 _ xg _ pg
      have qb : q ∈ ZFSet.sep (fun t => stronger R t p) P := ZFSet.mem_sep.mpr ⟨g.1.1 _ qg,qp⟩
      exact ⟨⟨q,tr _ _ qb b.property⟩,qb,(Lift.graph l ..).mpr qx,ZFSet.mem_inter.mpr ⟨qg,qb⟩⟩
    · rintro ⟨q,_,k,qg⟩
      exact g.1.2.2.1 _ (ZFSet.mem_inter.mp qg).1 _ hx ((Lift.graph l ..).mp k)

end PC2D1.FND06.ForceTruth
