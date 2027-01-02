import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHullClosure

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega
universe u
namespace PC2D1.FND06.DescentHullClosure
open InternalIteration InternalCuts InternalDescentDiagram DescentHullSizes
variable {M : Type u} {e : M → M → Prop} {S R o F : M}

def Intersections (e : M → M → Prop) (S : M) :=
  ∀ A B, e A S → e B S → ∃ C, e C S ∧ ∀ x, e x C ↔ e x A ∧ e x B

theorem intersectionsOfSeparation (tr : Core.transSet e S)
    (sep : ∀ n (p : Form (Option (Fin n))) (d : M) (v : Fin n → {x // e x S}), e d S →
      ∃ r, e r S ∧ ∀ z, e z r ↔ e z d ∧
        ∃ h : e z S, Core.truth (fun x y : {x // e x S} => e x.val y.val)
          p (fun i => i.elim ⟨z,h⟩ v)) : Intersections e S := by
  intro A B ha hb
  obtain ⟨C,hC,law⟩ := sep 1 (Core.mem none (some 0)) A (fun _ => ⟨B,hb⟩) ha
  refine ⟨C,hC,fun x => (law x).trans ?_⟩
  let _ := Core.interpret (fun x y : {x // e x S} => e x.val y.val)
  simp only [Core.truth,Option.elim]
  exact ⟨fun h => ⟨h.1,h.2.choose_spec⟩, fun h => ⟨h.1,tr A ha x h.1,h.2⟩⟩

private theorem pairBound {A B C x y z : M} (tr : Core.transSet e S)
    (b : ∀ t, e t B ↔ e t S ∧ setIncl e t A)
    (c : ∀ t, e t C ↔ e t S ∧ setIncl e t B)
    (hx : e x A) (hy : e y A) (hz : e z S) (p : kuratowski e x y z) : e z C := by
  obtain ⟨s,hs,t,ht,h⟩ := p
  refine (c z).mpr ⟨hz,?_⟩
  intro w hw
  refine (b w).mpr ⟨tr z hz w hw,?_⟩
  rcases (h w).mp hw with rfl | rfl
  · intro a ha
    rcases (hs a).mp ha with rfl | rfl <;> exact hx
  · intro a ha
    rcases (ht a).mp ha with rfl | rfl
    · exact hx
    · exact hy

/-- Trim arbitrary extra entries before working over the tower on R. -/
theorem trimOperation (tr : Core.transSet e S) (lt : LocalTheory e S)
    (inter : Intersections e S) (rs : e R S) (rt : Core.transSet e R)
    (os : setIncl e o R) (cl : Closed e o R) (op : Operation e o S R F) :
    ∃ D G, e D S ∧ Tower e (fun x => e x S) 4 R D ∧ setIncl e G D ∧
      Operation e o S R G ∧ setIncl e G F ∧ ∀ H, setIncl e H R → Stable e o G H → Stable e o F H := by
  obtain ⟨A,as',a⟩ := lt.1.2 R rs
  obtain ⟨B,bs,b⟩ := lt.1.2 A as'
  obtain ⟨C,cs,c⟩ := lt.1.2 B bs
  obtain ⟨D,ds,d⟩ := lt.1.2 C cs
  obtain ⟨G,gs,g⟩ := inter F D op.1 ds
  have up : ∀ x, e x R → e x A := fun x h => (a x).mpr ⟨tr R rs x h,rt x h⟩
  have down : ∀ i f y, Pair e G i f y → Pair e F i f y := by
    rintro i f y ⟨t,p,z,hz,q⟩
    exact ⟨t,p,z,((g z).mp hz).1,q⟩
  have keep : ∀ i f y, e i o → Into e f o R → Pair e F i f y → Pair e G i f y := by
    intro i f y hi hf py
    obtain ⟨v,_,hv,uniq⟩ := op.2 i f hi hf
    have yr : e y R := (uniq y py).symm ▸ hv
    obtain ⟨t,p,z,hz,q⟩ := py
    have zs := tr F op.1 z hz
    have qq := q
    obtain ⟨s,hs,_,_,w⟩ := q
    have ts := tr s (tr z zs s ((w s).mpr (.inl rfl))) t ((hs t).mpr (.inl rfl))
    have tb := pairBound tr a b (os i hi) (cl f hf) ts p
    have yb := (b y).mpr ⟨tr R rs y yr,fun x hx => up x (rt y yr x hx)⟩
    exact ⟨t,p,z,(g z).mpr ⟨hz,pairBound tr c d tb yb zs qq⟩,qq⟩
  refine ⟨D,G,ds,⟨C,cs,⟨B,bs,⟨A,as',⟨R,rs,rfl,a⟩,b⟩,c⟩,d⟩,
    fun z h => ((g z).mp h).2,⟨gs,?_⟩,fun z h => ((g z).mp h).1,?_⟩
  · intro i f hi hf
    obtain ⟨y,py,hy,u⟩ := op.2 i f hi hf
    exact ⟨y,keep i f y hi hf py,hy,fun z p => u z (down i f z p)⟩
  · intro H sub stable i f y hi hf p
    exact stable i f y hi hf (keep i f y hi ⟨hf.1,fun j x h => sub x (hf.2 j x h)⟩ p)

open FirstOrder.Language Core.Absolute

variable [Nonempty M]
private abbrev carrier (e : M → M → Prop) (B : M) : Set M := {x | e x B}
local notation "dom" B:max => carrier e B

theorem powerSeparation (Z : modelsZF e) {A B : M}
    (power : ∀ x, e x B ↔ True ∧ setIncl e x A)
    [Nonempty ↥(dom B)] {n} (p : Form (Option (Fin n))) :
    Core.satisfies (sub e (dom B)) (Core.separation p) default := by
  apply (separationSemantics _ p).mpr
  intro a v
  let q := Core.translate (Core.mem none (some none)) some p
  let P := fun x => Core.truth e q
    (fun i => i.elim B (fun j => j.elim x (Subtype.val ∘ v)))
  have d : Reflection.D e (fun s : Unit → M => P (s ())) := by
    refine ⟨_,inferInstanceAs (Finite (Option (Option (Fin n)))),q,
      fun i => i.elim (.inr B) (fun j => j.elim (.inl ()) (fun k => .inr (v k).val)),?_⟩
    intro s
    unfold P Core.truth JointFoundations.FND02.satisfies Core.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|i) <;> rfl
  obtain ⟨k,r,w,law⟩ := Reflection.one (P := P) d
  obtain ⟨b,hb,_⟩ := exactSubset e Z r w a.val
  have bB := (power b).mpr ⟨trivial,fun t h =>
    ((power _).mp a.property).2 t ((hb t).mp h).1⟩
  refine ⟨⟨b,bB⟩,fun t => (hb t.val).trans (and_congr_right' ((law _).trans ?_))⟩
  refine Iff.trans ?_ (setInterpretation e B p (fun i => i.elim t v)).symm
  unfold P q Core.truth
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|i) <;> rfl

theorem towerSeparation (Z : modelsZF e) (lt : LocalTheory e S)
    {n : ℕ} {B : M} (rs : e R S) (bs : e B S)
    (tw : Tower e (fun x => e x S) (n+1) R B) (rb : e R B)
    [Nonempty ↥(dom B)] {k} (p : Form (Option (Fin k))) :
    Core.satisfies (sub e (dom B)) (Core.separation p) default := by
  let θ : TupleForm 1 := Formula.relabel Empty.elim (Core.separation p)
  have spec (A T : M) (h : e A T) [Nonempty ↥(dom T)] :
      Core.truth (sub e (dom T)) θ (fun _ => ⟨A,h⟩) ↔
      Core.satisfies (sub e (dom T)) (Core.separation p) default := by
    let _ := Core.interpret (sub e (dom T))
    unfold θ Core.truth Core.satisfies
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    exact Subsingleton.elim _ _
  apply (spec R B rb).mp
  refine lt.2 (n+1) θ ?_ R B rs bs tw rb
  rintro A T _ _ ⟨C,_,_,pw⟩ h
  let : Nonempty ↥(dom T) := ⟨⟨A,h⟩⟩
  exact (spec A T h).mpr (powerSeparation Z pw p)
open Codes Codes.Grid

section Syntax
variable {α : Type}
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)

private def intoForm (f d a : α) : Form α :=
  Core.functionGraph f d ⊓ Core.univ (Core.univ
    ((Core.eval (↑₂ f) v1 v0).imp (Core.mem v0 (↑₂ a))))

private def operationForm (p i f y : α) : Form α :=
  Core.exist (Core.pair (↑₁ i) (↑₁ f) v0 ⊓ Core.eval (↑₁ p) v0 (↑₁ y))

private theorem memSat (v : α → M) (i j : α) :
    Core.satisfies e (Core.mem i j) v ↔ e (v i) (v j) := Iff.rfl

private theorem graphSat (v : α → M) (f d : α) :
    Core.satisfies e (Core.functionGraph f d) v ↔ graphOn e (v f) (v d) :=
  (graphFormulas e v f d d).2.2.1

private theorem intoSat (v : α → M) (f d a : α) :
    Core.satisfies e (intoForm f d a) v ↔ Into e (v f) (v d) (v a) := by
  simp only [intoForm,sat_inf,sat_all,sat_imp,sat_eval,graphSat,memSat,Option.elim,Into]

private theorem operationSat (v : α → M) (p i f y : α) :
    Core.satisfies e (operationForm p i f y) v ↔ Pair e (v p) (v i) (v f) (v y) := by
  simp only [operationForm,sat_ex,sat_inf,sat_pair,sat_eval,Option.elim,Pair]

private def rulesForm (o X φ u h F J : α) : Form α :=
  Core.univ ((Core.mem v0 (↑₁ X)).imp (Core.mem v0 (↑₁ J))) ⊓
  (Core.mem φ J ⊓ (Core.mem u J ⊓ (Core.mem h J ⊓
  (Core.univ ((intoForm v0 (↑₁ o) (↑₁ J)).imp (Core.mem v0 (↑₁ J))) ⊓
   Core.univ (Core.univ (Core.univ
     ((Core.mem v2 (↑₃ o)).imp ((intoForm v1 (↑₃ o) (↑₃ J)).imp
       ((operationForm (↑₃ F) v2 v1 v0).imp (Core.mem v0 (↑₃ J)))))))))))

def Rules (e : M → M → Prop) (o X φ u h F J : M) :=
  setIncl e X J ∧ e φ J ∧ e u J ∧ e h J ∧ Closed e o J ∧ Stable e o F J

private theorem rulesSat (v : α → M) (o X φ u h F J : α) :
    Core.satisfies e (rulesForm o X φ u h F J) v ↔
    Rules e (v o) (v X) (v φ) (v u) (v h) (v F) (v J) := by
  simp only [rulesForm,sat_inf,sat_all,sat_imp,memSat,intoSat,operationSat,Option.elim,
    Rules,setIncl,Closed,Stable]

private def hullForm : Form (Option (Fin 6)) :=
  Core.univ ((rulesForm (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) (↑₂ 4) (↑₂ 5) v0).imp
    (Core.mem v1 v0))

theorem intersectionHull (o X φ u h F R : M)
    (sep : Core.satisfies e (Core.separation hullForm) default) :
    ∃ H, ∀ x, e x H ↔ e x R ∧ ∀ J, Rules e o X φ u h F J → e x J := by
  obtain ⟨H,law⟩ := (separationSemantics e hullForm).mp sep R ![o,X,φ,u,h,F]
  refine ⟨H,fun x => (law x).trans (and_congr_right' ?_)⟩
  unfold JointFoundations.FND02.satisfies
  simp only [hullForm,sat_all,sat_imp,rulesSat,memSat,Option.elim]
  rfl
end Syntax

section Transport
omit [Nonempty M]
variable {T : Set M} (d : Down e T)
include d

theorem intoAbsolute (f o A : T) :
    Into (sub e T) f o A ↔ Into e f.val o.val A.val := by
  refine and_congr (graphIff d f o) ⟨?_,?_⟩
  · intro h i x hx
    obtain ⟨hi,ht⟩ := valueMem d (f := f) hx
    exact h ⟨i,hi⟩ ⟨x,ht⟩ ((valueIff d _ _ _).mpr hx)
  · exact fun h i x hx => h _ _ ((valueIff d _ _ _).mp hx)

theorem pairAbsolute (p i f y : T) :
    Pair (sub e T) p i f y ↔ Pair e p.val i.val f.val y.val := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨_,pairUp d ht,(valueIff d _ _ _).mp h⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨⟨t,(valueMem d (f := p) h).1⟩,pairDown d ht,(valueIff d _ _ _).mpr h⟩

theorem rulesDown (o X φ u h F J : T)
    (r : Rules e o.val X.val φ.val u.val h.val F.val J.val) :
    Rules (sub e T) o X φ u h F J := by
  obtain ⟨a,b,c,g,l,s⟩ := r
  exact ⟨fun x => a x.val,b,c,g,fun f hf => l _ ((intoAbsolute d f o J).mp hf),
    fun i f y hi hf p => s _ _ _ hi ((intoAbsolute d f o J).mp hf)
      ((pairAbsolute d F i f y).mp p)⟩

theorem liftIntersection (o X φ u h F R H : T)
    (xr : setIncl e X.val R.val) (pr : e φ.val R.val) (ur : e u.val R.val)
    (hr : e h.val R.val) (cl : Closed e o.val R.val) (st : Stable e o.val F.val R.val)
    (law : ∀ x : T, sub e T x H ↔ sub e T x R ∧
      ∀ J, Rules (sub e T) o X φ u h F J → sub e T x J) :
    setIncl e H.val R.val ∧ Rules e o.val X.val φ.val u.val h.val F.val H.val ∧
      ∀ J : T, Rules e o.val X.val φ.val u.val h.val F.val J.val → setIncl e H.val J.val := by
  have le : setIncl e H.val R.val := fun x hx =>
    ((law ⟨x,d _ _ hx H.property⟩).mp hx).1
  have inc (J : T) (r : Rules (sub e T) o X φ u h F J) : setIncl e H.val J.val :=
    fun x hx => ((law ⟨x,d _ _ hx H.property⟩).mp hx).2 J r
  have up (A : T) (ha : setIncl e H.val A.val) {f} (hf : Into e f o.val H.val) :
      Into e f o.val A.val := ⟨hf.1,fun i x h => ha x (hf.2 i x h)⟩
  refine ⟨le,⟨?_,(law φ).mpr ⟨pr,fun _ r => r.2.1⟩,
    (law u).mpr ⟨ur,fun _ r => r.2.2.1⟩,(law h).mpr ⟨hr,fun _ r => r.2.2.2.1⟩,
    ?_,?_⟩,fun J r => inc J (rulesDown d _ _ _ _ _ _ _ r)⟩
  · intro x hx
    let t : T := ⟨x,d _ _ hx X.property⟩
    exact (law t).mpr ⟨xr x hx,fun _ r => r.1 t hx⟩
  · intro f hf
    have fr := cl f (up R le hf)
    let t : T := ⟨f,d _ _ fr R.property⟩
    exact (law t).mpr ⟨fr,fun J r => r.2.2.2.2.1 t
      ((intoAbsolute d t o J).mpr (up J (inc J r) hf))⟩
  · intro i f y hi hf p
    have yr := st i f y hi (up R le hf) p
    let b : T := ⟨i,d _ _ hi o.property⟩
    let t : T := ⟨f,d _ _ (cl f (up R le hf)) R.property⟩
    let w : T := ⟨y,d _ _ yr R.property⟩
    exact (law w).mpr ⟨yr,fun J r => r.2.2.2.2.2 b t w hi
      ((intoAbsolute d t o J).mpr (up J (inc J r) hf))
      ((pairAbsolute d F b t w).mpr p)⟩
end Transport

omit [Nonempty M] in
theorem towerBounds (tr : Core.transSet e S) (rt : Core.transSet e R)
    {n : ℕ} {D : M} (tw : Tower e (fun x => e x S) n R D) :
    Core.transSet e D ∧ setIncl e R D := by
  induction n generalizing D with
  | zero =>
    change D = R at tw
    subst D
    exact ⟨rt,fun _ h => h⟩
  | succ n ih =>
    obtain ⟨C,cs,t,p⟩ := tw
    obtain ⟨ct,rc⟩ := ih t
    have cd : setIncl e C D := fun x hx => (p x).mpr ⟨tr C cs x hx,ct x hx⟩
    exact ⟨fun x hx y hy => cd y (((p x).mp hx).2 y hy),fun x hx => cd x (rc x hx)⟩

/-- The least subset in S satisfying the hull rules. This construction
does not require an enumeration of the intermediate stages. -/
theorem leastHull (Z : modelsZF e) (tr : Core.transSet e S) (lt : LocalTheory e S)
    (inter : Intersections e S) (rs : e R S) (rt : Core.transSet e R)
    (or' : e o R) (cl : Closed e o R) (op : Operation e o S R F)
    {X φ u h : M} (xs : e X S) (xr : setIncl e X R) (pr : e φ R)
    (ur : e u R) (hr : e h R) :
    ∃ H, e H S ∧ setIncl e H R ∧ Rules e o X φ u h F H ∧
      ∀ J, e J S → setIncl e J R → Rules e o X φ u h F J → setIncl e H J := by
  obtain ⟨D,G,ds,t,gd,og,gf,back⟩ :=
    trimOperation tr lt inter rs rt (rt o or') cl op
  obtain ⟨B,bs,p⟩ := lt.1.2 D ds
  have tw : Tower e (fun x => e x S) (4+1) R B := ⟨D,ds,t,p⟩
  have rd := (towerBounds tr rt t).2
  have down : Down e (dom B) := fun x y h hy => (towerBounds tr rt tw).1 y hy x h
  have liftSub (J : M) (js : e J S) (jr : setIncl e J R) : e J B :=
    (p J).mpr ⟨js,fun x hx => rd x (jr x hx)⟩
  have rb := liftSub R rs (fun _ h => h)
  let r : dom B := ⟨R,rb⟩
  let a : dom B := ⟨o,down _ _ or' rb⟩
  let x : dom B := ⟨X,liftSub X xs xr⟩
  let k : dom B := ⟨φ,down _ _ pr rb⟩
  let b : dom B := ⟨u,down _ _ ur rb⟩
  let c : dom B := ⟨h,down _ _ hr rb⟩
  let g : dom B := ⟨G,(p G).mpr ⟨og.1,gd⟩⟩
  let _ : Nonempty ↥(dom B) := ⟨r⟩
  obtain ⟨H,law⟩ := intersectionHull (e := sub e (dom B)) a x k b c g r
    (towerSeparation Z lt rs bs tw rb hullForm)
  have st : Stable e o G R := by
    intro i f y hi hf py
    obtain ⟨z,_,hz,uniq⟩ := og.2 i f hi hf
    exact (uniq y py).symm ▸ hz
  obtain ⟨subH,⟨xh,ph,uh,hh,ch,sh⟩,least⟩ :=
    liftIntersection down a x k b c g r H xr pr ur hr cl st law
  refine ⟨H.val,tr B bs _ H.property,subH,⟨xh,ph,uh,hh,ch,back _ subH sh⟩,?_⟩
  rintro J js jr ⟨xj,pj,uj,hj,cj,sj⟩
  refine least ⟨J,liftSub J js jr⟩ ⟨xj,pj,uj,hj,cj,?_⟩
  rintro i f y hi hf ⟨v,hv,z,hz,q⟩
  exact sj i f y hi hf ⟨v,hv,z,gf _ hz,q⟩

namespace Bounded
omit [Nonempty M]
variable {B : M} {α : Type}
-- Predicates represented on the top of a transitive power tower.
def Def (e : M → M → Prop) (B : M) [Nonempty ↥(carrier e B)] (P : (α → M) → Prop) :=
  Reflection.D (sub e (carrier e B)) (fun s : α → ↥(carrier e B) => P (Subtype.val ∘ s))

def Arg (e : M → M → Prop) (B : M) (x : (α → M) → M) :=
  ∃ i : α ⊕ ↥(carrier e B), ∀ s : α → ↥(carrier e B), (Sum.elim s id i).val = x (Subtype.val ∘ s)

variable [Nonempty ↥(carrier e B)] {P Q : (α → M) → Prop} {x y z : (α → M) → M}

omit [Nonempty ↥(carrier e B)] in
theorem var (i : α) : Arg e B (fun s => s i) := ⟨.inl i,fun _ => rfl⟩
omit [Nonempty ↥(carrier e B)] in
theorem const {a : M} (h : e a B) : Arg e B (fun _ : α → M => a) :=
  ⟨.inr ⟨a,h⟩,fun _ => rfl⟩
theorem conj (a : Def e B P) (b : Def e B Q) : Def e B (fun s => P s ∧ Q s) :=
  Reflection.D.and a b
theorem impl (a : Def e B P) (b : Def e B Q) : Def e B (fun s => P s → Q s) :=
  Reflection.D.imp a b
theorem neg (a : Def e B P) : Def e B (fun s => ¬ P s) := Reflection.D.neg a
theorem disj (a : Def e B P) (b : Def e B Q) : Def e B (fun s => P s ∨ Q s) :=
  (Reflection.D.imp (Reflection.D.neg a) b).cong fun _ => by tauto

theorem mem (a : Arg e B x) (b : Arg e B y) : Def e B (fun s => e (x s) (y s)) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨Bool,inferInstance,Core.mem true false,fun t => if t then i else j,fun s => by
    dsimp only; rw [← hi,← hj]; rfl⟩

theorem equal (a : Arg e B x) (b : Arg e B y) : Def e B (fun s => x s = y s) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨Bool,inferInstance,Core.eq true false,fun t => if t then i else j,fun s => by
    dsimp only; rw [← hi,← hj,Subtype.val_inj]; rfl⟩

theorem atom (p : Form (Fin 3)) (R : M → M → M → Prop)
    (hp : ∀ a b c : ↥(carrier e B), Core.satisfies (sub e (carrier e B)) p ![a,b,c] ↔ R a.val b.val c.val)
    (a : Arg e B x) (b : Arg e B y) (c : Arg e B z) :
    Def e B (fun s => R (x s) (y s) (z s)) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  obtain ⟨k,hk⟩ := c
  refine ⟨Fin 3,inferInstance,p,![i,j,k],fun s => ?_⟩
  dsimp only; rw [← hi,← hj,← hk,← hp]
  apply iff_of_eq
  unfold JointFoundations.FND02.satisfies
  congr 1
  funext l
  fin_cases l <;> rfl

variable (d : Down e (carrier e B))
include d
theorem value (a : Arg e B x) (b : Arg e B y) (c : Arg e B z) :
    Def e B (fun s => graphValue e (x s) (y s) (z s)) :=
  atom (Core.eval 0 1 2) (graphValue e)
    (fun i j k => (sat_eval ![i,j,k] 0 1 2).trans (valueIff d i j k)) a b c

theorem kur (a : Arg e B x) (b : Arg e B y) (c : Arg e B z) :
    Def e B (fun s => kuratowski e (x s) (y s) (z s)) :=
  atom (Core.pair 0 1 2) (kuratowski e)
    (fun i j k => (sat_pair ![i,j,k] 0 1 2).trans ⟨pairUp d,pairDown d⟩) a b c

theorem into (a : Arg e B x) (b : Arg e B y) (c : Arg e B z) :
    Def e B (fun s => Into e (x s) (y s) (z s)) :=
  atom (intoForm 0 1 2) (Into e)
    (fun i j k => (intoSat ![i,j,k] 0 1 2).trans (intoAbsolute d i j k)) a b c

theorem ball {R : (α → M) → M → Prop} (a : Arg e B x)
    (h : Def e B (fun s : Option α → M => R (s ∘ some) (s none))) :
    Def e B (fun s => ∀ i, e i (x s) → R s i) := by
  obtain ⟨j,hj⟩ := a
  have l : Arg e B (fun s : Option α → M => x (s ∘ some)) := by
    refine ⟨Sum.map some id j,fun s => ?_⟩
    refine Eq.trans ?_ (hj (s ∘ some))
    cases j <;> rfl
  apply (Reflection.D.all (R := fun s i => sub e (carrier e B) i (Sum.elim s id j) →
    R (Subtype.val ∘ s) i.val) ?_).cong
  · intro s
    dsimp only; rw [← hj]
    exact ⟨fun q i hi => q ⟨i,d _ _ hi (Sum.elim s id j).property⟩ hi,
      fun q i hi => q i.val hi⟩
  · apply (Reflection.D.imp (mem (var none) l) h).cong
    intro s
    dsimp [Function.comp_def]
    exact imp_congr (iff_of_eq (congrArg (e (s none).val) (hj (s ∘ some)).symm)) Iff.rfl

theorem bex {R : (α → M) → M → Prop} (a : Arg e B x)
    (h : Def e B (fun s : Option α → M => R (s ∘ some) (s none))) :
    Def e B (fun s => ∃ i, e i (x s) ∧ R s i) :=
  (Reflection.D.neg (ball d (R := fun s i => ¬ R s i) a (neg h))).cong fun _ => by simp
end Bounded

namespace Bounded
variable {B : M} [Nonempty ↥(carrier e B)]
structure Room (e : M → M → Prop) (S R B : M) [Nonempty ↥(carrier e B)] : Prop where
  z : modelsZF e
  tr : Core.transSet e S
  bs : e B S
  down : Down e (carrier e B)
  rb : e R B
  pair : ∀ x y, e x S → e y S → ∃ z, e z S ∧ twoSet e x y z
  powers : ∃ A C D, e A B ∧ e C B ∧ e D B ∧
    (∀ x, e x A ↔ e x S ∧ setIncl e x R) ∧
    (∀ x, e x C ↔ e x S ∧ setIncl e x A) ∧
    (∀ x, e x D ↔ e x S ∧ setIncl e x C)
  sep : ∀ {k} (p : Form (Option (Fin k))),
    Core.satisfies (sub e (carrier e B)) (Core.separation p) default

theorem Room.cut (w : Room e S R B) {a : M} (ha : e a B) (P : M → Prop)
    (dp : Def e B (fun s : Unit → M => P (s ()))) :
    ∃ b, e b S ∧ ∀ x, e x b ↔ e x a ∧ P x := by
  obtain ⟨n,p,v,h⟩ := Reflection.one (P := fun t : ↥(carrier e B) => P t.val) dp
  obtain ⟨b,hb⟩ := (separationSemantics _ p).mp (w.sep p) ⟨a,ha⟩ v
  refine ⟨b.val,w.tr B w.bs _ b.property,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · let t : ↥(carrier e B) := ⟨x,w.down _ _ hx b.property⟩
    exact ((hb t).mp hx).imp_right (h t).mp
  · let t : ↥(carrier e B) := ⟨x,w.down _ _ hx.1 ha⟩
    exact (hb t).mpr ⟨hx.1,(h t).mpr hx.2⟩

theorem Room.small (w : Room e S R B) {a : M} (ha : e a S) (suba : setIncl e a R) :
    e a B := by
  obtain ⟨A,_,_,ab,_,_,a',_⟩ := w.powers
  exact w.down _ _ ((a' a).mpr ⟨ha,suba⟩) ab

theorem Room.relation (w : Room e S R B) {a b : M} (ha : e a B) (hb : e b B)
    (ar : setIncl e a R) (br : setIncl e b R) (P : M → M → Prop)
    (dp : ∀ {α : Type} {x y : (α → M) → M}, Arg e B x → Arg e B y →
      Def e B (fun s => P (x s) (y s))) :
    ∃ f, e f S ∧ e f B ∧
      (∀ z, e z f → ∃ i, e i a ∧ ∃ y, e y b ∧ kuratowski e i y z) ∧
      ∀ i y, graphValue e f i y ↔ e i a ∧ e y b ∧ P i y := by
  obtain ⟨A,C,D,ab,cb,db,pa,pc,pd⟩ := w.powers
  let Q := fun z => ∃ i, e i a ∧ ∃ y, e y b ∧ kuratowski e i y z ∧ P i y
  have dq : Def e B (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply bex w.down (const ha)
    apply bex w.down (const hb)
    exact conj (kur w.down (var (some none)) (var none) (var (some (some ()))))
      (dp (var (some none)) (var none))
  obtain ⟨f,fs,hf⟩ := w.cut cb Q dq
  have fd := (pd f).mpr ⟨fs,fun z hz => ((hf z).mp hz).1⟩
  refine ⟨f,fs,w.down _ _ fd db,?_,fun i y => ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨i,hi,y,hy,k,_⟩ := ((hf z).mp hz).2
    exact ⟨i,hi,y,hy,k⟩
  · rintro ⟨z,hz,k⟩
    obtain ⟨j,hj,t,ht,l,p⟩ := ((hf z).mp hz).2
    obtain ⟨rfl,rfl⟩ := (pairEquality e w.z _ _ _ _ _ _ k l).mp rfl
    exact ⟨hj,ht,p⟩
  · rintro ⟨hi,hy,p⟩
    have si := w.tr B w.bs _ (w.down _ _ hi ha)
    have sy := w.tr B w.bs _ (w.down _ _ hy hb)
    obtain ⟨l,ls,hl⟩ := w.pair i i si si
    obtain ⟨t,ts,ht⟩ := w.pair i y si sy
    obtain ⟨z,zs,hz⟩ := w.pair l t ls ts
    have k : kuratowski e i y z := ⟨l,hl,t,ht,hz⟩
    exact ⟨z,(hf z).mpr ⟨pairBound w.tr pa pc (ar _ hi) (br _ hy) zs k,
      i,hi,y,hy,k,p⟩,k⟩

theorem Room.fixed (w : Room e S R B) {A U : M} (ab : e A B) (ub : e U B)
    (pw : ∀ x, e x S → setIncl e x A → e x U)
    (P : M → M → Prop)
    (mono : ∀ {x y}, setIncl e x y → ∀ i, P x i → P y i)
    (dp : ∀ {α : Type} {x y : (α → M) → M}, Arg e B x → Arg e B y →
      Def e B (fun s => P (x s) (y s))) :
    ∃ J, e J S ∧ e J B ∧ setIncl e J A ∧
      (∀ i, e i J ↔ e i A ∧ P J i) ∧
      ∀ t, e t U → (∀ i, e i A → P t i → e i t) → setIncl e J t := by
  let Q := fun i => ∀ t, e t U → (∀ j, e j A → P t j → e j t) → e i t
  have dq : Def e B (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply ball w.down (const ub)
    apply impl
    · apply ball w.down (const ab)
      exact impl (dp (var (some none)) (var none)) (mem (var none) (var (some none)))
    exact mem (var (some ())) (var none)
  obtain ⟨J,js,law⟩ := w.cut ab Q dq
  have ja : setIncl e J A := fun i hi => ((law i).mp hi).1
  have jb := w.down _ _ (pw J js ja) ub
  have least (t) (ht : e t U) (h : ∀ j, e j A → P t j → e j t) :
      setIncl e J t := fun i hi => ((law i).mp hi).2 t ht h
  have closed (i) (hi : e i A) (p : P J i) : e i J :=
    (law i).mpr ⟨hi,fun t ht h => h i hi (mono (least t ht h) i p)⟩
  obtain ⟨K,ks,k⟩ := w.cut ab (P J) (dp (const jb) (var ()))
  have ka : setIncl e K A := fun i hi => ((k i).mp hi).1
  have kj : setIncl e K J := fun i hi => closed i (ka _ hi) ((k i).mp hi).2
  have jk := least K (pw K ks ka) (fun i hi p => (k i).mpr ⟨hi,mono kj i p⟩)
  exact ⟨J,js,jb,ja,fun i => ⟨fun hi => (k i).mp (jk i hi),
    fun h => closed i h.1 h.2⟩,least⟩

theorem Room.graph (w : Room e S R B) {a b : M} (ha : e a B) (hb : e b B)
    (ar : setIncl e a R) (br : setIncl e b R) (P : M → M → Prop)
    (dp : ∀ {α : Type} {x y : (α → M) → M}, Arg e B x → Arg e B y →
      Def e B (fun s => P (x s) (y s)))
    (tot : ∀ i, e i a → ∃! y, e y b ∧ P i y) :
    ∃ f, e f S ∧ e f B ∧ Into e f a b ∧
      ∀ i y, graphValue e f i y ↔ e i a ∧ e y b ∧ P i y := by
  obtain ⟨f,fs,fb,all,law⟩ := w.relation ha hb ar br P dp
  have ev (i) (hi : e i a) : ∃! y, graphValue e f i y := by
    simp only [law,hi,true_and]
    exact tot i hi
  exact ⟨f,fs,fb,⟨⟨⟨fun i => ⟨fun h => (ev i h).exists,
    fun ⟨y,h⟩ => ((law i y).mp h).1⟩,ev⟩,fun z hz => by
      obtain ⟨i,hi,y,_,p⟩ := all z hz
      exact ⟨i,hi,y,p⟩⟩,fun i y h => ((law i y).mp h).2.1⟩,law⟩

theorem Room.bijection (w : Room e S R B) {φ H a g : M}
    (pb : e φ B) (hb : e H B) (pr : setIncl e φ R) (hr : setIncl e H R)
    (ab : e a B) (ga : Into e a φ H)
    (ia : ∀ i j y, graphValue e a i y → graphValue e a j y → i = j)
    (gb : e g B) (gg : Into e g H φ)
    (ig : ∀ i j y, graphValue e g i y → graphValue e g j y → i = j) :
    Indexed e S φ H := by
  obtain ⟨U,_,_,ub,_,_,pw,_⟩ := w.powers
  let P := fun t i => ∀ y, e y H → graphValue e g y i →
    ∃ j, e j t ∧ graphValue e a j y
  have mono : ∀ {x y}, setIncl e x y → ∀ i, P x i → P y i := by
    intro x y l i p z hz v
    obtain ⟨j,hj,k⟩ := p z hz v
    exact ⟨j,l j hj,k⟩
  have dp : ∀ {α : Type} {x y : (α → M) → M}, Arg e B x → Arg e B y →
      Def e B (fun s => P (x s) (y s)) := by
    intro α x y hx hy
    unfold P
    apply ball w.down (const hb)
    apply impl
    · apply value w.down (const gb) (var none)
      obtain ⟨i,hi⟩ := hy
      exact ⟨Sum.map some id i,fun s => by
        refine Eq.trans ?_ (hi (s ∘ some)); cases i <;> rfl⟩
    apply bex w.down
    · obtain ⟨i,hi⟩ := hx
      exact ⟨Sum.map some id i,fun s => by
        refine Eq.trans ?_ (hi (s ∘ some)); cases i <;> rfl⟩
    exact value w.down (const ab) (var none) (var (some none))
  obtain ⟨J,_,jb,jp,eq,_⟩ := w.fixed pb ub
    (fun x xs xp => (pw x).mpr ⟨xs,fun i hi => pr i (xp i hi)⟩) P mono dp
  let Q := fun i y => (e i J ∧ graphValue e a i y) ∨ (¬ e i J ∧ graphValue e g y i)
  have dq : ∀ {α : Type} {x y : (α → M) → M}, Arg e B x → Arg e B y →
      Def e B (fun s => Q (x s) (y s)) := fun hx hy =>
    disj (conj (mem hx (const jb)) (value w.down (const ab) hx hy))
      (conj (neg (mem hx (const jb))) (value w.down (const gb) hy hx))
  have tot (i) (hi : e i φ) : ∃! y, e y H ∧ Q i y := by
    by_cases h : e i J
    · obtain ⟨y,v,l⟩ := ga.1.1.2 i hi
      exact ⟨y,⟨ga.2 _ _ v,.inl ⟨h,v⟩⟩,fun z hz =>
        l z (hz.2.resolve_right (fun r => r.1 h)).2⟩
    · have n : ¬ P J i := fun k => h ((eq i).mpr ⟨hi,k⟩)
      unfold P at n
      push Not at n
      obtain ⟨y,hy,v,_⟩ := n
      exact ⟨y,⟨hy,.inr ⟨h,v⟩⟩,fun z hz =>
        ig _ _ _ (hz.2.resolve_left (fun r => h r.1)).2 v⟩
  obtain ⟨f,fs,_,gf,law⟩ := w.graph pb hb pr hr Q dq tot
  have test (y i) (hy : e y H) (v : graphValue e g y i) :
      e i J ↔ ∃ j, e j J ∧ graphValue e a j y :=
    ⟨fun h => ((eq i).mp h).2 y hy v,fun ⟨j,hj,wj⟩ =>
      (eq i).mpr ⟨gg.2 _ _ v,fun z _ vz => ⟨j,hj,(ig _ _ _ v vz) ▸ wj⟩⟩⟩
  refine ⟨f,fs,gf.1,fun y => ⟨?_,fun ⟨i,v⟩ => gf.2 i y v⟩,?_⟩
  · intro hy
    obtain ⟨i,v,_⟩ := gg.1.1.2 y hy
    by_cases h : e i J
    · obtain ⟨j,hj,k⟩ := (test y i hy v).mp h
      exact ⟨j,(law _ _).mpr ⟨jp _ hj,hy,.inl ⟨hj,k⟩⟩⟩
    exact ⟨i,(law _ _).mpr ⟨gg.2 _ _ v,hy,.inr ⟨h,v⟩⟩⟩
  · intro i j y v t
    have hy := gf.2 _ _ v
    rcases ((law _ _).mp v).2.2 with ⟨hi,a'⟩|⟨hi,g'⟩ <;>
      rcases ((law _ _).mp t).2.2 with ⟨hj,b'⟩|⟨hj,h'⟩
    · exact ia _ _ _ a' b'
    · exact (hj ((test _ _ hy h').mpr ⟨i,hi,a'⟩)).elim
    · exact (hi ((test _ _ hy g').mpr ⟨j,hj,b'⟩)).elim
    · exact (gg.1.1.2 y hy).unique g' h'

variable {α : Type}
omit [Nonempty M] [Nonempty ↥(carrier e B)] in
theorem Arg.lift {x : (α → M) → M} (hx : Arg e B x) :
    Arg e B (fun s : Option α → M => x (s ∘ some)) := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨Sum.map some id i,fun s => by
    refine Eq.trans ?_ (hi (s ∘ some)); cases i <;> rfl⟩

theorem Room.pick (w : Room e S R B) {φ H L : M}
    (pb : e φ B) (hb : e H B) (pr : setIncl e φ R) (hr : setIncl e H R)
    (ord : isOrdSet e φ) (lb : e L B)
    (tot : ∀ y, e y H → ∃ i, e i φ ∧ graphValue e L i y) :
    ∃ g, e g B ∧ Into e g H φ ∧ ∀ y i, graphValue e g y i → graphValue e L i y := by
  let P := fun y i => graphValue e L i y ∧ ∀ j, e j i → ¬ graphValue e L j y
  have dp : ∀ {α : Type} {x y : (α → M) → M}, Arg e B x → Arg e B y →
      Def e B (fun s => P (x s) (y s)) := by
    intro α x y hx hy
    exact conj (value w.down (const lb) hy hx)
      (ball w.down (R := fun s j => ¬ graphValue e L j (x s)) hy
        (neg (value w.down (const lb) (var none) hx.lift)))
  have least (y) (hy : e y H) : ∃! i, e i φ ∧ P y i := by
    obtain ⟨a,as',law⟩ := w.cut pb (fun i => graphValue e L i y)
      (value w.down (const lb) (var ()) (const (w.down _ _ hy hb)))
    obtain ⟨i,hi,v⟩ := tot y hy
    obtain ⟨j,hj,min⟩ := ord.2.1 a (fun i h => ((law i).mp h).1)
      ⟨i,(law i).mpr ⟨hi,v⟩⟩
    obtain ⟨jp,vj⟩ := (law j).mp hj
    refine ⟨j,⟨jp,vj,fun k hk vk => min k ((law k).mpr ⟨ord.1 _ jp _ hk,vk⟩) hk⟩,?_⟩
    rintro k ⟨kp,vk,mk⟩
    exact (ord.2.2.2.1 k kp j jp).resolve_right
      (fun h => h.elim (min k ((law k).mpr ⟨kp,vk⟩)) (fun h => mk j h vj))
  obtain ⟨g,_,gb,gg,law⟩ := w.graph hb pb hr pr P dp least
  exact ⟨g,gb,gg,fun y i v => ((law y i).mp v).2.2.1⟩

theorem Room.pairDef (w : Room e S R B) {p : M} (hp : e p B)
    {x y z : (α → M) → M} (hx : Arg e B x) (hy : Arg e B y) (hz : Arg e B z) :
    Def e B (fun s => Pair e p (x s) (y s) (z s)) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hk⟩ := hz
  let t : ↥(carrier e B) := ⟨p,hp⟩
  refine ⟨Fin 4,inferInstance,operationForm 0 1 2 3,![.inr t,i,j,k],fun s => ?_⟩
  dsimp only
  rw [← hi,← hj,← hk,← pairAbsolute w.down t (Sum.elim s id i)
    (Sum.elim s id j) (Sum.elim s id k)]
  exact operationSat _ 0 1 2 3

theorem Room.relMem (w : Room e S R B) {a b f : M} (fs : e f S)
    (ar : setIncl e a R) (br : setIncl e b R) (g : Into e f a b) : e f B := by
  obtain ⟨A,C,D,_,_,db,pa,pc,pd⟩ := w.powers
  apply w.down _ _ _ db
  refine (pd f).mpr ⟨fs,?_⟩
  intro z hz
  obtain ⟨i,hi,y,k⟩ := g.1.2 z hz
  exact pairBound w.tr pa pc (ar _ hi) (br _ (g.2 _ _ ⟨z,hz,k⟩)) (w.tr _ fs _ hz) k

def Refines (e : M → M → Prop) (t l : M) :=
  ∀ i y, graphValue e t i y → graphValue e l i y

theorem Room.decode (w : Room e S R B) {φ H : M}
    (pb : e φ B) (hb : e H B) (pr : setIncl e φ R) (hr : setIncl e H R)
    (P : M → M → M → Prop)
    (mono : ∀ {x y}, Refines e x y → ∀ i z, P x i z → P y i z)
    (unique : ∀ {x y}, (∀ i a b, graphValue e x i a → graphValue e y i b → a = b) →
      ∀ i a b, P x i a → P y i b → a = b)
    (dp : ∀ {α : Type} {x y z : (α → M) → M}, Arg e B x → Arg e B y → Arg e B z →
      Def e B (fun s => P (x s) (y s) (z s))) :
    ∃ L, e L B ∧ (∀ i y, graphValue e L i y ↔ e i φ ∧ e y H ∧ P L i y) ∧
      ∀ i a b, graphValue e L i a → graphValue e L i b → a = b := by
  obtain ⟨A,C,D,_,cb,db,pa,pc,pd⟩ := w.powers
  let Q := fun t z => ∃ i, e i φ ∧ ∃ y, e y H ∧ kuratowski e i y z ∧ P t i y
  have dq : ∀ {α : Type} {x y : (α → M) → M}, Arg e B x → Arg e B y →
      Def e B (fun s => Q (x s) (y s)) := by
    intro α x y hx hy
    unfold Q
    apply bex w.down (const pb)
    apply bex w.down (const hb)
    exact conj (kur w.down (var (some none)) (var none) hy.lift.lift)
      (dp hx.lift.lift (var (some none)) (var none))
  have mq : ∀ {x y}, setIncl e x y → ∀ i, Q x i → Q y i := by
    rintro x y l z ⟨i,hi,t,ht,k,p⟩
    exact ⟨i,hi,t,ht,k,mono (x := x) (y := y)
      (fun _ _ ⟨b,hb,k⟩ => ⟨b,l _ hb,k⟩) i t p⟩
  obtain ⟨L,ls,lb,lc,eq,least⟩ :=
    w.fixed cb db (fun t ts tc => (pd t).mpr ⟨ts,tc⟩) Q mq dq
  obtain ⟨f,fs,_,ff,fl⟩ := w.relation pb hb pr hr (P L) (dp (const lb))
  have law (i y) : graphValue e L i y ↔ e i φ ∧ e y H ∧ P L i y := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨j,hj,t,ht,l,p⟩ := ((eq z).mp hz).2
      obtain ⟨rfl,rfl⟩ := (pairEquality e w.z _ _ _ _ _ _ k l).mp rfl
      exact ⟨hj,ht,p⟩
    · intro h
      obtain ⟨z,hz,k⟩ := (fl i y).mpr h
      exact ⟨z,(eq z).mpr ⟨pairBound w.tr pa pc (pr _ h.1) (hr _ h.2.1)
        (w.tr _ fs _ hz) k,i,h.1,y,h.2.1,k,h.2.2⟩,k⟩
  let G := fun i y => graphValue e L i y ∧ ∀ t, e t H → graphValue e L i t → y = t
  have dg : ∀ {α : Type} {x y : (α → M) → M}, Arg e B x → Arg e B y →
      Def e B (fun s => G (x s) (y s)) := by
    intro α x y hx hy
    unfold G
    apply conj (value w.down (const lb) hx hy)
    apply ball w.down (const hb)
    exact impl (value w.down (const lb) hx.lift (var none)) (equal hy.lift (var none))
  obtain ⟨g,gs,_,gg,gl⟩ := w.relation pb hb pr hr G dg
  have gd : e g D := by
    refine (pd g).mpr ⟨gs,?_⟩
    intro z hz
    obtain ⟨i,hi,y,hy,k⟩ := gg z hz
    exact pairBound w.tr pa pc (pr _ hi) (hr _ hy) (w.tr _ gs _ hz) k
  have ref : Refines e g L := fun i y v => ((gl i y).mp v).2.2.1
  have lg : setIncl e L g := by
    apply least g gd
    rintro z _ ⟨i,hi,y,hy,k,p⟩
    have good : G i y := by
      refine ⟨(law i y).mpr ⟨hi,hy,mono ref _ _ p⟩,?_⟩
      intro t _ v
      exact unique (x := g) (y := L)
        (fun j a b va vb => ((gl _ _).mp va).2.2.2 b ((law _ _).mp vb).2.1 vb)
        _ _ _ p ((law _ _).mp v).2.2
    obtain ⟨t,ht,l⟩ := (gl i y).mpr ⟨hi,hy,good⟩
    exact ((pairEquality e w.z _ _ _ _ _ _ l k).mpr ⟨rfl,rfl⟩) ▸ ht
  refine ⟨L,lb,law,?_⟩
  rintro i a b ⟨z,hz,k⟩ vb
  exact ((gl i a).mp ⟨z,lg _ hz,k⟩).2.2.2 b ((law _ _).mp vb).2.1 vb

structure Params (M : Type u) where
  φ : M
  o : M
  H : M
  Y : M
  a : M
  b : M
  q : M
  F : M
  u : M
  h : M
  z : M
  m : M
  n : M

variable (p : Params M)
omit [Nonempty M] in
def Matches (e : M → M → Prop) (p : Params M) (t c f : M) :=
  Into e f p.o p.H ∧ ∀ i, e i p.o → ∃ j, e j p.φ ∧ graphValue e c i j ∧
    ∃ y, e y p.H ∧ graphValue e f i y ∧ graphValue e t j y

def Step (e : M → M → Prop) (p : Params M) (t i y : M) :=
  ∃ j, e j p.φ ∧ ∃ k, e k p.φ ∧ Pair e p.q j k i ∧
  ((j = p.z ∧ graphValue e p.a k y) ∨
   (j = p.m ∧ ((k = p.z ∧ y = p.φ) ∨ (k = p.m ∧ y = p.u) ∨ (k = p.n ∧ y = p.h))) ∨
   (j = p.n ∧ ∃ l, e l p.φ ∧ ∃ r, e r p.φ ∧ Pair e p.q l r k ∧
     ∃ c, e c p.Y ∧ graphValue e p.b r c ∧
     ∃ f, e f p.H ∧ Matches e p t c f ∧
       ((l = p.o ∧ y = f) ∨ (e l p.o ∧ Pair e p.F l f y))))

structure Inside (e : M → M → Prop) (B : M) (p : Params M) : Prop where
  pb : e p.φ B
  ob : e p.o B
  hb : e p.H B
  yb : e p.Y B
  ab : e p.a B
  bb : e p.b B
  qb : e p.q B
  fb : e p.F B
  ub : e p.u B
  h'b : e p.h B
  zb : e p.z B
  mb : e p.m B
  nb : e p.n B

theorem matchesDef (w : Room e S R B) (d : Inside e B p)
    {x y z : (α → M) → M} (hx : Arg e B x) (hy : Arg e B y) (hz : Arg e B z) :
    Def e B (fun s => Matches e p (x s) (y s) (z s)) := by
  unfold Matches
  apply conj (into w.down hz (const d.ob) (const d.hb))
  apply ball w.down (const d.ob)
  apply bex w.down (const d.pb)
  apply conj (value w.down hy.lift.lift (var (some none)) (var none))
  apply bex w.down (const d.hb)
  exact conj (value w.down hz.lift.lift.lift (var (some (some none))) (var none))
    (value w.down hx.lift.lift.lift (var (some none)) (var none))

set_option maxHeartbeats 1200000 in
theorem stepDef (w : Room e S R B) (d : Inside e B p)
    {x y z : (α → M) → M} (hx : Arg e B x) (hy : Arg e B y) (hz : Arg e B z) :
    Def e B (fun s => Step e p (x s) (y s) (z s)) := by
  unfold Step
  apply bex w.down (const d.pb)
  apply bex w.down (const d.pb)
  apply conj (w.pairDef d.qb (var (some none)) (var none) hy.lift.lift)
  apply disj (conj (equal (var (some none)) (const d.zb))
    (value w.down (const d.ab) (var none) hz.lift.lift))
  apply disj
  · exact conj (equal (var (some none)) (const d.mb))
      (disj (conj (equal (var none) (const d.zb)) (equal hz.lift.lift (const d.pb)))
        (disj (conj (equal (var none) (const d.mb)) (equal hz.lift.lift (const d.ub)))
          (conj (equal (var none) (const d.nb)) (equal hz.lift.lift (const d.h'b)))))
  apply conj (equal (var (some none)) (const d.nb))
  apply bex w.down (const d.pb)
  apply bex w.down (const d.pb)
  apply conj (w.pairDef d.qb (var (some none)) (var none) (var (some (some none))))
  apply bex w.down (const d.yb)
  apply conj (value w.down (const d.bb) (var (some none)) (var none))
  apply bex w.down (const d.hb)
  apply conj (matchesDef p w d hx.lift.lift.lift.lift.lift.lift (var (some none)) (var none))
  apply disj
  · exact conj (equal (var (some (some (some none)))) (const d.ob))
      (equal hz.lift.lift.lift.lift.lift.lift (var none))
  exact conj (mem (var (some (some (some none)))) (const d.ob))
    (w.pairDef d.fb (var (some (some (some none)))) (var none) hz.lift.lift.lift.lift.lift.lift)

omit [Nonempty M] in
theorem stepMono {x y : M} (ref : Refines e x y) (i z : M) (s : Step e p x i z) :
    Step e p y i z := by
  obtain ⟨j,jp,k,kp,q,v⟩ := s
  refine ⟨j,jp,k,kp,q,v.imp_right (Or.imp_right ?_)⟩
  rintro ⟨h,l,hl,r,hr,t,c,hc,vc,f,hf,⟨a,b⟩,g⟩
  refine ⟨h,l,hl,r,hr,t,c,hc,vc,f,hf,⟨a,?_⟩,g⟩
  intro m hm
  obtain ⟨u,hu,vu,w,hw,vw,rw⟩ := b m hm
  exact ⟨u,hu,vu,w,hw,vw,ref _ _ rw⟩

open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem matchesUnique (Z : modelsZF e) {x y c f g : M}
    (cross : ∀ i a b, graphValue e x i a → graphValue e y i b → a = b)
    (gc : graphOn e c p.o) (a : Matches e p x c f) (b : Matches e p y c g) : f = g := by
  apply graphExt Z a.1.1 b.1.1
  intro i v
  by_cases h : e i p.o
  · obtain ⟨j,_,cj,u,_,fu,xu⟩ := a.2 i h
    obtain ⟨k,_,ck,t,_,gt,yt⟩ := b.2 i h
    obtain rfl := (gc.1.2 i h).unique cj ck
    obtain rfl := cross j u t xu yt
    exact ⟨fun w => ((a.1.1.1.2 i h).unique fu w) ▸ gt,
      fun w => ((b.1.1.1.2 i h).unique gt w) ▸ fu⟩
  exact ⟨fun w => (h ((a.1.1.1.1 i).mpr ⟨v,w⟩)).elim,
    fun w => (h ((b.1.1.1.1 i).mpr ⟨v,w⟩)).elim⟩

structure Valid {S : M} (e : M → M → Prop) (p : Params M) : Prop where
  ord : isOrdSet e p.φ
  op : e p.o p.φ
  zn : p.z ≠ p.n
  zm : p.z ≠ p.m
  mn : p.m ≠ p.n
  zp : e p.z p.φ
  mp : e p.m p.φ
  np : e p.n p.φ
  ph : e p.φ p.H
  uh : e p.u p.H
  hh : e p.h p.H
  ga : Into e p.a p.φ p.H
  ia : ∀ i j y, graphValue e p.a i y → graphValue e p.a j y → i = j
  gb : graphOn e p.b p.φ
  rb : isRange e p.b p.Y
  seq : ∀ f, e f p.Y ↔ Into e f p.o p.φ
  code : Coding e p.q p.φ
  closed : Closed e p.o p.H
  stable : Stable e p.o p.F p.H
  uniq : ∀ i f y z, e i p.o → Into e f p.o p.H →
    Pair e p.F i f y → Pair e p.F i f z → y = z
  least : ∀ J, e J S → setIncl e J p.H →
    (∀ i y, graphValue e p.a i y → e y J) → e p.φ J → e p.u J → e p.h J →
    Closed e p.o J → Stable e p.o p.F J → setIncl e p.H J

set_option maxHeartbeats 600000 in
theorem stepCross (Z : modelsZF e) (v : Valid (S := S) e p) {x y : M}
    (cross : ∀ i a b, graphValue e x i a → graphValue e y i b → a = b)
    (i a b : M) (ha : Step e p x i a) (hb : Step e p y i b) : a = b := by
  obtain ⟨j,jp,k,kp,q,A⟩ := ha
  obtain ⟨j',jp',k',kp',q',B⟩ := hb
  have inj := v.code.2.2.2.2
  obtain ⟨rfl,rfl⟩ := (inj _ _ _ _ _ _ jp kp jp' kp' q q').1.mp rfl
  have zm := v.zm
  have mn := v.mn
  have zn := v.zn
  rcases A with ⟨a1,a2⟩|⟨a1,a2⟩|⟨a1,a2⟩ <;>
    rcases B with ⟨b1,b2⟩|⟨b1,b2⟩|⟨b1,b2⟩
  · exact (v.ga.1.1.2 k kp).unique a2 b2
  · exact (zm (a1.symm.trans b1)).elim
  · exact (zn (a1.symm.trans b1)).elim
  · exact (zm (b1.symm.trans a1)).elim
  · rcases a2 with ⟨ak,ay⟩|⟨ak,ay⟩|⟨ak,ay⟩ <;>
      rcases b2 with ⟨bk,by'⟩|⟨bk,by'⟩|⟨bk,by'⟩ <;>
      first | exact ay.trans by'.symm | exact (zm (ak.symm.trans bk)).elim |
        exact (zn (ak.symm.trans bk)).elim | exact (mn (ak.symm.trans bk)).elim |
        exact (zm (bk.symm.trans ak)).elim | exact (zn (bk.symm.trans ak)).elim |
        exact (mn (bk.symm.trans ak)).elim
  · exact (mn (a1.symm.trans b1)).elim
  · exact (zn (b1.symm.trans a1)).elim
  · exact (mn (b1.symm.trans a1)).elim
  obtain ⟨l,lp,r,rp,c,t,ty,bt,f,_,xf,u⟩ := a2
  obtain ⟨l',lp',r',rp',c',s,_,bs,g,_,yg,w⟩ := b2
  obtain ⟨rfl,rfl⟩ := (inj _ _ _ _ _ _ lp rp lp' rp' c c').1.mp rfl
  obtain rfl := (v.gb.1.2 r rp).unique bt bs
  obtain rfl := matchesUnique p Z cross ((v.seq t).mp ty).1 xf yg
  have no := v.ord.2.2.1 _ v.op
  rcases u with ⟨rfl,rfl⟩|⟨hl,pa⟩
  · exact w.elim (fun h => h.2.symm) (fun h => (no h.1).elim)
  rcases w with ⟨rfl,_⟩|⟨_,pb⟩
  · exact (no hl).elim
  exact v.uniq _ _ _ _ hl xf.1 pa pb

theorem matchingSeq (w : Room e S R B) (d : Inside e B p)
    (v : Valid (S := S) e p) (pr : setIncl e p.φ R) (hr : setIncl e p.H R)
    {L J : M} (lb : e L B) (jb : e J B) (jh : setIncl e J p.H)
    (tot : ∀ y, e y J → ∃ i, e i p.φ ∧ graphValue e L i y)
    (f : M) (hf : Into e f p.o J) :
    ∃ c, e c p.Y ∧ Matches e p L c f := by
  obtain ⟨g,gb,gg,pick⟩ := w.pick d.pb jb pr (fun i hi => hr _ (jh i hi)) v.ord lb tot
  have fh : Into e f p.o p.H := ⟨hf.1,fun i y h => jh _ (hf.2 i y h)⟩
  have fb := w.down _ _ (v.closed f fh) d.hb
  let P := fun i j => ∃ y, e y J ∧ graphValue e f i y ∧ graphValue e g y j
  have dp : ∀ {α : Type} {x y : (α → M) → M}, Arg e B x → Arg e B y →
      Def e B (fun s => P (x s) (y s)) := by
    intro α x y hx hy
    unfold P
    apply bex w.down (const jb)
    exact conj (value w.down (const fb) hx.lift (var none))
      (value w.down (const gb) (var none) hy.lift)
  have one (i) (hi : e i p.o) : ∃! j, e j p.φ ∧ P i j := by
    obtain ⟨y,fy,uy⟩ := hf.1.1.2 i hi
    have yj := hf.2 _ _ fy
    obtain ⟨j,gj,uj⟩ := gg.1.1.2 y yj
    refine ⟨j,⟨gg.2 _ _ gj,y,yj,fy,gj⟩,?_⟩
    rintro k ⟨_,z,_,fz,gk⟩
    obtain rfl := uy _ fz
    exact uj _ gk
  obtain ⟨c,_,_,gc,law⟩ := w.graph d.ob d.pb
    (fun i hi => pr i (v.ord.1 _ v.op i hi)) pr P dp one
  refine ⟨c,(v.seq c).mpr gc,fh,?_⟩
  intro i hi
  obtain ⟨j,cj,_⟩ := gc.1.1.2 i hi
  obtain ⟨_,jp,y,yj,fy,gj⟩ := (law _ _).mp cj
  exact ⟨j,jp,cj,y,jh y yj,fy,pick _ _ gj⟩

set_option maxHeartbeats 800000 in
theorem indexHull (w : Room e S R B) (d : Inside e B p)
    (v : Valid (S := S) e p) (pr : setIncl e p.φ R) (hr : setIncl e p.H R) :
    Indexed e S p.φ p.H := by
  obtain ⟨L,lb,law,uniq⟩ := w.decode d.pb d.hb pr hr (Step e p)
    (stepMono p) (stepCross p w.z v) (stepDef p w d)
  let Has := fun y => ∃ i, e i p.φ ∧ graphValue e L i y
  have dh : Def e B (fun s : Unit → M => Has (s ())) := by
    unfold Has
    apply bex w.down (const d.pb)
    exact value w.down (const lb) (var none) (var (some ()))
  obtain ⟨J,js,j⟩ := w.cut d.hb Has dh
  have jh : setIncl e J p.H := fun i hi => ((j i).mp hi).1
  have jb := w.small js (fun i hi => hr i (jh i hi))
  have tot : ∀ y, e y J → Has y := fun y h => ((j y).mp h).2
  have add (y) (hy : e y p.H) (a b) (ha : e a p.φ) (hb : e b p.φ)
      (step : ∀ i, Pair e p.q a b i → Step e p L i y) : e y J := by
    obtain ⟨i,q,_⟩ := v.code.2.1 a b ha hb
    have ip := v.code.2.2.2.1 a b i ha hb q
    exact (j y).mpr ⟨hy,i,ip,(law _ _).mpr ⟨ip,hy,step i q⟩⟩
  have extend (f) (hf : Into e f p.o J) (l y) (lp : e l p.φ) (yh : e y p.H)
      (res : (l = p.o ∧ y = f) ∨ (e l p.o ∧ Pair e p.F l f y)) : e y J := by
    obtain ⟨c,cy,match'⟩ := matchingSeq p w d v pr hr lb jb jh tot f hf
    obtain ⟨r,vc⟩ := (v.rb c).mp cy
    have rp := (v.gb.1.1 r).mpr ⟨c,vc⟩
    obtain ⟨k,q,_⟩ := v.code.2.1 l r lp rp
    have kp := v.code.2.2.2.1 l r k lp rp q
    apply add y yh p.n k v.np kp
    intro i qi
    exact ⟨_,v.np,_,kp,qi,.inr (.inr ⟨rfl,l,lp,r,rp,q,c,cy,vc,f,
      v.closed f match'.1,match',res⟩)⟩
  have hj : setIncl e p.H J := by
    apply v.least J js jh
    · intro i y vy
      have ip := (v.ga.1.1.1 i).mpr ⟨y,vy⟩
      exact add y (v.ga.2 _ _ vy) p.z i v.zp ip
        (fun _ q => ⟨_,v.zp,_,ip,q,.inl ⟨rfl,vy⟩⟩)
    · exact add _ v.ph p.m p.z v.mp v.zp
        (fun _ q => ⟨_,v.mp,_,v.zp,q,.inr (.inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩)⟩)
    · exact add _ v.uh p.m p.m v.mp v.mp
        (fun _ q => ⟨_,v.mp,_,v.mp,q,.inr (.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩)⟩)
    · exact add _ v.hh p.m p.n v.mp v.np
        (fun _ q => ⟨_,v.mp,_,v.np,q,.inr (.inl ⟨rfl,.inr (.inr ⟨rfl,rfl⟩)⟩)⟩)
    · intro f hf
      exact extend f hf p.o f v.op (v.closed f ⟨hf.1,fun i y h => jh _ (hf.2 i y h)⟩)
        (.inl ⟨rfl,rfl⟩)
    · intro i f y hi hf py
      exact extend f hf i y (v.ord.1 _ v.op _ hi)
        (v.stable _ _ _ hi ⟨hf.1,fun l z h => jh _ (hf.2 l z h)⟩ py) (.inr ⟨hi,py⟩)
  obtain ⟨g,gb,gg,pick⟩ := w.pick d.pb d.hb pr hr v.ord lb (fun y hy => tot y (hj y hy))
  exact w.bijection d.pb d.hb pr hr d.ab v.ga v.ia gb gg
    (fun i j k a b => uniq k i j (pick _ _ a) (pick _ _ b))
end Bounded

open Bounded

theorem prepareRoom (Z : modelsZF e) (tr : Core.transSet e S) (lt : LocalTheory e S)
    (inter : Intersections e S) (rs : e R S) (rt : Core.transSet e R)
    {D φ q : M} (ds : e D S) (tw : Tower e (fun x => e x S) 4 R D)
    (pr : setIncl e φ R) (qs : e q S) (code : Coding e q φ) :
    ∃ B, ∃ _ : Nonempty ↥(carrier e B), Room e S R B ∧
      (∀ t, e t S → setIncl e t D → e t B) ∧
      ∃ q', e q' B ∧ Coding e q' φ := by
  obtain ⟨B,bs,pb⟩ := lt.1.2 D ds
  have t5 : Tower e (fun x => e x S) (4+1) R B := ⟨D,ds,tw,pb⟩
  obtain ⟨dt,rd⟩ := towerBounds tr rt tw
  have rb := (pb R).mpr ⟨rs,rd⟩
  let ne : Nonempty ↥(carrier e B) := ⟨⟨R,rb⟩⟩
  have down : Down e (carrier e B) := fun x y h hy => (towerBounds tr rt t5).1 y hy x h
  obtain ⟨C,cs,⟨V,vs,⟨A,as',⟨W,ws,eq,a⟩,b⟩,c⟩,d⟩ := tw
  change W = R at eq
  subst W
  have db := (pb D).mpr ⟨ds,fun _ h => h⟩
  have cb := down _ _ ((d C).mpr ⟨cs,fun _ h => h⟩) db
  have vb := down _ _ ((c V).mpr ⟨vs,fun _ h => h⟩) cb
  have ab := down _ _ ((b A).mpr ⟨as',fun _ h => h⟩) vb
  refine ⟨B,ne,⟨Z,tr,bs,down,rb,lt.1.1,⟨A,V,C,ab,vb,cb,a,b,c⟩,
    fun p => towerSeparation Z lt rs bs t5 rb p⟩,fun t ts td => (pb t).mpr ⟨ts,td⟩,?_⟩
  obtain ⟨q',s',law⟩ := inter q D qs ds
  have subq (x y z) (h : Pair e q' x y z) : Pair e q x y z := by
    obtain ⟨t,k,w,hw,l⟩ := h
    exact ⟨t,k,w,((law w).mp hw).1,l⟩
  have keep (x y z) (hx : e x φ) (hy : e y φ) (h : Pair e q x y z) : Pair e q' x y z := by
    have zr := pr z (code.2.2.2.1 _ _ _ hx hy h)
    obtain ⟨t,k,w,hw,l⟩ := h
    have sw := tr q qs w hw
    have st := (components (S := {x | e x S}) (E := e)
      (fun _ _ h hy => tr _ hy _ h) sw l).1
    have tv := pairBound tr a b (pr _ hx) (pr _ hy) st k
    have zv := (b z).mpr ⟨tr R rs z zr,fun i hi =>
      (a i).mpr ⟨tr R rs i (rt z zr i hi),rt i (rt z zr i hi)⟩⟩
    exact ⟨t,k,w,(law w).mpr ⟨hw,pairBound tr c d tv zv sw l⟩,l⟩
  refine ⟨q',(pb q').mpr ⟨s',fun t ht => ((law t).mp ht).2⟩,code.1,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨z,hz,u⟩ := code.2.1 x y hx hy
    exact ⟨z,keep _ _ _ hx hy hz,fun t ht => u t (subq _ _ _ ht)⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,t⟩ := code.2.2.1 z hz
    exact ⟨x,y,hx,hy,keep _ _ _ hx hy t⟩
  · exact fun x y z hx hy t => code.2.2.2.1 x y z hx hy (subq _ _ _ t)
  · exact fun x y z i j k hx hy hi hj t u =>
      code.2.2.2.2 x y z i j k hx hy hi hj (subq _ _ _ t) (subq _ _ _ u)

set_option maxHeartbeats 1000000 in
theorem closure_conditional : Expected.closure.{u} := by
  intro V inst E Z o ho S φ X δ R tr _ lt inac lx _ _ lr _ rt cl xr phr
  rintro ⟨q,qs,cq⟩ inter ⟨a,as',ga,ra,ia⟩ ⟨Y,ys,seq,b,bs,gb,rb,_⟩ F u h op ur hr
  have zf : modelsZF E := fun σ hσ => Z σ (Set.mem_insert_of_mem _ hσ)
  have rs : E R S := lr.2.1
  have pr := rt φ phr
  have ord := inac.1
  have op' := inac.2.1
  have or' := pr o op'
  obtain ⟨D,G,ds,tw,gd,og,_,back⟩ :=
    trimOperation tr lt inter rs rt (rt o or') cl op
  obtain ⟨H,hs,subH,⟨xh,ph,uh,hh,ch,sh⟩,least⟩ :=
    leastHull zf tr lt inter rs rt or' cl og lx.2.1 xr phr ur hr
  refine ⟨H,hs,subH,xh,ph,uh,hh,ch,back _ subH sh,?_⟩
  obtain ⟨B,ne,w,lift,q',qb,code⟩ := prepareRoom zf tr lt inter rs rt ds tw pr qs cq
  have yr : setIncl E Y R := by
    intro f hf
    have g := (seq f).mp hf
    exact cl f ⟨g.1,fun i y v => pr y (g.2 i y v)⟩
  have ax : Into E a φ X := ⟨ga,fun i y v => (ra y).mpr ⟨i,v⟩⟩
  have by' : Into E b φ Y := ⟨gb,fun i y v => (rb y).mpr ⟨i,v⟩⟩
  obtain ⟨z,zo,void⟩ := ho.1.1
  obtain ⟨m,mo,s1⟩ := ho.1.2 z zo
  obtain ⟨n,no,s2⟩ := ho.1.2 m mo
  have zp := ord.1 _ op' _ zo
  have mp := ord.1 _ op' _ mo
  have np := ord.1 _ op' _ no
  have zm : E z m := (s1 z).mpr (.inr rfl)
  have mn : E m n := (s2 m).mpr (.inr rfl)
  have zn : E z n := (s2 z).mpr (.inl zm)
  have inB : setIncl E R B := fun x hx => w.down _ _ hx w.rb
  let p : Params V := ⟨φ,o,H,Y,a,b,q',G,u,h,z,m,n⟩
  have inside : Inside E B p :=
    ⟨inB _ phr,inB _ or',w.small hs subH,w.small ys yr,
     w.relMem as' pr xr ax,w.relMem bs pr yr by',qb,lift _ og.1 gd,inB _ ur,inB _ hr,
     inB _ (pr _ zp),inB _ (pr _ mp),inB _ (pr _ np)⟩
  apply indexHull p w inside _ pr subH
  refine ⟨ord,op',fun eq => ord.2.2.1 _ np ((show z = n from eq) ▸ zn : E n n),
    fun eq => ord.2.2.1 _ mp ((show z = m from eq) ▸ zm : E m m),
    fun eq => ord.2.2.1 _ np ((show m = n from eq) ▸ mn : E n n),zp,mp,np,ph,uh,hh,
    ⟨ga,fun i y v => xh _ (ax.2 i y v)⟩,ia,gb,rb,seq,code,ch,sh,?_,?_⟩
  · intro i f y t hi hf py pt
    obtain ⟨v,_,_,uniq⟩ := og.2 i f hi ⟨hf.1,fun j x hx => subH _ (hf.2 j x hx)⟩
    exact (uniq y py).trans (uniq t pt).symm
  · intro J js jh incl pj uj hj cj sj
    refine least J js (fun x hx => subH x (jh x hx)) ⟨?_,pj,uj,hj,cj,sj⟩
    intro y hy
    obtain ⟨i,vy⟩ := (ra y).mp hy
    exact incl i y vy

end PC2D1.FND06.DescentHullClosure

universe v8_closure_aa5bbe1e0f809c1b_u0
theorem _root_.«PC2D1».«FND06».«DescentHullClosure».«closure» : _root_.«PC2D1».«FND06».«DescentHullClosure».«Expected».«closure».{v8_closure_aa5bbe1e0f809c1b_u0} :=
  @_root_.«PC2D1».«FND06».«DescentHullClosure».«closure_conditional».{v8_closure_aa5bbe1e0f809c1b_u0}
