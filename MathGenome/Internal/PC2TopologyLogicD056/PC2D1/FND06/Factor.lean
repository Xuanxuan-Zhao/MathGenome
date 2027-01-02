import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Factor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Recursion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09a1
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
open Reflection PC2D1.FND06.ExtenderTruth.Codes
open private extSet power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
universe u w
namespace PC2D1.FND06.Factor
noncomputable section
variable {V : Type u} [Nonempty V] {B : Base V V} {M : Set V}
  {h : V → M} (U : UniverseBase B) (H : modelsZF B.r) (C : Core.classEmbedding B.r M h)

include C in
theorem restrictH (a : V) : CodedOn B.r a (Subtype.val ∘ h) := by
  obtain ⟨g,fg,ev⟩ := C.2.1 a
  have hg : graphOn B.r g a :=
    (graphFormulas B.r (fun b : Bool => if b then a else g) false true true).2.2.1.mp fg
  have hv (x) (hx : B.r x a) : graphValue B.r g x (h x).val :=
    (graphFormulas B.r (fun i : Option Bool => i.elim g (fun b => if b then (h x).val else x))
      none (some false) (some true)).2.1.mp (ev x hx)
  refine ⟨g,hg,fun x y => ⟨fun hy => ?_,?_⟩⟩
  · have hx := (hg.1.1 x).mpr ⟨y,hy⟩
    exact ⟨hx,(hg.1.2 x hx).unique hy (hv x hx)⟩
  · rintro ⟨hx,rfl⟩
    exact hv x hx

include U in
theorem named (X : B.Input) : ∃ a, Names a X.val := by
  obtain ⟨a,ha,he⟩ := X.property
  rw [U.rel,U.cut] at ha
  refine ⟨a,ha,fun i => ?_⟩
  have e : i ∈ X.val ↔ B.s (ground i) a := he i
  rwa [U.rel,U.coord,iff_comm] at e

def action (U : UniverseBase B) (h : V → M) : B.Action :=
  fun X => {b | B.r b.val (h (named U X).choose).val}

include H in
theorem action_spec (h : V → M) (X : B.Input) {a : V} (ha : Names a X.val)
    (b : B.Lg) : b ∈ action U h X ↔ B.r b.val (h a).val := by
  unfold action
  rw [D01_09a1.namesUnique H (named U X).choose_spec ha]
  rfl

include H C in
theorem actionGraph (laws : Preserves B (action U h)) :
    ∃ g, Graph (⟨action U h,laws⟩ : Short B) g := by
  obtain ⟨P,hP⟩ := power H B.κ
  obtain ⟨f,_,hf⟩ := restrictH C P
  let S := fun a d => ∃ z, graphValue B.r f a z ∧
    ∀ t, B.r t d ↔ B.r t B.support ∧ B.r t z
  have ds : Def₂ B.r S := by
    intro α x y
    unfold S
    repeat' first | apply graphC | apply D.mem | apply memC | apply D.ex | apply D.all | apply D.and | apply iffD
  have tot (a) (ha : B.r a P) : ∃! d, S a d := by
    obtain ⟨d,hd⟩ := cut H B.support (fun t => B.r t (h a).val) (k := 1)
      (Core.mem none (some 0)) (fun _ => (h a).val) (fun _ => Iff.rfl)
    refine ⟨d,⟨_,(hf _ _).mpr ⟨ha,rfl⟩,hd⟩,?_⟩
    rintro e ⟨z,hz,he⟩
    obtain ⟨_,rfl⟩ := (hf _ _).mp hz
    exact extSet H fun t => (he t).trans (hd t).symm
  obtain ⟨g,hg,eg⟩ := restriction H @ds P tot
  have out (X : B.Input) {a d} (ha : Names a X.val) (gd : graphValue B.r g a d) :
      Names d (action U h X) := by
    obtain ⟨_,z,hz,hd⟩ := (eg _ _).mp gd
    obtain ⟨_,rfl⟩ := (hf _ _).mp hz
    exact ⟨fun t ht => ((hd t).mp ht).1,fun b => (hd _).trans
      ((and_iff_right b.property).trans (action_spec U H h X ha b).symm)⟩
  refine ⟨g,fun X => ?_,fun z hz => ?_⟩
  · obtain ⟨a,ha⟩ := named U X
    obtain ⟨d,gd⟩ := (hg.1.1 a).mp ((hP a).mpr ha.1)
    exact ⟨a,d,ha,out X ha gd,gd⟩
  · obtain ⟨a,ha,d,hd⟩ := hg.2 z hz
    obtain ⟨X,hX⟩ := D01_09a1.inputOf U ((hP a).mp ha)
    exact ⟨X,a,d,hX,out X hX ⟨z,hz,hd⟩,hd⟩

variable {E : Short B} {rank : Rep B → Ordinal.{w}} {k : Ult E rank → M}

include H C in
theorem codeFactor
    (ev : ∀ (f : Fn B) (b : B.Lg) z, graphValue B.r (h f.val).val b.val z ↔
      z = (k (name E rank (f,b))).val)
    (A : V) (dom : ∀ p, B.r p A → ∃ x : Rep B, pairCode x p) :
    ∃ g, graphOn B.r g A ∧ ∀ p y, graphValue B.r g p y ↔
      B.r p A ∧ ∃ x : Rep B, pairCode x p ∧ y = (k (name E rank x)).val := by
  obtain ⟨a,ha⟩ := unionSet H A
  obtain ⟨d,hd⟩ := unionSet H a
  obtain ⟨g,_,hg⟩ := restrictH C d
  let S := fun p y => ∃ f b t, kuratowski B.r f b p ∧
    graphValue B.r g f t ∧ graphValue B.r t b y
  have ds : Def₂ B.r S := by
    intro α x y
    unfold S
    repeat' first | apply graphC | apply graphD | apply pairD | apply D.ex | apply D.and
  have val (p) (hp : B.r p A) (x : Rep B) (hx : pairCode x p) (y) :
      S p y ↔ y = (k (name E rank x)).val := by
    constructor
    · rintro ⟨f,b,t,hp',ht,hy⟩
      obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ hp' hx).mp rfl
      obtain ⟨_,rfl⟩ := (hg _ _).mp ht
      exact (ev x.1 x.2 y).mp hy
    · intro e
      refine ⟨_,_,_,hx,(hg _ _).mpr ⟨?_,rfl⟩,(ev x.1 x.2 y).mpr e⟩
      obtain ⟨s,hs,t,_,hp'⟩ := hx
      exact (hd _).mpr ⟨s,(ha _).mpr ⟨p,hp,(hp' _).mpr (.inl rfl)⟩,(hs _).mpr (.inl rfl)⟩
  have tot (p) (hp : B.r p A) : ∃! y, S p y := by
    obtain ⟨x,hx⟩ := dom p hp
    exact ⟨_,(val p hp x hx _).mpr rfl,fun y => (val p hp x hx y).mp⟩
  obtain ⟨l,hl,el⟩ := restriction H @ds A tot
  refine ⟨l,hl,fun p y => (el p y).trans (and_congr_right fun hp => ?_)⟩
  obtain ⟨x,hx⟩ := dom p hp
  exact ⟨fun hy => ⟨x,hx,(val p hp x hx y).mp hy⟩,by
    rintro ⟨z,hz,e⟩
    exact (val p hp z hz y).mpr e⟩

abbrev rel (B : Base V V) (M : Set V) := fun x y : M => B.r x.val y.val

include C in
theorem evalAbs (f a : M) (z : V) :
    graphValue B.r f.val a.val z ↔ ∃ y : M, y.val = z ∧ graphValue (rel B M) f a y := by
  have lift (x y t : M) (e : twoSet (rel B M) x y t) :
      twoSet B.r x.val y.val t.val := by
    intro w
    constructor
    · intro hw
      exact ((e ⟨w,C.1 hw t.property⟩).mp hw).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (e x).mpr (.inl rfl)
      · exact (e y).mpr (.inr rfl)
  have down (x y t : M) (e : twoSet B.r x.val y.val t.val) :
      twoSet (rel B M) x y t := fun w =>
    (e w.val).trans (or_congr Subtype.val_inj Subtype.val_inj)
  constructor
  · rintro ⟨p,hp,s,hs,t,ht,ep⟩
    have pm := C.1 hp f.property
    have sm := C.1 ((ep s).mpr (.inl rfl)) pm
    have tm := C.1 ((ep t).mpr (.inr rfl)) pm
    let y : M := ⟨z,C.1 ((ht z).mpr (.inr rfl)) tm⟩
    exact ⟨y,rfl,⟨p,pm⟩,hp,⟨s,sm⟩,down a a _ hs,⟨t,tm⟩,down a y _ ht,down _ _ _ ep⟩
  · rintro ⟨y,rfl,p,hp,s,hs,t,ht,ep⟩
    exact ⟨p.val,hp,s.val,lift _ _ _ hs,t.val,lift _ _ _ ht,lift _ _ _ ep⟩

variable (le : B.support = (h B.κ).val ∨ B.r B.support (h B.κ).val)

include C le in
theorem seedMem (b : B.Lg) : B.r b.val (h B.κ).val := by
  letI : Nonempty M := ⟨h B.κ⟩
  have ho : IsOrdinal (rel B M) (h B.κ) := by
    have e := C.2.2 (Core.ordinal (0 : Fin 1)) (fun _ => B.κ)
    exact e.mp B.small.ord
  rcases le with e|e
  · rw [← e]
    exact b.property
  · have s := C.1 e (h B.κ).property
    exact SeedOrdinal.transitive ho ⟨_,s⟩ e ⟨_,C.1 b.property s⟩ b.property

include C le U in
theorem evaluations :
    ∃ v : Rep B → M, ∀ (x : Rep B) z,
      graphValue B.r (h x.1.val).val x.2.val z ↔ z = (v x).val := by
  letI : Nonempty M := ⟨h B.κ⟩
  suffices ∀ x : Rep B, ∃ y : M, ∀ z,
      graphValue B.r (h x.1.val).val x.2.val z ↔ z = y.val by
    choose v hv using this
    exact ⟨v,hv⟩
  intro x
  let s : Fin 2 → V := ![x.1.val,B.κ]
  have fn : graphOn (rel B M) (h x.1.val) (h B.κ) :=
    (graphFormulas (rel B M) (h ∘ s) 0 1 1).2.2.1.mp
      ((C.2.2 (Core.functionGraph 0 1) s).mp
        ((graphFormulas B.r s 0 1 1).2.2.1.mpr ((fnReal U _).mpr x.1.property)))
  have hb := seedMem C le x.2
  let a : M := ⟨_,C.1 hb (h B.κ).property⟩
  obtain ⟨y,hy,ey⟩ := fn.1.2 a hb
  refine ⟨y,fun z => (evalAbs C (h x.1.val) a z).trans ?_⟩
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact congrArg Subtype.val (ey t ht)
  · rintro rfl
    exact ⟨y,rfl,hy⟩

def Transfers (E : Short B) (v : Rep B → M) : Prop :=
  ∀ {n} (p : TupleForm n) (x : Fin n → Rep B),
    Test E (fun t => Core.truth B.s p (fun i => value (x i).1 (t i))) (Prod.snd ∘ x) ↔
    Core.truth (rel B M) p (v ∘ x)

omit [Nonempty V] in
theorem descend (L : Laws E rank) (v : Rep B → M) (T : Transfers E v) :
    ∃ k : Ult E rank → M, (∀ x, k (name E rank x) = v x) ∧
      ∀ {n} (p : TupleForm n) s,
        Core.truth (edge E rank) p s ↔ Core.truth (rel B M) p (k ∘ s) := by
  have tr {n} (p : TupleForm n) (x : Fin n → Rep B) :=
    (L.los p x).trans (T p x)
  have sameV (x y : Rep B) : name E rank x = name E rank y ↔ v x = v y :=
    tr (Core.eq (0 : Fin 2) 1) ![x,y]
  have onto (y : Ult E rank) : ∃ x, name E rank x = y := by
    obtain ⟨_,x,rfl⟩ := y
    exact ⟨x,rfl⟩
  choose r hr using onto
  let k := v ∘ r
  have eq (x) : k (name E rank x) = v x := (sameV _ _).mp (hr _)
  refine ⟨k,eq,?_⟩
  intro n p s
  have hs : name E rank ∘ (r ∘ s) = s := funext fun i => hr _
  exact (congrArg (Core.truth (edge E rank) p) hs.symm).to_iff.trans (tr p (r ∘ s))

open FirstOrder.Language
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

include C le U in
theorem evaluateSimple (f : Fn B) (d : Option V)
    (hf : ∀ i, value f i = d.elim i.val id) (b : B.Lg) :
    graphValue B.r (h f.val).val b.val (d.elim b.val (Subtype.val ∘ h)) := by
  letI : Nonempty M := ⟨h B.κ⟩
  have hb := seedMem C le b
  let a : M := ⟨_,C.1 hb (h B.κ).property⟩
  apply (evalAbs C (h f.val) a _).mpr
  have t (x : V) (hx : B.r x B.κ) : graphValue B.r f.val x (d.elim x id) :=
    (valReal U f ⟨x,hx⟩ _).mpr (hf _)
  cases d with
  | none =>
    have e := C.2.2 (Core.ball (0 : Fin 2) (Core.eval (some 1) none none)) ![B.κ,f.val]
    simp only [Core.satisfies, Core.ball, univClause, Formula.realize_imp,
      memReal,realEval,Option.elim,Function.comp_apply] at e
    exact ⟨a,rfl,e.mp t a hb⟩
  | some q =>
    have e := C.2.2 (Core.ball (0 : Fin 3) (Core.eval (some 1) none (some 2))) ![B.κ,f.val,q]
    simp only [Core.satisfies, Core.ball, univClause, Formula.realize_imp,
      memReal,realEval,Option.elim,Function.comp_apply] at e
    exact ⟨h q,rfl,e.mp t a hb⟩

open private powerBound byInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes

include H in
theorem smallFunctions (ac : Core.satisfies B.r Core.choiceAx default)
    (hi : Core.satisfies B.r (Core.stronglyInaccessible ()) (fun _ => B.support)) :
    ∃ F l, isCardOf B.r F l ∧ B.r l B.support ∧
      ∀ f : Fn B, graphOn B.r f.val B.κ →
        (∀ i, Core.boolSubset B.r (value f i) B.κ) →
        (∀ i, graphValue B.r f.val i.val (value f i)) → B.r f.val F := by
  let _ := Core.interpret B.r
  have sl : Core.satisfies B.r (Core.strongLimit ()) (fun _ => B.support) := by
    simp only [Core.satisfies,Core.stronglyInaccessible,Formula.realize_inf] at hi
    exact hi.2
  have ok := (ordinalRealize B.r (fun _ => B.support) ()).2.1.mp B.large.ord
  have sk := byInj H ac ok B.lt (inclusionInjection H (a := B.κ) fun _ h => h)
  obtain ⟨P,hp⟩ := power H B.κ
  obtain ⟨Q,hq⟩ := power H P
  obtain ⟨R,hr⟩ := power H Q
  obtain ⟨F,hf⟩ := power H R
  have sp := powerBound H ac sl sk hp
  have sq := powerBound H ac sl sp hq
  have sr := powerBound H ac sl sq hr
  obtain ⟨l,cl,hl⟩ := powerBound H ac sl sr hf
  refine ⟨F,l,cl,hl,fun f fn sub ev => (hf _).mpr ?_⟩
  intro p h
  obtain ⟨x,hx,y,s,hs,t,ht,hp'⟩ := fn.2 p h
  have xy := (fn.1.2 x hx).unique (show graphValue B.r f.val x y from
    ⟨p,h,s,hs,t,ht,hp'⟩) (ev ⟨x,hx⟩)
  have xp := (hp x).mpr (SeedOrdinal.transitive B.small.ord x hx)
  have yp := (hp y).mpr (xy.symm ▸ sub ⟨x,hx⟩)
  apply (hr _).mpr
  intro u hu
  apply (hq _).mpr
  intro z hz
  rcases (hp' u).mp hu with rfl | rfl
  · rcases (hs z).mp hz with rfl|rfl <;> exact xp
  · rcases (ht z).mp hz with rfl|rfl
    · exact xp
    · exact yp

variable {j : V → Ult E rank} {I : Fn B}

include H U in
theorem modified (S : SeedOrdinal.Conclusions E rank j I)
    (el : letI : Nonempty (Ult E rank) := ⟨j B.κ⟩
          SetTheory.elementary B.r (edge E rank) j)
    (c : V → Fn B) (hc : ∀ q i, value (c q) i = q)
    (hj : ∀ q b, j q = name E rank (c q,b))
    {A} (hA : Present E rank I A) :
    ∃ (f : Fn B) (b : B.Lg), (∀ i, Core.boolSubset B.r (value f i) B.κ) ∧
      ∀ a : B.Lg, edge E rank (name E rank (I,a)) (name E rank (f,b)) ↔ B.r a.val A := by
  letI : Nonempty (Ult E rank) := ⟨j B.κ⟩
  obtain ⟨P,hp⟩ := power H B.κ
  obtain ⟨x,hx⟩ := hA
  have sub (y) (hy : edge E rank y x) : edge E rank y (j B.κ) := by
    obtain ⟨b,_,rfl⟩ := (hx y).mp hy
    rw [← U.cut]
    exact S.height.2 b
  have t := el (Core.univ ((Core.mem none (some (0 : Fin 2))).iff
    (Core.ball none (Core.mem none (some (some 1)))))) ![P,B.κ]
  simp only [Core.satisfies, Core.ball, univClause, Formula.realize_imp, Formula.realize_iff,
    memReal, Option.elim, Function.comp_apply] at t
  have hxP : edge E rank x (j P) := (t.mp hp x).mpr sub
  let b : B.Lg := ⟨B.κ,B.lt⟩
  rw [hj P b] at hxP
  obtain ⟨f,a,rfl,hf⟩ := S.bounded _ _ _ hxP B.κ
  refine ⟨f,a,fun i => ?_,fun d => (hx _).trans ?_⟩
  · rcases hf i with e|⟨z,hz⟩
    · rw [e]
      exact fun _ => id
    · rw [U.rel,hc] at hz
      exact (hp _).mp hz
  · constructor
    · rintro ⟨e,he,eq⟩
      exact S.injective eq ▸ he
    · exact fun hd => ⟨d,hd,rfl⟩

include H C in
theorem diagonal (F l : V) (card : isCardOf B.r F l) (hl : B.r l B.support) :
    ∃ A, Core.boolSubset B.r A B.support ∧ ∀ f, B.r f F → ∀ b : B.Lg,
      ∀ y, (∀ z, graphValue B.r (h f).val b.val z ↔ z = y) →
      ¬ ∀ a : B.Lg, B.r a.val y ↔ B.r a.val A := by
  obtain ⟨g,hg,rg,inj⟩ := card.2.1
  obtain ⟨m,hm⟩ := coding (B := B) H
  obtain ⟨d,_,hd⟩ := restrictH C F
  let bad := fun a => ∃ i b f t y, Codes.join B.r m i b a ∧ graphValue B.r g f i ∧
    graphValue B.r d f t ∧ graphValue B.r t b y ∧ B.r a y
  have db : D B.r (fun s : Unit → V => ¬ bad (s ())) := by
    unfold bad
    repeat' first | apply D.neg | apply joinD | apply graphC | apply graphD | apply D.mem | apply D.ex | apply D.and
  obtain ⟨_,p,v,hp⟩ := one (P := fun a => ¬ bad a) db
  obtain ⟨A,hA⟩ := cut H B.support _ p v hp
  refine ⟨A,fun a ha => ((hA a).mp ha).1,?_⟩
  intro f hf b y hy tr
  obtain ⟨i,hi⟩ := (hg.1.1 f).mp hf
  let j : B.Lg := ⟨i,SeedOrdinal.transitive B.large.ord l hl i ((rg i).mpr ⟨f,hi⟩)⟩
  let a := B.large.pair j b
  have yes : B.r a.val A := by
    apply (hA _).mpr
    refine ⟨a.property,?_⟩
    rintro ⟨i',b',f',t,y',hjoin,hg',hd',he,hm'⟩
    obtain ⟨rfl,rfl⟩ := (joinIff hm j b i' b').mp hjoin
    obtain rfl := inj f' f _ hg' hi
    obtain ⟨_,rfl⟩ := (hd _ _).mp hd'
    obtain rfl := (hy _).mp he
    exact ((hA _).mp ((tr a).mp hm')).2 ⟨_,_,_,_,_,hjoin,hg',hd',he,hm'⟩
  exact ((hA _).mp yes).2 ⟨_,_,_,_,_,(joinIff hm j b _ _).mpr ⟨rfl,rfl⟩,hi,
    (hd _ _).mpr ⟨hf,rfl⟩,(hy _).mpr rfl,(tr a).mpr yes⟩

structure Comparison (h : V → M) (E : Short B) (rank : Rep B → Ordinal.{w})
    (j : V → Ult E rank) (I : Fn B) (k : Ult E rank → M) : Prop where
  seeds : SeedOrdinal.Conclusions E rank j I
  constants : ∃ c : V → Fn B, (∀ q i, value (c q) i = q) ∧
    ∀ q a, j q = name E rank (c q,a)
  elem : letI : Nonempty (Ult E rank) := ⟨j B.κ⟩
         SetTheory.elementary B.r (edge E rank) j
  trans : ∀ {n} (p : TupleForm n) s,
    Core.truth (edge E rank) p s ↔ Core.truth (rel B M) p (k ∘ s)
  ev : ∀ (f : Fn B) (b : B.Lg) z, graphValue B.r (h f.val).val b.val z ↔
    z = (k (name E rank (f,b))).val
  fix : ∀ b, (k (name E rank (I,b))).val = b.val
  comp : ∀ q, k (j q) = h q

include U C le in
theorem compare (fr : Fragment B) (L : Laws E rank)
    (tr : ∀ v : Rep B → M, (∀ (x : Rep B) z,
      graphValue B.r (h x.1.val).val x.2.val z ↔ z = (v x).val) → Transfers E v) :
    ∃ j I k, Comparison h E rank j I k := by
  obtain ⟨v,hv⟩ := evaluations U C le
  obtain ⟨k,ke,kt⟩ := descend L v (tr v hv)
  obtain ⟨c,j,hc,hj,el,_⟩ := L.embedding
  obtain ⟨I,S⟩ := SeedOrdinal.seeds fr E rank c j hc hj
  refine ⟨j,I,k,S,⟨c,hc,hj⟩,?_,kt,?_,?_,?_⟩
  · rw [← U.rel]
    exact el
  · intro f b z
    rw [ke]
    exact hv (f,b) z
  · intro b
    rw [ke]
    exact ((hv (I,b) b.val).mp (evaluateSimple U C le I none
      (fun i => (S.identity i).trans (U.coord i)) b)).symm
  · intro q
    let a : B.Lg := ⟨B.κ,B.lt⟩
    rw [hj q a,ke]
    exact Subtype.ext ((hv (c q,a) (h q).val).mp
      (evaluateSimple U C le (c q) (some q) (hc q) a)).symm

variable (Dk : Comparison h E rank j I k)
include Dk

theorem memFactor (x y) : edge E rank x y ↔ B.r (k x).val (k y).val :=
  Dk.trans (Core.mem (0 : Fin 2) 1) ![x,y]

theorem injFactor : Function.Injective k := by
  intro x y
  have e : x = y ↔ k x = k y := Dk.trans (Core.eq (0 : Fin 2) 1) ![x,y]
  exact e.mpr

theorem presentOfImage {A} (sub : Core.boolSubset B.r A B.support)
    (im : ∃ x, (k x).val = A) : Present E rank I A := by
  obtain ⟨x,rfl⟩ := im
  refine ⟨x,fun y => (memFactor Dk y x).trans ?_⟩
  constructor
  · intro hy
    let b : B.Lg := ⟨_,sub _ hy⟩
    exact ⟨b,hy,injFactor Dk (Subtype.ext (Dk.fix b).symm)⟩
  · rintro ⟨b,hb,rfl⟩
    rwa [Dk.fix]

include H C U in
theorem missing (ac : Core.satisfies B.r Core.choiceAx default)
    (hi : Core.satisfies B.r (Core.stronglyInaccessible ()) (fun _ => B.support)) :
    ∃ A, Core.boolSubset B.r A B.support ∧ ¬ Present E rank I A := by
  obtain ⟨F,l,cl,hl,hF⟩ := smallFunctions H ac hi
  obtain ⟨A,sub,diag⟩ := diagonal H C F l cl hl
  refine ⟨A,sub,fun hA => ?_⟩
  obtain ⟨c,hc,hj⟩ := Dk.constants
  obtain ⟨f,b,hf,e⟩ := modified U H Dk.seeds Dk.elem c hc hj hA
  have fF := hF f ((fnReal U _).mpr f.property) hf (fun i => (valReal U f i _).mpr rfl)
  apply diag _ fF b _ (Dk.ev f b)
  intro a
  have w := (memFactor Dk (name E rank (I,a)) (name E rank (f,b))).symm.trans (e a)
  rwa [Dk.fix] at w

omit Dk in
include H in
theorem subsetLevel {R D : V → V → Prop} (hier : Core.hierarchy B.r R D)
    (dr : Def₂ B.r R) {L} (hL : D B.support L) {ξ A}
    (hξ : B.r ξ B.support) (ha : Core.boolSubset B.r A ξ) : B.r A L := by
  have ok := hier.2.1 _ _ hL
  have down {i x r} (oi : isOrdSet B.r i) (hx : B.r x i) (rr : R x r)
      (sub : setIncl B.r r x) : B.r r i := by
    rcases (ordinalComparison _ H r x (hier.1.2 x r rr).1 (ordMember oi hx)).2.2.2.1.mp sub with h|e
    · exact oi.1 x hx r h
    · exact e.symm ▸ hx
  let bad := fun x => ∃ z t, R x z ∧ B.r t z ∧ ¬ B.r t x
  have db : Reflection.D B.r (fun s : Unit → V => bad (s ())) := by
    unfold bad
    repeat' first | apply dr | apply Reflection.D.mem | apply Reflection.D.neg | apply Reflection.D.and | apply Reflection.D.ex
  obtain ⟨_,p,v,hp⟩ := one (P := bad) db
  obtain ⟨d,hd⟩ := cut H B.support _ p v hp
  have bounded (x) (hx : B.r x B.support) (z) (hz : R x z) : setIncl B.r z x := by
    intro t ht
    by_contra hn
    obtain ⟨b,hb,minb⟩ := ok.2.1 d (fun i hi => ((hd i).mp hi).1)
      ⟨x,(hd x).mpr ⟨hx,z,t,hz,ht,hn⟩⟩
    obtain ⟨bk,r,u,hr,hu,nu⟩ := (hd b).mp hb
    have ob := ordMember ok bk
    apply nu
    apply ((hier.1.2 b r hr).2.2.2 b ob).mpr _ u hu
    intro y hy w hw
    apply down ob hy hw
    intro s hs
    by_contra hns
    exact minb y ((hd y).mpr ⟨ok.1 _ bk _ hy,w,s,hw,hs,hns⟩) hy
  obtain ⟨r,hr,_⟩ := hier.1.1 A
  apply ((hier.2.2.2.1 _ _ hL).2.2.2.2.2 A r hr).mpr
  have sub : setIncl B.r r ξ := by
    apply ((hier.1.2 A r hr).2.2.2 ξ (ordMember ok hξ)).mpr
    intro i hi z hz
    exact down (ordMember ok hξ) (ha _ hi) hz (bounded i (ok.1 ξ hξ i (ha i hi)) z hz)
  rcases (ordinalComparison _ H r ξ (hier.1.2 A r hr).1 (ordMember ok hξ)).2.2.2.1.mp sub with h|e
  · exact ok.1 ξ hξ r h
  · exact e.symm ▸ hξ

def Covers (B : Base V V) {E : Short B} {rank : Rep B → Ordinal.{w}}
    (k : Ult E rank → M) :=
  Core.satisfies B.r (Core.stronglyInaccessible ()) (fun _ => B.support) →
    ∀ R D, Core.hierarchy B.r R D → Def₂ B.r R →
    ∀ L, D B.support L → (∀ x, B.r x L → x ∈ M) →
      ∀ x, B.r x L → ∃ y, (k y).val = x

include U H C in
theorem finishComparison (ac : Core.satisfies B.r Core.choiceAx default)
    (cover : Covers B (E := E) (rank := rank) k) :
    Factorization h E rank j I k := by
  refine ⟨Dk.seeds,Dk.elem,Dk.trans,Dk.ev,Dk.fix,Dk.comp,codeFactor H C Dk.ev,?_⟩
  intro hi R D hier dr K L _ hL incl
  have cv := cover hi R D hier dr L hL incl
  refine ⟨cv,?_,?_,missing U H C Dk ac hi⟩
  · intro A _ x _ y eq
    rw [memFactor Dk,Dk.comp,eq]
  · intro ξ hξ A sub
    exact presentOfImage Dk (fun i hi => (hier.2.1 _ _ hL).1 ξ hξ i (sub i hi))
      (cv A (subsetLevel H hier dr hL hξ sub))

omit Dk
variable (crit : Core.criticalPoint B.r M h B.κ)

include C le H in
theorem topMap (n : ℕ) :
    B.Maps (action U h) n (fun _ => True) (fun _ => True) := by
  cases n with
  | zero => exact Iff.rfl
  | succ m =>
    obtain ⟨X,hX⟩ := D01_09a1.inputOf U (a := B.κ) (fun _ => id)
    exact ⟨X,fun t => iff_of_true trivial ((hX.2 _).mp (tuple B.small.pair m t).property),
      fun t => iff_of_true trivial ((action_spec U H h X hX _).mpr (seedMem C le _))⟩

include C H crit in
theorem fixedMap (a : B.K) :
    B.Maps (action U h) 1 (fun t => B.r (t 0).val a.val)
      (fun t => B.r (t 0).val a.val) := by
  obtain ⟨X,hX⟩ := D01_09a1.inputOf U (SeedOrdinal.transitive B.small.ord _ a.property)
  refine ⟨X,fun t => hX.2 (t 0),fun t => ?_⟩
  exact ((action_spec U H h X hX (t 0)).trans (by rw [crit.2.2 _ a.property])).symm

include C crit in
theorem memberMap (X : B.Input) (a : B.K) : B.lift a ∈ action U h X ↔ a ∈ X.val := by
  let q := (named U X).choose
  have e : B.r a.val q ↔ B.r (h a.val).val (h q).val :=
    C.2.2 (Core.mem (0 : Fin 2) 1) ![a.val,q]
  rw [crit.2.2 _ a.property] at e
  exact e.symm.trans ((named U X).choose_spec.2 a)

include C H le in
theorem negMap {n A D} (m : B.Maps (action U h) n A D) :
    B.Maps (action U h) n (fun t => ¬ A t) (fun t => ¬ D t) := by
  cases n with
  | zero => exact not_congr m
  | succ n =>
    obtain ⟨X,hx,dx⟩ := m
    obtain ⟨a,ha⟩ := named U X
    obtain ⟨d,hd⟩ := cut H B.κ (fun t => ¬ B.r t a) (k := 1)
      (Core.mem none (some 0)).not (fun _ => a) (by
        intro x
        simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim])
    obtain ⟨Y,hy⟩ := D01_09a1.inputOf U (a := d) (fun x h => ((hd x).mp h).1)
    refine ⟨Y,fun t => ?_,fun t => ?_⟩
    · dsimp only; rw [hx,← ha.2,← hy.2,hd,and_iff_right (tuple B.small.pair n t).property]
    · have e := C.2.2 (Core.univ ((Core.mem none (some (0 : Fin 3))).iff
        (Core.mem none (some 1) ⊓ (Core.mem none (some 2)).not))) ![d,B.κ,a]
      simp only [Core.satisfies,univClause,Formula.realize_inf,Formula.realize_iff,
        Formula.realize_not,memReal,Option.elim,Function.comp_apply] at e
      let b := tuple B.large.pair n t
      have hb := seedMem C le b
      dsimp only; rw [dx,action_spec U H h X ha,action_spec U H h Y hy]
      exact ((e.mp hd ⟨_,C.1 hb (h B.κ).property⟩).trans (and_iff_right hb)).symm

include C H le in
theorem interMap {n A D P F} (m : B.Maps (action U h) n A D)
    (l : B.Maps (action U h) n P F) :
    B.Maps (action U h) n (fun t => A t ∧ P t) (fun t => D t ∧ F t) := by
  cases n with
  | zero => exact and_congr m l
  | succ n =>
    obtain ⟨X,hx,dx⟩ := m
    obtain ⟨Y,hy,dy⟩ := l
    obtain ⟨a,ha⟩ := named U X
    obtain ⟨b,hb⟩ := named U Y
    obtain ⟨d,hd⟩ := cut H a (fun t => B.r t b) (k := 1)
      (Core.mem none (some 0)) (fun _ => b) (fun _ => Iff.rfl)
    obtain ⟨Z,hz⟩ := D01_09a1.inputOf U (a := d) (fun x h => ha.1 x ((hd x).mp h).1)
    refine ⟨Z,fun t => ?_,fun t => ?_⟩
    · dsimp only; rw [hx,hy,← ha.2,← hb.2,← hz.2,hd]
    · have e := C.2.2 (Core.univ ((Core.mem none (some (0 : Fin 3))).iff
        (Core.mem none (some 1) ⊓ Core.mem none (some 2)))) ![d,a,b]
      simp only [Core.satisfies,univClause,Formula.realize_inf,Formula.realize_iff,
        memReal,Option.elim,Function.comp_apply] at e
      have hm := C.1 (seedMem C le (tuple B.large.pair n t)) (h B.κ).property
      dsimp only; rw [dx,dy,action_spec U H h X ha,action_spec U H h Y hb,action_spec U H h Z hz]
      exact (e.mp hd ⟨_,hm⟩).symm

include C le in
theorem assemble (Z : SetTheory.models B.r Core.ZFC)
    (laws : Preserves B (action U h))
    (complete : InternalComplete (⟨action U h,laws⟩ : Short B))
    (transfer : ∀ v : Rep B → M, (∀ (x : Rep B) z,
      graphValue B.r (h x.1.val).val x.2.val z ↔ z = (v x).val) →
      Transfers (⟨action U h,laws⟩ : Short B) v)
    (cover : ∀ (r : Rep B → Ordinal.{w}) j I k,
      Comparison h (⟨action U h,laws⟩ : Short B) r j I k →
      Covers B (E := ⟨action U h,laws⟩) (rank := r) k) :
    ∃ E : Extender B, Trace h E.toShort ∧ Fragment B ∧
      ∀ rank : Rep B → Ordinal.{w}, ClassCodes E.toShort rank ∧
        ∃ j I k, Factorization h E.toShort rank j I k := by
  have zf : modelsZF B.r := fun σ hσ => Z σ (.inr hσ)
  obtain ⟨g,hg⟩ := actionGraph U zf C laws
  let E : Extender B := ⟨⟨action U h,laws⟩,g,hg,complete⟩
  obtain ⟨fr,allRanks⟩ := classUltrapower.{u,w} U Z E.toShort g hg
  refine ⟨E,fun X _ ha => action_spec U zf h X ha,fr,fun r => ⟨(allRanks r).2,?_⟩⟩
  obtain ⟨j,I,k,d⟩ := compare U C le fr (allRanks r).1 transfer
  exact ⟨j,I,k,finishComparison U zf C d (Z _ (.inl rfl)) (cover r j I k d)⟩

end
end PC2D1.FND06.Factor

namespace PC2D1.FND06.Factor
open FirstOrder.Language
noncomputable section
variable {V : Type u} [Nonempty V] {B : Base V V} {M : Set V}
  {h : V → M} (U : UniverseBase B) (H : modelsZF B.r) (C : Core.classEmbedding B.r M h)
  (le : B.support = (h B.κ).val ∨ B.r B.support (h B.κ).val)
  {α β : Type}

/-- A single formula with a finite list of slots, read in the two models.
The same variables occur on both sides. The parameters are transported by h. -/
def Both (B : Base V V) (h : V → M) (P : (α → V) → Prop) (Q : (α → M) → Prop) :=
  ∃ (ι : Type) (_ : Finite ι) (p : Form ι) (f : ι → α ⊕ V),
    (∀ s, Core.truth B.r p (Sum.elim s id ∘ f) ↔ P s) ∧
    (∀ s, Core.truth (rel B M) p (Sum.elim s h ∘ f) ↔ Q s)

namespace Both
variable {P R : (α → V) → Prop} {Q S : (α → M) → Prop}

theorem cong (d : Both B h P Q) (e : ∀ s, P s ↔ R s) (i : ∀ s, Q s ↔ S s) :
    Both B h R S := by
  rwa [show R = P from funext fun s => propext (e s).symm,
    show S = Q from funext fun s => propext (i s).symm]

theorem and (d : Both B h P Q) (e : Both B h R S) :
    Both B h (fun s => P s ∧ R s) (fun s => Q s ∧ S s) := by
  obtain ⟨ι,_,p,f,a,b⟩ := d
  obtain ⟨κ,_,q,g,c,d⟩ := e
  let _ := Core.interpret B.r
  let _ := Core.interpret (rel B M)
  exact ⟨ι ⊕ κ,inferInstance,Formula.relabel Sum.inl p ⊓ Formula.relabel Sum.inr q,
    Sum.elim f g,fun s => Formula.realize_inf.trans
      (and_congr (Formula.realize_relabel.trans (a s)) (Formula.realize_relabel.trans (c s))),
    fun s => Formula.realize_inf.trans
      (and_congr (Formula.realize_relabel.trans (b s)) (Formula.realize_relabel.trans (d s)))⟩

theorem neg (d : Both B h P Q) : Both B h (fun s => ¬ P s) (fun s => ¬ Q s) := by
  obtain ⟨ι,i,p,f,a,b⟩ := d
  let _ := Core.interpret B.r
  let _ := Core.interpret (rel B M)
  exact ⟨ι,i,p.not,f,fun s => Formula.realize_not.trans (not_congr (a s)),
    fun s => Formula.realize_not.trans (not_congr (b s))⟩

theorem imp (d : Both B h P Q) (e : Both B h R S) :
    Both B h (fun s => P s → R s) (fun s => Q s → S s) :=
  (d.and e.neg).neg.cong (fun _ => by simp) (fun _ => by simp)

theorem iffB (d : Both B h P Q) (e : Both B h R S) :
    Both B h (fun s => P s ↔ R s) (fun s => Q s ↔ S s) :=
  ((d.imp e).and (e.imp d)).cong (fun _ => iff_iff_implies_and_implies.symm)
    (fun _ => iff_iff_implies_and_implies.symm)

theorem or (d : Both B h P Q) (e : Both B h R S) :
    Both B h (fun s => P s ∨ R s) (fun s => Q s ∨ S s) :=
  (d.neg.imp e).cong (fun _ => by tauto) (fun _ => by tauto)

theorem ex {A : (α → V) → V → Prop} {D : (α → M) → M → Prop}
    (d : Both B h (fun s : Option α → V => A (s ∘ some) (s none))
      (fun s : Option α → M => D (s ∘ some) (s none))) :
    Both B h (fun s => ∃ x, A s x) (fun s => ∃ x, D s x) := by
  obtain ⟨ι,i,p,f,a,b⟩ := d
  let g : ι → α ⊕ V := fun j => (f j).elim (fun o => o.elim (.inr B.κ) Sum.inl) Sum.inr
  let r : ι → Option ι := fun j => (f j).elim (fun o => o.map fun _ => j) (fun _ => some j)
  have aux {W : Type u} (m : W → W → Prop) (k : V → W) (s : α → W) :
      Core.truth m (Core.exist (Formula.relabel r p)) (Sum.elim s k ∘ g) ↔
      ∃ x, Core.truth m p (Sum.elim (fun j : Option α => j.elim x s) k ∘ f) := by
    let _ := Core.interpret m
    unfold Core.truth
    refine (existClause _ _).trans (exists_congr fun x => Formula.realize_relabel.trans ?_)
    apply iff_of_eq
    congr 1
    funext j
    simp only [Function.comp_apply,r,g]
    cases hj : f j with
    | inr => simp [hj]
    | inl o => cases o <;> simp [hj]
  exact ⟨ι,i,Core.exist (Formula.relabel r p),g,
    fun s => (aux _ id s).trans (exists_congr fun x => a (fun j => j.elim x s)),
    fun s => (aux _ h s).trans (exists_congr fun x => b (fun j => j.elim x s))⟩

theorem all {A : (α → V) → V → Prop} {D : (α → M) → M → Prop}
    (d : Both B h (fun s : Option α → V => A (s ∘ some) (s none))
      (fun s : Option α → M => D (s ∘ some) (s none))) :
    Both B h (fun s => ∀ x, A s x) (fun s => ∀ x, D s x) :=
  (ex (A := fun s x => ¬ A s x) (D := fun s x => ¬ D s x) d.neg).neg.cong
    (fun _ => by simp) (fun _ => by simp)

theorem mem (x y : α) :
    Both B h (fun s => B.r (s x) (s y)) (fun s => rel B M (s x) (s y)) :=
  ⟨Fin 2,inferInstance,Core.mem 0 1,![.inl x,.inl y],fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem eq (x y : α) :
    Both B h (fun s => s x = s y) (fun s => s x = s y) :=
  ⟨Fin 2,inferInstance,Core.eq 0 1,![.inl x,.inl y],fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem bound (x : α) (c : V) :
    Both B h (fun s => B.r (s x) c) (fun s => rel B M (s x) (h c)) :=
  ⟨Fin 2,inferInstance,Core.mem 0 1,![.inl x,.inr c],fun _ => Iff.rfl,fun _ => Iff.rfl⟩

include C in
theorem transport [Finite α] (d : Both B h P Q) : (∀ s, P s) ↔ ∀ s, Q s := by
  obtain ⟨ι,i,p,f,a,b⟩ := d
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let r : ι → Fin n ⊕ α := fun j => (f j).elim Sum.inr (fun _ => .inl (e j))
  let v : Fin n → V := fun j => (f (e.symm j)).elim (fun _ => B.κ) id
  have aux {W : Type u} (m : W → W → Prop) (k : V → W) :
      Core.truth m (Formula.iAlls α (Formula.relabel r p)) (k ∘ v) ↔
      ∀ s, Core.truth m p (Sum.elim s k ∘ f) := by
    let _ := Core.interpret m
    unfold Core.truth
    refine Formula.realize_iAlls.trans (forall_congr' fun s => Formula.realize_relabel.trans ?_)
    apply iff_of_eq
    congr 1
    funext j
    simp only [Function.comp_apply,r]
    cases hj : f j with
    | inl => rfl
    | inr => simp [v,hj]
  exact ((aux B.r id).trans (forall_congr' a)).symm.trans
    ((C.2.2 _ v).trans ((aux (rel B M) h).trans (forall_congr' b)))
end Both

namespace Both

theorem pair (x y z : α) :
    Both B h (fun s => kuratowski B.r (s x) (s y) (s z))
      (fun s => kuratowski (rel B M) (s x) (s y) (s z)) := by
  let _ : Nonempty M := ⟨h B.κ⟩
  exact ⟨Fin 3,inferInstance,Core.pair 0 1 2,![.inl x,.inl y,.inl z],
    fun _ => (graphFormulas _ _ 0 1 2).1,fun _ => (graphFormulas _ _ 0 1 2).1⟩

theorem graph (g : V) (x y : α) :
    Both B h (fun s => graphValue B.r g (s x) (s y))
      (fun s => graphValue (rel B M) (h g) (s x) (s y)) := by
  let _ : Nonempty M := ⟨h B.κ⟩
  exact ⟨Fin 3,inferInstance,Core.eval 0 1 2,![.inr g,.inl x,.inl y],
    fun _ => (graphFormulas _ _ 0 1 2).2.1,fun _ => (graphFormulas _ _ 0 1 2).2.1⟩

theorem joins (g : V) (x y z : α) :
    Both B h (fun s => Codes.join B.r g (s x) (s y) (s z))
      (fun s => Codes.join (rel B M) (h g) (s x) (s y) (s z)) := by
  unfold Codes.join
  apply Both.ex
  exact (Both.pair (some x) (some y) none).and (Both.graph g none (some z))

theorem maximum (x y z : α) :
    Both B h (fun s => Maximum B.r (s x) (s y) (s z))
      (fun s => Maximum (rel B M) (s x) (s y) (s z)) := by
  unfold Maximum
  repeat' first | apply Both.eq | apply Both.mem | apply Both.and | apply Both.or

theorem before (x y z w : α) :
    Both B h (fun s => PairBefore B.r (s x) (s y) (s z) (s w))
      (fun s => PairBefore (rel B M) (s x) (s y) (s z) (s w)) := by
  unfold PairBefore
  repeat' first | apply Both.maximum | apply Both.eq | apply Both.mem | apply Both.and | apply Both.or | apply Both.ex

theorem dec (g : V) (n : ℕ) (x : α) (t : Fin (n+1) → α) :
    Both B h (fun s => Codes.decode B.r g n (s x) (s ∘ t))
      (fun s => Codes.decode (rel B M) (h g) n (s x) (s ∘ t)) := by
  induction n generalizing α with
  | zero => exact Both.eq (t 0) x
  | succ n ih =>
    simp only [Codes.decode, Function.comp_apply]
    apply Both.ex
    exact (Both.joins g none (some (t _)) (some x)).and (ih none (fun i => some (t i.castSucc)))

theorem restrict (n : ℕ) (f : Fin n → α) :
    Both B h (fun s => ∀ i, B.r (s (f i)) B.κ)
      (fun s => ∀ i, rel B M (s (f i)) (h B.κ)) := by
  let _ := Core.interpret B.r
  let _ := Core.interpret (rel B M)
  exact ⟨Option (Fin n),inferInstance,Formula.iInf (fun i : Fin n => Core.mem (some i) none),
    fun i => i.elim (.inr B.κ) (Sum.inl ∘ f),fun _ => Formula.realize_iInf,
    fun _ => Formula.realize_iInf⟩

end Both

include C le in
def seedPoint (b : B.Lg) : M := ⟨b.val,C.1 (seedMem C le b) (h B.κ).property⟩

def PairLaw {W : Type u} (r : W → W → Prop) (g x y : W) :=
  ∃ z, Codes.join r g x y z ∧ (∀ w, Codes.join r g x y w → w = z) ∧
    ∀ t, r t z ↔ ∃ a b, PairBefore r a b x y ∧ Codes.join r g a b t

variable {g : V} (cg : ∀ x y z, Codes.join B.r g x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z)

include C cg le in
theorem targetPair (x y : B.Lg) :
    PairLaw (rel B M) (h g) (seedPoint C le x) (seedPoint C le y) := by
  have d : Both B h (fun s : Fin 2 → V =>
      B.r (s 0) B.κ → B.r (s 1) B.κ → PairLaw B.r g (s 0) (s 1))
      (fun s => rel B M (s 0) (h B.κ) → rel B M (s 1) (h B.κ) →
        PairLaw (rel B M) (h g) (s 0) (s 1)) := by
    unfold PairLaw
    repeat' first | apply Both.joins | apply Both.before | apply Both.eq | apply Both.mem |
      apply Both.bound | apply Both.and | apply Both.imp | apply Both.iffB | apply Both.ex | apply Both.all
  refine (Both.transport C d).mp ?_ ![seedPoint C le x,seedPoint C le y]
    (seedMem C le x) (seedMem C le y)
  intro s hx hy
  let a : B.Lg := ⟨_,B.incl _ hx⟩
  let b : B.Lg := ⟨_,B.incl _ hy⟩
  refine ⟨_,(cg _ _ _).mpr ⟨a,b,rfl,rfl,rfl⟩,?_,?_⟩
  · intro w hw
    obtain ⟨i,j,hi,hj,rfl⟩ := (cg _ _ _).mp hw
    rw [show i = a from Subtype.ext hi,show j = b from Subtype.ext hj]
  · intro t
    constructor
    · intro ht
      obtain ⟨i,j,e⟩ := B.large.onto ⟨t,SeedOrdinal.transitive B.large.ord _ (B.large.pair a b).property t ht⟩
      have et : (B.large.pair i j).val = t := congrArg Subtype.val e
      exact ⟨_,_,(B.large.order i j a b).mp (et.symm ▸ ht),(cg _ _ _).mpr ⟨i,j,rfl,rfl,et⟩⟩
    · rintro ⟨i,j,lt,hj⟩
      obtain ⟨c,d,rfl,rfl,rfl⟩ := (cg _ _ _).mp hj
      exact (B.large.order c d a b).mpr lt


include C in
theorem pairAbs (x y z : M) :
    kuratowski B.r x.val y.val z.val ↔ kuratowski (rel B M) x y z := by
  have t (a b p : M) : twoSet B.r a.val b.val p.val ↔ twoSet (rel B M) a b p := by
    constructor
    · exact fun d w => (d w.val).trans (or_congr Subtype.val_inj Subtype.val_inj)
    · intro d w
      constructor
      · intro hw
        exact ((d ⟨w,C.1 hw p.property⟩).mp hw).imp (congrArg Subtype.val) (congrArg Subtype.val)
      · rintro (rfl|rfl)
        · exact (d a).mpr (.inl rfl)
        · exact (d b).mpr (.inr rfl)
  constructor
  · rintro ⟨a,ha,b,hb,hz⟩
    let i : M := ⟨a,C.1 ((hz a).mpr (.inl rfl)) z.property⟩
    let j : M := ⟨b,C.1 ((hz b).mpr (.inr rfl)) z.property⟩
    exact ⟨i,(t _ _ _).mp ha,j,(t _ _ _).mp hb,(t i j _).mp hz⟩
  · rintro ⟨a,ha,b,hb,hz⟩
    exact ⟨_,(t _ _ _).mpr ha,_,(t _ _ _).mpr hb,(t _ _ _).mpr hz⟩

include C in
theorem joinAbs (f x y z : M) :
    Codes.join B.r f.val x.val y.val z.val ↔ Codes.join (rel B M) f x y z := by
  constructor
  · rintro ⟨p,hp,hv⟩
    have pm : p ∈ M := by
      obtain ⟨q,hq,s,hs,t,_,e⟩ := hv
      exact C.1 ((hs p).mpr (.inl rfl)) (C.1 ((e s).mpr (.inl rfl)) (C.1 hq f.property))
    let i : M := ⟨p,pm⟩
    obtain ⟨w,hw,ew⟩ := (evalAbs C f i z.val).mp hv
    exact ⟨i,(pairAbs C x y i).mp hp,(Subtype.ext hw : w = z) ▸ ew⟩
  · rintro ⟨p,hp,hv⟩
    exact ⟨p.val,(pairAbs C _ _ _).mpr hp,(evalAbs C _ _ _).mpr ⟨z,rfl,hv⟩⟩

omit [Nonempty V] in
theorem beforeAbs (i j x y : M) :
    PairBefore (rel B M) i j x y ↔ PairBefore B.r i.val j.val x.val y.val := by
  have mx (a b c : M) :
      Maximum (rel B M) a b c ↔ Maximum B.r a.val b.val c.val := by
    simp only [Maximum,rel,Subtype.val_inj]
  have lift (a b : M) (c : V) (e : Maximum B.r a.val b.val c) : c ∈ M := by
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact a.property
    · exact b.property
  constructor
  · rintro ⟨a,b,ha,hb,e⟩
    refine ⟨_,_,(mx _ _ _).mp ha,(mx _ _ _).mp hb,?_⟩
    simpa only [Subtype.val_inj] using e
  · rintro ⟨a,b,ha,hb,e⟩
    refine ⟨⟨a,lift _ _ _ ha⟩,⟨b,lift _ _ _ hb⟩,(mx _ _ _).mpr ha,(mx _ _ _).mpr hb,?_⟩
    simpa only [rel,Subtype.ext_iff] using e

omit [Nonempty V] in
theorem earlier {i j : V} (x y : B.Lg) (p : PairBefore B.r i j x.val y.val) :
    B.r i B.support ∧ B.r j B.support := by
  obtain ⟨a,b,ha,hb,lt⟩ := p
  have tr := SeedOrdinal.transitive B.large.ord
  have bb : B.r b B.support := by
    rcases hb with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact x.property
    · exact y.property
  have aa : B.r a B.support := by
    rcases lt with l|⟨rfl,_⟩
    · exact tr _ bb _ l
    · exact bb
  rcases ha with ⟨rfl,e|l⟩|⟨rfl,l⟩
  · exact ⟨aa,e.symm ▸ aa⟩
  · exact ⟨aa,tr _ aa _ l⟩
  · exact ⟨tr _ aa _ l,aa⟩

include H C cg le in
theorem pairAgreement (x y : B.Lg) :
    Codes.join (rel B M) (h g) (seedPoint C le x) (seedPoint C le y)
      (seedPoint C le (B.large.pair x y)) := by
  let bad := fun z => ∃ i j, Codes.join B.r g i j z ∧ ¬ Codes.join B.r (h g).val i j z
  have db : D B.r (fun s : Unit → V => bad (s ())) := by
    unfold bad
    repeat' first | apply joinD | apply D.ex | apply D.and | apply D.neg
  obtain ⟨_,p,v,hp⟩ := one (P := bad) db
  obtain ⟨d,hd⟩ := cut H B.support _ p v hp
  have ok := (ordinalRealize B.r (fun _ => B.support) ()).2.1.mp B.large.ord
  apply (joinAbs C _ _ _ _).mp
  by_contra fail
  obtain ⟨b,hb,minb⟩ := ok.2.1 d (fun i hi => ((hd i).mp hi).1)
    ⟨_,(hd _).mpr ⟨(B.large.pair x y).property,_,_,(cg _ _ _).mpr ⟨x,y,rfl,rfl,rfl⟩,fail⟩⟩
  obtain ⟨_,i,j,hij,no⟩ := (hd b).mp hb
  obtain ⟨a,c,rfl,rfl,rfl⟩ := (cg _ _ _).mp hij
  have ih (s t : B.Lg) (lt : PairBefore B.r s.val t.val a.val c.val) :
      Codes.join (rel B M) (h g) (seedPoint C le s) (seedPoint C le t)
        (seedPoint C le (B.large.pair s t)) := by
    apply (joinAbs C _ _ _ _).mp
    by_contra ne
    exact minb _ ((hd _).mpr ⟨(B.large.pair s t).property,_,_,
      (cg _ _ _).mpr ⟨s,t,rfl,rfl,rfl⟩,ne⟩) ((B.large.order _ _ _ _).mpr lt)
  obtain ⟨z,hz,_,pred⟩ := targetPair C le cg a c
  have eqz : z.val = (B.large.pair a c).val := by
    apply extSet H
    intro u
    constructor
    · intro hu
      let w : M := ⟨u,C.1 hu z.property⟩
      obtain ⟨s,t,lt,e⟩ := (pred w).mp hu
      have lt' := (beforeAbs (B := B) _ _ _ _).mp lt
      obtain ⟨hs,ht⟩ := earlier a c lt'
      let r : B.Lg := ⟨_,hs⟩
      let q : B.Lg := ⟨_,ht⟩
      obtain ⟨_,_,uniq,_⟩ := targetPair C le cg r q
      have eq : u = (B.large.pair r q).val :=
        congrArg Subtype.val ((uniq w e).trans (uniq _ (ih r q lt')).symm)
      rw [eq]
      exact (B.large.order _ _ _ _).mpr lt'
    · intro hu
      obtain ⟨s,t,e⟩ := B.large.onto ⟨u,ok.1 _ (B.large.pair a c).property _ hu⟩
      have eu : (B.large.pair s t).val = u := congrArg Subtype.val e
      rw [← eu] at hu ⊢
      have lt := (B.large.order _ _ _ _).mp hu
      exact (pred (seedPoint C le (B.large.pair s t))).mpr ⟨seedPoint C le s,seedPoint C le t,
        (beforeAbs (B := B) _ _ _ _).mpr lt,ih s t lt⟩
  apply no
  rw [← eqz]
  exact (joinAbs C _ _ _ _).mpr hz

include cg in
theorem smallDecode {n} (t : Fin (n+1) → B.K) (z : V) :
    Codes.decode B.r g n z (Subtype.val ∘ t) ↔ z = (tuple B.small.pair n t).val := by
  induction n generalizing z with
  | zero => exact eq_comm
  | succ n ih =>
    let a := tuple B.small.pair n (fun i => t i.castSucc)
    let b := t (Fin.last _)
    rw [Codes.decode,PreExtender.tuple,B.restrictPair]
    constructor
    · rintro ⟨p,hp,d⟩
      have ep : p = a.val := (ih (fun i => t i.castSucc) p).mp d
      obtain ⟨x,y,hx,hy,rfl⟩ := (cg _ _ _).mp hp
      rw [show x = B.lift a from Subtype.ext (hx.trans ep),
          show y = B.lift b from Subtype.ext hy]
      rfl
    · rintro rfl
      exact ⟨_,(cg _ _ _).mpr ⟨B.lift a,B.lift b,rfl,rfl,rfl⟩,
        (ih (fun i => t i.castSucc) _).mpr rfl⟩

include H C cg le in
theorem largeDecode {n} (t : Fin (n+1) → B.Lg) (z : M) :
    Codes.decode (rel B M) (h g) n z (seedPoint C le ∘ t) ↔
      z = seedPoint C le (tuple B.large.pair n t) := by
  induction n generalizing z with
  | zero => exact eq_comm
  | succ n ih =>
    let a := tuple B.large.pair n (fun i => t i.castSucc)
    let b := t (Fin.last _)
    obtain ⟨_,_,uniq,_⟩ := targetPair C le cg a b
    rw [Codes.decode,PreExtender.tuple]
    constructor
    · rintro ⟨p,hp,d⟩
      obtain rfl := (ih (fun i => t i.castSucc) p).mp d
      exact (uniq _ hp).trans (uniq _ (pairAgreement H C le cg a b)).symm
    · rintro rfl
      exact ⟨_,pairAgreement H C le cg a b,(ih (fun i => t i.castSucc) _).mpr rfl⟩

theorem Both.reindex {P : (α → V) → Prop} {Q : (α → M) → Prop}
    (d : Both B h P Q) (u : α → β) :
    Both B h (fun s => P (s ∘ u)) (fun s => Q (s ∘ u)) := by
  obtain ⟨ι,i,p,f,a,b⟩ := d
  refine ⟨ι,i,p,Sum.map u id ∘ f,fun s => ?_,fun s => ?_⟩
  · refine Iff.trans ?_ (a (s ∘ u))
    apply iff_of_eq
    congr 1
    funext j
    simp only [Function.comp_apply]
    cases f j <;> rfl
  · refine Iff.trans ?_ (b (s ∘ u))
    apply iff_of_eq
    congr 1
    funext j
    simp only [Function.comp_apply]
    cases f j <;> rfl

variable (fr : Fragment B)

include fr U in
theorem separateBoth {n} {P : (Fin (n+1) → V) → Prop} {Q : (Fin (n+1) → M) → Prop}
    (d : Both B h P Q) :
    ∃ a, Core.boolSubset B.r a B.κ ∧ ∀ t : Fin (n+1) → B.K,
      B.r (tuple B.small.pair n t).val a ↔ P (Subtype.val ∘ t) := by
  obtain ⟨ι,i,p,f,a,_⟩ := d
  let r : ι → Fin (n+1) ⊕ ι := fun j => (f j).elim Sum.inl (fun _ => .inr j)
  let v : ι → V := fun j => (f j).elim (fun _ => B.κ) id
  obtain ⟨x,hx,tx⟩ := fr.separate (Formula.relabel r p) v
  rw [U.rel,U.cut] at hx
  refine ⟨x,hx,fun t => ?_⟩
  have e := tx t
  rw [U.rel,U.coord] at e
  let _ := Core.interpret B.r
  refine e.trans (Formula.realize_relabel.trans (Iff.trans ?_ (a (Subtype.val ∘ t))))
  apply iff_of_eq
  unfold Core.truth
  congr 1
  funext j
  simp only [Function.comp_apply,r]
  cases hj : f j with
  | inl => simp [U.coord]
  | inr => simp [v,hj]

include U H C le cg fr in
theorem mapsBoth {n} {P : (Fin n → V) → Prop} {Q : (Fin n → M) → Prop}
    (d : Both B h P Q) :
    B.Maps (action U h) n (fun t => P (Subtype.val ∘ t)) (fun t => Q (seedPoint C le ∘ t)) := by
  cases n with
  | zero =>
    have e := Both.transport C d
    exact ⟨fun p => e.mp (fun t => (Subsingleton.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → B.K)) t) ▸ p) _,
      fun q => e.mpr (fun t => (Subsingleton.elim (seedPoint C le ∘ (Fin.elim0 : Fin 0 → B.Lg)) t) ▸ q) _⟩
  | succ m =>
    obtain ⟨a,ha,ta⟩ := separateBoth U fr d
    obtain ⟨X,hx⟩ := D01_09a1.inputOf U ha
    refine ⟨X,fun t => (ta t).symm.trans (hx.2 _),fun t => ?_⟩
    let r := Both.restrict (B := B) (h := h) (m+1) some
    have eq := Both.transport C
      (r.imp ((Both.dec g m none some).imp ((Both.bound none a).iffB (d.reindex some))))
    have src : ∀ s : Option (Fin (m+1)) → V, (∀ i, B.r (s (some i)) B.κ) →
        Codes.decode B.r g m (s none) (s ∘ some) → (B.r (s none) a ↔ P (s ∘ some)) := by
      intro s hs dec
      let w : Fin (m+1) → B.K := fun i => ⟨_,hs i⟩
      rw [(smallDecode cg w _).mp dec]
      exact ta w
    let u := seedPoint C le ∘ t
    let b := tuple B.large.pair m t
    let y : Option (Fin (m+1)) → M := fun j => j.elim (seedPoint C le b) u
    exact (eq.mp src y (fun i => seedMem C le (t i))
      ((largeDecode H C le cg t _).mpr rfl)).symm.trans (action_spec U H h X hx b).symm

def readsAt {W : Type u} (r : W → W → Prop) (g a : W) {n : ℕ} (t : Fin (n+1) → W) :=
  ∃ z, Codes.decode r g n z t ∧ r z a

include U H C le cg in
theorem presentRelation {n A D} (m : B.Maps (action U h) (n+1) A D) :
    ∃ P Q, Both B h P Q ∧ (∀ t, A t ↔ P (Subtype.val ∘ t)) ∧
      ∀ t, D t ↔ Q (seedPoint C le ∘ t) := by
  obtain ⟨X,hx,dx⟩ := m
  obtain ⟨a,ha⟩ := named U X
  refine ⟨readsAt B.r g a,readsAt (rel B M) (h g) (h a),?_,fun t => ?_,fun t => ?_⟩
  · unfold readsAt
    apply Both.ex
    exact (Both.dec g n none some).and (Both.bound none a)
  · unfold readsAt
    simp only [smallDecode cg,exists_eq_left]
    exact (hx t).trans (ha.2 _).symm
  · unfold readsAt
    simp only [largeDecode H C le cg,exists_eq_left]
    exact (dx t).trans (action_spec U H h X ha _)

include U H C le cg fr in
theorem realizeMap {n} {P : (Fin n → V) → Prop} {Q : (Fin n → M) → Prop}
    {A : (Fin n → B.K) → Prop} {D : (Fin n → B.Lg) → Prop}
    (d : Both B h P Q) (a : ∀ t, A t ↔ P (Subtype.val ∘ t))
    (b : ∀ t, D t ↔ Q (seedPoint C le ∘ t)) : B.Maps (action U h) n A D := by
  rw [show A = _ from funext fun t => propext (a t),
      show D = _ from funext fun t => propext (b t)]
  exact mapsBoth U H C le cg fr d

include U H C le cg fr in
theorem substMap {n m A D} (d : B.Maps (action U h) n A D) (f : Fin n → Fin m) :
    B.Maps (action U h) m (fun t => A (t ∘ f)) (fun t => D (t ∘ f)) := by
  cases n with
  | zero =>
    have e (t : Fin m → B.K) : A (t ∘ f) ↔ A Fin.elim0 := by rw [Subsingleton.elim (t ∘ f) Fin.elim0]
    have l (t : Fin m → B.Lg) : D (t ∘ f) ↔ A Fin.elim0 := by
      rw [Subsingleton.elim (t ∘ f) Fin.elim0]
      exact Iff.symm d
    by_cases p : A Fin.elim0
    · rw [show (fun t => A (t ∘ f)) = (fun _ => True) from
        funext fun t => propext (iff_of_true ((e t).mpr p) trivial),
        show (fun t => D (t ∘ f)) = (fun _ => True) from
        funext fun t => propext (iff_of_true ((l t).mpr p) trivial)]
      exact topMap U H C le m
    · rw [show (fun t => A (t ∘ f)) = (fun _ => ¬ True) from
        funext fun t => propext (iff_of_false (mt (e t).mp p) (fun h => h trivial)),
        show (fun t => D (t ∘ f)) = (fun _ => ¬ True) from
        funext fun t => propext (iff_of_false (mt (l t).mp p) (fun h => h trivial))]
      exact negMap U H C le (topMap U H C le m)
  | succ n =>
    obtain ⟨P,Q,p,a,b⟩ := presentRelation U H C le cg d
    exact realizeMap U H C le cg fr (p.reindex f) (fun t => a _) (fun t => b _)

omit [Nonempty V] in
theorem snocMap {X : Type*} {Y : Type u} (k : X → Y) {n} (t : Fin n → X) (b : X) :
    k ∘ Fin.snoc (α := fun _ => X) t b =
      Fin.snoc (α := fun _ => Y) (k ∘ t) (k b) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

include U H C le cg fr in
theorem boundedMap {n A D} (m : B.Maps (action U h) (n+1) A D) (i : Fin n) :
    B.Maps (action U h) n (project (fun x y => B.r x.val y.val) i A)
      (project (fun x y => B.r x.val y.val) i D) := by
  obtain ⟨P,Q,p,a,b⟩ := presentRelation U H C le cg m
  let R := fun t : Fin n → V => ∃ z, B.r z (t i) ∧ P (Fin.snoc (α := fun _ => V) t z)
  let S := fun t : Fin n → M => ∃ z, rel B M z (t i) ∧ Q (Fin.snoc (α := fun _ => M) t z)
  have d : Both B h R S := by
    unfold R S
    apply Both.ex
    apply Both.and
    · exact Both.mem none (some i)
    · let f := Fin.snoc (α := fun _ => Option (Fin n)) some none
      exact (p.reindex f).cong (fun s => by rw [show s ∘ f = _ from snocMap s some none])
        (fun s => by rw [show s ∘ f = _ from snocMap s some none])
  refine realizeMap U H C le cg fr d (fun t => ?_) (fun t => ?_)
  · unfold R project
    simp only [a,snocMap]
    constructor
    · rintro ⟨z,hz,e⟩
      exact ⟨_,hz,e⟩
    · rintro ⟨z,hz,e⟩
      exact ⟨⟨_,SeedOrdinal.transitive B.small.ord _ (t i).property z hz⟩,hz,e⟩
  · unfold S project
    simp only [b,snocMap]
    constructor
    · rintro ⟨z,hz,e⟩
      exact ⟨seedPoint C le z,hz,e⟩
    · rintro ⟨z,hz,e⟩
      exact ⟨⟨_,SeedOrdinal.transitive B.large.ord _ (t i).property z.val hz⟩,hz,e⟩


include U H C le cg fr in
theorem codingMap (n : ℕ) : B.Maps (action U h) (n+2)
    (codeGraph B.small.pair n) (codeGraph B.large.pair n) := by
  refine realizeMap U H C le cg fr (Both.dec g n (Fin.last _) Fin.castSucc) ?_ ?_
  · intro t
    exact (iff_of_eq (congrArg (fun z => tuple B.small.pair n (fun i => t i.castSucc) = z)
      (rfl : t (Fin.last _) = t (Fin.last _)))).trans
      ((eq_comm.trans Subtype.val_inj.symm).trans
        (smallDecode cg (fun i => t i.castSucc) (t (Fin.last _)).val).symm)
  · intro t
    refine Iff.trans ?_ (largeDecode H C le cg (fun i => t i.castSucc)
      (seedPoint C le (t (Fin.last _)))).symm
    exact ⟨fun e => congrArg (seedPoint C le) (Eq.symm e),
      fun e => Subtype.ext (congrArg (fun z : M => z.val) e.symm)⟩

include H C le fr in
theorem preservation (crit : Core.criticalPoint B.r M h B.κ) : Preserves B (action U h) := by
  obtain ⟨g,hg⟩ := coding (B := B) H
  refine ⟨topMap U H C le,fixedMap U H C crit,memberMap U C crit,
    negMap U H C le,interMap U H C le,substMap U H C le hg fr,?_,?_,
    codingMap U H C le hg fr,boundedMap U H C le hg fr⟩
  · refine realizeMap U H C le hg fr (Both.eq 0 1) (fun t => Subtype.val_inj.symm) ?_
    exact fun t => ⟨fun e => congrArg (seedPoint C le) e,fun e => Subtype.ext (congrArg (fun z : M => z.val) e)⟩
  · exact realizeMap U H C le hg fr (Both.mem 0 1) (fun t => Iff.rfl) (fun t => Iff.rfl)

def formulaValues {W : Type u} (r : W → W → Prop) {n} (p : TupleForm n)
    (f t : Fin n → W) :=
  ∃ v, (∀ i, graphValue r (f i) (t i) (v i)) ∧ Core.truth r p v

theorem bothValues {n} (p : TupleForm n) (f : Fin n → V) :
    Both B h (formulaValues B.r p f) (formulaValues (rel B M) p (h ∘ f)) := by
  let q : Form (Fin n ⊕ Fin n) := Formula.iExs (Fin n)
    (Formula.iInf (fun i : Fin n => Core.eval (.inl (.inr i)) (.inl (.inl i)) (.inr i)) ⊓
      Formula.relabel Sum.inr p)
  let a : Fin n ⊕ Fin n → Fin n ⊕ V := Sum.map id f
  have e {W : Type u} [Nonempty W] (r : W → W → Prop) (k : V → W) (s : Fin n → W) :
      Core.truth r q (Sum.elim s k ∘ a) ↔ formulaValues r p (k ∘ f) s := by
    let _ := Core.interpret r
    unfold formulaValues Core.truth q
    simp only [Formula.realize_iExs,Formula.realize_inf,Formula.realize_iInf,
      Formula.realize_relabel,evalReal,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
    rfl
  let _ : Nonempty M := ⟨h B.κ⟩
  exact ⟨_,inferInstance,q,a,e B.r id,e (rel B M) h⟩

omit [Nonempty V] in
theorem formulaValuesIff {W : Type u} {r : W → W → Prop} {n} (p : TupleForm n)
    (f t v : Fin n → W) (e : ∀ i z, graphValue r (f i) (t i) z ↔ z = v i) :
    formulaValues r p f t ↔ Core.truth r p v := by
  constructor
  · rintro ⟨w,hw,tw⟩
    rwa [← show w = v from funext fun i => (e i _).mp (hw i)]
  · exact fun t => ⟨v,fun i => (e i _).mpr rfl,t⟩

include H C le fr in
theorem transferValues (laws : Preserves B (action U h)) (v : Rep B → M)
    (hv : ∀ (x : Rep B) z, graphValue B.r (h x.1.val).val x.2.val z ↔ z = (v x).val) :
    Transfers (⟨action U h,laws⟩ : Short B) v := by
  obtain ⟨g,hg⟩ := coding (B := B) H
  intro n p x
  let f : Fin n → V := fun i => (x i).1.val
  let t : Fin n → M := seedPoint C le ∘ (Prod.snd ∘ x)
  have m := mapsBoth U H C le hg fr (bothValues p f)
  have e : (fun s : Fin n → B.K => formulaValues B.r p f (Subtype.val ∘ s)) =
      (fun s => Core.truth B.s p (fun i => value (x i).1 (s i))) := by
    funext s
    rw [U.rel]
    exact propext (formulaValuesIff p _ _ _ fun i z => (valReal U _ _ z).trans eq_comm)
  rw [e] at m
  have tgt : formulaValues (rel B M) p (h ∘ f) t ↔ Core.truth (rel B M) p (v ∘ x) := by
    apply formulaValuesIff
    intro i z
    have r := (evalAbs C (h (f i)) (t i) z.val).symm.trans (hv (x i) z.val)
    rw [Subtype.val_inj] at r
    exact Iff.trans (show graphValue (rel B M) (h (f i)) (t i) z ↔
      ∃ y : M, y.val = z.val ∧ graphValue (rel B M) (h (f i)) (t i) y by
        simp only [Subtype.val_inj,exists_eq_left]) r
  refine Iff.trans ?_ tgt
  constructor
  · rintro ⟨D,d,w⟩
    obtain rfl := d.unique m
    exact w
  · exact fun w => ⟨_,m,w⟩



/-- A certificate of rank below b. The graph need only contain decreasing
labels for all members of any labelled set. -/
def Desc {W : Type u} (r : W → W → Prop) (g : W) :=
  ∀ x i, graphValue r g x i → ∀ y, r y x → ∃ j, r j i ∧ graphValue r g y j

def Low {W : Type u} (r : W → W → Prop) (x b : W) :=
  ∃ g i, r i b ∧ graphValue r g x i ∧ Desc r g

variable {R T : V → V → Prop}
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private Stage.closure Stage.graphIn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel

section
variable {r : V → V → Prop} (Z : modelsZF r)
include Z in
theorem rankUpper (rnk : Core.Rank.ranks r R) (dr : Def₂ r R)
    {b g x} (ob : isOrdSet r b) (desc : Desc r g)
    {i} (hi : r i b) (gv : graphValue r g x i) {z} (hz : R x z) : r z b := by
  let bad := fun j => ∃ y w t, graphValue r g y j ∧ R y w ∧ r t w ∧ ¬ r t j
  have db : D r (fun s : Unit → V => bad (s ())) := by
    unfold bad
    repeat' first | apply dr | apply graphC | apply D.mem | apply D.neg | apply D.and | apply D.ex
  obtain ⟨_,p,v,hp⟩ := one (P := bad) db
  obtain ⟨d,hd⟩ := cut Z b _ p v hp
  have down {a j w} (oa : isOrdSet r a) (hj : r j a) (ow : isOrdSet r w)
      (e : setIncl r w j) : r w a := by
    rcases (ordinalComparison _ Z w j ow (ordMember oa hj)).2.2.2.1.mp e with h|h
    · exact oa.1 _ hj _ h
    · exact h.symm ▸ hj
  apply down ob hi (rnk.2 _ _ hz).1
  intro t ht
  by_contra ne
  obtain ⟨j,hj,mj⟩ := ob.2.1 d (fun a ha => ((hd a).mp ha).1)
    ⟨i,(hd i).mpr ⟨hi,x,z,t,gv,hz,ht,ne⟩⟩
  obtain ⟨jb,y,w,s,ey,ry,sw,ns⟩ := (hd j).mp hj
  have oj := ordMember ob jb
  apply ns
  apply ((rnk.2 y w ry).2.2.2 j oj).mpr _ s sw
  intro u uy a ra
  obtain ⟨l,lj,gu⟩ := desc y j ey u uy
  apply down oj lj (rnk.2 _ _ ra).1
  intro v va
  by_contra nv
  exact mj _ ((hd l).mpr ⟨ob.1 _ jb _ lj,u,a,v,gu,ra,va,nv⟩) lj

include Z in
theorem labelLevel (hier : Core.hierarchy r R T) (dr : Def₂ r R) {b A} (ha : T b A) :
    ∃ g, graphOn r g A ∧ (∀ x i, graphValue r g x i ↔ r x A ∧ R x i) ∧ Desc r g := by
  obtain ⟨g,hg,e⟩ := restriction Z @dr A (fun x _ => hier.1.1 x)
  refine ⟨g,hg,e,?_⟩
  intro x i gv y hy
  obtain ⟨xa,rx⟩ := (e x i).mp gv
  obtain ⟨j,ry,_⟩ := hier.1.1 y
  exact ⟨j,((hier.1.2 x i rx).2.1 j).mpr ⟨y,hy,j,ry,.inr rfl⟩,
    (e y j).mpr ⟨(hier.2.2.2.1 _ _ ha).1 x xa y hy,ry⟩⟩

include Z in
theorem levelEq (hier : Core.hierarchy r R T) (dr : Def₂ r R)
    {R' T' : V → V → Prop} (hier' : Core.hierarchy r R' T') (dr' : Def₂ r R')
    {b A A'} (ha : T b A) (ha' : T' b A') : A = A' := by
  obtain ⟨g,_,eg,dg⟩ := labelLevel Z hier dr ha
  obtain ⟨f,_,ef,df⟩ := labelLevel Z hier' dr' ha'
  apply extSet Z
  intro x
  obtain ⟨i,ri,_⟩ := hier.1.1 x
  obtain ⟨j,rj,_⟩ := hier'.1.1 x
  have e := (hier.2.2.2.1 _ _ ha).2.2.2.2.2 x i ri
  have e' := (hier'.2.2.2.1 _ _ ha').2.2.2.2.2 x j rj
  have o := hier.2.1 _ _ ha
  exact ⟨fun hx => e'.mpr (rankUpper Z hier'.1 dr' o dg (e.mp hx) ((eg _ _).mpr ⟨hx,ri⟩) rj),
    fun hx => e.mpr (rankUpper Z hier.1 dr o df (e'.mp hx) ((ef _ _).mpr ⟨hx,rj⟩) ri)⟩
end

include C in
theorem graphAbs (g x i : M) :
    graphValue (rel B M) g x i ↔ graphValue B.r g.val x.val i.val :=
  ⟨fun e => (evalAbs C g x _).mpr ⟨i,rfl,e⟩,fun e => by
    obtain ⟨z,hz,hv⟩ := (evalAbs C g x _).mp e
    exact (Subtype.ext hz : z = i) ▸ hv⟩

include C in
theorem descAbs (g : M) : Desc (rel B M) g ↔ Desc B.r g.val := by
  constructor
  · intro d x i e y hy
    have inM : x ∈ M ∧ i ∈ M := by
      obtain ⟨p,hp,s,hs,t,ht,ep⟩ := e
      have tm := C.1 ((ep t).mpr (.inr rfl)) (C.1 hp g.property)
      exact ⟨C.1 ((ht x).mpr (.inl rfl)) tm,C.1 ((ht i).mpr (.inr rfl)) tm⟩
    obtain ⟨j,hj,ev⟩ := d ⟨x,inM.1⟩ ⟨i,inM.2⟩ ((graphAbs C _ _ _).mpr e)
      ⟨y,C.1 hy inM.1⟩ hy
    exact ⟨_,hj,(graphAbs C _ _ _).mp ev⟩
  · intro d x i e y hy
    obtain ⟨j,hj,ev⟩ := d _ _ ((graphAbs C _ _ _).mp e) _ hy
    exact ⟨⟨_,C.1 hj i.property⟩,hj,(graphAbs C _ _ _).mpr ev⟩

local notation "n0" => none
local notation "n1" => some none
local notation "n2" => some (some none)
local notation "n3" => some (some (some none))
local notation "up2" x:max => some (some x)
local notation "up4" x:max => some (some (some (some x)))

def descF (g : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (up2 g) n1 n0).imp
    (Core.ball n1 (Core.bex n1 (Core.eval (up4 g) n1 n0)))))

def lowF (x b : α) : Form α :=
  Core.exist (Core.bex (some b) (Core.eval n1 (up2 x) n0 ⊓ descF n1))

open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {W : Type u} [Nonempty W]

theorem lowReal (r : W → W → Prop) (x b : α) (s : α → W) :
    @Formula.Realize L W (Core.interpret r) α (lowF x b) s ↔ Low r (s x) (s b) := by
  let _ := Core.interpret r
  simp only [lowF,descF,Core.bex,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,realEval,memReal,Option.elim]
  rfl


def Enumerates {W : Type u} (r : W → W → Prop) (f b l : W) :=
  ∀ x, Low r x b → ∃ i, r i l ∧ graphValue r f x i ∧
    ∀ y, graphValue r f y i → y = x

def enumF (f b l : α) : Form α :=
  Core.univ ((lowF n0 (some b)).imp (Core.bex (some l)
    (Core.eval (up2 f) n1 n0 ⊓ Core.univ
      ((Core.eval (some (up2 f)) n0 n1).imp (Core.eq n0 n2)))))

theorem enumReal (r : W → W → Prop) (f b l : α) (s : α → W) :
    @Formula.Realize L W (Core.interpret r) α (enumF f b l) s ↔
    Enumerates r (s f) (s b) (s l) := by
  let _ := Core.interpret r
  simp only [enumF,Core.bex,existClause,univClause,Formula.realize_inf,lowReal,
    Formula.realize_imp,realEval,memReal,eqReal,Option.elim]
  rfl

variable {E : Short B} {rank : Rep B → Ordinal.{w}} {k : Ult E rank → M}
    {j : V → Ult E rank} {I : Fn B} (Dk : Comparison h E rank j I k)

include Dk in
theorem witness {n} (p : Form (Option (Fin n))) (s : Fin n → Ult E rank)
    (ex : ∃ y, Core.truth (rel B M) p (fun i => i.elim y (k ∘ s))) :
    ∃ x, Core.truth (rel B M) p (fun i => i.elim (k x) (k ∘ s)) := by
  let _ := Core.interpret (rel B M)
  let _ := Core.interpret (edge E rank)
  have t := Dk.trans (Core.exist p) s
  unfold Core.truth at t
  rw [existClause,existClause] at t
  obtain ⟨x,hx⟩ := t.mpr ex
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin (Option (Fin n))
  let u := fun i : Option (Fin n) => i.elim x s
  have l := Dk.trans (Formula.relabel e p) (u ∘ e.symm)
  unfold Core.truth at l
  rw [Formula.realize_relabel,Formula.realize_relabel] at l
  have eq : (u ∘ e.symm) ∘ e = u := by ext; simp
  rw [Function.comp_assoc k,eq] at l
  refine ⟨x,?_⟩
  rw [show (fun i : Option (Fin n) => i.elim (k x) (k ∘ s)) = k ∘ u from
    funext fun i => by cases i <;> rfl]
  exact l.mp hx

include Dk in
theorem hitLow (x f b l : M) (hb : B.r b.val B.support) (hl : B.r l.val B.support)
    (low : Low (rel B M) x b) (en : Enumerates (rel B M) f b l) : ∃ u, (k u).val = x.val := by
  let _ : Nonempty M := ⟨x⟩
  let _ := Core.interpret (rel B M)
  have seed (a : M) (ha : B.r a.val B.support) : ∃ u, k u = a :=
    ⟨_,Subtype.ext (Dk.fix ⟨_,ha⟩)⟩
  obtain ⟨a,rfl⟩ := seed b hb
  obtain ⟨c,rfl⟩ := seed l hl
  let p := enumF none (some (0 : Fin 2)) (some 1)
  obtain ⟨g,hg⟩ := witness Dk p ![a,c] ⟨f,(enumReal _ _ _ _ _).mpr en⟩
  obtain ⟨i,hi,ev,uniq⟩ := (enumReal _ _ _ _ _).mp hg x low
  obtain ⟨d,rfl⟩ := seed i (SeedOrdinal.transitive B.large.ord _ hl _ hi)
  obtain ⟨y,hy⟩ := witness Dk (Core.eval (some (0 : Fin 2)) none (some 1))
    ![g,d] ⟨x,(evalReal _ _ _ _ _).mpr ev⟩
  exact ⟨y,congrArg Subtype.val (uniq _ ((evalReal _ _ _ _ _).mp hy))⟩

include H in
theorem lowerOrdinal {b A} (hier : Core.hierarchy B.r R T) (dr : Def₂ B.r R)
    (ha : T B.support A) (hb : B.r b B.support) : B.r b A :=
  subsetLevel H hier dr ha hb (fun _ => id)

include C H Dk in
theorem coverLevel (hier : Core.hierarchy B.r R T) (dr : Def₂ B.r R)
    {L b A l} (hL : T B.support L) (closed : Stage.Closed B.r L)
    (incl : ∀ x, B.r x L → x ∈ M) (hb : B.r b B.support) (ha : T b A)
    (hl : B.r l B.support) (card : isCardOf B.r A l)
    {x} (hx : B.r x A) : ∃ u, (k u).val = x := by
  have ob := hier.2.1 _ _ ha
  have ord := hier.2.1 _ _ hL
  have tr := (hier.2.2.2.1 _ _ ha).1
  have rk := (hier.2.2.2.1 _ _ ha).2.2.2.2.2
  have aL : B.r A L := by
    obtain ⟨t,ht,_⟩ := hier.1.1 A
    have r := hier.1.2 _ _ ht
    have sub := (r.2.2.2 b ob).mpr (fun y hy z hz => (rk y z hz).mp hy)
    apply ((hier.2.2.2.1 _ _ hL).2.2.2.2.2 A t ht).mpr
    rcases (ordinalComparison _ H t b r.1 ob).2.2.2.1.mp sub with h|h
    · exact ord.1 _ hb _ h
    · exact h.symm ▸ hb
  have small (i) (hi : B.r i B.support) : B.r i L := lowerOrdinal H hier dr hL hi
  obtain ⟨g,gg,eg,dg⟩ := labelLevel H hier dr ha
  have gm : g ∈ M := incl _ (Stage.graphIn closed H aL gg (by
    intro y z e
    obtain ⟨ya,ry⟩ := (eg _ _).mp e
    exact small z (ord.1 b hb z ((rk _ _ ry).mp ya))))
  obtain ⟨f,gf,rf,inj⟩ := card.2.1
  have fm : f ∈ M := incl _ (Stage.graphIn closed H aL gf (fun y z e =>
    small z (ord.1 _ hl _ ((rf z).mpr ⟨y,e⟩))))
  let a : M := ⟨x,incl _ (closed.tr _ aL _ hx)⟩
  let m : M := ⟨b,incl _ (small b hb)⟩
  let n : M := ⟨l,incl _ (small l hl)⟩
  apply hitLow Dk a ⟨f,fm⟩ m n hb hl
  · obtain ⟨i,ri,_⟩ := hier.1.1 x
    have ib := (rk _ _ ri).mp hx
    exact ⟨⟨g,gm⟩,⟨i,C.1 ib m.property⟩,ib,(graphAbs C _ _ _).mpr
      ((eg _ _).mpr ⟨hx,ri⟩),(descAbs C _).mpr dg⟩
  · rintro y ⟨u,i,ib,gv,d⟩
    obtain ⟨z,rz,_⟩ := hier.1.1 y.val
    have ya := (rk _ _ rz).mpr (rankUpper H hier.1 dr ob ((descAbs C _).mp d)
      ib ((graphAbs C _ _ _).mp gv) rz)
    obtain ⟨j,hj⟩ := (gf.1.1 _).mp ya
    have jl := (rf j).mpr ⟨_,hj⟩
    exact ⟨⟨j,C.1 jl n.property⟩,jl,(graphAbs C _ _ _).mpr hj,fun t ht =>
      Subtype.ext (inj _ _ _ ((graphAbs C _ _ _).mp ht) hj)⟩


include H C Dk in
theorem coverage (ac : Core.satisfies B.r Core.choiceAx default) :
    Covers B (E := E) (rank := rank) k := by
  intro hi R T hier dr L hL incl x hx
  obtain ⟨r,q,w⟩ := cumulativeHierarchy.{u}
  have hh := w B.r H Fin.elim0
  have d : Def₂ B.r (instanceRel B.r r Fin.elim0) := by
    intro α a b
    refine ⟨_,inferInstance,r,fun i => .inl (i.elim b (fun j => j.elim a Fin.elim0)),?_⟩
    intro s
    unfold instanceRel JointFoundations.FND02.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|i)
    · rfl
    · rfl
    · exact Fin.elim0 i
  obtain ⟨K,hK,cl⟩ := Stage.closure H ac (fun _ => B.support) () hi q Fin.elim0 r hh
  have eq : L = K := levelEq H hier dr hh d hL hK
  subst L
  have sizes := rankSizes B.r H ac (fun _ => B.support) () hi q Fin.elim0 _ hh
  let _ := Core.interpret B.r
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at hi
  have inf := ((cofinalRealize B.r (fun _ => B.support) () ()).2.2.mp hi.1.1).1
  obtain ⟨hk,o,ho,sub⟩ := (sizeRealize B.r (fun _ => B.support) () ()).2.2.2.mp inf
  have lim := infiniteInitialLimit B.r H B.support o hk ho sub
  obtain ⟨b,hb,A,hA,xa⟩ := ((hh.2.2.2.1 _ K hK).2.2.2.1 lim x).mp hx
  obtain ⟨l,card,hl⟩ := sizes.1 b A hb hA
  exact coverLevel H C Dk hh d hK cl incl hb hA hl card xa

include C le in
theorem fromComplete (Z : SetTheory.models B.r Core.ZFC)
    (crit : Core.criticalPoint B.r M h B.κ)
    (complete : ∀ laws : Preserves B (action U h),
      InternalComplete (⟨action U h,laws⟩ : Short B)) :
    ∃ E : Extender B, Trace h E.toShort ∧ Fragment B ∧
      ∀ rank : Rep B → Ordinal.{w}, ClassCodes E.toShort rank ∧
        ∃ j I k, Factorization h E.toShort rank j I k := by
  have zf : modelsZF B.r := fun _ hσ => Z _ (.inr hσ)
  have ac := Z _ (.inl rfl)
  have fg := Codes.fragment U zf ac
  have laws := preservation U zf C le fg crit
  exact assemble U C le Z laws (complete laws) (transferValues U zf C le fg laws)
    (fun _ _ _ _ d => coverage zf C d ac)


namespace Tree
open private indBy closeNext closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

variable {r : V → V → Prop} {o : V} (Z : modelsZF r) (wo : Omega.leastInductive r o)
  (ac : Core.satisfies r Core.choiceAx default)

include Z in
theorem subset (a : V) (P : V → Prop) (d : D r (fun s : Unit → V => P (s ()))) :
    ∃ b, ∀ x, r x b ↔ r x a ∧ P x := by
  obtain ⟨_,p,v,hp⟩ := one (P := P) d
  exact cut Z a P p v hp

include Z wo in
theorem inductionOn (P : V → Prop) (d : D r (fun s : Unit → V => P (s ())))
    (base : ∀ z, Omega.voidSet r z → P z)
    (step : ∀ i j, r i o → Omega.nextSet r i j → P i → P j) :
    ∀ i, r i o → P i := by
  obtain ⟨_,p,v,hp⟩ := one (P := P) d
  exact indBy Z wo P p v hp base step

include Z ac in
theorem select (a : V) (S : V → V → Prop) (d : Def₂ r S) (tot : ∀ x, r x a → ∃ y, S x y) :
    ∃ f, graphOn r f a ∧ ∀ x y, graphValue r f x y → S x y := by
  obtain ⟨_,p,v,hp⟩ := D.binary (R := S) (d true false)
  obtain ⟨f,hf,ef⟩ := Los.chooseGraph Z ac p v (I := a) (by simp_rw [hp]; exact tot)
  exact ⟨f,hf,fun x y h => (hp _ _).mp (ef x ((hf.1.1 _).mpr ⟨_,h⟩) y h)⟩

theorem orD {P Q : (α → V) → Prop} (d : D r P) (e : D r Q) :
    D r (fun s => P s ∨ Q s) := (d.neg.imp e).cong (fun _ => by tauto)

theorem nextD (i j : α) : D r (fun s => Omega.nextSet r (s i) (s j)) := by
  unfold Omega.nextSet
  repeat' first | apply D.mem | apply D01_09a1.equalD | apply orD | apply iffD | apply D.all

theorem voidD (i : α) : D r (fun s => Omega.voidSet r (s i)) := by
  unfold Omega.voidSet
  repeat' first | apply D.mem | apply D.neg | apply D.all

def pass {W : Type u} (r : W → W → Prop) (A i y : W) :=
  ∃ a, graphValue r A i a ∧ r y a

def Node (r : V → V → Prop) (o κ A p : V) :=
  ∃ i y, kuratowski r i y p ∧ r i o ∧ r y κ ∧ pass r A i y

def Child (r : V → V → Prop) (g κ p q : V) :=
  ∃ i y j z x, kuratowski r i y p ∧ kuratowski r j z q ∧ Omega.nextSet r i j ∧
    r x κ ∧ Codes.join r g y x z

theorem nodeD (o κ A : V) (p : α) : D r (fun s => Node r o κ A (s p)) := by
  unfold Node pass
  repeat' first | apply pairD | apply memC | apply graphC | apply D.mem | apply D.and | apply D.ex

theorem childD (g κ : V) (p q : α) : D r (fun s => Child r g κ (s p) (s q)) := by
  unfold Child
  repeat' first | apply pairD | apply memC | apply nextD | apply joinD | apply D.and | apply D.ex

include Z in
theorem treeSets (o κ A g : V) :
    ∃ N R, (∀ p, r p N ↔ Node r o κ A p) ∧
      ∀ p q, graphValue r R q p ↔ r p N ∧ r q N ∧ Child r g κ p q := by
  obtain ⟨P,hP⟩ := (existsProduct _ Z o κ).exists
  obtain ⟨N,hN⟩ := subset Z P (Node r o κ A) (nodeD o κ A ())
  have n (p) : r p N ↔ Node r o κ A p := by
    rw [hN]
    apply and_iff_right_of_imp
    rintro ⟨i,y,k,hi,hy,_⟩
    exact (hP _).mpr ⟨i,hi,y,hy,k⟩
  obtain ⟨S,hS⟩ := (existsProduct _ Z N N).exists
  let L := fun t => ∃ p q, kuratowski r q p t ∧ Child r g κ p q
  have d : D r (fun s : Unit → V => L (s ())) := by
    unfold L
    repeat' first | apply pairD | apply childD | apply D.and | apply D.ex
  obtain ⟨R,hR⟩ := subset Z S L d
  refine ⟨N,R,n,fun p q => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,k⟩
    obtain ⟨hs,b,a,k',e⟩ := (hR _).mp ht
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ k' k).mp rfl
    obtain ⟨x,hx,y,hy,l⟩ := (hS t).mp hs
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ l k).mp rfl
    exact ⟨hy,hx,e⟩
  · rintro ⟨hp,hq,e⟩
    obtain ⟨t,k⟩ := (pairExists _ Z q p).exists
    exact ⟨t,(hR t).mpr ⟨(hS t).mpr ⟨q,hq,p,hp,k⟩,p,q,k,e⟩,k⟩

def Alive (r : V → V → Prop) (N R p : V) :=
  ∃ S, r p S ∧ ∀ x, r x S → r x N ∧ ∃ y, r y S ∧ graphValue r R y x

variable {N F : V}

include Z in
theorem deadPart (N F : V) :
    ∃ d, (∀ p, r p d ↔ r p N ∧ ¬ Alive r N F p) ∧ Core.Recursion.minimalProperty r d F := by
  have df : D r (fun s : Unit → V => ¬ Alive r N F (s ())) := by
    unfold Alive
    repeat' first | apply memC | apply D.mem | apply graphC | apply D.neg | apply D.and |
      apply D.imp | apply D.ex | apply D.all
  obtain ⟨d,hd⟩ := subset Z N (fun p => ¬ Alive r N F p) df
  refine ⟨d,hd,?_⟩
  intro S sub ne
  by_contra h
  obtain ⟨p,hp⟩ := ne
  apply ((hd p).mp (sub p hp)).2
  refine ⟨S,hp,fun x hx => ⟨((hd x).mp (sub x hx)).1,?_⟩⟩
  by_contra no
  exact h ⟨x,hx,fun y hy e => no ⟨y,hy,e⟩⟩

include Z in
theorem inheritDead {p q} (hp : r p N) (np : ¬ Alive r N F p)
    (e : graphValue r F q p) : ¬ Alive r N F q := by
  rintro ⟨S,hq,step⟩
  obtain ⟨T,ht⟩ := subset Z N (fun x => x = p ∨ r x S)
    (orD (D01_09a1.constD' r () p) (memC r () S))
  have sub (x) (hx : r x S) := (ht x).mpr ⟨(step _ hx).1,.inr hx⟩
  apply np
  refine ⟨T,(ht p).mpr ⟨hp,.inl rfl⟩,?_⟩
  intro x hx
  obtain ⟨xn,l⟩ := (ht x).mp hx
  refine ⟨xn,?_⟩
  rcases l with rfl|s
  · exact ⟨_,sub q hq,e⟩
  · obtain ⟨y,hy,m⟩ := (step _ s).2
    exact ⟨_,sub y hy,m⟩


variable {κ A : V}
  (nodes : ∀ p, r p N ↔ Node r o κ A p)
  (edges : ∀ p q, graphValue r F q p ↔ r p N ∧ r q N ∧ Child r g κ p q)

include Z ac wo nodes edges in
theorem livePath {p i y} (zero : Omega.voidSet r i) (kp : kuratowski r i y p)
    (alive : Alive r N F p) :
    ∃ c, graphOn r c o ∧
      (∀ i y, graphValue r c i y → r y κ ∧ pass r A i y) ∧
      ∀ i j y z, Omega.nextSet r i j → graphValue r c i y → graphValue r c j z →
        ∃ x, r x κ ∧ Codes.join r g y x z := by
  obtain ⟨S,ps,live⟩ := alive
  have d : Def₂ r (fun a b => r b S ∧ graphValue r F b a) := by
    intro α a b
    exact (memC r b S).and (graphC r F b a)
  obtain ⟨f,hf,ef⟩ := select Z ac S _ d (fun a ha => (live a ha).2)
  obtain ⟨t,gt,et⟩ := D01_09a1.iterate Z wo hf (fun _ _ e => (ef _ _ e).1) ps
  have step (i j a b) (nj : Omega.nextSet r i j) (ea : graphValue r t i a)
      (eb : graphValue r t j b) : Child r g κ a b :=
    ((edges _ _).mp (ef _ _ ((et j b eb).2.2 i nj a ea)).2).2.2
  let L := fun i y => ∃ a, graphValue r t i a ∧ kuratowski r i y a
  have dl : Def₂ r L := by
    intro α x y
    unfold L
    repeat' first | apply graphC | apply pairD | apply D.ex | apply D.and
  have total : ∀ i, r i o → ∃ y, L i y := by
    apply inductionOn Z wo
    · apply D.ex
      exact dl (some ()) none
    · intro j vj
      have e : j = i := extSet Z fun z => iff_of_false (vj _) (zero _)
      subst j
      obtain ⟨a,ea⟩ := (gt.1.1 _).mp (closeZero Z wo.1 zero)
      obtain rfl := (et _ _ ea).2.1 zero
      exact ⟨_,_,ea,kp⟩
    · rintro u v hu nv ⟨z,a,ea,ka⟩
      obtain ⟨b,eb⟩ := (gt.1.1 _).mp (closeNext Z wo.1 hu nv)
      obtain ⟨l,w,m,q,x,kl,km,nm,_⟩ := step u v a b nv ea eb
      obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ kl ka).mp rfl
      obtain rfl : m = v := extSet Z fun t => (nm t).trans (nv t).symm
      exact ⟨q,_,eb,km⟩
  obtain ⟨c,gc,ec⟩ := select Z ac o _ dl total
  refine ⟨c,gc,?_,?_⟩
  · intro j z hz
    obtain ⟨a,ea,ka⟩ := ec j z hz
    obtain ⟨l,w,k,_,hw,hw'⟩ := (nodes a).mp (live a (et _ _ ea).1).1
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ k ka).mp rfl
    exact ⟨hw,hw'⟩
  · intro u v y z nv hy hz
    obtain ⟨a,ea,ka⟩ := ec _ _ hy
    obtain ⟨b,eb,kb⟩ := ec _ _ hz
    obtain ⟨l,w,m,q,x,kl,km,_,hx,hx'⟩ := step u v a b nv ea eb
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ kl ka).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ km kb).mp rfl
    exact ⟨x,hx,hx'⟩

include Z wo in
theorem prevUnique {i j l} (hl : r l o) (e : Omega.nextSet r i l) (f : Omega.nextSet r j l) :
    i = j := by
  have nat := omegaOrder _ Z _ wo
  have il := (e i).mpr (.inr rfl)
  have jl := (f j).mpr (.inr rfl)
  rcases (f i).mp il with ij | eq
  · rcases (e j).mp jl with ji | eq
    · have n := nat.2 i (nat.1 _ hl _ il)
      exact (n.2.1 (n.1 _ ji _ ij)).elim
    · exact eq.symm
  · exact eq

include Z ac wo in
theorem pathEntries {c} (gc : graphOn r c o)
    (vals : ∀ i y, graphValue r c i y → r y κ ∧ pass r A i y)
    (step : ∀ i j y z, Omega.nextSet r i j → graphValue r c i y → graphValue r c j z →
        ∃ x, r x κ ∧ Codes.join r g y x z) :
    ∃ b, graphOn r b o ∧ ∀ i, r i o → ∃ x y, r x κ ∧ r y κ ∧
      graphValue r b i x ∧ graphValue r c i y ∧ pass r A i y ∧
      (Omega.voidSet r i → y = x) ∧ ∀ j, Omega.nextSet r j i →
        ∃ z, r z κ ∧ graphValue r c j z ∧ Codes.join r g z x y := by
  let L := fun i x => r x κ ∧ ∃ y, graphValue r c i y ∧
      (Omega.voidSet r i → y = x) ∧ ∀ j, Omega.nextSet r j i →
        ∃ z, graphValue r c j z ∧ Codes.join r g z x y
  have dl : Def₂ r L := by
    intro α x y
    unfold L
    repeat' first | apply graphC | apply memC | apply joinD | apply nextD | apply voidD |
      apply D01_09a1.equalD | apply D.ex | apply D.all | apply D.imp | apply D.and
  have tot (i) (hi : r i o) : ∃ x, L i x := by
    obtain ⟨y,hy⟩ := (gc.1.1 i).mp hi
    rcases ((omegaOrder _ Z _ wo).2 i hi).2.2.1 with zi|⟨j,hj,nj⟩
    · exact ⟨y,(vals _ _ hy).1,y,hy,fun _ => rfl,
        fun j e => (zi _ ((e j).mpr (.inr rfl))).elim⟩
    obtain ⟨z,hz⟩ := (gc.1.1 j).mp hj
    obtain ⟨x,hx,ej⟩ := step _ _ _ _ nj hz hy
    refine ⟨x,hx,y,hy,fun zi => (zi _ ((nj j).mpr (.inr rfl))).elim,?_⟩
    intro l nl
    obtain rfl := prevUnique Z wo hi nj nl
    exact ⟨z,hz,ej⟩
  obtain ⟨b,gb,eb⟩ := select Z ac o _ dl tot
  refine ⟨b,gb,fun i hi => ?_⟩
  obtain ⟨x,ex⟩ := (gb.1.1 i).mp hi
  obtain ⟨hx,y,hy,e,f⟩ := eb _ _ ex
  refine ⟨x,y,hx,(vals _ _ hy).1,ex,hy,(vals _ _ hy).2,e,fun j nj => ?_⟩
  obtain ⟨z,hz,w⟩ := f j nj
  exact ⟨z,(vals _ _ hz).1,hz,w⟩

include H cg in
theorem branchOfLive (ac : Core.satisfies B.r Core.choiceAx default)
    (wo : Omega.leastInductive B.r o)
    (hn : ∀ p, B.r p N ↔ Node B.r o B.κ A p)
    (he : ∀ p q, graphValue B.r F q p ↔ B.r p N ∧ B.r q N ∧ Child B.r g B.κ p q)
    {p i y} (zero : Omega.voidSet B.r i) (kp : kuratowski B.r i y p)
    (alive : Alive B.r N F p) :
    Branch B.small o (fun i y => pass B.r A i y.val) := by
  obtain ⟨c,gc,ec,s⟩ := livePath H wo ac hn he zero kp alive
  obtain ⟨b,gb,eb⟩ := pathEntries H wo ac gc ec s
  refine ⟨b,c,gb,gc,fun j hj => ?_⟩
  obtain ⟨x,y,hx,hy,ex,ey,t,z,l⟩ := eb j hj
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,ex,ey,t,fun v => Subtype.ext (z v),?_⟩
  intro i ni
  obtain ⟨u,hu,eu,k⟩ := l i ni
  refine ⟨⟨u,hu⟩,eu,Subtype.ext ?_⟩
  rw [B.restrictPair]
  exact ((D01_09a1.joinExact cg (B.lift ⟨u,hu⟩) (B.lift ⟨x,hx⟩) _).mp k).symm


/-- The two local clauses needed on a branch, without quantifying over
branches in the target. Only failed nodes receive ranks. -/
def Start {W : Type u} (r : W → W → Prop) (o κ A f : W) :=
  ∀ i y, r i o → Omega.voidSet r i → r y κ → pass r A i y → ∃ t, Codes.join r f i y t

def Decrease {W : Type u} (r : W → W → Prop) (o κ A g f : W) :=
  ∀ i j y z x t, Omega.nextSet r i j → r j o → r z κ → pass r A j z →
    r x κ → Codes.join r g y x z → Codes.join r f i y t →
      ∃ w, r w t ∧ Codes.join r f j z w

include H cg in
theorem rankFailure (ac : Core.satisfies B.r Core.choiceAx default)
    (wo : Omega.leastInductive B.r o)
    (no : ¬ Branch B.small o (fun i y => pass B.r A i y.val)) :
    ∃ f, Start B.r o B.κ A f ∧ Decrease B.r o B.κ A g f := by
  obtain ⟨N,F,hn,he⟩ := treeSets H o B.κ A g
  obtain ⟨d,hd,wf⟩ := deadPart H N F
  obtain ⟨f,hf,desc⟩ := PC2D1.FND06.Recursion.treeRank B.r H d F wf
  refine ⟨f,?_,?_⟩
  · intro i y hi zi hy test
    obtain ⟨p,kp⟩ := (pairExists _ H i y).exists
    have hp := (hn p).mpr ⟨i,y,kp,hi,hy,test⟩
    have dead : B.r p d := (hd _).mpr ⟨hp,fun alive =>
      no (branchOfLive H cg ac wo hn he zi kp alive)⟩
    obtain ⟨t,ht⟩ := (hf.1.1 _).mp dead
    exact ⟨t,p,kp,ht⟩
  · rintro i j y z x t nj hj hz test hx ej ⟨p,kp,pt⟩
    obtain ⟨q,kq⟩ := (pairExists _ H j z).exists
    have pd := (hf.1.1 p).mpr ⟨_,pt⟩
    obtain ⟨pn,dp⟩ := (hd p).mp pd
    have qn := (hn _).mpr ⟨_,_,kq,hj,hz,test⟩
    have edge := (he p q).mpr ⟨pn,qn,i,y,j,z,x,kp,kq,nj,hx,ej⟩
    have qd := (hd q).mpr ⟨qn,inheritDead H pn dp edge⟩
    obtain ⟨w,qw⟩ := (hf.1.1 q).mp qd
    exact ⟨w,(desc _ pd _ pt).2.2 q qd edge w qw,q,kq,qw⟩

theorem bothVoid (i : α) :
    Both B h (fun s => Omega.voidSet B.r (s i)) (fun s => Omega.voidSet (rel B M) (s i)) := by
  unfold Omega.voidSet
  repeat' first | apply Both.mem | apply Both.neg | apply Both.all

theorem bothNext (i j : α) :
    Both B h (fun s => Omega.nextSet B.r (s i) (s j))
      (fun s => Omega.nextSet (rel B M) (s i) (s j)) := by
  unfold Omega.nextSet
  repeat' first | apply Both.mem | apply Both.eq | apply Both.or | apply Both.iffB | apply Both.all

theorem bothPass (A : V) (i y : α) :
    Both B h (fun s => pass B.r A (s i) (s y)) (fun s => pass (rel B M) (h A) (s i) (s y)) := by
  unfold pass
  repeat' first | apply Both.graph | apply Both.mem | apply Both.and | apply Both.ex

include C in
theorem carryRank {f : V} (st : Start B.r o B.κ A f) (de : Decrease B.r o B.κ A g f) :
    Start (rel B M) (h o) (h B.κ) (h A) (h f) ∧
    Decrease (rel B M) (h o) (h B.κ) (h A) (h g) (h f) := by
  have d : Both B h (fun _ : Unit → V => Start B.r o B.κ A f)
      (fun _ => Start (rel B M) (h o) (h B.κ) (h A) (h f)) := by
    unfold Start
    repeat' first | apply bothVoid | apply bothPass | apply Both.bound | apply Both.joins |
      apply Both.imp | apply Both.all | apply Both.ex
  have e : Both B h (fun _ : Unit → V => Decrease B.r o B.κ A g f)
      (fun _ => Decrease (rel B M) (h o) (h B.κ) (h A) (h g) (h f)) := by
    unfold Decrease
    repeat' first | apply bothNext | apply bothPass | apply Both.bound | apply Both.joins |
      apply Both.mem | apply Both.and | apply Both.imp | apply Both.all | apply Both.ex
  exact ⟨(Both.transport C d).mp (fun _ => st) (fun _ => h o),
    (Both.transport C e).mp (fun _ => de) (fun _ => h o)⟩

include C in
theorem pointwise {P : (α → V) → Prop} {Q : (α → M) → Prop}
    (d : Both B h P Q) (s : α → V) : P s ↔ Q (h ∘ s) := by
  obtain ⟨ι,i,p,f,a,b⟩ := d
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let u := Sum.elim s id ∘ f
  have l := C.2.2 (Formula.relabel e p) (u ∘ e.symm)
  let _ := Core.interpret B.r
  let _ := Core.interpret (rel B M)
  unfold Core.satisfies at l
  rw [Formula.realize_relabel,Formula.realize_relabel] at l
  have eq : (u ∘ e.symm) ∘ e = u := by ext; simp
  rw [Function.comp_assoc h,eq] at l
  have c : h ∘ u = Sum.elim (h ∘ s) h ∘ f := by
    funext j
    simp only [u,Function.comp_apply]
    cases f j <;> rfl
  rw [c] at l
  exact (a s).symm.trans (l.trans (b _))

include C in
theorem joinedIn {f : M} {i y t : V} (e : Codes.join B.r f.val i y t) : t ∈ M := by
  obtain ⟨_,_,q,hq,s,_,l,hl,k⟩ := e
  exact C.1 ((hl t).mpr (.inr rfl)) (C.1 ((k l).mpr (.inr rfl)) (C.1 hq f.property))

/- Minimality in the set of labels occurring on the given branch.
The branch need not belong to the target. -/
include H C in
theorem noRanks {c : V} (f : M)
    (start : ∃ i y t, B.r i o ∧ graphValue B.r c i y ∧ Codes.join B.r f.val (h i).val y t)
    (step : ∀ i y t, B.r i o → graphValue B.r c i y → Codes.join B.r f.val (h i).val y t →
      ∃ j z w, B.r j o ∧ graphValue B.r c j z ∧ Codes.join B.r f.val (h j).val z w ∧ B.r w t) :
    False := by
  obtain ⟨m,_,hm⟩ := restrictH C o
  obtain ⟨d,hd⟩ := (existsRange _ H f.val).exists
  let L := fun t => ∃ i u y, graphValue B.r m i u ∧ graphValue B.r c i y ∧ Codes.join B.r f.val u y t
  have dl : D B.r (fun s : Unit → V => L (s ())) := by
    unfold L
    repeat' first | apply joinD | apply graphC | apply D.ex | apply D.and
  obtain ⟨a,ha⟩ := subset H d _ dl
  have into (i y t) (hi : B.r i o) (e : graphValue B.r c i y)
      (j : Codes.join B.r f.val (h i).val y t) : B.r t a := by
    refine (ha t).mpr ⟨?_,i,_,y,(hm _ _).mpr ⟨hi,rfl⟩,e,j⟩
    obtain ⟨p,_,hp⟩ := j
    exact (hd _).mpr ⟨p,hp⟩
  obtain ⟨i,y,t,hi,ey,et⟩ := start
  obtain ⟨b,hb,mb⟩ := minimalMember H a ⟨_,into i y t hi ey et⟩
  obtain ⟨_,j,u,z,hj,hz,ej⟩ := (ha _).mp hb
  obtain ⟨jo,rfl⟩ := (hm _ _).mp hj
  obtain ⟨k,q,w,hk,hq,eq,wlt⟩ := step j z b jo hz ej
  exact mb w (into k q w hk hq eq) wlt


include H C le in
theorem completeness (ac : Core.satisfies B.r Core.choiceAx default)
    (laws : Preserves B (action U h)) :
    InternalComplete (⟨action U h,laws⟩ : Short B) := by
  obtain ⟨o,⟨wo,_⟩,_⟩ := omegaExists B.r H
  refine ⟨o,(UP.omegaReal o).mpr wo,?_⟩
  intro A _ _ branch
  by_contra no
  obtain ⟨g,hg⟩ := coding (B := B) H
  obtain ⟨f,st,de⟩ := rankFailure H hg ac wo (A := A) no
  obtain ⟨start,step⟩ := carryRank C st de
  obtain ⟨b,c,_,gc,path⟩ := branch
  have ho (i) (hi : B.r i o) : rel B M (h i) (h o) :=
    (pointwise C (Both.bound () o) (fun _ => i)).mp hi
  have test (i) (y : B.Lg)
      (p : ∃ a, graphValue B.r A i a ∧ ∃ X : B.Input, Names a X.val ∧ y ∈ action U h X) :
      pass (rel B M) (h A) (h i) (seedPoint C le y) := by
    obtain ⟨a,ga,X,hX,ey⟩ := p
    exact ⟨h a,(pointwise C (Both.graph A (0 : Fin 2) 1) ![i,a]).mp ga,
      (action_spec U H h X hX _).mp ey⟩
  apply noRanks H C (o := o) (c := c) (h f)
  · obtain ⟨i,hi,zi⟩ := wo.1.1
    obtain ⟨_,y,_,ey,ty,_⟩ := path i hi
    have v : Omega.voidSet (rel B M) (h i) :=
      (pointwise C (bothVoid ()) (fun _ => i)).mp zi
    obtain ⟨t,et⟩ := start _ _ (ho i hi) v (seedMem C le y) (test _ _ ty)
    exact ⟨i,y.val,t.val,hi,ey,(joinAbs C _ _ _ _).mpr et⟩
  · intro i y t hi ey et
    obtain ⟨j,hj,nj⟩ := wo.1.2 i hi
    obtain ⟨x,z,_,ez,tz,_,q⟩ := path j hj
    obtain ⟨u,eu,e⟩ := q i nj
    obtain rfl := (gc.1.2 i hi).unique ey eu
    have next : Omega.nextSet (rel B M) (h i) (h j) :=
      (pointwise C (bothNext (0 : Fin 2) 1) ![i,j]).mp nj
    have code : Codes.join (rel B M) (h g) (seedPoint C le u)
        (seedPoint C le x) (seedPoint C le z) := by
      rw [e]
      exact pairAgreement H C le hg u x
    let a : M := ⟨t,joinedIn C (f := h f) et⟩
    obtain ⟨w,wt,ew⟩ := step _ _ (seedPoint C le u) _ (seedPoint C le x) a
      next (ho j hj) (seedMem C le z) (test j z tz) (seedMem C le x) code
      ((joinAbs C _ _ _ _).mp et)
    exact ⟨j,z.val,w.val,hj,ez,(joinAbs C _ _ _ _).mpr ew,wt⟩

end Tree

theorem factor : expected.{u,w} := by
  intro V _ B U Z M h C crit le
  have H : modelsZF B.r := fun _ hσ => Z _ (.inr hσ)
  exact fromComplete U C le Z crit (Tree.completeness U H C le (Z _ (.inl rfl)))

end
end PC2D1.FND06.Factor

