import Mathlib.Basic.Finite.Sum
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ExtenderTruth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PreExtender

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender
universe u v w
namespace PC2D1.FND06.ExtenderTruth
noncomputable section
variable {M : Type u} {Q : Type v} {B : Base M Q} {E : Short B}
abbrev World (B : Base M Q) := B.Lg → B.K
def Big (E : Short B) (P : World B → Prop) :=
  ∃ (n : ℕ) (A : (Fin n → B.K) → Prop) (D : (Fin n → B.Lg) → Prop) (a : Fin n → B.Lg),
    B.Maps E.image n A D ∧ D a ∧ ∀ w : World B, A (w ∘ a) → P w

variable {P R : World B → Prop}

theorem Big.mono (h : Big E P) (f : ∀ w, P w → R w) : Big E R := by
  obtain ⟨n,A,D,a,m,d,k⟩ := h
  exact ⟨n,A,D,a,m,d,fun w h => f w (k w h)⟩

theorem Big.meet (h : Big E P) (g : Big E R) : Big E (fun w => P w ∧ R w) := by
  obtain ⟨n,A,D,a,m,d,k⟩ := h
  obtain ⟨l,C,F,b,s,e,j⟩ := g
  let i := fun t : Fin n => finSumFinEquiv (Sum.inl t : Fin n ⊕ Fin l)
  let r := fun t : Fin l => finSumFinEquiv (Sum.inr t : Fin n ⊕ Fin l)
  let c := Sum.elim a b ∘ finSumFinEquiv.symm
  have ci : c ∘ i = a := by ext; simp [c,i]
  have cr : c ∘ r = b := by ext; simp [c,r]
  refine ⟨n+l,fun t => A (t ∘ i) ∧ C (t ∘ r),fun t => D (t ∘ i) ∧ F (t ∘ r),c,E.laws.inter (E.laws.subst m i) (E.laws.subst s r),?_,?_⟩
  · exact ⟨ci.symm ▸ d,cr.symm ▸ e⟩
  · intro w h
    change A (w ∘ c ∘ i) ∧ C (w ∘ c ∘ r) at h
    rw [ci,cr] at h
    exact ⟨k w h.1,j w h.2⟩

theorem bigTrue (E : Short B) : Big E (fun _ => True) :=
  ⟨0,fun _ => True,fun _ => True,Fin.elim0,E.laws.top 0,trivial,fun _ _ => trivial⟩

theorem point {n} {A D} (m : B.Maps E.image n A D) {a} (d : D a) : ∃ t, A t := by
  by_contra h
  have e : A = fun _ => ¬ True := funext fun t => propext
    ⟨fun ht _ => h ⟨t,ht⟩,fun ht => (ht trivial).elim⟩
  rw [e] at m
  rw [m.unique (E.laws.neg (E.laws.top n))] at d
  exact d trivial

theorem Big.point (h : Big E P) : ∃ w, P w := by
  classical
  obtain ⟨n,A,D,a,m,d,k⟩ := h
  obtain ⟨t,_⟩ := ExtenderTruth.point (E := E) (E.laws.top 1)
    (a := fun _ => ⟨B.κ,B.lt⟩) trivial
  obtain ⟨l,⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range a)
  let i := fun j => e (Set.rangeFactorization a j)
  let b := Subtype.val ∘ e.symm
  have bi : b ∘ i = a := by funext j; simp [b,i]
  obtain ⟨z,hz⟩ := ExtenderTruth.point (E := E) (E.laws.subst m i)
    (a := b) (show D (b ∘ i) by rw [bi]; exact d)
  let w := fun x => if hx : x ∈ Set.range a then z (e ⟨x,hx⟩) else t 0
  refine ⟨w,k w ?_⟩
  have eq : w ∘ a = z ∘ i := by funext j; simp [w,i,Set.rangeFactorization]
  rw [eq]
  exact hz

theorem Test.big {n A a} (h : Test E (n := n) A a) : Big E (fun w => A (w ∘ a)) := by
  obtain ⟨D,m,d⟩ := h
  exact ⟨n,A,D,a,m,d,fun _ => id⟩

theorem decideBig {n A D} (m : B.Maps E.image n A D) (a : Fin n → B.Lg) :
    Test E A a ∨ Big E (fun w => ¬ A (w ∘ a)) := by
  by_cases h : D a
  · exact .inl ⟨D,m,h⟩
  exact .inr (Test.big (E := E) (A := fun t => ¬ A t) (a := a) ⟨_,E.laws.neg m,h⟩)

theorem testIff {n A D} (m : B.Maps E.image n A D) (a : Fin n → B.Lg) :
    Test E A a ↔ Big E (fun w => A (w ∘ a)) := by
  refine ⟨Test.big,fun h => ?_⟩
  rcases decideBig (E := E) m a with g|g
  · exact g
  obtain ⟨w,p,q⟩ := (h.meet g).point
  exact (q p).elim

variable {α : Type} [Finite α] {n : ℕ}
theorem evalReal (r : Q → Q → Prop) [Nonempty Q] {β : Type} (x y z : β) (s : β → Q) :
    @Formula.Realize L Q (Core.interpret r) β (Core.eval x y z) s ↔
    Core.graphValue r (s x) (s y) (s z) := (graphFormulas r s x y z).2.1

theorem readVal (f : Fn B) (x : B.K) : Core.graphValue B.s f.val (ground x) (value f x) :=
  (f.property.1.2 _ (B.identify x).property).choose_spec.1

def decoded (i : α → Fin (n+1)) (p : Form (Option α)) :
    Form (Option (Fin (n+1) ⊕ α)) :=
  Formula.iExs α (Formula.iInf (fun j : α =>
    Core.eval (.inl (some (.inr j))) (.inl (some (.inl (i j)))) (.inr j)) ⊓
    Formula.relabel (fun j => j.elim (.inl none) Sum.inr) p)

theorem decodedReal (i : α → Fin (n+1)) (p : Form (Option α)) (f : α → Fn B)
    (t : Fin (n+1) → B.K) (y : Q) :
    Core.truth B.s (decoded i p)
      (fun j => j.elim y (Sum.elim (ground ∘ t) (Subtype.val ∘ f))) ↔
    Core.truth B.s p (fun j => j.elim y (fun k => value (f k) (t (i k)))) := by
  let _ : Nonempty Q := ⟨y⟩
  let _ := Core.interpret B.s
  unfold Core.truth decoded
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, evalReal,
    Formula.realize_relabel, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Option.elim]
  let v := fun k => value (f k) (t (i k))
  have e : (fun j : Option α => Sum.elim (fun j : Option (Fin (n+1) ⊕ α) =>
      j.elim y (Sum.elim (ground ∘ t) (Subtype.val ∘ f))) v (j.elim (.inl none) Sum.inr)) =
      (fun j => j.elim y v) := by funext j; cases j <;> rfl
  constructor
  · rintro ⟨z,hz,h⟩
    have ez : z = v := funext fun j =>
      ((f j).property.1.2 _ (B.identify (t (i j))).property).unique (hz j) (readVal _ _)
    subst z
    exact (congrArg (Formula.Realize p) e).mp h
  · intro h
    exact ⟨v,fun j => readVal _ _,(congrArg (Formula.Realize p) e).mpr h⟩

variable (H : Fragment B) (E : Short B)
include H in
theorem mapsFormula (i : α → Fin (n+1)) (p : Form α) (f : α → Fn B) :
    ∃ D, B.Maps E.image (n+1)
      (fun t => Core.truth B.s p (fun k => value (f k) (t (i k)))) D := by
  let q := Core.exist (decoded i (Formula.relabel some p))
  obtain ⟨d,hd,h⟩ := H.separate q (Subtype.val ∘ f)
  let X : B.Input := ⟨{x | B.s (ground x) d},d,hd,fun _ => Iff.rfl⟩
  refine ⟨_,X,?_,fun _ => Iff.rfl⟩
  intro t
  change _ ↔ B.s _ d
  rw [h]
  let _ := Core.interpret B.s
  unfold Core.truth q
  rw [existClause]
  have hy (y : Q) := decodedReal i (Formula.relabel some p) f t y
  unfold Core.truth at hy
  simp_rw [hy,Formula.realize_relabel]
  exact ⟨fun h => ⟨B.cut,h⟩,fun ⟨_,h⟩ => h⟩

include H in
theorem mapsAll (p : TupleForm n) (f : Fin n → Fn B) :
    ∃ D, B.Maps E.image n (fun t => Core.truth B.s p (fun k => value (f k) (t k))) D := by
  cases n with
  | zero => exact ⟨fun _ => Core.truth B.s p (fun k => value (f k) (Fin.elim0 k)),Iff.rfl⟩
  | succ n => exact mapsFormula H E id p f

include H in
theorem atomIff (r : Q → Q → Prop) (p : TupleForm 2)
    (hp : ∀ s, Core.truth B.s p s ↔ r (s 0) (s 1)) (x y : Rep B) :
    atom E r x y ↔ Big E (fun w => r (atWorld x w) (atWorld y w)) := by
  obtain ⟨D,m⟩ := mapsAll H E p ![x.1,y.1]
  have e : (fun t : Fin 2 → B.K => Core.truth B.s p (fun k => value (![x.1,y.1] k) (t k))) =
      (fun t => r (value x.1 (t 0)) (value y.1 (t 1))) := funext fun t => propext (hp _)
  rw [e] at m
  exact testIff (E := E) m ![x.2,y.2]

include H in
theorem eqIff (x y : Rep B) :
    atom E Eq x y ↔ Big E (fun w => atWorld x w = atWorld y w) :=
  atomIff H E Eq (Core.eq 0 1) (fun _ => Iff.rfl) x y
include H in
theorem memIff (x y : Rep B) :
    atom E B.s x y ↔ Big E (fun w => B.s (atWorld x w) (atWorld y w)) :=
  atomIff H E B.s (Core.mem 0 1) (fun _ => Iff.rfl) x y

variable (rank : Rep B → Ordinal.{w})
include H
theorem reflAtom (x : Rep B) : atom E Eq x x :=
  (eqIff H E x x).mpr ((bigTrue E).mono fun _ _ => rfl)

theorem least (x : Rep B) : (scott E rank x).Nonempty := by
  let S := rank '' {z | atom E Eq x z}
  have h : S.Nonempty := ⟨_,x,reflAtom H E x,rfl⟩
  obtain ⟨y,hy,ey⟩ := wellFounded_lt.min_mem S h
  refine ⟨y,hy,fun z hz => ?_⟩
  rw [ey]
  exact le_of_not_gt (wellFounded_lt.not_lt_min S ⟨z,hz,rfl⟩)

theorem same (x y : Rep B) : name E rank x = name E rank y ↔ atom E Eq x y := by
  constructor
  · intro e
    obtain ⟨z,hz⟩ := least H E rank x
    have h : z ∈ (name E rank x).val := hz
    rw [e] at h
    exact (eqIff H E x y).mpr ((((eqIff H E x z).mp hz.1).meet
      ((eqIff H E y z).mp h.1)).mono fun _ p => p.1.trans p.2.symm)
  · intro e
    have m := (eqIff H E x y).mp e
    have a : atom E Eq x = atom E Eq y := by
      funext z
      apply propext
      rw [eqIff H,eqIff H]
      exact ⟨fun g => (m.meet g).mono fun _ h => h.1.symm.trans h.2,
        fun g => (m.meet g).mono fun _ h => h.1.trans h.2⟩
    apply Subtype.ext
    change scott E rank x = scott E rank y
    unfold scott
    rw [a]

theorem member (x y : Rep B) :
    edge E rank (name E rank x) (name E rank y) ↔ atom E B.s x y := by
  rw [memIff H]
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    apply ((((eqIff H E x a).mp ha.1).meet ((eqIff H E y b).mp hb.1)).meet
      ((memIff H E a b).mp h)).mono
    rintro w ⟨⟨e,d⟩,h⟩
    rwa [e,d]
  · intro h
    obtain ⟨a,ha⟩ := least H E rank x
    obtain ⟨b,hb⟩ := least H E rank y
    refine ⟨a,ha,b,hb,(memIff H E a b).mpr ?_⟩
    apply ((((eqIff H E x a).mp ha.1).meet ((eqIff H E y b).mp hb.1)).meet h).mono
    rintro w ⟨⟨e,d⟩,h⟩
    rwa [← e,← d]

def vals (x : α → Rep B) (w : World B) := fun j => atWorld (x j) w

theorem dichotomy (p : Form α) (x : α → Rep B) :
    Big E (fun w => Core.truth B.s p (vals x w)) ∨
    Big E (fun w => ¬ Core.truth B.s p (vals x w)) := by
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin α
  let i := fun j => (e j).castSucc
  let a := Fin.snoc (α := fun _ => B.Lg) (Prod.snd ∘ x ∘ e.symm) ⟨B.κ,B.lt⟩
  have ai : ∀ j, a (i j) = (x j).2 := by intro j; simp [i,a]
  obtain ⟨D,m⟩ := mapsFormula H E i p (Prod.fst ∘ x)
  have d := (decideBig (E := E) m a).imp_left Test.big
  simp only [Function.comp_apply,ai] at d
  exact d

omit H in
theorem coded (a : Fin (n+1) → B.Lg) :
    Big E (fun w => tuple B.small.pair n (w ∘ a) = w (tuple B.large.pair n a)) := by
  let b := Fin.snoc (α := fun _ => B.Lg) a (tuple B.large.pair n a)
  have hb : codeGraph B.large.pair n b := by simp [codeGraph,b]
  have h := Test.big (E := E) (A := codeGraph B.small.pair n) (a := b)
    ⟨_,E.laws.coding n,hb⟩
  simpa [codeGraph,b,Function.comp_def] using h

theorem selectWorld (p : Form (Option α)) (x : α → Rep B)
    (total : ∀ v : α → Q, ∃ y, Core.truth B.s p (fun j => j.elim y v)) :
    ∃ z : Rep B, Big E (fun w => Core.truth B.s p
      (fun j => j.elim (atWorld z w) (vals x w))) := by
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin α
  let i := fun j => (e j).castSucc
  let a := Fin.snoc (α := fun _ => B.Lg) (Prod.snd ∘ x ∘ e.symm) ⟨B.κ,B.lt⟩
  have ai : ∀ j, a (i j) = (x j).2 := by intro j; simp [i,a]
  let f := Prod.fst ∘ x
  obtain ⟨d,g,hg,h⟩ := H.select (decoded i p) (Subtype.val ∘ f) (by
    intro t
    obtain ⟨y,hy⟩ := total (fun j => value (f j) (t (i j)))
    exact ⟨y,(decodedReal i p f t y).mpr hy⟩)
  let G : Fn B := ⟨g,hg⟩
  refine ⟨(G,tuple B.large.pair k a),(coded E a).mono ?_⟩
  intro w hw
  obtain ⟨y,_,hy,hp⟩ := h (w ∘ a)
  have eq := (hg.1.2 _ (B.identify _).property).unique hy (readVal G _)
  have hq := (decodedReal i p f (w ∘ a) y).mp hp
  rw [eq,hw] at hq
  simp only [Function.comp_apply,ai] at hq
  exact hq

theorem counter (p : Form (Option α)) (x : α → Rep B) :
    ∃ z : Rep B, Big E (fun w => Core.truth B.s p
      (fun j => j.elim (atWorld z w) (vals x w)) →
      ∀ y, Core.truth B.s p (fun j => j.elim y (vals x w))) := by
  let q := p.imp (Formula.relabel some (Core.univ p))
  have eq (v : α → Q) (y : Q) :
      Core.truth B.s q (fun j => j.elim y v) ↔
      (Core.truth B.s p (fun j => j.elim y v) →
       ∀ z, Core.truth B.s p (fun j => j.elim z v)) := by
    let _ := Core.interpret B.s
    unfold Core.truth q
    rw [Formula.realize_imp,Formula.realize_relabel,univClause]
    rfl
  obtain ⟨z,h⟩ := selectWorld H E q x (by
    intro v
    simp_rw [eq]
    by_cases h : ∀ z, Core.truth B.s p (fun j => j.elim z v)
    · exact ⟨B.cut,fun _ => h⟩
    obtain ⟨z,hz⟩ := not_forall.mp h
    exact ⟨z,fun g => (hz g).elim⟩)
  exact ⟨z,h.mono fun _ g => (eq _ _).mp g⟩

omit H in
theorem impBig (d : Big E P ∨ Big E (fun w => ¬ P w)) :
    (Big E P → Big E R) ↔ Big E (fun w => P w → R w) := by
  constructor
  · intro f
    rcases d with h|h
    · exact (f h).mono fun _ r _ => r
    · exact h.mono fun _ g p => (g p).elim
  · exact fun g h => (g.meet h).mono fun _ p => p.1 p.2

def holds {N : Type w} (r : N → N → Prop) (p : L.BoundedFormula α n)
    (s : α → N) (t : Fin n → N) :=
  let _ := Core.interpret r
  p.Realize s t

private def index (t : L.Term α) : α :=
  match t with
  | .var j => j
  | .func r _ => nomatch r

omit H [Finite α] in
private theorem termIndex {N : Type w} [L.Structure N] (t : L.Term α) (s : α → N) :
    t.realize s = s (index t) := by
  cases t with
  | var => rfl
  | func r => exact nomatch r

private def slot : α ⊕ Fin (n+1) → Option (α ⊕ Fin n) :=
  Sum.elim (some ∘ Sum.inl) (Fin.lastCases none (fun j => some (.inr j)))

omit H [Finite α] in
theorem body (p : L.BoundedFormula α (n+1)) (v : α → Q) (b : Fin n → Q) (y : Q) :
    Core.truth B.s (Formula.relabel slot p.toFormula)
      (fun j => j.elim y (Sum.elim v b)) ↔ holds B.s p v (Fin.snoc b y) := by
  let _ := Core.interpret B.s
  have hf : Core.truth B.s p.toFormula (Sum.elim v (Fin.snoc b y)) ↔ holds B.s p v (Fin.snoc b y) := by
    unfold Core.truth holds
    rw [BoundedFormula.realize_toFormula]
    rfl
  rw [← hf]
  unfold Core.truth
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  cases j with
  | inl => rfl
  | inr j => cases j using Fin.lastCases <;> simp [slot]

omit H [Finite α] in
theorem combine (x : α → Rep B) (b : Fin n → Rep B) (w : World B) :
    vals (Sum.elim x b) w = Sum.elim (vals x w) (vals b w) := by
  funext j
  cases j <;> rfl

omit H in
theorem snocMap {N : Type w} (g : Rep B → N) (b : Fin n → Rep B) (z : Rep B) :
    g ∘ Fin.snoc b z = Fin.snoc (g ∘ b) (g z) := by
  funext j
  cases j using Fin.lastCases <;> simp

omit H in
theorem snocVals (b : Fin n → Rep B) (z : Rep B) (w : World B) :
    vals (Fin.snoc b z) w = Fin.snoc (vals b w) (atWorld z w) :=
  snocMap (fun x => atWorld x w) b z

theorem transfer (p : L.BoundedFormula α n) (x : α → Rep B) (b : Fin n → Rep B) :
    holds (edge E rank) p (name E rank ∘ x) (name E rank ∘ b) ↔
    Big E (fun w => holds B.s p (vals x w) (vals b w)) := by
  let _ := Core.interpret B.s
  let _ := Core.interpret (edge E rank)
  have coord (g : Rep B → Ult E rank) {m} (c : Fin m → Rep B) (j : α ⊕ Fin m) :
      Sum.elim (g ∘ x) (g ∘ c) j = g (Sum.elim x c j) := by cases j <;> rfl
  induction p with
  | falsum => exact ⟨fun h => False.elim h,fun h => h.point.choose_spec⟩
  | equal t r =>
    change t.realize (Sum.elim (name E rank ∘ x) (name E rank ∘ b)) =
      r.realize (Sum.elim (name E rank ∘ x) (name E rank ∘ b)) ↔ Big E
        (fun w => t.realize (Sum.elim (vals x w) (vals b w)) =
          r.realize (Sum.elim (vals x w) (vals b w)))
    simp only [termIndex,coord,← combine,same H,eqIff H]
    rfl
  | rel r ts =>
    let i := Fin.cast r.down.symm 0
    let j := Fin.cast r.down.symm 1
    change edge E rank ((ts i).realize (Sum.elim (name E rank ∘ x) (name E rank ∘ b)))
      ((ts j).realize (Sum.elim (name E rank ∘ x) (name E rank ∘ b))) ↔ Big E
        (fun w => B.s ((ts i).realize (Sum.elim (vals x w) (vals b w)))
          ((ts j).realize (Sum.elim (vals x w) (vals b w))))
    simp only [termIndex,coord,← combine,member H,memIff H]
    rfl
  | imp p q ih iq =>
    apply (imp_congr (ih b) (iq b)).trans
    apply impBig
    have d := dichotomy H E p.toFormula (Sum.elim x b)
    unfold Core.truth at d
    simp only [combine,BoundedFormula.realize_toFormula] at d
    exact d
  | @all m p ih =>
    change (∀ y, holds (edge E rank) p (name E rank ∘ x) (Fin.snoc (name E rank ∘ b) y)) ↔
      Big E (fun w => ∀ y, holds B.s p (vals x w) (Fin.snoc (vals b w) y))
    have step (z : Rep B) := ih (Fin.snoc b z)
    simp only [snocMap,snocVals] at step
    constructor
    · intro h
      obtain ⟨z,hz⟩ := counter H E (Formula.relabel slot p.toFormula) (Sum.elim x b)
      simp only [combine,body (B := B)] at hz
      exact (hz.meet ((step z).mp (h _))).mono fun _ g => g.1 g.2
    · rintro h ⟨_,z,rfl⟩
      exact (step z).mpr (h.mono fun w g => g (atWorld z w))

theorem truthBig (p : Form α) (x : α → Rep B) :
    Core.truth (edge E rank) p (name E rank ∘ x) ↔
    Big E (fun w => Core.truth B.s p (vals x w)) := by
  have h := transfer H E rank p x (default : Fin 0 → Rep B)
  have e : name E rank ∘ (default : Fin 0 → Rep B) = default := Subsingleton.elim _ _
  have d (w : World B) : vals (default : Fin 0 → Rep B) w = default := Subsingleton.elim _ _
  simp only [e,d] at h
  exact h

theorem los (p : TupleForm n) (x : Fin n → Rep B) :
    Core.truth (edge E rank) p (name E rank ∘ x) ↔
    Test E (fun t => Core.truth B.s p (fun i => value (x i).1 (t i))) (Prod.snd ∘ x) := by
  obtain ⟨D,m⟩ := mapsAll H E p (Prod.fst ∘ x)
  exact (truthBig H E rank p x).trans (testIff (E := E) m (Prod.snd ∘ x)).symm

theorem constant (q : Q) : ∃ c : Fn B, ∀ i, value c i = q := by
  let p : Form (Option (Fin 1 ⊕ Unit)) := Core.eq none (some (.inr ()))
  obtain ⟨_,c,hc,h⟩ := H.select (n := 0) p (fun _ => q) (fun _ => ⟨q,rfl⟩)
  refine ⟨⟨c,hc⟩,fun i => ?_⟩
  obtain ⟨y,_,hy,e⟩ := h (fun _ => i)
  exact ((hc.1.2 _ (B.identify i).property).unique (readVal ⟨c,hc⟩ i) hy).trans
    (show y = q from e)

theorem laws : Laws E rank := by
  refine ⟨least H E rank,same H E rank,member H E rank,los H E rank,?_⟩
  choose c hc using constant H
  let b : B.Lg := ⟨B.κ,B.lt⟩
  let j := fun q => name E rank (c q,b)
  refine ⟨c,j,hc,?_,?_,?_⟩
  · intro q a
    apply (same H E rank _ _).mpr
    apply (eqIff H E _ _).mpr
    exact (bigTrue E).mono fun w _ => (hc q (w b)).trans (hc q (w a)).symm
  · intro n p s
    let x : Fin n → Rep B := fun i => (c (s i),b)
    have h := truthBig H E rank p x
    have e : ∀ w, vals x w = s := fun w => funext fun i => hc _ (w b)
    simp only [e] at h
    exact (Iff.intro (fun t => (bigTrue E).mono fun _ _ => t)
      (fun g => g.point.choose_spec)).trans h.symm
  · intro A
    exact ⟨{p | p.1 ∈ A ∧ p.2 = (j p.1).val},fun _ _ => Iff.rfl⟩

omit H in
theorem ultrapower : expected.{u,v,w} := by
  intro M Q B h e r
  exact laws h e r

omit H
/-- For applying the theorem inside a fragment, a decoder formula has one
input code and a block of candidate coordinates. It need only be correct
on the segment. No graph of the pairing function is required in Q. -/
def Decoders (B : Base M Q) : Prop :=
  ∀ n, ∃ (m : ℕ) (d : Form (Option (Fin (n+1) ⊕ Fin m))) (b : Fin m → Q),
    ∀ (t : Fin (n+1) → B.K) (z : Fin (n+1) → Q),
      Core.truth B.s d (fun j => j.elim (ground (tuple B.small.pair n t)) (Sum.elim z b)) ↔
      z = ground ∘ t

def binary (B : Base M Q) {k} (q : BinaryForm (Fin k)) (v : Fin k → Q) (x y : Q) :=
  Core.truth B.s q (fun j => j.elim y (fun i => i.elim x v))

def expresses {k} (q : BinaryForm (Fin k)) (v : Fin k → Q)
    (R : (Fin (n+1) → B.K) → Q → Prop) :=
  ∀ t y, binary B q v (ground (tuple B.small.pair n t)) y ↔ R t y

theorem compile (D : Decoders B) (p : Form (Option (Fin (n+1) ⊕ α))) (a : α → Q) :
    ∃ k q v, expresses (B := B) (n := n) (k := k) q v (fun t y =>
      Core.truth B.s p (fun j => j.elim y (Sum.elim (ground ∘ t) a))) := by
  obtain ⟨m,d,b,hd⟩ := D n
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin (Fin m ⊕ α)
  let v := Sum.elim b a ∘ e.symm
  let l : Option (Fin (n+1) ⊕ Fin m) → Option (Option (Fin k)) ⊕ Fin (n+1) :=
    fun j => j.elim (.inl (some none)) (Sum.elim Sum.inr
      (fun i => .inl (some (some (e (.inl i))))))
  let r : Option (Fin (n+1) ⊕ α) → Option (Option (Fin k)) ⊕ Fin (n+1) :=
    fun j => j.elim (.inl none) (Sum.elim Sum.inr
      (fun i => .inl (some (some (e (.inr i))))))
  refine ⟨k, Formula.iExs (Fin (n+1)) (Formula.relabel l d ⊓ Formula.relabel r p), v, ?_⟩
  intro t y
  let x := ground (tuple B.small.pair n t)
  let s := fun j : Option (Option (Fin k)) => j.elim y (fun i => i.elim x v)
  have el (z : Fin (n+1) → Q) :
      Sum.elim s z ∘ l = fun j => j.elim x (Sum.elim z b) := by
    funext j
    rcases j with _|(_|_) <;> simp [l,s,v]
  have er (z : Fin (n+1) → Q) :
      Sum.elim s z ∘ r = fun j => j.elim y (Sum.elim z a) := by
    funext j
    rcases j with _|(_|_) <;> simp [r,s,v]
  let _ := Core.interpret B.s
  unfold binary Core.truth
  rw [Formula.realize_iExs]
  change (∃ z, Formula.Realize _ (Sum.elim s z)) ↔ _
  unfold Core.truth at hd
  simp only [Formula.realize_inf, Formula.realize_relabel,el,er]
  change (∃ z, Core.truth B.s d (fun j => j.elim (ground (tuple B.small.pair n t))
    (Sum.elim z b)) ∧ _) ↔ _
  simp only [Core.truth,hd,exists_eq_left]

theorem groundOnto (B : Base M Q) (n : ℕ) (x : Q) (hx : B.s x B.cut) :
    ∃ t, ground (tuple B.small.pair n t) = x := by
  obtain ⟨t,ht⟩ := (B.small.tuple_bijective n).2 (B.identify.symm ⟨x,hx⟩)
  exact ⟨t,by simp [ground,ht]⟩

def needed (B : Base M Q) (k : ℕ) (q : BinaryForm (Fin k)) (v : Fin k → Q) (x : Q) :=
  x = B.cut ∧ ∃ (n m : ℕ) (p : Form (Option (Fin (n+1) ⊕ Fin m))) (a : Fin m → Q),
    expresses (B := B) (n := n) q v (fun t y =>
      Core.truth B.s p (fun j => j.elim y (Sum.elim (ground ∘ t) a)))

theorem useInstance (D : Decoders B) (I : B.instances (needed B))
    (p : Form (Option (Fin (n+1) ⊕ α))) (a : α → Q)
    (tot : ∀ t : Fin (n+1) → B.K, ∃ y, Core.truth B.s p
      (fun j => j.elim y (Sum.elim (ground ∘ t) a))) :
    let R := fun (t : Fin (n+1) → B.K) (y : Q) =>
      Core.truth B.s p (fun j => j.elim y (Sum.elim (ground ∘ t) a))
    (∃ d, ∀ t, ∃ y, B.s y d ∧ R t y) ∧
      ∃ f, Core.graphOn B.s f B.cut ∧ ∀ t, ∃ y,
        Core.graphValue B.s f (ground (tuple B.small.pair n t)) y ∧ R t y := by
  obtain ⟨k,q,v,h⟩ := compile D p a
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin α
  have req : needed B k q v B.cut := by
    refine ⟨rfl,n,m,Formula.relabel (Option.map (Sum.map id e)) p,a ∘ e.symm,?_⟩
    intro t y
    rw [h]
    let _ := Core.interpret B.s
    unfold Core.truth
    simp only [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext j
    rcases j with _|(_|_) <;> simp
  have allx : ∀ x, B.s x B.cut → ∃ y, binary B q v x y := by
    intro x hx
    obtain ⟨t,rfl⟩ := groundOnto B n x hx
    obtain ⟨y,hy⟩ := tot t
    exact ⟨y,(h t y).mpr hy⟩
  obtain ⟨hc,hs⟩ := I k q v B.cut req
  obtain ⟨d,hd⟩ := hc allx
  obtain ⟨f,hf,hw⟩ := hs allx
  refine ⟨⟨d,fun t => ?_⟩,f,hf,fun t => ?_⟩
  · obtain ⟨y,hy,hr⟩ := hd _ (B.identify (tuple B.small.pair n t)).property
    exact ⟨y,hy,(h t y).mp hr⟩
  · obtain ⟨y,hy,hr⟩ := hw _ (B.identify (tuple B.small.pair n t)).property
    exact ⟨y,hy,(h t y).mp hr⟩

theorem fragmentOfInstances (D : Decoders B) (I : B.instances (needed B))
    (sep : letI : Nonempty Q := ⟨B.cut⟩
      ∀ k (q : BinaryForm (Fin k)), Core.satisfies B.s (Core.separation (Core.exist q)) default) :
    Fragment B := by
  let _ : Nonempty Q := ⟨B.cut⟩
  let _ := Core.interpret B.s
  constructor
  · intro n α _ p a
    obtain ⟨k,q,v,h⟩ := compile D (Formula.relabel some p) a
    obtain ⟨d,hd⟩ := (separationSemantics B.s _).mp (sep k q) B.cut v
    refine ⟨d,fun z hz => ((hd z).mp hz).1,fun t => ?_⟩
    rw [hd,and_iff_right (show B.s (ground _) B.cut from (B.identify _).property)]
    unfold satisfies Core.satisfies
    rw [existClause]
    unfold expresses binary Core.truth at h
    simp_rw [h,Formula.realize_relabel]
    exact ⟨fun ⟨_,g⟩ => g,fun g => ⟨B.cut,g⟩⟩
  · intro n α _ p a _ tot
    obtain ⟨d,hd⟩ := (useInstance D I p a tot).1
    let i := Option.map (Sum.map (id : Fin (n+1) → _) (some : α → Option α))
    let r := Core.mem none (some (.inr none)) ⊓ Formula.relabel i p
    let b := fun j : Option α => j.elim d a
    have eq (t : Fin (n+1) → B.K) (y : Q) :
        Core.truth B.s r (fun j => j.elim y (Sum.elim (ground ∘ t) b)) ↔
        B.s y d ∧ Core.truth B.s p (fun j => j.elim y (Sum.elim (ground ∘ t) a)) := by
      unfold Core.truth r
      rw [Formula.realize_inf,Formula.realize_relabel]
      apply and_congr Iff.rfl
      apply iff_of_eq
      congr 1
      funext j
      rcases j with _|(_|_) <;> rfl
    obtain ⟨f,hf,h⟩ := (useInstance D I r b (by simp_rw [eq]; exact hd)).2
    refine ⟨d,f,hf,fun t => ?_⟩
    obtain ⟨y,hy,hr⟩ := h t
    exact ⟨y,((eq t y).mp hr).1,hy,((eq t y).mp hr).2⟩
end

namespace Codes
open Reflection Core
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
variable {M : Type u} [Nonempty M] {r : M → M → Prop} {α : Type}

def join (r : M → M → Prop) (h x y z : M) :=
  ∃ p, kuratowski r x y p ∧ graphValue r h p z

theorem pairD (r : M → M → Prop) (x y z : α) :
    D r (fun s => kuratowski r (s x) (s y) (s z)) :=
  ⟨Fin 3,inferInstance,Core.pair 0 1 2,![.inl x,.inl y,.inl z],
    fun _ => (graphFormulas r _ 0 1 2).1⟩

theorem joinD (r : M → M → Prop) (h : M) (x y z : α) :
    D r (fun s => join r h (s x) (s y) (s z)) := by
  unfold join
  apply D.ex
  apply D.and
  · apply pairD
  · exact (graphD r (0 : Fin 3) 1 2).sub ![.inr h,.inl none,.inl (some z)]

variable {B : Base M M} (U : UniverseBase B) (H : modelsZF B.r)
section
variable {Q : Type v} {B : Base M Q} (ZFh : modelsZF B.r)
include ZFh in
theorem coding : ∃ h, ∀ x y z, join B.r h x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z := by
  obtain ⟨h,hh⟩ := B.ambientCode
  refine ⟨h,fun x y z => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,hz⟩
    obtain ⟨a,b,ha,e⟩ := (hh p z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality _ ZFh _ _ _ _ _ _ ha hp).mp rfl
    exact ⟨a,b,rfl,rfl,e⟩
  · rintro ⟨a,b,rfl,rfl,e⟩
    obtain ⟨p,hp⟩ := (pairExists _ ZFh a.val b.val).exists
    exact ⟨p,hp,(hh p z).mpr ⟨a,b,hp,e⟩⟩

end


def decode (r : M → M → Prop) (h : M) :
    (n : ℕ) → M → (Fin (n+1) → M) → Prop
  | 0,x,t => t 0 = x
  | n+1,x,t => ∃ y, join r h y (t (Fin.last _)) x ∧ decode r h n y (fun i => t i.castSucc)

theorem decD (r : M → M → Prop) (h : M) (n : ℕ) (x : α) (t : Fin (n+1) → α) :
    D r (fun s => decode r h n (s x) (s ∘ t)) := by
  induction n generalizing α with
  | zero =>
    exact ⟨Bool,inferInstance,Core.eq true false,fun b => .inl (if b then t 0 else x),
      fun _ => Iff.rfl⟩
  | succ n ih =>
    simp only [decode, Function.comp_apply]
    apply D.ex
    apply D.and
    · exact joinD r h none (some (t _)) (some x)
    · exact ih none (fun i => some (t i.castSucc))

variable {h : M} (hc : ∀ x y z, join B.r h x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z)
include hc in
omit [Nonempty M] in
theorem joinIff (a b : B.Lg) (x y : M) :
    join B.r h x y (B.large.pair a b).val ↔ x = a.val ∧ y = b.val := by
  rw [hc]
  constructor
  · rintro ⟨c,d,rfl,rfl,e⟩
    obtain ⟨rfl,rfl⟩ := B.large.inj c d a b (Subtype.ext e)
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨a,b,rfl,rfl,rfl⟩

include U hc in
theorem decReal (n : ℕ) (t : Fin (n+1) → B.K) (z : Fin (n+1) → M) :
    decode B.r h n (ground (tuple B.small.pair n t)) z ↔ z = ground ∘ t := by
  induction n with
  | zero =>
    exact ⟨fun e => funext fun i => Subsingleton.elim (0 : Fin 1) i ▸
      (show z 0 = ground (t 0) from e),fun e => congrFun e 0⟩
  | succ n ih =>
    rw [decode,PreExtender.tuple,U.coord,B.restrictPair]
    simp only [joinIff hc, ← U.coord]
    constructor
    · rintro ⟨y,⟨e,l⟩,d⟩
      subst y
      have eq := (ih (fun i => t i.castSucc) (fun i => z i.castSucc)).mp d
      exact funext (Fin.lastCases l (fun i => congrFun eq i))
    · rintro rfl
      exact ⟨_,⟨rfl,rfl⟩,(ih (fun i => t i.castSucc) _).mpr rfl⟩

include U H in
theorem decoders : Decoders B := by
  classical
  obtain ⟨h,hc⟩ := coding H
  intro n
  obtain ⟨ι,fi,p,f,hp⟩ := decD B.r h n (none : Option (Fin (n+1))) some
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let v : ι → M := fun j => (f j).elim (fun _ => B.κ) id
  let g : ι → Option (Fin (n+1) ⊕ Fin (Fintype.card ι)) :=
    fun j => (f j).elim (Option.map Sum.inl) (fun _ => some (.inr (e j)))
  refine ⟨_,Formula.relabel g p,v ∘ e.symm,fun t z => ?_⟩
  let _ := Core.interpret B.r
  let x := ground (tuple B.small.pair n t)
  rw [U.rel]
  refine Formula.realize_relabel.trans (Iff.trans ?_ (decReal U hc n t z))
  refine Iff.trans ?_ (hp (fun j => j.elim x z))
  apply iff_of_eq
  unfold JointFoundations.FND02.satisfies Core.satisfies
  congr 1
  funext j
  simp only [Function.comp_apply,g]
  cases hj : f j with
  | inl a => cases a <;> rfl
  | inr a => simp [v,hj]

include U H in
theorem fragment (ac : Core.satisfies B.r Core.choiceAx default) : Fragment B := by
  apply fragmentOfInstances (decoders U H)
  · intro k q v a _
    rw [U.rel]
    refine ⟨collectionScheme B.r H q v a,fun tot => ?_⟩
    obtain ⟨f,hf,w⟩ := Los.chooseGraph H ac q v tot
    refine ⟨f,hf,fun i hi => ?_⟩
    obtain ⟨y,hy⟩ := (hf.1.2 i hi).exists
    exact ⟨y,hy,w i hi y hy⟩
  · intro k q
    rw [U.rel]
    exact H _ (.inl (.inr ⟨k,_,rfl⟩))


def hit (r : M → M → Prop) (h i j d : M) := ∃ z, join r h i j z ∧ r z d

section
variable {Q : Type v} {B : Base M Q} (hcode : ∀ x y z, join B.r h x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z)
include hcode in
omit [Nonempty M] in
theorem hitReal (i j : B.Lg) (d : M) :
    hit B.r h i.val j.val d ↔ B.r (B.large.pair i j).val d := by
  constructor
  · rintro ⟨z,hz,hd⟩
    obtain ⟨a,b,ea,eb,rfl⟩ := (hcode _ _ _).mp hz
    have : a = i := Subtype.ext ea
    have : b = j := Subtype.ext eb
    rwa [‹a = i›,‹b = j›] at hd
  · exact fun e => ⟨_,(hcode _ _ _).mpr ⟨i,j,rfl,rfl,rfl⟩,e⟩
end

def testEq (B : Base M M) (h g f a k b : M) :=
  ∃ x d, graphValue B.r g x d ∧ hit B.r h a b d ∧
    ∀ i, B.r i B.κ → ∀ j, B.r j B.κ →
      (hit B.r h i j x ↔ ∃ y, graphValue B.r f i y ∧ graphValue B.r k j y)

theorem memC (r : M → M → Prop) (x : α) (c : M) :
    D r (fun s => r (s x) c) :=
  (D.mem r true false).sub (fun b => if b then .inl x else .inr c)

theorem graphC (r : M → M → Prop) (g : M) (x y : α) :
    D r (fun s => graphValue r g (s x) (s y)) :=
  (graphD r (0 : Fin 3) 1 2).sub ![.inr g,.inl x,.inl y]

theorem iffD {P Q : (α → M) → Prop} (d : D r P) (e : D r Q) :
    D r (fun s => P s ↔ Q s) :=
  ((d.imp e).and (e.imp d)).cong fun _ => iff_iff_implies_and_implies.symm

theorem testD (B : Base M M) (h g : M) (f a k b : α) :
    D B.r (fun s => testEq B h g (s f) (s a) (s k) (s b)) := by
  unfold testEq hit
  repeat' first | apply joinD | apply D.mem | apply memC | apply graphD | apply graphC | apply D.ex | apply D.all | apply D.and | apply D.imp | apply iffD

variable {E : Short B} {g : M} (G : Graph E g)
include U in
omit [Nonempty M] in
theorem valReal (f : Fn B) (i : B.K) (y : M) :
    graphValue B.r f.val i.val y ↔ value f i = y := by
  simp only [← U.rel, ← U.coord]
  exact ⟨fun hy => (f.property.1.2 _ (B.identify i).property).unique (readVal f i) hy,
    fun e => e ▸ readVal f i⟩

include U hc in
theorem testInput (x : M) (X : B.Input) (hx : Names x X.val) (f k : Fn B) :
    (∀ i, B.r i B.κ → ∀ j, B.r j B.κ →
      (hit B.r h i j x ↔ ∃ y, graphValue B.r f.val i y ∧ graphValue B.r k.val j y)) ↔
    ∀ t : Fin 2 → B.K, value f (t 0) = value k (t 1) ↔
      PreExtender.tuple B.small.pair 1 t ∈ X.val := by
  have eq (i j : B.K) : hit B.r h i.val j.val x ↔ B.small.pair i j ∈ X.val := by
    rw [← hx.2,B.restrictPair]
    exact hitReal hc (B.lift i) (B.lift j) x
  have ev (i j : B.K) :
      (∃ y, graphValue B.r f.val i.val y ∧ graphValue B.r k.val j.val y) ↔
        value f i = value k j := by simp [valReal U, eq_comm]
  constructor
  · intro l t
    exact (ev _ _).symm.trans ((l _ (t 0).property _ (t 1).property).symm.trans (eq _ _))
  · intro l i hi j hj
    exact (eq ⟨i,hi⟩ ⟨j,hj⟩).trans ((l ![⟨i,hi⟩,⟨j,hj⟩]).symm.trans (ev ⟨i,hi⟩ ⟨j,hj⟩).symm)

include U H hc G in
theorem testReal (a b : Rep B) :
    testEq B h g a.1.val a.2.val b.1.val b.2.val ↔ atom E Eq a b := by
  constructor
  · rintro ⟨x,d,⟨p,hp,he⟩,hd,l⟩
    obtain ⟨X,u,v,hu,hv,huv⟩ := G.2 p hp
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ he huv).mp rfl
    exact ⟨_,⟨X,(testInput U hc x X hu a.1 b.1).mp l,fun _ => Iff.rfl⟩,
      (hv.2 _).mp ((hitReal hc a.2 b.2 d).mp hd)⟩
  · rintro ⟨D,⟨X,l,w⟩,ok⟩
    obtain ⟨x,d,hx,hd,e⟩ := G.1 X
    exact ⟨x,d,e,(hitReal hc a.2 b.2 d).mpr ((hd.2 _).mpr ((w _).mp ok)),
      (testInput U hc x X hx a.1 b.1).mpr l⟩


theorem fnD (r : M → M → Prop) (x : α) (a : M) :
    D r (fun s => graphOn r (s x) a) :=
  ⟨Bool,inferInstance,Core.functionGraph true false,
    fun b => if b then .inl x else .inr a,
    fun _ => (graphFormulas r _ true false true).2.2.1⟩

include U in
omit [Nonempty M] in
theorem fnReal (f : M) : graphOn B.r f B.κ ↔ graphOn B.s f B.cut := by rw [U.rel,U.cut]

def related (E : Short B) (p q : M) :=
  ∃ x y : Rep B, pairCode x p ∧ pairCode y q ∧ atom E Eq x y

include U H hc G in
theorem relatedD : Def₂ B.r (related E) := by
  intro α p q
  let P := fun s : α → M => ∃ f a k b,
    graphOn B.r f B.κ ∧ B.r a B.support ∧ kuratowski B.r f a (s p) ∧
    graphOn B.r k B.κ ∧ B.r b B.support ∧ kuratowski B.r k b (s q) ∧ testEq B h g f a k b
  have d : D B.r P := by
    unfold P
    repeat' first | apply testD | apply fnD | apply memC | apply pairD | apply D.and | apply D.ex
  apply d.cong
  intro s
  constructor
  · rintro ⟨f,a,k,b,hf,ha,hp,hk,hb,hq,e⟩
    let x : Rep B := (⟨f,(fnReal U f).mp hf⟩,⟨a,ha⟩)
    let y : Rep B := (⟨k,(fnReal U k).mp hk⟩,⟨b,hb⟩)
    exact ⟨x,y,hp,hq,(testReal U H hc G x y).mp e⟩
  · rintro ⟨x,y,hp,hq,e⟩
    exact ⟨_,_,_,_,(fnReal U _).mpr x.1.property,x.2.property,hp,
      (fnReal U _).mpr y.1.property,y.2.property,hq,(testReal U H hc G x y).mpr e⟩

include H in
theorem pairInj {x y : Rep B} {p : M} (hx : pairCode x p) (hy : pairCode y p) : x = y := by
  obtain ⟨a,b⟩ := (pairEquality _ H _ _ _ _ _ _ hx hy).mp rfl
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)

def attained (P : M → Prop) (R : M → M → Prop) (z : M) := ∃ q, P q ∧ R q z
def minimalSet (r R : M → M → Prop) (P : M → Prop) (A : M) :=
  ∃ z, Least r (attained P R) z ∧ ∀ q, r q A ↔ P q ∧ R q z

variable {R V S : M → M → Prop}

theorem minimalD (d : Def₂ r S) (e : Def₂ r R) :
    Def₂ r (fun p => minimalSet r R (S p)) := by
  have a : Def₂ r (fun p => attained (S p) R) := by
    intro β x y
    unfold attained
    apply D.ex
    exact (d (some x) none).and (e none (some y))
  intro β x y
  unfold minimalSet
  apply D.ex
  apply D.and
  · exact leastDef (R := fun p => attained (S p) R) @a (some x) none
  · apply D.all
    exact iffD (D.mem r none (some (some y)))
      ((d (some (some x)) none).and (e none (some none)))

theorem minimalExists (Z : modelsZF r) (hh : hierarchy r R V) (e : Def₂ r R)
    {P : M → Prop} (d : D r (fun s : Unit → M => P (s ()))) (ne : ∃ p, P p) :
    ∃! A, minimalSet r R P A := by
  obtain ⟨p,hp⟩ := ne
  obtain ⟨b,hb⟩ := (hh.1.1 p).exists
  have da : D r (fun s : Unit → M => attained P R (s ())) := by
    unfold attained
    apply D.ex
    exact (d.sub (fun _ => .inl none)).and (e none (some ()))
  have m := Reflection.least Z (P := attained P R) da ⟨b,(hh.1.2 _ _ hb).1,p,hp,hb⟩
  obtain ⟨z,hz⟩ := m.exists
  obtain ⟨a,oa,ha⟩ := HierarchyProof.successorOrd Z hz.1
  obtain ⟨v,hv⟩ := (hh.2.2.1 a oa).exists
  have dz : D r (fun s : Unit → M => P (s ()) ∧ R (s ()) z) :=
    d.and ((e true false).sub (fun i => if i then .inl () else .inr z))
  obtain ⟨n,f,t,hf⟩ := Reflection.one (P := fun q => P q ∧ R q z) dz
  obtain ⟨A,hA,_⟩ := exactSubset _ Z f t v
  have law (q) : r q A ↔ P q ∧ R q z := by
    rw [hA,hf]
    exact and_iff_right_of_imp fun h =>
      ((hh.2.2.2.1 a v hv).2.2.2.2.2 q z h.2).mpr ((ha z).mpr (.inr rfl))
  refine ⟨A,⟨z,hz,law⟩,?_⟩
  rintro C ⟨w,hw,hw'⟩
  have := m.unique hw hz
  subst w
  exact extSet Z fun q => (hw' q).trans (law q).symm

theorem hierarchyExists (Z : modelsZF r) : ∃ R V, hierarchy r R V ∧ Def₂ r R := by
  obtain ⟨f,t,w⟩ := cumulativeHierarchy.{u}
  refine ⟨_,_,w r Z Fin.elim0,?_⟩
  intro β x y
  refine ⟨_,inferInstance,f,fun i => .inl (i.elim y (fun j => j.elim x Fin.elim0)),?_⟩
  intro s
  unfold instanceRel JointFoundations.FND02.satisfies
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|j)
  · rfl
  · rfl
  · exact Fin.elim0 j


theorem restriction (Z : modelsZF r) (d : Def₂ r S) (A : M)
    (tot : ∀ p, r p A → ∃! y, S p y) :
    ∃ g, graphOn r g A ∧ ∀ p y, graphValue r g p y ↔ r p A ∧ S p y := by
  obtain ⟨n,f,v,hf⟩ := D.binary (R := S) (d true false)
  have h : ∀ p, r p A → ∃! y, instanceRel r f v p y := by
    simp_rw [hf]
    exact tot
  obtain ⟨g,hg,l⟩ := (exactGraph _ Z f v A h).exists
  exact ⟨g,hg,fun p y => (l p y).trans (and_congr_right fun _ => hf p y)⟩

def constPair (B : Base M M) (q p : M) :=
  ∃ f a, graphOn B.r f B.κ ∧ B.r a B.support ∧ kuratowski B.r f a p ∧
    ∀ i, B.r i B.κ → graphValue B.r f i q

theorem constD (B : Base M M) : Def₂ B.r (constPair B) := by
  intro β x y
  unfold constPair
  repeat' first | apply fnD | apply memC | apply pairD | apply graphD | apply D.and | apply D.ex | apply D.all | apply D.imp

include U in
theorem constReal (q p : M) : constPair B q p ↔
    ∃ x : Rep B, pairCode x p ∧ ∀ i, value x.1 i = q := by
  constructor
  · rintro ⟨f,a,hf,ha,hp,w⟩
    let x : Rep B := (⟨f,(fnReal U _).mp hf⟩,⟨a,ha⟩)
    exact ⟨x,hp,fun i => (valReal U x.1 i q).mp (w _ i.property)⟩
  · rintro ⟨x,hp,w⟩
    exact ⟨_,_,(fnReal U _).mpr x.1.property,x.2.property,hp,
      fun i hi => (valReal U x.1 ⟨i,hi⟩ q).mpr (w _)⟩

variable {rank : Rep B → Ordinal.{w}} (Lw : Laws E rank)

def fiber (E : Short B) (rank : Rep B → Ordinal.{w}) (u : Ult E rank) (p : M) :=
  ∃ x, u = name E rank x ∧ pairCode x p

include H Lw in
theorem fiberEq {x : Rep B} {p : M} (hp : pairCode x p) :
    related E p = fiber E rank (name E rank x) := by
  funext q
  apply propext
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    obtain rfl := pairInj H hp ha
    exact ⟨b,(Lw.equal _ _).mpr he,hb⟩
  · rintro ⟨y,e,hy⟩
    exact ⟨x,y,hp,hy,(Lw.equal _ _).mp e⟩

include H in
theorem pairTotal (x : Rep B) : ∃ p, pairCode x p :=
  (pairExists _ H x.1.val x.2.val).exists

include H Lw in
theorem namesExist (d : Def₂ B.r (related E)) (hh : hierarchy B.r R V) (e : Def₂ B.r R)
    (u : Ult E rank) : ∃! A, minimalSet B.r R (fiber E rank u) A := by
  obtain ⟨_,x,rfl⟩ := u
  obtain ⟨p,hp⟩ := pairTotal H x
  change ∃! A, minimalSet B.r R (fiber E rank (name E rank x)) A
  apply minimalExists H hh @e
  · rw [← fiberEq H Lw hp]
    exact (d true false).sub (fun i => if i then .inr p else .inl ())
  · exact ⟨p,x,rfl,hp⟩

include H in
theorem injective {code : Ult E rank → M}
    (spec : ∀ u, minimalSet B.r R (fiber E rank u) (code u)) : Function.Injective code := by
  intro u v eq
  obtain ⟨z,⟨_,⟨p,⟨x,hx,hp⟩,hz⟩,_⟩,s⟩ := spec u
  have m := (s p).mpr ⟨⟨x,hx,hp⟩,hz⟩
  rw [eq] at m
  obtain ⟨_,_,t⟩ := spec v
  obtain ⟨y,hy,hq⟩ := ((t p).mp m).1
  rw [hx,hy,pairInj H hp hq]


include U H G Lw in
theorem build (fr : Fragment B) : ClassCodes E rank := by
  obtain ⟨h,hc⟩ := coding H
  have d : Def₂ B.r (related E) := relatedD U H hc G
  obtain ⟨R,V,hh,e⟩ := hierarchyExists H
  have tot := namesExist H Lw @d hh @e
  choose code spec using fun u => (tot u).exists
  obtain ⟨c,j,hcst,hj,elem,_⟩ := Lw.embedding
  let S := fun p => minimalSet B.r R (related E p)
  have ds : Def₂ B.r S := minimalD (S := related E) (R := R) @d @e
  have agree (x : Rep B) (p y : M) (hp : pairCode x p) :
      S p y ↔ y = code (name E rank x) := by
    unfold S
    rw [fiberEq H Lw hp]
    exact ⟨fun hy => (tot _).unique hy (spec _),fun eq => eq.symm ▸ spec _⟩
  refine ⟨R,code,c,j,hh.1,injective H spec,?_,hcst,hj,elem,?_,?_⟩
  · intro x
    obtain ⟨z,⟨_,⟨p,⟨y,eq,hy⟩,hz⟩,mn⟩,w⟩ := spec (name E rank x)
    refine ⟨z,⟨y,p,(Lw.equal _ _).mp eq,hy,hz⟩,?_,?_⟩
    · intro b q t he hq ht lt
      exact mn t lt ⟨q,⟨b,(Lw.equal _ _).mpr he,hq⟩,ht⟩
    · intro q
      rw [w]
      simp only [fiber,Lw.equal]
  · intro A
    let T := fun q y => ∃ p, constPair B q p ∧ S p y
    have dt : Def₂ B.r T := by
      intro β a b
      unfold T
      apply D.ex
      exact (constD B (some a) none).and (ds none (some b))
    have te (q y) : T q y ↔ y = code (j q) := by
      constructor
      · rintro ⟨p,hp,hs⟩
        obtain ⟨x,hx,hv⟩ := (constReal U q p).mp hp
        have ex : name E rank x = j q := by
          rw [hj q x.2,Lw.equal,eqIff fr]
          exact (bigTrue E).mono fun w _ => (hv (w x.2)).trans (hcst q (w x.2)).symm
        rw [← ex]
        exact (agree x p y hx).mp hs
      · intro ey
        let a : B.Lg := ⟨B.κ,B.lt⟩
        obtain ⟨p,hp⟩ := pairTotal H (c q,a)
        refine ⟨p,(constReal U q p).mpr ⟨(c q,a),hp,hcst q⟩,
          (agree (c q,a) p y hp).mpr ?_⟩
        rwa [← hj q a]
    have t : ∀ q, B.r q A → ∃! y, T q y := by
      intro q _
      exact ⟨_,(te q _).mpr rfl,fun _ hy => (te q _).mp hy⟩
    obtain ⟨f,hf,w⟩ := restriction H @dt A t
    exact ⟨f,hf,fun q y => (w q y).trans (and_congr_right fun _ => te q y)⟩
  · intro A hA
    have t : ∀ p, B.r p A → ∃! y, S p y := by
      intro p hp
      obtain ⟨x,hx⟩ := hA p hp
      exact ⟨_,(agree x p _ hx).mpr rfl,fun _ hy => (agree x p _ hx).mp hy⟩
    obtain ⟨f,hf,w⟩ := restriction H @ds A t
    refine ⟨f,hf,fun p y => (w p y).trans (and_congr_right fun hp => ?_)⟩
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := hA p hp
      exact ⟨x,hx,(agree x p y hx).mp hy⟩
    · rintro ⟨x,hx,eq⟩
      exact (agree x p y hx).mpr eq

end Codes

theorem classUltrapower : classExpected.{u,w} := by
  intro M _ B U Z E g G
  have H : Core.modelsZF B.r := fun σ h => Z σ (.inr h)
  have fr := Codes.fragment U H (Z _ (.inl rfl))
  refine ⟨fr,fun rank => ?_⟩
  have l := laws fr E rank
  exact ⟨l,Codes.build U H G l fr⟩

namespace Ambient
open Reflection Core Codes
variable {M : Type u} [Nonempty M] {Q : Type v} {B : Base M Q} (P : Presentation B)
  {α : Type}

def dom (x : M) := ∃ a, P.enc a = x
def rel (x y : M) := ∃ a b, P.enc a = x ∧ P.enc b = y ∧ B.s a b
def coord (x y : M) := ∃ i : B.K, i.val = x ∧ P.enc (ground i) = y
def every (F : M → Prop) := ∀ x, dom P x → F x
def someQ (F : M → Prop) := ∃ x, dom P x ∧ F x

theorem domD (x : α) : D B.r (fun s => dom P (s x)) :=
  P.domain.sub (fun _ => .inl x)
theorem relD (x y : α) : D B.r (fun s => rel P (s x) (s y)) := P.mem x y
theorem coordD (x y : α) : D B.r (fun s => coord P (s x) (s y)) := P.coord x y
theorem eqD (r : M → M → Prop) (x y : α) : D r (fun s => s x = s y) :=
  ⟨Bool,inferInstance,Core.eq true false,fun b => .inl (if b then x else y),fun _ => Iff.rfl⟩
theorem orD {r : M → M → Prop} {F G : (α → M) → Prop} (d : D r F) (e : D r G) :
    D r (fun s => F s ∨ G s) := (d.neg.and e.neg).neg.cong fun _ => by tauto

theorem everyReal (F : M → Prop) : every P F ↔ ∀ a, F (P.enc a) := by
  unfold every dom
  simp
theorem someReal (F : M → Prop) : someQ P F ↔ ∃ a, F (P.enc a) := by
  unfold someQ dom
  simp
theorem relReal (a b : Q) : rel P (P.enc a) (P.enc b) ↔ B.s a b := by
  simp [rel,P.inj.eq_iff]

def two (x y z : M) := every P fun t => rel P t z ↔ t = x ∨ t = y
def kp (x y z : M) := someQ P fun a => two P x x a ∧
  someQ P fun b => two P x y b ∧ two P a b z
def gv (f x y : M) := someQ P fun z => rel P z f ∧ kp P x y z
def onCut (x : M) := rel P x (P.enc B.cut)
def fn (f : M) := dom P f ∧
  ((every P fun x => onCut P x ↔ someQ P (gv P f x)) ∧
   (every P fun x => onCut P x → someQ P fun y => gv P f x y ∧
     every P fun z => gv P f x z → z = y) ∧
   (every P fun z => rel P z f → someQ P fun x => onCut P x ∧
     someQ P fun y => kp P x y z))
def ev (f i y : M) := dom P y ∧ ∃ x, coord P i x ∧ gv P f x y

theorem twoD (x y z : α) : D B.r (fun s => two P (s x) (s y) (s z)) := by
  unfold two every
  repeat' first | apply relD | apply domD | apply eqD | apply D.all | apply D.imp | apply iffD | apply orD
theorem kpD (x y z : α) : D B.r (fun s => kp P (s x) (s y) (s z)) := by
  unfold kp someQ
  repeat' first | apply twoD | apply domD | apply D.and | apply D.ex
theorem gvD (x y z : α) : D B.r (fun s => gv P (s x) (s y) (s z)) := by
  unfold gv someQ
  repeat' first | apply kpD | apply relD | apply domD | apply D.and | apply D.ex
theorem cutD (x : α) : D B.r (fun s => onCut P (s x)) :=
  (relD P true false).sub (fun b => if b then .inl x else .inr (P.enc B.cut))
theorem fnDef (x : α) : D B.r (fun s => fn P (s x)) := by
  unfold fn someQ every
  repeat' first | apply gvD | apply kpD | apply relD | apply domD | apply cutD | apply eqD | apply D.and | apply D.ex | apply D.all | apply D.imp | apply iffD
theorem evD (x y z : α) : D B.r (fun s => ev P (s x) (s y) (s z)) := by
  unfold ev
  repeat' first | apply gvD | apply coordD | apply domD | apply D.and | apply D.ex

theorem kpReal (x y z : Q) : kp P (P.enc x) (P.enc y) (P.enc z) ↔ kuratowski B.s x y z := by
  simp only [kp,two,someReal,everyReal,relReal,P.inj.eq_iff,kuratowski,twoSet]
theorem gvReal (f x y : Q) : gv P (P.enc f) (P.enc x) (P.enc y) ↔ graphValue B.s f x y := by
  simp only [gv,someReal,kpReal,relReal,graphValue]
theorem fnReal (f : Q) : fn P (P.enc f) ↔ graphOn B.s f B.cut := by
  have hd : dom P (P.enc f) := ⟨_,rfl⟩
  simp only [fn,hd,true_and,onCut,everyReal,someReal,relReal,gvReal,kpReal,P.inj.eq_iff,
    graphOn,ExistsUnique,and_assoc]
theorem evReal (f : Fn B) (i : B.K) (y : M) :
    ev P (P.enc f.val) i.val y ↔ P.enc (value f i) = y := by
  constructor
  · rintro ⟨⟨a,rfl⟩,_,⟨j,e,rfl⟩,h⟩
    obtain rfl : j = i := Subtype.ext e
    exact congrArg P.enc ((f.property.1.2 _ (B.identify _).property).unique
      (readVal f j) ((gvReal P _ _ _).mp h))
  · rintro rfl
    exact ⟨⟨_,rfl⟩,_,⟨i,rfl,rfl⟩,(gvReal P _ _ _).mpr (readVal f i)⟩

variable (H : modelsZF B.r) {h : M} (hc : ∀ x y z, join B.r h x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z)
variable {E : Short B} {g : M} (G : Graph E g)

def testEq (h g f a k b : M) :=
  ∃ x d, graphValue B.r g x d ∧ hit B.r h a b d ∧
    ∀ i, B.r i B.κ → ∀ j, B.r j B.κ →
      (hit B.r h i j x ↔ ∃ y, ev P f i y ∧ ev P k j y)

theorem testD (h g : M) (f a k b : α) :
    D B.r (fun s => testEq P h g (s f) (s a) (s k) (s b)) := by
  unfold testEq hit
  repeat' first | apply evD | apply joinD | apply D.mem | apply memC | apply graphD | apply graphC | apply D.ex | apply D.all | apply D.and | apply D.imp | apply iffD
include P hc in
theorem testInput (x : M) (X : B.Input) (hx : Names x X.val) (f k : Fn B) :
    (∀ i, B.r i B.κ → ∀ j, B.r j B.κ →
      (hit B.r h i j x ↔ ∃ y, ev P (P.enc f.val) i y ∧ ev P (P.enc k.val) j y)) ↔
    ∀ t : Fin 2 → B.K, value f (t 0) = value k (t 1) ↔
      PreExtender.tuple B.small.pair 1 t ∈ X.val := by
  have eq (i j : B.K) : hit B.r h i.val j.val x ↔ B.small.pair i j ∈ X.val := by
    rw [← hx.2,B.restrictPair]
    exact hitReal hc (B.lift i) (B.lift j) x
  have ev (i j : B.K) :
      (∃ y, ev P (P.enc f.val) i.val y ∧ ev P (P.enc k.val) j.val y) ↔
        value f i = value k j := by simp [evReal P, P.inj.eq_iff, eq_comm]
  constructor
  · intro l t
    exact (ev _ _).symm.trans ((l _ (t 0).property _ (t 1).property).symm.trans (eq _ _))
  · intro l i hi j hj
    exact (eq ⟨i,hi⟩ ⟨j,hj⟩).trans ((l ![⟨i,hi⟩,⟨j,hj⟩]).symm.trans (ev ⟨i,hi⟩ ⟨j,hj⟩).symm)

include P H hc G in
theorem testReal (a b : Rep B) :
    testEq P h g (P.enc a.1.val) a.2.val (P.enc b.1.val) b.2.val ↔ atom E Eq a b := by
  constructor
  · rintro ⟨x,d,⟨p,hp,he⟩,hd,l⟩
    obtain ⟨X,u,v,hu,hv,huv⟩ := G.2 p hp
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ he huv).mp rfl
    exact ⟨_,⟨X,(testInput P hc x X hu a.1 b.1).mp l,fun _ => Iff.rfl⟩,
      (hv.2 _).mp ((hitReal hc a.2 b.2 d).mp hd)⟩
  · rintro ⟨D,⟨X,l,w⟩,ok⟩
    obtain ⟨x,d,hx,hd,e⟩ := G.1 X
    exact ⟨x,d,e,(hitReal hc a.2 b.2 d).mpr ((hd.2 _).mpr ((w _).mp ok)),
      (testInput P hc x X hx a.1 b.1).mpr l⟩



theorem asFn (f : M) : fn P f ↔ ∃ x : Fn B, P.enc x.val = f := by
  constructor
  · intro hf
    obtain ⟨a,rfl⟩ := hf.1
    exact ⟨⟨a,(fnReal P a).mp hf⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact (fnReal P _).mpr x.property

def related (E : Short B) (p q : M) :=
  ∃ x y : Rep B, ambientPair P x p ∧ ambientPair P y q ∧ atom E Eq x y

include H hc G in
theorem relatedD : Def₂ B.r (related P E) := by
  intro α p q
  let Pred := fun s : α → M => ∃ f a k b,
    fn P f ∧ B.r a B.support ∧ kuratowski B.r f a (s p) ∧
    fn P k ∧ B.r b B.support ∧ kuratowski B.r k b (s q) ∧ testEq P h g f a k b
  have d : D B.r Pred := by
    unfold Pred
    repeat' first | apply testD | apply fnDef | apply memC | apply pairD | apply D.and | apply D.ex
  apply d.cong
  intro s
  constructor
  · rintro ⟨f,a,k,b,hf,ha,hp,hk,hb,hq,e⟩
    obtain ⟨f,rfl⟩ := (asFn P _).mp hf
    let x : Rep B := (f,⟨a,ha⟩)
    obtain ⟨k,rfl⟩ := (asFn P _).mp hk
    let y : Rep B := (k,⟨b,hb⟩)
    exact ⟨x,y,hp,hq,(testReal P H hc G x y).mp e⟩
  · rintro ⟨x,y,hp,hq,e⟩
    exact ⟨_,_,_,_,(fnReal P _).mpr x.1.property,x.2.property,hp,
      (fnReal P _).mpr y.1.property,y.2.property,hq,(testReal P H hc G x y).mpr e⟩

include H in
theorem pairInj {x y : Rep B} {p : M} (hx : ambientPair P x p) (hy : ambientPair P y p) : x = y := by
  obtain ⟨a,b⟩ := (pairEquality _ H _ _ _ _ _ _ hx hy).mp rfl
  exact Prod.ext (Subtype.ext (P.inj a)) (Subtype.ext b)


def constant (q p : M) :=
  ∃ f a, fn P f ∧ B.r a B.support ∧ kuratowski B.r f a p ∧
    ∀ i, B.r i B.κ → ev P f i q

theorem constantD : Def₂ B.r (constant P) := by
  intro β x y
  unfold constant
  repeat' first | apply fnDef | apply memC | apply pairD | apply evD | apply D.and | apply D.ex | apply D.all | apply D.imp

theorem constantReal (q : Q) (p : M) : constant P (P.enc q) p ↔
    ∃ x : Rep B, ambientPair P x p ∧ ∀ i, value x.1 i = q := by
  constructor
  · rintro ⟨f,a,hf,ha,hp,w⟩
    obtain ⟨f,rfl⟩ := (asFn P _).mp hf
    exact ⟨(f,⟨a,ha⟩),hp,fun i => P.inj ((evReal P f i _).mp (w _ i.property))⟩
  · rintro ⟨x,hp,w⟩
    exact ⟨_,_,(fnReal P _).mpr x.1.property,x.2.property,hp,
      fun i hi => (evReal P x.1 ⟨i,hi⟩ _).mpr (congrArg P.enc (w _))⟩
variable {R V : M → M → Prop}

variable {rank : Rep B → Ordinal.{w}} (Lw : Laws E rank)

def fiber (E : Short B) (rank : Rep B → Ordinal.{w}) (u : Ult E rank) (p : M) :=
  ∃ x, u = name E rank x ∧ ambientPair P x p

include H Lw in
theorem fiberEq {x : Rep B} {p : M} (hp : ambientPair P x p) :
    related P E p = fiber P E rank (name E rank x) := by
  funext q
  apply propext
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    obtain rfl := pairInj P H hp ha
    exact ⟨b,(Lw.equal _ _).mpr he,hb⟩
  · rintro ⟨y,e,hy⟩
    exact ⟨x,y,hp,hy,(Lw.equal _ _).mp e⟩

include H in
theorem pairTotal (x : Rep B) : ∃ p, ambientPair P x p :=
  (pairExists _ H (P.enc x.1.val) x.2.val).exists

include H Lw in
theorem namesExist (d : Def₂ B.r (related P E)) (hh : hierarchy B.r R V) (e : Def₂ B.r R)
    (u : Ult E rank) : ∃! A, minimalSet B.r R (fiber P E rank u) A := by
  obtain ⟨_,x,rfl⟩ := u
  obtain ⟨p,hp⟩ := pairTotal P H x
  change ∃! A, minimalSet B.r R (fiber P E rank (name E rank x)) A
  apply minimalExists H hh @e
  · rw [← fiberEq P H Lw hp]
    exact (d true false).sub (fun i => if i then .inr p else .inl ())
  · exact ⟨p,x,rfl,hp⟩

include H in
theorem injective {code : Ult E rank → M}
    (spec : ∀ u, minimalSet B.r R (fiber P E rank u) (code u)) : Function.Injective code := by
  intro u v eq
  obtain ⟨z,⟨_,⟨p,⟨x,hx,hp⟩,hz⟩,_⟩,s⟩ := spec u
  have m := (s p).mpr ⟨⟨x,hx,hp⟩,hz⟩
  rw [eq] at m
  obtain ⟨_,_,t⟩ := spec v
  obtain ⟨y,hy,hq⟩ := ((t p).mp m).1
  rw [hx,hy,pairInj P H hp hq]


include H G Lw in
theorem build (fr : Fragment B) : AmbientCodes P E rank := by
  obtain ⟨h,hc⟩ := coding H
  have d : Def₂ B.r (related P E) := relatedD P H hc G
  obtain ⟨R,V,hh,e⟩ := hierarchyExists H
  have tot := namesExist P H Lw @d hh @e
  choose code spec using fun u => (tot u).exists
  obtain ⟨c,j,hcst,hj,elem,_⟩ := Lw.embedding
  let S := fun p => minimalSet B.r R (related P E p)
  have ds : Def₂ B.r S := minimalD (S := related P E) (R := R) @d @e
  have agree (x : Rep B) (p y : M) (hp : ambientPair P x p) :
      S p y ↔ y = code (name E rank x) := by
    unfold S
    rw [fiberEq P H Lw hp]
    exact ⟨fun hy => (tot _).unique hy (spec _),fun eq => eq.symm ▸ spec _⟩
  refine ⟨R,code,c,j,hh.1,injective P H spec,?_,hcst,hj,elem,?_,?_⟩
  · intro x
    obtain ⟨z,⟨_,⟨p,⟨y,eq,hy⟩,hz⟩,mn⟩,w⟩ := spec (name E rank x)
    refine ⟨z,⟨y,p,(Lw.equal _ _).mp eq,hy,hz⟩,?_,?_⟩
    · intro b q t he hq ht lt
      exact mn t lt ⟨q,⟨b,(Lw.equal _ _).mpr he,hq⟩,ht⟩
    · intro q
      rw [w]
      simp only [fiber,Lw.equal]
  · intro A hA
    let T := fun q y => ∃ p, constant P q p ∧ S p y
    have dt : Def₂ B.r T := by
      intro β a b
      unfold T
      apply D.ex
      exact (constantD P (some a) none).and (ds none (some b))
    have te (q : Q) (y : M) : T (P.enc q) y ↔ y = code (j q) := by
      constructor
      · rintro ⟨p,hp,hs⟩
        obtain ⟨x,hx,hv⟩ := (constantReal P q p).mp hp
        have ex : name E rank x = j q := by
          rw [hj q x.2,Lw.equal,eqIff fr]
          exact (bigTrue E).mono fun w _ => (hv (w x.2)).trans (hcst q (w x.2)).symm
        rw [← ex]
        exact (agree x p y hx).mp hs
      · intro ey
        let a : B.Lg := ⟨B.κ,B.lt⟩
        obtain ⟨p,hp⟩ := pairTotal P H (c q,a)
        refine ⟨p,(constantReal P q p).mpr ⟨(c q,a),hp,hcst q⟩,
          (agree (c q,a) p y hp).mpr ?_⟩
        rwa [← hj q a]
    have t : ∀ q, B.r q A → ∃! y, T q y := by
      intro p hp
      obtain ⟨q,rfl⟩ := hA p hp
      exact ⟨_,(te q _).mpr rfl,fun _ hy => (te q _).mp hy⟩
    obtain ⟨f,hf,w⟩ := restriction H @dt A t
    refine ⟨f,hf,fun p y => (w p y).trans (and_congr_right fun hp => ?_)⟩
    obtain ⟨q,rfl⟩ := hA p hp
    rw [te]
    simp only [P.inj.eq_iff,exists_eq_left]
  · intro A hA
    have t : ∀ p, B.r p A → ∃! y, S p y := by
      intro p hp
      obtain ⟨x,hx⟩ := hA p hp
      exact ⟨_,(agree x p _ hx).mpr rfl,fun _ hy => (agree x p _ hx).mp hy⟩
    obtain ⟨f,hf,w⟩ := restriction H @ds A t
    refine ⟨f,hf,fun p y => (w p y).trans (and_congr_right fun hp => ?_)⟩
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := hA p hp
      exact ⟨x,hx,(agree x p y hx).mp hy⟩
    · rintro ⟨x,hx,eq⟩
      exact (agree x p y hx).mpr eq

end Ambient

theorem ambientUltrapower : ambientExpected.{u,v,w} := by
  intro M _ Q B P Z fr E g G rank
  have l := laws fr E rank
  exact ⟨l,Ambient.build P Z G l fr⟩

end PC2D1.FND06.ExtenderTruth
