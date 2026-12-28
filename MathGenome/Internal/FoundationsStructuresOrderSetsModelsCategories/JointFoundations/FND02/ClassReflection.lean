import Mathlib.Data.Fintype.Sum
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClassReflection
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.InnerModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Reflection
open Core Core.Omega
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α β : Type}

open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realizeMember realizeEqual from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- Each slot of a fixed formula takes either a variable or a parameter. Finiteness
of the slot type lets us compile these presentations to the ZF scheme interfaces. -/
def D (E : M → M → Prop) (P : (α → M) → Prop) :=
  ∃ (ι : Type) (_ : Finite ι) (p : Form ι) (f : ι → α ⊕ M),
    ∀ s, satisfies E p (Sum.elim s id ∘ f) ↔ P s

namespace D
variable {P Q : (α → M) → Prop}

theorem cong (h : D E P) (e : ∀ s, P s ↔ Q s) : D E Q :=
  (show P = Q from funext fun s => propext (e s)) ▸ h

theorem sub (h : D E P) (f : α → β ⊕ M) :
    D E (fun s : β → M => P (Sum.elim s id ∘ f)) := by
  obtain ⟨ι,i,p,g,h⟩ := h
  refine ⟨ι,i,p,Sum.elim f Sum.inr ∘ g,fun s => ?_⟩
  dsimp only; rw [← h]
  apply iff_of_eq
  congr 1
  funext j
  simp only [Function.comp_apply]
  cases g j <;> rfl

theorem and (h : D E P) (k : D E Q) : D E (fun s => P s ∧ Q s) := by
  obtain ⟨ι,i,p,f,h⟩ := h
  obtain ⟨κ,j,q,g,k⟩ := k
  let _ := Core.interpret E
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  exact ⟨ι ⊕ κ,inferInstance,Formula.relabel Sum.inl p ⊓ Formula.relabel Sum.inr q,
    Sum.elim f g, fun s => Formula.realize_inf.trans
      (and_congr (Formula.realize_relabel.trans (h s)) (Formula.realize_relabel.trans (k s)))⟩

theorem neg (h : D E P) : D E (fun s => ¬ P s) := by
  obtain ⟨ι,i,p,f,h⟩ := h
  let _ := Core.interpret E
  exact ⟨ι,i,p.not,f,fun s => Formula.realize_not.trans (not_congr (h s))⟩

theorem imp (h : D E P) (k : D E Q) : D E (fun s => P s → Q s) :=
  (h.and k.neg).neg.cong fun _ => by simp

theorem all {R : (α → M) → M → Prop}
    (h : D E (fun s : Option α → M => R (s ∘ some) (s none))) :
    D E (fun s => ∀ x, R s x) := by
  obtain ⟨ι,i,p,f,h⟩ := h
  let _ := Core.interpret E
  let g : ι → α ⊕ M := fun j => (f j).elim
    (fun a => a.elim (.inr (Classical.arbitrary M)) Sum.inl) Sum.inr
  let r : ι → Option ι := fun j => (f j).elim (fun a => a.map fun _ => j) (fun _ => some j)
  refine ⟨ι,i,Core.univ (Formula.relabel r p),g,fun s =>
    (univClause _ _).trans (forall_congr' fun x => Formula.realize_relabel.trans ?_)⟩
  refine Iff.trans ?_ (h (fun j => j.elim x s))
  apply iff_of_eq
  unfold satisfies
  congr 1
  funext j
  simp only [Function.comp_apply,r,g]
  cases hj : f j with
  | inr => simp [hj, Option.elim]
  | inl a => cases a <;> simp [hj, Option.elim]

theorem ex {R : (α → M) → M → Prop}
    (h : D E (fun s : Option α → M => R (s ∘ some) (s none))) :
    D E (fun s => ∃ x, R s x) :=
  (all (R := fun s x => ¬ R s x) h.neg).neg.cong fun _ => by simp

theorem mem (E : M → M → Prop) (x y : α) : D E (fun s => E (s x) (s y)) :=
  ⟨Bool,inferInstance,Core.mem true false,fun b => .inl (if b then x else y),fun _ => Iff.rfl⟩

theorem ord (E : M → M → Prop) (x : α) : D E (fun s => isOrdSet E (s x)) :=
  ⟨Unit,inferInstance,Core.ordinal (),fun _ => .inl x,fun s =>
    (ordinalRealize E (fun _ => s x) ()).2.1⟩

theorem binary {R : M → M → Prop}
    (h : D E (fun s : Bool → M => R (s true) (s false))) :
    ∃ (n : ℕ) (p : BinaryForm (Fin n)) (v : Fin n → M), ∀ x y, instanceRel E p v x y ↔ R x y := by
  classical
  obtain ⟨ι,i,p,f,h⟩ := h
  let _ := Core.interpret E
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let v : ι → M := fun j => (f j).elim (fun _ => Classical.arbitrary M) id
  let g : ι → Option (Option (Fin (Fintype.card ι))) :=
    fun j => (f j).elim (fun b => if b then some none else none) (fun _ => some (some (e j)))
  refine ⟨_,Formula.relabel g p,v ∘ e.symm,fun x y =>
    Formula.realize_relabel.trans ?_⟩
  refine Iff.trans ?_ (h (fun b => if b then x else y))
  apply iff_of_eq
  unfold satisfies
  congr 1
  funext j
  simp only [Function.comp_apply,g,Option.elim]
  cases hj : f j with
  | inl b => cases b <;> rfl
  | inr a => simp [v,hj]

end D


def Def₂ (E : M → M → Prop) (R : M → M → Prop) :=
  ∀ {α : Type} (x y : α), D E (fun s => R (s x) (s y))

theorem one {P : M → Prop} (h : D E (fun s : Unit → M => P (s ()))) :
    ∃ (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → M),
      ∀ x, satisfies E p (fun i => i.elim x v) ↔ P x := by
  obtain ⟨n,p,v,hp⟩ := D.binary (R := fun _ y => P y)
    (h.sub (β := Bool) (fun _ => .inl false))
  let _ := Core.interpret E
  refine ⟨n,Formula.relabel (fun i => i.elim none id) p,v,fun x =>
    Formula.realize_relabel.trans ?_⟩
  refine Iff.trans ?_ (hp x x)
  unfold instanceRel Core.satisfies
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

def Least (E : M → M → Prop) (P : M → Prop) (y : M) :=
  isOrdSet E y ∧ P y ∧ ∀ t, E t y → ¬ P t

theorem leastDef {R : M → M → Prop} (h : Def₂ E R) :
    Def₂ E (fun x => Least E (R x)) := by
  intro α x y
  refine (D.ord E y).and ((h x y).and ?_)
  exact D.all (R := fun s t => E t (s y) → ¬ R (s x) t)
    ((D.mem E none (some y)).imp (h (some x) none).neg)

theorem least (H : modelsZF E) {P : M → Prop}
    (h : D E (fun s : Unit → M => P (s ()))) (he : ∃ b, isOrdSet E b ∧ P b) :
    ∃! y, Least E P y := by
  obtain ⟨a,ha,pa⟩ := he
  have ex : ∃ y, Least E P y := by
    by_cases h' : ∃ x, E x a ∧ P x
    · obtain ⟨n,p,v,hp⟩ := one (P := P) h
      obtain ⟨b,hb,_⟩ := exactSubset E H p v a
      simp_rw [hp] at hb
      obtain ⟨x,hx⟩ := h'
      obtain ⟨y,hy,m⟩ := ha.2.1 b (fun t ht => ((hb t).mp ht).1) ⟨x,(hb x).mpr hx⟩
      obtain ⟨ya,py⟩ := (hb y).mp hy
      exact ⟨y,ordMember ha ya,py,fun t ht pt => m t ((hb t).mpr ⟨ha.1 y ya t ht,pt⟩) ht⟩
    · exact ⟨a,ha,pa,fun t ht pt => h' ⟨t,ht,pt⟩⟩
  obtain ⟨y,hy⟩ := ex
  refine ⟨y,hy,fun z hz => ?_⟩
  rcases (ordinalComparison E H z y hz.1 hy.1).1 with l|e|l
  · exact (hy.2.2 z l hz.2.1).elim
  · exact e
  · exact (hz.2.2 y l hy.2.1).elim

/-- Apply Replacement to the least successful ordinal for each input. Monotonicity
allows the union of the image to serve as a common bound. -/
theorem collect (H : modelsZF E) (a : M) {R : M → M → Prop}
    (d : Def₂ E R) (ex : ∀ x, E x a → ∃ b, isOrdSet E b ∧ R x b)
    (up : ∀ x, E x a → ∀ b c, isOrdSet E b → isOrdSet E c → E b c → R x b → R x c) :
    ∃ b, isOrdSet E b ∧ ∀ x, E x a → R x b := by
  obtain ⟨n,p,v,hp⟩ := D.binary (R := fun x => Least E (R x)) (leastDef d true false)
  have total (x : M) (hx : E x a) : ∃! y, instanceRel E p v x y := by
    simp_rw [hp]
    exact least H (P := R x) ((d true false).sub (β := Unit)
      (fun i => if i then .inr x else .inl ())) (ex x hx)
  obtain ⟨r,hr,_⟩ := exactImage E H p v a total
  have ords (y : M) (hy : E y r) : isOrdSet E y := by
    obtain ⟨x,_,h⟩ := (hr y).mp hy
    exact ((hp x y).mp h).1
  obtain ⟨_,b,_,hb,bound,_⟩ := ordinalFamily E H r ords
  refine ⟨b,hb,fun x hx => ?_⟩
  obtain ⟨y,hy,_⟩ := total x hx
  have l := (hp x y).mp hy
  rcases bound y ((hr y).mpr ⟨x,hx,hy⟩) with lt|rfl
  · exact up x hx y b l.1 hb lt l.2.1
  · exact l.2.1

theorem bigger (H : modelsZF E) {a : M} (ha : isOrdSet E a) :
    ∃ b, isOrdSet E b ∧ E a b := by
  obtain ⟨s,hs⟩ := two H a a
  obtain ⟨p,hp⟩ := two H a s
  obtain ⟨b,hb⟩ := unionSet H p
  have m (x : M) : E x b ↔ E x a ∨ x = a := by
    simp only [hb,show ∀ y, E y p ↔ y = a ∨ y = s from hp]
    constructor
    · rintro ⟨y,rfl|rfl,h⟩
      · exact .inl h
      · exact .inr (Or.elim ((hs x).mp h) id id)
    · rintro (h|h)
      · exact ⟨a,.inl rfl,h⟩
      · exact ⟨s,.inr rfl,(hs x).mpr (.inl h)⟩
  refine ⟨b,ordOfTransitiveMembers H ?_ ?_,(m a).mpr (.inr rfl)⟩
  · intro x hx t ht
    apply (m t).mpr
    rcases (m x).mp hx with h|rfl
    · exact .inl (ha.1 x h t ht)
    · exact .inl ht
  · intro x hx
    rcases (m x).mp hx with h|rfl
    · exact (ordMember ha h).1
    · exact ha.1

theorem common (H : modelsZF E) {a b : M} (ha : isOrdSet E a) (hb : isOrdSet E b) :
    ∃ c, isOrdSet E c ∧ E a c ∧ E b c := by
  rcases (ordinalComparison E H a b ha hb).1 with l|rfl|l
  · obtain ⟨c,hc,h⟩ := bigger H hb
    exact ⟨c,hc,hc.1 b h a l,h⟩
  · obtain ⟨c,hc,h⟩ := bigger H ha
    exact ⟨c,hc,h,h⟩
  · obtain ⟨c,hc,h⟩ := bigger H ha
    exact ⟨c,hc,h,hc.1 a h b l⟩


structure Bound (E : M → M → Prop) (R : M → M → Prop) : Prop where
  defin : Def₂ E R
  existsAt : ∀ a, ∃ b, isOrdSet E b ∧ R a b
  mono : ∀ a b c, isOrdSet E b → isOrdSet E c → E b c → R a b → R a c

theorem Bound.join (H : modelsZF E) {R S : M → M → Prop} (h : Bound E R) (k : Bound E S) :
    Bound E (fun a b => R a b ∧ S a b) := by
  refine ⟨fun x y => (h.defin x y).and (k.defin x y),fun a => ?_,
    fun a b c hb hc l p => ⟨h.mono a b c hb hc l p.1,k.mono a b c hb hc l p.2⟩⟩
  obtain ⟨b,hb,r⟩ := h.existsAt a
  obtain ⟨c,hc,s⟩ := k.existsAt a
  obtain ⟨d,hd,l,m⟩ := common H hb hc
  exact ⟨d,hd,h.mono a b d hb hd l r,k.mono a c d hc hd m s⟩

theorem graphD (E : M → M → Prop) (x y z : α) :
    D E (fun s => graphValue E (s x) (s y) (s z)) :=
  ⟨Fin 3,inferInstance,Core.eval 0 1 2,![.inl x,.inl y,.inl z],fun _ => realEval 0 1 2 _⟩

/-- At each nonzero internal natural number, bound the entire earlier range.
This gives a total rule even on arbitrary histories, and the successor
of each index supplies the desired next bound. -/
theorem iterateBound (H : modelsZF E) {R : M → M → Prop} (h : Bound E R)
    {a : M} (ha : isOrdSet E a) :
    ∃ r, E a r ∧ (∀ b, E b r → isOrdSet E b) ∧ ∀ b, E b r → ∃ c, E c r ∧ R b c := by
  let S := fun f b => ∀ x, (∃ i, graphValue E f i x) → R x b
  have ds : Def₂ E S := by
    intro α f b
    apply D.all (R := fun s x => (∃ i, graphValue E (s f) i x) → R x (s b))
    exact D.imp (D.ex (R := fun s i => graphValue E (s (some f)) i (s none))
      (graphD E (some (some f)) none (some none))) (h.defin none (some b))
  obtain ⟨n,p,v,hp⟩ := D.binary (R := fun f => Least E (S f)) (leastDef ds true false)
  have tot (f : M) : ∃! y, instanceRel E p v f y := by
    simp_rw [hp]
    apply least H (P := S f) ((ds true false).sub (β := Unit)
      (fun i => if i then .inr f else .inl ()))
    obtain ⟨r,hr,_⟩ := existsRange E H f
    obtain ⟨b,hb,k⟩ := collect H r h.defin (fun x _ => h.existsAt x) (fun x _ => h.mono x)
    exact ⟨b,hb,fun x hx => k x ((hr x).mpr hx)⟩
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨F,hF,_⟩ := (omegaRecursion E H o ho p v a (fun _ _ _ f _ => tot f)).2.1
  obtain ⟨r,hr,_⟩ := existsRange E H F
  obtain ⟨z,hz,vz⟩ := ho.1.1
  refine ⟨r,(hr a).mpr ?_,?_,?_⟩
  · obtain ⟨y,hy,g,_,k⟩ := hF.2 z hz
    rcases k with ⟨_,rfl⟩|⟨u,_⟩
    · exact ⟨z,hy⟩
    · exact (u vz).elim
  · intro b hb
    obtain ⟨i,hi⟩ := (hr b).mp hb
    have io := (hF.1.1.1 i).mpr ⟨b,hi⟩
    obtain ⟨y,hy,g,_,k⟩ := hF.2 i io
    obtain rfl := (hF.1.1.2 i io).unique hi hy
    rcases k with ⟨_,rfl⟩|⟨_,u⟩
    · exact ha
    · exact ((hp g b).mp u).1
  · intro b hb
    obtain ⟨i,hi⟩ := (hr b).mp hb
    have io := (hF.1.1.1 i).mpr ⟨b,hi⟩
    obtain ⟨j,hj,sj⟩ := ho.1.2 i io
    have ij := (sj i).mpr (.inr rfl)
    obtain ⟨y,hy,g,hg,k⟩ := hF.2 j hj
    refine ⟨y,(hr y).mpr ⟨j,hy⟩,?_⟩
    rcases k with ⟨u,_⟩|⟨_,u⟩
    · exact (u i ij).elim
    apply ((hp g y).mp u).2.1 b
    obtain ⟨t,ht,q⟩ := hi
    exact ⟨i,t,(hg t).mpr ⟨ht,i,ij,b,q⟩,q⟩

theorem limitTruth {b : M} (hb : isOrdSet E b) (ne : ∃ a, E a b)
    (more : ∀ a, E a b → ∃ c, E a c ∧ E c b) :
    truth E (Core.nonzeroLimit ()) (fun _ => b) := by
  let _ := Core.interpret E
  have o : truth E (Core.ordinal ()) (fun _ => b) :=
    (ordinalRealize E (fun _ => b) ()).2.1.mpr hb
  unfold truth at *
  simp only [Core.nonzeroLimit,Core.ordinalZero,Core.ordinalSucc,Core.empty,Core.successor,
    Core.bex,Formula.realize_inf,Formula.realize_not,existClause,univClause,Formula.realize_iff,
    Formula.realize_sup,realizeMember,realizeEqual,Option.elim]
  obtain ⟨a,ha⟩ := ne
  refine ⟨⟨o,fun h => h a ha⟩,?_⟩
  rintro ⟨x,hx,h⟩
  obtain ⟨c,xc,cb⟩ := more x hx
  rcases (h c).mp cb with l|rfl
  · exact (hb.2.2.1 x hx) ((ordMember hb hx).1 c l x xc)
  · exact hb.2.2.1 c hx xc


def Family (E : M → M → Prop) (P : (α → M) → (β → M) → M → Prop) :=
  ∀ {ι : Type} (u : α → ι) (v : β → ι) (b : ι), D E (fun s => P (s ∘ u) (s ∘ v) (s b))

def Over (E : M → M → Prop) (a : M) (P : (α → M) → Prop) :=
  ∀ u, (∀ i, E (u i) a) → P u

/-- Bound a finite power one coordinate at a time. The extra variables β keep
the remaining coordinates available as parameters in the induction. -/
theorem tupleBound (H : modelsZF E) {α : Type} [Finite α] :
    ∀ {β : Type} (P : (α → M) → (β → M) → M → Prop), Family E P →
    (∀ u v, ∃ b, isOrdSet E b ∧ P u v b) →
    (∀ u v b c, isOrdSet E b → isOrdSet E c → E b c → P u v b → P u v c) →
    (∀ {ι : Type} (a : ι) (v : β → ι) (b : ι),
      D E (fun s => Over E (s a) (fun u => P u (s ∘ v) (s b)))) ∧
    (∀ a v, ∃ b, isOrdSet E b ∧ Over E a (fun u => P u v b)) := by
  induction α using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro β P d ex up
    obtain ⟨d',ex'⟩ := ih (fun u => P (u ∘ e.symm))
      (fun u v b => d (u ∘ e.symm) v b) (fun u => ex _) (fun u => up _)
    have iff (a v b) : Over E a (fun u => P (u ∘ e.symm) v b) ↔ Over E a (fun u => P u v b) := by
      constructor
      · intro h u hu
        simpa [Function.comp_def] using h (u ∘ e) (fun i => hu (e i))
      · exact fun h u hu => h _ (fun i => hu (e.symm i))
    exact ⟨fun a v b => (d' a v b).cong fun _ => iff _ _ _,
      fun a v => by simpa only [iff] using ex' a v⟩
  | h_empty =>
    intro β P d ex up
    have iff (a v b) : P PEmpty.elim v b ↔ Over E a (fun u => P u v b) := by
      constructor
      · intro h u _
        rwa [Subsingleton.elim u PEmpty.elim]
      · exact fun h => h _ (fun i => i.elim)
    exact ⟨fun a v b => (d PEmpty.elim v b).cong fun s => by rw [Subsingleton.elim (s ∘ PEmpty.elim) PEmpty.elim]; exact iff _ _ _,
      fun a v => by simpa only [← iff] using ex PEmpty.elim v⟩
  | @h_option α _ ih =>
    intro β P d ex up
    let Q := fun (u : α → M) (v : Option β → M) => P (fun i => i.elim (v none) u) (v ∘ some)
    have dq : Family E Q := by
      intro ι u v b
      apply (d (fun i => i.elim (v none) u) (v ∘ some) b).cong
      intro s
      unfold Q
      apply iff_of_eq
      congr 2
      funext i
      cases i <;> rfl
    obtain ⟨d',ex'⟩ := ih Q dq (fun _ _ => ex _ _) (fun _ _ => up _ _)
    let T := fun a (v : β → M) x b =>
      Over E a (fun u => Q u (fun i => i.elim x v) b)
    have iff (a v b) : (∀ x, E x a → T a v x b) ↔ Over E a (fun u => P u v b) := by
      constructor
      · intro h u hu
        have k := h (u none) (hu none) (u ∘ some) (fun i => hu (some i))
        have e : (fun i : Option α => i.elim (u none) (u ∘ some)) = u := by
          funext i; cases i <;> rfl
        change P (fun i => i.elim (u none) (u ∘ some)) v b at k
        rw [e] at k
        exact k
      · intro h x hx u hu
        apply h (fun i => i.elim x u)
        intro i
        cases i with
        | none => exact hx
        | some j => exact hu j
    constructor
    · intro ι a v b
      refine (D.all (R := fun s x => E x (s a) → T (s a) (s ∘ v) x (s b))
        ((D.mem E none (some a)).imp ?_)).cong fun _ => iff _ _ _
      apply (d' (some a) (fun i => i.elim none (some ∘ v)) (some b)).cong
      intro s
      have e : s ∘ (fun i : Option β => i.elim none (some ∘ v)) =
          fun i => i.elim (s none) (s ∘ some ∘ v) := by funext i; cases i <;> rfl
      rw [e]
      rfl
    · intro a v
      have dt : Def₂ E (T a v) := by
        intro ι x y
        let f : Option (Option (Option β)) → ι ⊕ M :=
          fun i => i.elim (.inr a) (fun j => j.elim (.inl y)
            (fun l => l.elim (.inl x) (Sum.inr ∘ v)))
        apply ((d' none (some ∘ some) (some none)).sub f).cong
        intro s
        have e : (Sum.elim s id ∘ f) ∘ (some ∘ some) =
            fun i : Option β => i.elim (s x) v := by funext i; cases i <;> rfl
        rw [e]
        rfl
      obtain ⟨b,hb,k⟩ := collect H a dt (fun x _ => ex' a (fun i => i.elim x v))
        (fun x _ b c hb hc l p u hu => up _ _ b c hb hc l (p u hu))
      exact ⟨b,hb,(iff a v b).mp k⟩


structure Tower (E : M → M → Prop) (W : Set M) (G : M → M → Prop) : Prop where
  defin : Def₂ E G
  stage : ∀ a, isOrdSet E a → ∃! s, G a s
  mono : ∀ a b s t, isOrdSet E a → isOrdSet E b → E a b → G a s → G b t → incl E s t
  cont : ∀ b t, truth E (Core.nonzeroLimit ()) (fun _ => b) → G b t →
    ∀ x, E x t ↔ ∃ a s, E a b ∧ G a s ∧ E x s
  cover : ∀ x, x ∈ W ↔ ∃ a s, isOrdSet E a ∧ G a s ∧ E x s

variable {W : Set M} {G R S : M → M → Prop} {t : M}

/-- Each finite tuple lies in a set a with a successful target stage inside t. -/
def Closed (E G R : M → M → Prop) (t : M) :=
  ∀ {α : Type} [Finite α] (u : α → M), (∀ i, E (u i) t) →
    ∃ a b z, (∀ i, E (u i) a) ∧ R a b ∧ isOrdSet E b ∧ G b z ∧ incl E z t

omit [Nonempty M] in
theorem Closed.left (h : Closed E G (fun a b => R a b ∧ S a b) t) : Closed E G R t := by
  intro α _ u hu
  obtain ⟨a,b,z,k,p,l⟩ := h u hu
  exact ⟨a,b,z,k,p.1,l⟩

omit [Nonempty M] in
theorem Closed.right (h : Closed E G (fun a b => R a b ∧ S a b) t) : Closed E G S t := by
  intro α _ u hu
  obtain ⟨a,b,z,k,p,l⟩ := h u hu
  exact ⟨a,b,z,k,p.2,l⟩

theorem witness (H : modelsZF E) (T : Tower E W G)
    (dw : ∀ {ι : Type} (x : ι), D E (fun s => s x ∈ W))
    [Finite α] (P : (α → M) → M → Prop)
    (dp : ∀ {ι : Type} (u : α → ι) (x : ι), D E (fun s => P (s ∘ u) (s x))) :
    ∃ R, Bound E R ∧ ∀ t, Closed E G R t →
      ∀ u, (∀ i, E (u i) t) → (∃ x, x ∈ W ∧ P u x) → ∃ x, E x t ∧ P u x := by
  let Q := fun u (_ : Empty → M) b => (∃ x, x ∈ W ∧ P u x) →
    ∃ z, G b z ∧ ∃ x, E x z ∧ P u x
  have dq : Family E Q := by
    intro ι u _ b
    apply D.imp
    · exact D.ex (R := fun s x => x ∈ W ∧ P (s ∘ u) x)
        ((dw none).and (dp (some ∘ u) none))
    · apply D.ex (R := fun s z => G (s b) z ∧ ∃ x, E x z ∧ P (s ∘ u) x)
      exact (T.defin (some b) none).and
        (D.ex (R := fun s x => E x (s none) ∧ P (s ∘ some ∘ u) x)
          ((D.mem E none (some none)).and (dp (some ∘ some ∘ u) none)))
  have ex (u v) : ∃ b, isOrdSet E b ∧ Q u v b := by
    by_cases k : ∃ x, x ∈ W ∧ P u x
    · obtain ⟨x,hx,p⟩ := k
      obtain ⟨a,s,ha,g,m⟩ := (T.cover x).mp hx
      exact ⟨a,ha,fun _ => ⟨s,g,x,m,p⟩⟩
    · obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
      obtain ⟨z,_,hz⟩ := ho.1.1
      exact ⟨z,ordOfTransitiveMembers H (fun x h => (hz x h).elim)
        (fun x h => (hz x h).elim),fun h => (k h).elim⟩
  have up (u v b c) (hb : isOrdSet E b) (hc : isOrdSet E c) (l : E b c)
      (h : Q u v b) : Q u v c := by
    intro w
    obtain ⟨s,g,x,m,p⟩ := h w
    obtain ⟨z,g',_⟩ := T.stage c hc
    exact ⟨z,g',x,T.mono b c s z hb hc l g g' x m,p⟩
  obtain ⟨d,e⟩ := tupleBound H Q dq ex up
  refine ⟨fun a b => Over E a (fun u => Q u Empty.elim b),
    ⟨?_,fun a => e a Empty.elim,fun a b c hb hc l h u hu => up u Empty.elim b c hb hc l (h u hu)⟩,?_⟩
  · exact fun a b => d a Empty.elim b
  · intro t h u hu w
    obtain ⟨a,b,z,k,p,hb,g,i⟩ := h u hu
    obtain ⟨s,gs,x,m,q⟩ := p u k w
    obtain rfl := (T.stage b hb).unique gs g
    exact ⟨x,i x m,q⟩

def translated (E : M → M → Prop) (c : ClassCode M) (p : Form α) (s : α → M) :=
  truth E (Core.translate (Formula.relabel (Option.map Sum.inr) c.predicate)
    Sum.inl p) (Sum.elim s c.params)

theorem transD (E : M → M → Prop) (c : ClassCode M) [Finite α] (p : Form α) (u : α → β) :
    D E (fun s => translated E c p (s ∘ u)) := by
  let _ := Fintype.ofFinite α
  refine ⟨α ⊕ Fin c.arity,inferInstance,Core.translate
    (Formula.relabel (Option.map Sum.inr) c.predicate) Sum.inl p,
    Sum.elim (Sum.inl ∘ u) (Sum.inr ∘ c.params),fun s => ?_⟩
  unfold translated truth satisfies
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

theorem classD (E : M → M → Prop) (c : ClassCode M) (x : α) :
    D E (fun s => s x ∈ classSet E c) := by
  refine ⟨Option (Fin c.arity),inferInstance,c.predicate,
    fun i => i.elim (.inl x) (Sum.inr ∘ c.params),fun s => ?_⟩
  change _ ↔ Core.satisfies E c.predicate (fun i => i.elim (s x) c.params)
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl


theorem trivialBound {a : M} (ha : isOrdSet E a) : Bound E (fun _ _ => True) := by
  refine ⟨fun x y => ?_,fun _ => ⟨a,ha,trivial⟩,fun _ _ _ _ _ _ _ => trivial⟩
  exact ((D.mem E x y).imp (D.mem E x y)).cong fun s => by simp

def liftVal (h : ∀ x, E x t → x ∈ W) (x : {x // E x t}) : W := ⟨x.val,h _ x.property⟩

omit [Nonempty M] in
theorem termLift (h : ∀ x, E x t → x ∈ W) {n : ℕ}
    (s : α → {x // E x t}) (v : Fin n → {x // E x t}) (q : L.Term (α ⊕ Fin n)) :
    letI := Core.interpret (fun x y : W => E x.val y.val)
    letI := Core.interpret (fun x y : {x // E x t} => E x.val y.val)
    (q.realize (Sum.elim (liftVal h ∘ s) (liftVal h ∘ v))).val =
    (q.realize (Sum.elim s v)).val := by
  cases q with
  | var i => cases i <;> rfl
  | func f => exact nomatch f

variable {c : ClassCode M} {n : ℕ}

def counter (E : M → M → Prop) (c : ClassCode M)
    (p : L.BoundedFormula α (n+1)) (u : α ⊕ Fin n → M) (x : M) :=
  ¬ translated E c p.toFormula (Sum.elim (u ∘ Sum.inl) (Fin.snoc (u ∘ Sum.inr) x))

theorem counterReal (E : M → M → Prop) (c : ClassCode M)
    (p : L.BoundedFormula α (n+1)) (s : α → classSet E c) (v : Fin n → classSet E c)
    (x : classSet E c) :
    letI := Core.interpret (fun x y : classSet E c => E x.val y.val)
    counter E c p (Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ v)) x.val ↔
      ¬ p.Realize s (Fin.snoc v x) := by
  let _ := Core.interpret (fun x y : classSet E c => E x.val y.val)
  have k := classInterpretation E c p.toFormula (Sum.elim s (Fin.snoc v x))
  have e : Subtype.val ∘ Sum.elim s (Fin.snoc v x) =
      Sum.elim (Subtype.val ∘ s) (Fin.snoc (Subtype.val ∘ v) x.val) := by
    rw [← Fin.comp_snoc]
    funext i; cases i <;> rfl
  rw [e] at k
  exact not_congr (k.symm.trans (BoundedFormula.realize_toFormula p (Sum.elim s (Fin.snoc v x))))

theorem counterD [Finite α] (E : M → M → Prop) (c : ClassCode M)
    (p : L.BoundedFormula α (n+1)) (u : α ⊕ Fin n → β) (x : β) :
    D E (fun s => counter E c p (s ∘ u) (s x)) := by
  let _ := Fintype.ofFinite α
  apply (transD E c p.toFormula
    (Sum.elim (u ∘ Sum.inl) (Fin.snoc (u ∘ Sum.inr) x))).neg.cong
  intro s
  have e : s ∘ Sum.elim (u ∘ Sum.inl) (Fin.snoc (u ∘ Sum.inr) x) =
      Sum.elim ((s ∘ u) ∘ Sum.inl) (Fin.snoc ((s ∘ u) ∘ Sum.inr) (s x)) := by
    rw [Function.comp_assoc s u Sum.inr, ← Fin.comp_snoc]
    funext i; cases i <;> rfl
  rw [e]
  rfl

/-- Induct on syntax with both free and bound assignments. For a universal
quantifier the extra bound brings any counterexample into the stage. -/
theorem reflectBounded (H : modelsZF E) (T : Tower E (classSet E c) G)
    {a : M} (ha : isOrdSet E a) [Fintype α] (p : L.BoundedFormula α n) :
    ∃ R, Bound E R ∧ ∀ t, Closed E G R t → ∀ h : ∀ x, E x t → x ∈ classSet E c,
    ∀ (s : α → {x // E x t}) (v : Fin n → {x // E x t}),
    letI := Core.interpret (fun x y : classSet E c => E x.val y.val)
    letI := Core.interpret (fun x y : {x // E x t} => E x.val y.val)
    p.Realize (liftVal h ∘ s) (liftVal h ∘ v) ↔ p.Realize s v := by
  let _ := Core.interpret (fun x y : classSet E c => E x.val y.val)
  induction p with
  | falsum => exact ⟨_,trivialBound ha,fun _ _ _ _ _ => Iff.rfl⟩
  | equal q r =>
    refine ⟨_,trivialBound ha,fun t _ h s v => ?_⟩
    let _ := Core.interpret (fun x y : {x // E x t} => E x.val y.val)
    change q.realize (Sum.elim (liftVal h ∘ s) (liftVal h ∘ v)) =
        r.realize (Sum.elim (liftVal h ∘ s) (liftVal h ∘ v)) ↔
      q.realize (Sum.elim s v) = r.realize (Sum.elim s v)
    rw [← Subtype.val_inj,termLift h s v,termLift h s v,Subtype.val_inj]
  | rel r ts =>
    refine ⟨_,trivialBound ha,fun t _ h s v => ?_⟩
    exact iff_of_eq (congrArg₂ E (termLift h s v (ts (Fin.cast r.down.symm 0)))
      (termLift h s v (ts (Fin.cast r.down.symm 1))))
  | imp p q ip iq =>
    obtain ⟨R,r,f⟩ := ip
    obtain ⟨S,s,g⟩ := iq
    exact ⟨_,Bound.join H r s,fun t cl h u v =>
      imp_congr (f t cl.left h u v) (g t cl.right h u v)⟩
  | @all n p ih =>
    obtain ⟨R,r,f⟩ := ih
    obtain ⟨S,k,w⟩ := witness H T (classD E c) (counter E c p) (counterD E c p)
    refine ⟨_,Bound.join H r k,fun t cl h s v => ?_⟩
    let _ := Core.interpret (fun x y : {x // E x t} => E x.val y.val)
    change (∀ x : classSet E c, p.Realize (liftVal h ∘ s) (Fin.snoc (liftVal h ∘ v) x)) ↔
      ∀ x : {x // E x t}, p.Realize s (Fin.snoc v x)
    have eqv (x : {x // E x t}) := f t cl.left h s (Fin.snoc v x)
    simp only [Fin.comp_snoc] at eqv
    constructor
    · exact fun l x => (eqv x).mp (l _)
    · intro l x
      by_contra bad
      let u := Sum.elim (Subtype.val ∘ s) (Subtype.val ∘ v)
      have hu (i) : E (u i) t := by
        cases i with
        | inl j => exact (s j).property
        | inr j => exact (v j).property
      have z (y : classSet E c) : counter E c p u y.val ↔
          ¬ p.Realize (liftVal h ∘ s) (Fin.snoc (liftVal h ∘ v) y) :=
        counterReal E c p (liftVal h ∘ s) (liftVal h ∘ v) y
      obtain ⟨y,hy,m⟩ := w t cl.right u hu ⟨x.val,x.property,(z x).mpr bad⟩
      exact (z (liftVal h ⟨y,hy⟩)).mp m ((eqv ⟨y,hy⟩).mpr (l _))


theorem reflectList (H : modelsZF E) (T : Tower E (classSet E c) G)
    {a : M} (ha : isOrdSet E a) (Φ : List (Σ n, TupleForm n)) :
    ∃ R, Bound E R ∧ ∀ t, Closed E G R t → ∀ h : ∀ x, E x t → x ∈ classSet E c,
    ∀ n (p : TupleForm n), Sigma.mk n p ∈ Φ → ∀ s : Fin n → {x // E x t},
      inside E (classSet E c) p (liftVal h ∘ s) ↔ inside E {x | E x t} p s := by
  induction Φ with
  | nil => exact ⟨_,trivialBound ha,by simp⟩
  | cons q qs ih =>
    obtain ⟨n,p⟩ := q
    obtain ⟨R,r,f⟩ := reflectBounded H T ha p
    obtain ⟨S,k,g⟩ := ih
    refine ⟨_,Bound.join H r k,?_⟩
    intro t cl h m q l s
    rcases List.mem_cons.mp l with e|l
    · cases e
      have w := f t cl.left h s default
      rw [show liftVal h ∘ (default : Fin 0 → {x // E x t}) =
        (default : Fin 0 → classSet E c) from Subsingleton.elim _ _] at w
      exact w
    · exact g t cl.right h m q l s

theorem stageBound (H : modelsZF E) (T : Tower E W G) (r : Bound E R) :
    Bound E (fun a b => isOrdSet E a → E a b ∧ ∀ s, G a s → R s b) := by
  constructor
  · intro α x y
    exact (D.ord E x).imp ((D.mem E x y).and
      (D.all (R := fun s z => G (s x) z → R z (s y))
        ((T.defin (some x) none).imp (r.defin none (some y)))))
  · intro a
    obtain ⟨b,hb,p⟩ := r.existsAt a
    by_cases ha : isOrdSet E a
    · obtain ⟨s,gs,u⟩ := T.stage a ha
      obtain ⟨d,hd,q⟩ := r.existsAt s
      obtain ⟨z,hz,az,dz⟩ := common H ha hd
      refine ⟨z,hz,fun _ => ⟨az,fun t gt => ?_⟩⟩
      rw [u t gt]
      exact r.mono s d z hd hz dz q
    · exact ⟨b,hb,fun h => (ha h).elim⟩
  · intro a b c hb hc l h ha
    exact ⟨hc.1 b l a (h ha).1,fun s gs => r.mono s b c hb hc l ((h ha).2 s gs)⟩

theorem tupleStage (H : modelsZF E) (T : Tower E W G) {η : M}
    (o : isOrdSet E η) (l : truth E (Core.nonzeroLimit ()) (fun _ => η)) (g : G η t)
    {r a : M} (ar : E a r) (lt : ∀ b, E b r → E b η)
    (sup : ∀ b, E b η → ∃ d, E d r ∧ E b d)
    [Finite α] (u : α → M) (hu : ∀ i, E (u i) t) :
    ∃ b s, E b r ∧ G b s ∧ ∀ i, E (u i) s := by
  classical
  let _ := Fintype.ofFinite α
  suffices ∀ I : Finset α, ∃ b s, E b r ∧ G b s ∧ ∀ i ∈ I, E (u i) s by
    obtain ⟨b,s,h,k,p⟩ := this Finset.univ
    exact ⟨b,s,h,k,fun i => p i (Finset.mem_univ _)⟩
  intro I
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨s,gs,_⟩ := T.stage a (ordMember o (lt a ar))
    exact ⟨a,s,ar,gs,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨b,s,br,gs,k⟩ := ih
    obtain ⟨x,y,xη,gy,m⟩ := (T.cont η t l g (u i)).mp (hu i)
    have hb := ordMember o (lt b br)
    have hx := ordMember o xη
    have ex : ∃ d, E d r ∧ E x d ∧ E b d := by
      rcases (ordinalComparison E H x b hx hb).1 with h|rfl|h
      · obtain ⟨d,dr,bd⟩ := sup b (lt b br)
        exact ⟨d,dr,(ordMember o (lt d dr)).1 b bd x h,bd⟩
      · obtain ⟨d,dr,bd⟩ := sup x xη
        exact ⟨d,dr,bd,bd⟩
      · obtain ⟨d,dr,xd⟩ := sup x xη
        exact ⟨d,dr,xd,(ordMember o (lt d dr)).1 x xd b h⟩
    obtain ⟨d,dr,xd,bd⟩ := ex
    have hd := ordMember o (lt d dr)
    obtain ⟨z,gz,_⟩ := T.stage d hd
    refine ⟨d,z,dr,gz,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact T.mono x d y z hx hd xd gy gz _ m
    · exact T.mono b d s z hb hd bd gs gz _ (k j h)

/-- The range has no last ordinal. Continuity at its union puts each tuple
inside an earlier stage, whose next bound still lies below the union. -/
theorem closedStage (H : modelsZF E) (T : Tower E W G) (r : Bound E R)
    {a : M} (ha : isOrdSet E a) :
    ∃ η t, truth E (Core.nonzeroLimit ()) (fun _ => η) ∧ isOrdSet E η ∧
      E a η ∧ G η t ∧ Closed E G R t := by
  obtain ⟨z,az,ords,step⟩ := iterateBound H (stageBound H T r) ha
  obtain ⟨_,η,sup,o,_,_⟩ := ordinalFamily E H z ords
  have lt (b) (h : E b z) : E b η := by
    obtain ⟨d,dz,k⟩ := step b h
    exact (sup b).mpr ⟨d,dz,(k (ords b h)).1⟩
  have l : truth E (Core.nonzeroLimit ()) (fun _ => η) := by
    apply limitTruth o ⟨a,lt a az⟩
    intro b h
    obtain ⟨d,dz,bd⟩ := (sup b).mp h
    exact ⟨d,bd,lt d dz⟩
  obtain ⟨t,g,_⟩ := T.stage η o
  refine ⟨η,t,l,o,lt a az,g,?_⟩
  intro α _ u hu
  obtain ⟨b,s,bz,gs,k⟩ := tupleStage H T o l g az lt (fun b => (sup b).mp) u hu
  obtain ⟨d,dz,p⟩ := step b bz
  obtain ⟨y,gy,_⟩ := T.stage d (ords d dz)
  exact ⟨s,d,y,k,(p (ords b bz)).2 s gs,ords d dz,gy,
    T.mono d η y t (ords d dz) o (lt d dz) gy g⟩


theorem ordIff (E : M → M → Prop) (a : M) : Core.ordinalAt E a ↔ isOrdSet E a :=
  (ordinalRealize E (fun _ => a) ()).2.1

theorem exhaustionTower {k : ℕ} {g : BinaryForm (Fin k)} {v : Fin k → M}
    (h : Core.continuousExhaustion E W g v) : Tower E W (Core.stageAt E g v) := by
  obtain ⟨st,_,m,l,w⟩ := h
  simp_rw [ordIff] at st m w
  refine ⟨?_,st,m,l,w⟩
  intro α x y
  refine ⟨Option (Option (Fin k)),inferInstance,g,
    fun i => i.elim (.inl x) (fun j => j.elim (.inl y) (Sum.inr ∘ v)),fun s => ?_⟩
  unfold Core.stageAt satisfies
  apply iff_of_eq
  congr 1
  funext i
  cases i with
  | none => rfl
  | some j => cases j <;> rfl

end JointFoundations.FND02.Reflection

namespace JointFoundations.FND02
open Core Core.Omega Reflection

theorem classReflection : Specs.JointFoundations.FND02.classReflection_type.{w} := by
  intro M _ E H c ne _ k g v h Φ γ hγ A hA
  have T := exhaustionTower h
  obtain ⟨x,hx⟩ := ne
  obtain ⟨b,s,hb,gs,m⟩ := (T.cover x).mp hx
  obtain ⟨d,y,hd,gy,i⟩ := hA
  have od := (ordIff E d).mp hd
  have og := (ordIff E γ).mp hγ
  obtain ⟨f,hf,bf,df⟩ := common H hb od
  obtain ⟨a,ha,fa,ga⟩ := common H hf og
  obtain ⟨R,r,agree⟩ := reflectList H T ha Φ
  obtain ⟨η,t,l,o,ae,gt,cl⟩ := closedStage H T r ha
  have fe := o.1 a ae f fa
  have xt := T.mono b η s t hb o (o.1 f fe b bf) gs gt x m
  have sub := T.mono d η y t od o (o.1 f fe d df) gy gt
  have inc (z) (hz : E z t) : z ∈ classSet E c := (T.cover z).mpr ⟨η,t,o,gt,hz⟩
  have nt : ¬ voidSet E t := fun u => u x xt
  refine ⟨η,t,l,o.1 a ae γ ga,gt,nt,fun z hz => sub z (i z hz),inc,agree t cl inc,?_⟩
  intro o' ho D P laws rep
  obtain ⟨e,ok,edge,sat⟩ := setSatGuard E H o' ho D P laws rep t nt
  refine ⟨e,⟨ok,edge⟩,?_⟩
  intro n p hp u
  obtain ⟨q,hq,vals⟩ := (finiteSat E H o' ho D P laws rep t e ok n p u).1
  exact ⟨q,hq,vals,(agree t cl inc n p hp u).trans
    ((setInterpretation E t p u).trans (sat p Fin.val u q hq vals).symm)⟩

end JointFoundations.FND02

