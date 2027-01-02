import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SetOperations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TheoryT
import Batteries.Tactic.OpenPrivate
universe u
namespace PC2D1.FND04.TCodes
open TheoryT Alphabet JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection (D)
open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {M : Type u} {c : Alphabet M} {E : M → M → Prop}

theorem induction : Expected.induction.{u} := by
  intro M _ E Z c P d step x hx
  obtain ⟨S,hx,hS⟩ := hx
  obtain ⟨n,p,v,r⟩ := Reflection.one (P := fun x => ¬ P x) d.neg
  obtain ⟨B,hB,_⟩ := exactSubset E Z p v S
  have mark (z) : E z B ↔ E z S ∧ ¬ P z := by rw [hB,r]
  by_contra h
  obtain ⟨y,_,hy,j,ps,hc,eq,hp⟩ := hS B ⟨x,hx,(mark x).mpr ⟨hx,h⟩⟩
  apply ((mark y).mp hy).2
  refine step y ⟨j,ps,hc,eq,?_⟩
  intro q hq
  obtain ⟨a,b⟩ := hp q hq
  exact Classical.byContradiction fun hn => b ((mark _).mpr ⟨a,hn⟩)

section
variable [Nonempty M] (Z : modelsZF E)
include Z

private theorem merge (a b : M) : ∃ s, ∀ x, E x s ↔ E x a ∨ E x b := by
  obtain ⟨p,h⟩ := two Z a b
  obtain ⟨s,k⟩ := unionSet Z p
  refine ⟨s, fun x => (k x).trans ?_⟩
  constructor
  · rintro ⟨u,hu,hx⟩
    rcases (h u).mp hu with rfl|rfl
    · exact .inl hx
    · exact .inr hx
  · rintro (hx|hx)
    · exact ⟨a,(h a).mpr (.inl rfl),hx⟩
    · exact ⟨b,(h b).mpr (.inr rfl),hx⟩

omit Z [Nonempty M] in
private theorem enlarge {s t B : M} (h : c.Support E s) (sub : ∀ x, E x s → E x t)
    (hit : ∃ x, E x s ∧ E x B) :
    ∃ x, E x t ∧ E x B ∧ c.Node x (fun y => E y t ∧ ¬ E y B) := by
  obtain ⟨x,hx,k,j,ps,a,b,d⟩ := h B hit
  exact ⟨x,sub _ hx,k,j,ps,a,b,fun q hq => ⟨sub _ (d q hq).1,(d q hq).2⟩⟩

private theorem collect (ps : List (M × M)) (h : ∀ q ∈ ps, c.Checked E (c.p q.1 q.2)) :
    ∃ s, c.Support E s ∧ ∀ q ∈ ps, E (c.p q.1 q.2) s := by
  induction ps with
  | nil =>
    obtain ⟨s,hs⟩ := (emptySetSemantics E).mp (Z _ ((memZF _).mpr (.inr (.inl rfl))))
    exact ⟨s,fun _ ⟨x,hx,_⟩ => (hs x hx).elim,by simp⟩
  | cons x xs ih =>
    obtain ⟨s,hx,hs⟩ := h x (by simp)
    obtain ⟨t,ht,hq⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨u,hu⟩ := merge Z s t
    refine ⟨u,?_,?_⟩
    · rintro B ⟨y,a,b⟩
      rcases (hu y).mp a with v|v
      · exact enlarge hs (fun z hz => (hu z).mpr (.inl hz)) ⟨y,v,b⟩
      · exact enlarge ht (fun z hz => (hu z).mpr (.inr hz)) ⟨y,v,b⟩
    · intro q h
      apply (hu _).mpr
      rcases List.mem_cons.mp h with rfl|v
      · exact .inl hx
      · exact .inr (hq q v)
end


theorem verifyNode [Nonempty M] (Z : modelsZF E) (c : Alphabet M) (x : M) :
    c.Checked E x ↔ c.Node x (c.Checked E) := by
  constructor
  · rintro ⟨s,hx,hs⟩
    obtain ⟨b,hb⟩ := two Z x x
    obtain ⟨y,_,hy,j,ps,a,eq,k⟩ := hs b ⟨x,hx,(hb x).mpr (.inl rfl)⟩
    have e := ((hb y).mp hy).elim id id
    rw [e] at eq
    exact ⟨j,ps,a,eq,fun q h => ⟨s,(k q h).1,hs⟩⟩
  rintro ⟨j,qs,a,rfl,h⟩
  obtain ⟨s,hs,hq⟩ := collect Z qs h
  let l := c.seq (qs.map fun q => c.p q.1 q.2)
  let x := c.p j l
  obtain ⟨t,ht⟩ := two Z x x
  obtain ⟨u,hu⟩ := merge Z s t
  have sub (z) (hz : E z s) := (hu z).mpr (.inl hz)
  have hx := (hu x).mpr (.inr ((ht x).mpr (.inl rfl)))
  refine ⟨u,hx,?_⟩
  rintro B ⟨y,hy,hB⟩
  by_cases hit : ∃ z, E z s ∧ E z B
  · exact enlarge hs sub hit
  have eq : y = x := by
    rcases (hu y).mp hy with v|v
    · exact (hit ⟨y,v,hB⟩).elim
    · exact ((ht y).mp v).elim id id
  subst y
  exact ⟨x,hx,hB,j,qs,a,rfl,fun q h => ⟨sub _ (hq q h),fun v => hit ⟨_,hq q h,v⟩⟩⟩


theorem assembly : Expected.assembly.{u} := by
  intro M _ E Z c j ps a h
  classical
  have pick (x : M) : ∃ l, x ∈ ps → c.Checked E (c.p x l) := by
    by_cases hx : x ∈ ps
    · obtain ⟨l,hl⟩ := h x hx
      exact ⟨l,fun _ => hl⟩
    · exact ⟨c.nil,fun v => (hx v).elim⟩
  choose f hf using pick
  let qs := ps.map fun x => (x,f x)
  refine ⟨_,(verifyNode Z c _).mpr ⟨j,qs,?_,rfl,?_⟩⟩
  · simpa [qs,Function.comp_def] using a
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact hf x hx

theorem verification : Expected.verification.{u} := by
  intro M _ E Z c hc
  have inj (i j a b) := (pairEquality E Z _ _ _ _ _ _ (hc.2 i j) (hc.2 a b)).mp
  refine ⟨?_,verifyNode Z c,?_,?_⟩
  · intro j ps a
    cases a <;> simp only [List.length_cons,List.length_nil] <;> decide
  · intro j
    constructor
    · rintro ⟨l,h⟩
      obtain ⟨i,qs,a,eq,k⟩ := (verifyNode Z c _).mp h
      obtain ⟨rfl,_⟩ := inj _ _ _ _ eq
      refine ⟨_,a,?_⟩
      intro y hy
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      exact ⟨q.2,k q hq⟩
    · rintro ⟨ps,a,h⟩
      exact assembly E Z c j ps a h
  · intro P d step j h
    let Q (x : M) := ∃ a b, kuratowski E a b x ∧ P a
    have dq : D E (fun s : Unit → M => Q (s ())) := by
      exact D.ex (R := fun s a => ∃ b, kuratowski E a b (s ()) ∧ P a)
        (D.ex (R := fun s b => kuratowski E (s none) b (s (some ())) ∧ P (s none))
          ((SetOperations.pairD E (some none) none (some (some ()))).and
            (d.sub fun _ => .inl (some none))))
    have extract (a b) (v : Q (c.p a b)) : P a := by
      obtain ⟨x,y,k,p⟩ := v
      exact (SetOperations.coords Z k (hc.2 a b)).1 ▸ p
    obtain ⟨l,hl⟩ := h
    refine extract j l (induction E Z c Q dq ?_ _ hl)
    rintro _ ⟨a,qs,b,rfl,k⟩
    refine ⟨a,_,hc.2 _ _,step a _ b ?_⟩
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact extract _ _ (k q hq)

theorem accept [Nonempty M] (Z : modelsZF E) {j : M} (h : c.FiniteProof j) : c.Accepted E j := by
  induction h with
  | step a _ ih => exact assembly E Z c _ _ a ih

private inductive Batch (c : Alphabet M) : List M → Prop where
  | nil : Batch c []
  | cons {x xs} : c.FiniteProof x → Batch c xs → Batch c (x::xs)

private theorem proveStep {x : M} {ps : List M} (a : c.Clause x ps) (b : Batch c ps) :
    c.FiniteProof x := by
  apply FiniteProof.step a
  clear a
  induction b with
  | nil => simp
  | cons h _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|v
    · exact h
    · exact ih y v

namespace Alphabet
variable (c : Alphabet M)
theorem shiftVar (i k : Nat) :
    c.FiniteProof (c.applyS (c.shift (c.n k)) (c.n i) (c.v (c.n (i+k)))) := by
  induction k with
  | zero => exact proveStep (.shiftZero _) .nil
  | succ k ih => exact proveStep (.shiftNext _ _ _) (.cons ih .nil)

theorem ren (t : Expr) (s : M) (ρ : Nat → Nat)
    (h : ∀ i, c.FiniteProof (c.applyS s (c.n i) (c.v (c.n (ρ i))))) :
    c.FiniteProof (c.sub s (c.expr t) (c.expr (rename ρ t))) := by
  induction t generalizing s ρ with
  | var i => exact proveStep (.var _ _ _) (.cons (h i) .nil)
  | atom i => exact proveStep (.atom _ _) .nil
  | join t u a b => exact proveStep (.join _ _ _ _ _) (.cons (a s ρ h) (.cons (b s ρ h) .nil))
  | scope t a =>
    refine proveStep (.scope _ _ _) (.cons (a (c.lift s) (liftRen ρ) ?_) .nil)
    rintro (_|i)
    · exact proveStep (.liftZero _) .nil
    · exact proveStep (.liftNext _ _ _ _) (.cons (h i)
        (.cons (proveStep (.var _ _ _) (.cons (c.shiftVar (ρ i) 1) .nil)) .nil))

theorem weaken (k : Nat) (t : Expr) :
    c.FiniteProof (c.sub (c.shift (c.n k)) (c.expr t) (c.expr (up k t))) :=
  c.ren t _ _ (fun i => c.shiftVar i k)

theorem replaceExpr (t : Expr) (s : M) (σ : Nat → Expr)
    (h : ∀ i, c.FiniteProof (c.applyS s (c.n i) (c.expr (σ i)))) :
    c.FiniteProof (c.sub s (c.expr t) (c.expr (subst σ t))) := by
  induction t generalizing s σ with
  | var i => exact proveStep (.var _ _ _) (.cons (h i) .nil)
  | atom i => exact proveStep (.atom _ _) .nil
  | join t u a b => exact proveStep (.join _ _ _ _ _) (.cons (a s σ h) (.cons (b s σ h) .nil))
  | scope t a =>
    refine proveStep (.scope _ _ _) (.cons (a (c.lift s) (liftSub σ) ?_) .nil)
    rintro (_|i)
    · exact proveStep (.liftZero _) .nil
    · exact proveStep (.liftNext _ _ _ _) (.cons (h i) (.cons (c.weaken 1 (σ i)) .nil))

end Alphabet

theorem substitution : Expected.substitution.{u} := by
  intro M c t
  constructor
  · intro k n
    apply c.ren t _ (Nat.repeat liftRen k (· + n))
    induction k with
    | zero => exact fun i => c.shiftVar i n
    | succ k ih =>
      rintro (_|i)
      · exact proveStep (.liftZero _) .nil
      · exact proveStep (.liftNext _ _ _ _) (.cons (ih i)
          (.cons (proveStep (.var _ _ _) (.cons (c.shiftVar _ 1) .nil)) .nil))
  · intro k xs
    apply c.replaceExpr t _ (env k xs)
    induction xs with
    | nil => exact fun i => proveStep (.tail _ _ _) (.cons (c.shiftVar i k) .nil)
    | cons x xs ih =>
      rintro (_|i)
      · exact proveStep (.first _ _ _) .nil
      · exact proveStep (.next _ _ _ _ _) (.cons (ih i) .nil)

open TheoryT.Syntax Expr
set_option maxHeartbeats 3000000 in
theorem tables : Expected.tables.{u} := by
  intro M c m
  constructor
  · intro h xs t a H perm
    cases H with
    | pi A B =>
      exact proveStep (.form_pi m (c.expr A) (c.expr B))
        .nil
    | sigma A B =>
      exact proveStep (.form_sigma m (c.expr A) (c.expr B))
        .nil
    | tree A B =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_tree (c.expr A) (c.expr B))
        .nil
    | lam A B b =>
      exact proveStep (.form_lam m (c.expr A) (c.expr B) (c.expr b))
        .nil
    | app A B f a =>
      exact proveStep (.form_app m (c.expr A) (c.expr B) (c.expr f) (c.expr a) (c.expr (inst B [a])))
        (.cons ((substitution c B).2 0 [a]) .nil)
    | pair A B a b =>
      exact proveStep (.form_pair m (c.expr A) (c.expr B) (c.expr a) (c.expr b) (c.expr (inst B [a])))
        (.cons ((substitution c B).2 0 [a]) .nil)
    | fst A B v =>
      exact proveStep (.form_fst m (c.expr A) (c.expr B) (c.expr v))
        .nil
    | snd A B v =>
      exact proveStep (.form_snd m (c.expr A) (c.expr B) (c.expr v) (c.expr (inst B [(fst A B v)])))
        (.cons ((substitution c B).2 0 [(fst A B v)]) .nil)
    | ident A a b =>
      exact proveStep (.form_ident m (c.expr A) (c.expr a) (c.expr b))
        .nil
    | refl A a =>
      exact proveStep (.form_refl m (c.expr A) (c.expr a))
        .nil
    | based A a D d b q =>
      exact proveStep (.form_based m (c.expr A) (c.expr a) (c.expr D) (c.expr d) (c.expr b) (c.expr q) (c.expr (up 1 A)) (c.expr (up 1 a)) (c.expr (inst D [(refl A a), a])) (c.expr (inst D [q, b])))
        (.cons (c.weaken 1 A) (.cons (c.weaken 1 a) (.cons ((substitution c D).2 0 [(refl A a), a]) (.cons ((substitution c D).2 0 [q, b]) .nil))))
    | void  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_void )
        .nil
    | unit  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_unit )
        .nil
    | nat  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_nat )
        .nil
    | univ  =>
      exact proveStep (.form_univ m)
        .nil
    | star  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_star )
        .nil
    | plus A B =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_plus (c.expr A) (c.expr B))
        .nil
    | left A B a =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_left (c.expr A) (c.expr B) (c.expr a))
        .nil
    | right A B b =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_right (c.expr A) (c.expr B) (c.expr b))
        .nil
    | zero  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_zero )
        .nil
    | succ n =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_succ (c.expr n))
        .nil
    | abort D t =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_abort (c.expr D) (c.expr t) (c.expr (inst D [t])))
        (.cons ((substitution c D).2 0 [t]) .nil)
    | unitRec D d t =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_unitRec (c.expr D) (c.expr d) (c.expr t) (c.expr (inst D [star])) (c.expr (inst D [t])))
        (.cons ((substitution c D).2 0 [star]) (.cons ((substitution c D).2 0 [t]) .nil))
    | cases A B D l r t =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_cases (c.expr A) (c.expr B) (c.expr D) (c.expr l) (c.expr r) (c.expr t) (c.expr (up 1 A)) (c.expr (up 1 B)) (c.expr (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))) (c.expr (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))) (c.expr (inst D [t])))
        (.cons (c.weaken 1 A) (.cons (c.weaken 1 B) (.cons ((substitution c D).2 1 [(left (up 1 A) (up 1 B) (var 0))]) (.cons ((substitution c D).2 1 [(right (up 1 A) (up 1 B) (var 0))]) (.cons ((substitution c D).2 0 [t]) .nil)))))
    | natRec D z s t =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_natRec (c.expr D) (c.expr z) (c.expr s) (c.expr t) (c.expr (inst D [zero])) (c.expr (atNew 2 D (succ (var 1)))) (c.expr (inst D [t])))
        (.cons ((substitution c D).2 0 [zero]) (.cons ((substitution c D).2 2 [(succ (var 1))]) (.cons ((substitution c D).2 0 [t]) .nil)))
    | el a =>
      exact proveStep (.form_el m (c.expr a))
        .nil
    | cVoid  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_cVoid )
        .nil
    | cUnit  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_cUnit )
        .nil
    | cNat  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_cNat )
        .nil
    | cPlus a b =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_cPlus (c.expr a) (c.expr b))
        .nil
    | cPi a b =>
      exact proveStep (.form_cPi m (c.expr a) (c.expr b))
        .nil
    | cSigma a b =>
      exact proveStep (.form_cSigma m (c.expr a) (c.expr b))
        .nil
    | cTree a b =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_cTree (c.expr a) (c.expr b))
        .nil
    | cId a u v =>
      exact proveStep (.form_cId m (c.expr a) (c.expr u) (c.expr v))
        .nil
    | sup A B a f =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_sup (c.expr A) (c.expr B) (c.expr a) (c.expr f) (c.expr (inst B [a])) (c.expr (up 1 (tree A B))))
        (.cons ((substitution c B).2 0 [a]) (.cons (c.weaken 1 (tree A B)) .nil))
    | treeRec A B D d w =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.form_treeRec (c.expr A) (c.expr B) (c.expr D) (c.expr d) (c.expr w) (c.expr (up 1 B)) (c.expr (up 2 B)) (c.expr (up 4 (tree A B))) (c.expr (atNew 3 D (app (up 2 B) (up 4 (tree A B)) (var 1) (var 0)))) (c.expr (up 1 (tree A B))) (c.expr (up 1 (up 1 (tree A B)))) (c.expr (up 3 A)) (c.expr (under 1 3 B)) (c.expr (atNew 3 D (sup (up 3 A) (under 1 3 B) (var 2) (var 1)))) (c.expr (inst D [w])))
        (.cons (c.weaken 1 B) (.cons (c.weaken 2 B) (.cons (c.weaken 4 (tree A B)) (.cons ((substitution c D).2 3 [(app (up 2 B) (up 4 (tree A B)) (var 1) (var 0))]) (.cons (c.weaken 1 (tree A B)) (.cons (c.weaken 1 (up 1 (tree A B))) (.cons (c.weaken 3 A) (.cons ((substitution c B).1 1 3) (.cons ((substitution c D).2 3 [(sup (up 3 A) (under 1 3 B) (var 2) (var 1))]) (.cons ((substitution c D).2 0 [w]) .nil))))))))))
  · intro h xs t rhs cls H perm
    cases H with
    | beta A B b a =>
      exact proveStep (.law_beta m (c.expr A) (c.expr B) (c.expr b) (c.expr a) (c.expr (inst b [a])) (c.expr (inst B [a])))
        (.cons ((substitution c b).2 0 [a]) (.cons ((substitution c B).2 0 [a]) .nil))
    | eta A B f =>
      exact proveStep (.law_eta m (c.expr A) (c.expr B) (c.expr rhs) (c.expr (up 1 A)) (c.expr (under 1 1 B)) (c.expr (up 1 rhs)))
        (.cons (c.weaken 1 A) (.cons ((substitution c B).1 1 1) (.cons (c.weaken 1 rhs) .nil)))
    | first A B a b =>
      exact proveStep (.law_first m (c.expr A) (c.expr B) (c.expr rhs) (c.expr b) (c.expr (inst B [rhs])))
        (.cons ((substitution c B).2 0 [rhs]) .nil)
    | second A B a b =>
      exact proveStep (.law_second m (c.expr A) (c.expr B) (c.expr a) (c.expr rhs) (c.expr (inst B [a])))
        (.cons ((substitution c B).2 0 [a]) .nil)
    | pairEta A B v =>
      exact proveStep (.law_pairEta m (c.expr A) (c.expr B) (c.expr rhs))
        .nil
    | basedRefl A a D d =>
      exact proveStep (.law_basedRefl m (c.expr A) (c.expr a) (c.expr D) (c.expr rhs) (c.expr (up 1 A)) (c.expr (up 1 a)) (c.expr (inst D [(refl A a), a])))
        (.cons (c.weaken 1 A) (.cons (c.weaken 1 a) (.cons ((substitution c D).2 0 [(refl A a), a]) .nil)))
    | atStar D d =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_atStar (c.expr D) (c.expr rhs) (c.expr (inst D [star])))
        (.cons ((substitution c D).2 0 [star]) .nil)
    | left A B D l r a =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_left (c.expr A) (c.expr B) (c.expr D) (c.expr l) (c.expr r) (c.expr a) (c.expr (up 1 A)) (c.expr (up 1 B)) (c.expr (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))) (c.expr (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))) (c.expr (inst l [a])) (c.expr (inst D [(left A B a)])))
        (.cons (c.weaken 1 A) (.cons (c.weaken 1 B) (.cons ((substitution c D).2 1 [(left (up 1 A) (up 1 B) (var 0))]) (.cons ((substitution c D).2 1 [(right (up 1 A) (up 1 B) (var 0))]) (.cons ((substitution c l).2 0 [a]) (.cons ((substitution c D).2 0 [(left A B a)]) .nil))))))
    | right A B D l r b =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_right (c.expr A) (c.expr B) (c.expr D) (c.expr l) (c.expr r) (c.expr b) (c.expr (up 1 A)) (c.expr (up 1 B)) (c.expr (atNew 1 D (left (up 1 A) (up 1 B) (var 0)))) (c.expr (atNew 1 D (right (up 1 A) (up 1 B) (var 0)))) (c.expr (inst r [b])) (c.expr (inst D [(right A B b)])))
        (.cons (c.weaken 1 A) (.cons (c.weaken 1 B) (.cons ((substitution c D).2 1 [(left (up 1 A) (up 1 B) (var 0))]) (.cons ((substitution c D).2 1 [(right (up 1 A) (up 1 B) (var 0))]) (.cons ((substitution c r).2 0 [b]) (.cons ((substitution c D).2 0 [(right A B b)]) .nil))))))
    | atZero D z s =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_atZero (c.expr D) (c.expr rhs) (c.expr s) (c.expr (inst D [zero])) (c.expr (atNew 2 D (succ (var 1)))))
        (.cons ((substitution c D).2 0 [zero]) (.cons ((substitution c D).2 2 [(succ (var 1))]) .nil))
    | atSucc D z s n =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_atSucc (c.expr D) (c.expr z) (c.expr s) (c.expr n) (c.expr (inst D [zero])) (c.expr (atNew 2 D (succ (var 1)))) (c.expr (inst s [(natRec D z s n), n])) (c.expr (inst D [(succ n)])))
        (.cons ((substitution c D).2 0 [zero]) (.cons ((substitution c D).2 2 [(succ (var 1))]) (.cons ((substitution c s).2 0 [(natRec D z s n), n]) (.cons ((substitution c D).2 0 [(succ n)]) .nil))))
    | atSup A B D d a f =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_atSup (c.expr A) (c.expr B) (c.expr D) (c.expr d) (c.expr a) (c.expr f) (c.expr (up 1 B)) (c.expr (up 2 B)) (c.expr (up 4 (tree A B))) (c.expr (atNew 3 D (app (up 2 B) (up 4 (tree A B)) (var 1) (var 0)))) (c.expr (up 1 (tree A B))) (c.expr (up 1 (up 1 (tree A B)))) (c.expr (up 3 A)) (c.expr (under 1 3 B)) (c.expr (atNew 3 D (sup (up 3 A) (under 1 3 B) (var 2) (var 1)))) (c.expr (inst B [a])) (c.expr (up 1 (inst B [a]))) (c.expr (up 2 (tree A B))) (c.expr (up 1 f)) (c.expr (atNew 1 D (app (up 1 (inst B [a])) (up 2 (tree A B)) (up 1 f) (var 0)))) (c.expr (up 1 A)) (c.expr (under 1 1 B)) (c.expr (under 1 1 D)) (c.expr (under 3 1 d)) (c.expr (inst d [(recursiveSection A B D d a f), f, a])) (c.expr (inst D [(sup A B a f)])))
        (.cons (c.weaken 1 B) (.cons (c.weaken 2 B) (.cons (c.weaken 4 (tree A B)) (.cons ((substitution c D).2 3 [(app (up 2 B) (up 4 (tree A B)) (var 1) (var 0))]) (.cons (c.weaken 1 (tree A B)) (.cons (c.weaken 1 (up 1 (tree A B))) (.cons (c.weaken 3 A) (.cons ((substitution c B).1 1 3) (.cons ((substitution c D).2 3 [(sup (up 3 A) (under 1 3 B) (var 2) (var 1))]) (.cons ((substitution c B).2 0 [a]) (.cons (c.weaken 1 (inst B [a])) (.cons (c.weaken 2 (tree A B)) (.cons (c.weaken 1 f) (.cons ((substitution c D).2 1 [(app (up 1 (inst B [a])) (up 2 (tree A B)) (up 1 f) (var 0))]) (.cons (c.weaken 1 A) (.cons ((substitution c B).1 1 1) (.cons ((substitution c D).1 1 1) (.cons ((substitution c d).1 3 1) (.cons ((substitution c d).2 0 [(recursiveSection A B D d a f), f, a]) (.cons ((substitution c D).2 0 [(sup A B a f)]) .nil))))))))))))))))))))
    | cVoid  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_cVoid )
        .nil
    | cUnit  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_cUnit )
        .nil
    | cNat  =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_cNat )
        .nil
    | cPlus a b =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_cPlus (c.expr a) (c.expr b))
        .nil
    | cPi a b =>
      exact proveStep (.law_cPi m (c.expr a) (c.expr b))
        .nil
    | cSigma a b =>
      exact proveStep (.law_cSigma m (c.expr a) (c.expr b))
        .nil
    | cTree a b =>
      rcases perm with rfl | bad
      case inr => exact False.elim bad
      exact proveStep (.law_cTree (c.expr a) (c.expr b))
        .nil
    | cId a u v =>
      exact proveStep (.law_cId m (c.expr a) (c.expr u) (c.expr v))
        .nil
private def key : Head → Nat ⊕ Nat
  | .pi => .inl 0
  | .sigma => .inl 1
  | .tree => .inl 2
  | .lam => .inl 3
  | .app => .inl 4
  | .pair => .inl 5
  | .fst => .inl 6
  | .snd => .inl 7
  | .ident => .inl 8
  | .refl => .inl 9
  | .based => .inl 10
  | .void => .inl 11
  | .unit => .inl 12
  | .star => .inl 13
  | .plus => .inl 14
  | .left => .inl 15
  | .right => .inl 16
  | .nat => .inl 17
  | .zero => .inl 18
  | .succ => .inl 19
  | .abort => .inl 20
  | .unitRec => .inl 21
  | .cases => .inl 22
  | .natRec => .inl 23
  | .sup => .inl 24
  | .treeRec => .inl 25
  | .univ => .inl 26
  | .el => .inl 27
  | .cVoid => .inl 28
  | .cUnit => .inl 29
  | .cNat => .inl 30
  | .cPlus => .inl 31
  | .cPi => .inl 32
  | .cSigma => .inl 33
  | .cTree => .inl 34
  | .cId => .inl 35
  | .extra i => .inr i
private def readKey : Nat ⊕ Nat → Head
  | .inl 0 => .pi
  | .inl 1 => .sigma
  | .inl 2 => .tree
  | .inl 3 => .lam
  | .inl 4 => .app
  | .inl 5 => .pair
  | .inl 6 => .fst
  | .inl 7 => .snd
  | .inl 8 => .ident
  | .inl 9 => .refl
  | .inl 10 => .based
  | .inl 11 => .void
  | .inl 12 => .unit
  | .inl 13 => .star
  | .inl 14 => .plus
  | .inl 15 => .left
  | .inl 16 => .right
  | .inl 17 => .nat
  | .inl 18 => .zero
  | .inl 19 => .succ
  | .inl 20 => .abort
  | .inl 21 => .unitRec
  | .inl 22 => .cases
  | .inl 23 => .natRec
  | .inl 24 => .sup
  | .inl 25 => .treeRec
  | .inl 26 => .univ
  | .inl 27 => .el
  | .inl 28 => .cVoid
  | .inl 29 => .cUnit
  | .inl 30 => .cNat
  | .inl 31 => .cPlus
  | .inl 32 => .cPi
  | .inl 33 => .cSigma
  | .inl 34 => .cTree
  | .inl 35 => .cId
  | .inl _ => .pi
  | .inr i => .extra i

theorem coding : Expected.coding.{u} := by
  intro M _ E Z
  constructor
  · obtain ⟨z,hz⟩ := (emptySetSemantics E).mp (Z _ ((memZF _).mpr (.inr (.inl rfl))))
    exact ⟨⟨z,fun x y => (pairExists E Z x y).exists.choose⟩,hz,
      fun x y => (pairExists E Z x y).exists.choose_spec⟩
  intro c h
  have inj (i j a b : M) : c.p i j = c.p a b ↔ i = a ∧ j = b :=
    pairEquality E Z _ _ _ _ _ _ (h.2 i j) (h.2 a b)
  have dis (i j : M) : c.p i j ≠ c.nil := by
    obtain ⟨s,_,t,_,w⟩ := h.2 i j
    intro eq
    exact h.1 s (eq ▸ (w s).mpr (.inl rfl))
  have ni : Function.Injective c.n := by
    intro i j
    induction i generalizing j with
    | zero => cases j with
      | zero => exact fun _ => rfl
      | succ j => exact fun eq => (dis _ _ eq.symm).elim
    | succ i ih => cases j with
      | zero => exact fun eq => (dis _ _ eq).elim
      | succ j => exact fun eq => congrArg Nat.succ (ih ((inj _ _ _ _).mp eq).2)
  let pack : Nat ⊕ Nat → M := Sum.elim c.n (fun i => c.p (c.n 1) (c.n i))
  have apart (i j) : c.n i ≠ c.p (c.n 1) (c.n j) := by
    cases i with
    | zero => exact fun eq => dis _ _ eq.symm
    | succ i => exact fun eq => dis _ _ ((inj _ _ _ _).mp eq).1.symm
  have kp : Function.Injective pack := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (ni eq)
    · exact (apart i j eq).elim
    · exact (apart j i eq.symm).elim
    · exact congrArg Sum.inr (ni ((inj _ _ _ _).mp eq).2)
  have hi : Function.Injective c.encHead := by
    have k (a) : c.encHead a = pack (key a) := by cases a <;> rfl
    have l : Function.LeftInverse readKey key := by intro a; cases a <;> rfl
    intro a b eq
    rw [k,k] at eq
    exact l.injective (kp eq)
  have ei : Function.Injective c.expr := by
    intro x y
    induction x generalizing y <;> cases y <;>
      simp only [expr,Alphabet.v,Alphabet.atom,Alphabet.join,Alphabet.scope,tag,seq,
        List.foldr_cons,List.foldr_nil,inj,ni.eq_iff,hi.eq_iff] <;> simp_all
    · intro h k; constructor <;> solve_by_elim
    · intro h; solve_by_elim
  have ci : Function.Injective c.ctx := by
    intro x y
    induction x generalizing y with
    | nil => cases y with
      | nil => exact fun _ => rfl
      | cons => exact fun eq => (dis _ _ eq.symm).elim
    | cons t ts ih => cases y with
      | nil => exact fun eq => (dis _ _ eq).elim
      | cons u us =>
        intro eq
        obtain ⟨a,b⟩ := (inj (c.expr t) (c.ctx ts) (c.expr u) (c.ctx us)).mp eq
        rw [ei a,ih b]
  have oi : Function.Injective c.opt := by
    rintro (_|a) (_|b) eq
    · rfl
    · exact (dis _ _ eq.symm).elim
    · exact (dis _ _ eq).elim
    · exact congrArg some (ei ((inj _ _ _ _).mp eq).1)
  refine ⟨fun i j a b => (inj i j a b).mp,dis,ei,?_⟩
  intro a b
  cases a <;> cases b <;> simp [jud,valid,has,eqJ,tag,seq,inj,ni.eq_iff,ci.eq_iff,oi.eq_iff,ei.eq_iff]

namespace Alphabet
variable (c : Alphabet M)
theorem appendCtx (g d : Ctx) :
    c.FiniteProof (c.append (c.ctx g) (c.ctx d) (c.ctx (g ++ d))) := by
  induction g with
  | nil => exact proveStep (.nilAppend _) .nil
  | cons x g ih => exact proveStep (.consAppend _ _ _ _) (.cons ih .nil)

theorem lookupCtx (g : Ctx) (i : Nat) (a : Expr) (h : g[i]? = some a) :
    c.FiniteProof (c.get (c.ctx g) (c.n i) (c.expr a)) := by
  induction g generalizing i with
  | nil => simp at h
  | cons x g ih =>
    cases i with
    | zero =>
      simp at h
      subst x
      exact proveStep (.head _ _) .nil
    | succ i => exact proveStep (.tailGet _ _ _ _) (.cons (ih i (by simpa using h)) .nil)

def proves (m e : M) (j : Judgment) := c.FiniteProof (c.run m e (c.jud j))
variable {m e : M}

theorem checkArgs (g : Ctx) (xs : List Arg)
    (h : ∀ i : Fin xs.length, c.proves m e (Arg.check g xs[i])) :
    c.FiniteProof (c.checks m e (c.ctx g) (c.args xs)) := by
  induction xs with
  | nil => exact proveStep (.nilCheck _ _ _) .nil
  | cons x xs ih =>
    exact proveStep (.consCheck _ _ _ _ _ _ _ _) (.cons (c.appendCtx x.localCtx g)
      (.cons (h ⟨0,Nat.zero_lt_succ _⟩) (.cons (ih (fun i => h i.succ)) .nil)))

theorem compareArgs (g : Ctx) (xs ys : List Arg) (l : xs.length = ys.length)
    (h : ∀ i : Fin (List.zipWith (Arg.compare g) xs ys).length,
      c.proves m e ((List.zipWith (Arg.compare g) xs ys)[i])) :
    c.FiniteProof (c.comparisons m e (c.ctx g) (c.args xs) (c.args ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact proveStep (.nilCmp _ _ _) .nil
    | cons => simp at l
  | cons x xs ih =>
    cases ys with
    | nil => simp at l
    | cons y ys =>
      exact proveStep (.consCmp _ _ _ _ _ _ _ _ _ _ _ _) (.cons (c.appendCtx x.localCtx g)
        (.cons (h ⟨0,Nat.zero_lt_succ _⟩)
          (.cons (ih ys (Nat.succ.inj l) (fun i => h i.succ)) .nil)))

theorem derivation (R : Rules)
    (mode : c.FiniteProof (c.allowed m)) (good : c.FiniteProof (c.ok e))
    (fm : ∀ h, R.formation h → m = c.full ∨ smallHead h)
    (cm : ∀ h, R.computation h → m = c.full ∨ smallLaw h)
    (extra : ∀ ps j, R.extension ps j → (∀ i : Fin ps.length, c.proves m e ps[i]) →
      c.proves m e j) {j : Judgment} (d : Deriv R j) : c.proves m e j := by
  induction d with
  | empty => exact proveStep (.empty _ _) (.cons mode (.cons good .nil))
  | extend _ _ a b => exact proveStep (.extend _ _ _ _) (.cons a (.cons b .nil))
  | @lookup g i a _ h v =>
    exact proveStep (.lookup _ _ _ _ _ _) (.cons v
      (.cons (c.lookupCtx g i a h) (.cons (c.weaken (i+1) a) .nil)))
  | @form g h xs t a p k _ _ v r =>
    exact proveStep (.formation _ _ _ _ _ _ _) (.cons ((tables c m).1 _ _ _ _ k (fm h p))
      (.cons v (.cons (c.checkArgs g xs r) .nil)))
  | reflexive _ a => exact proveStep (.reflexive _ _ _ _ _) (.cons a .nil)
  | symmetric _ a => exact proveStep (.symmetric _ _ _ _ _ _) (.cons a .nil)
  | transitive _ _ a b => exact proveStep (.transitive _ _ _ _ _ _ _) (.cons a (.cons b .nil))
  | convert _ _ a b => exact proveStep (.convert _ _ _ _ _ _) (.cons a (.cons b .nil))
  | convertEq _ _ a b => exact proveStep (.convertEq _ _ _ _ _ _ _) (.cons a (.cons b .nil))
  | @congr g h xs ys t u a b p k l len _ _ _ _ v r s z =>
    exact proveStep (.congr _ _ _ _ _ _ _ _ _ _)
      (.cons ((tables c m).1 _ _ _ _ k (fm h p)) (.cons ((tables c m).1 _ _ _ _ l (fm h p))
        (.cons v (.cons (c.checkArgs g xs r) (.cons (c.checkArgs g ys s)
          (.cons (c.compareArgs g xs ys len z) .nil))))))
  | @compute g h xs t u a p k _ _ v r =>
    exact proveStep (.compute _ _ _ _ _ _ _ _) (.cons ((tables c m).2 _ _ _ _ _ k (cm h p))
      (.cons v (.cons (c.checkArgs g xs r) .nil)))
  | additional p _ r => exact extra _ _ p r

theorem appendDefs (l r : Env) :
    c.FiniteProof (c.append (c.defs l) (c.defs r) (c.defs (l ++ r))) := by
  induction l with
  | nil => exact proveStep (.nilAppend _) .nil
  | cons x l ih => exact proveStep (.consAppend _ _ _ _) (.cons ih .nil)

theorem lengthDefs (l : Env) : c.FiniteProof (c.sizeOfList (c.defs l) (c.n l.length)) := by
  induction l with
  | nil => exact proveStep .lenZero .nil
  | cons x l ih => exact proveStep (.lenNext _ _ _) (.cons ih .nil)

theorem invokeCode (i : Nat) (xs : List Expr) :
    c.FiniteProof (c.call (c.n i) (c.ctx xs) (c.expr (invoke i xs))) := by
  induction xs with
  | nil => exact proveStep (.callNil _) .nil
  | cons x l ih => exact proveStep (.callCons _ _ _ _) (.cons ih .nil)

theorem specCode (a : Option Expr) (xs : List Expr) :
    c.FiniteProof (c.specialize (c.opt a) (c.ctx xs) (c.opt (a.map fun t => inst t xs))) := by
  cases a with
  | none => exact proveStep (.typeSpec _) .nil
  | some t => exact proveStep (.termSpec _ _ _) (.cons ((substitution c t).2 0 xs) .nil)

theorem actualCode {g d xs ps} (a : Actual g d xs ps)
    (h : ∀ i : Fin ps.length, c.proves c.full e ps[i]) :
    c.FiniteProof (c.typed e (c.ctx g) (c.ctx d) (c.ctx xs)) := by
  induction a with
  | nil => exact proveStep (.typedNil _ _) (.cons (h ⟨0,by simp⟩) .nil)
  | @cons d xs ps a x _ ih =>
    exact proveStep (.typedCons _ _ _ _ _ _ _) (.cons (ih fun i => h i.succ.succ)
      (.cons (h ⟨0,by simp⟩) (.cons ((substitution c a).2 0 xs)
        (.cons (h ⟨1,by simp⟩) .nil))))

theorem parallelCode {g d xs ys ps} (a : Parallel g d xs ys ps)
    (h : ∀ i : Fin ps.length, c.proves c.full e ps[i]) :
    c.FiniteProof (c.same e (c.ctx g) (c.ctx d) (c.ctx xs) (c.ctx ys)) := by
  induction a with
  | nil => exact proveStep (.sameNil _ _) (.cons (h ⟨0,by simp⟩) .nil)
  | @cons d xs ys ps a x y _ ih =>
    exact proveStep (.sameCons _ _ _ _ _ _ _ _ _ _)
      (.cons (ih fun i => h i.succ.succ.succ.succ) (.cons (h ⟨0,by simp⟩)
        (.cons ((substitution c a).2 0 xs) (.cons ((substitution c a).2 0 ys)
          (.cons (h ⟨1,by simp⟩) (.cons (h ⟨2,by simp⟩) (.cons (h ⟨3,by simp⟩) .nil)))))))

theorem extendProof {env : Env} (good : c.FiniteProof (c.ok (c.defs env)))
    {j} (p : Provable (extended env) j) : c.proves c.full (c.defs env) j := by
  obtain ⟨p⟩ := p
  refine c.derivation (extended env) (proveStep .fullMode .nil) good
    (fun _ _ => .inl rfl) (fun _ _ => .inl rfl) ?_ p
  intro ps j a h
  change Extra env ps j at a
  cases a with
  | @useDef l r d g xs ps eq t =>
    subst env
    exact proveStep (.alias _ _ _ _ _ _ _ _ _ _ _)
      (.cons good (.cons (c.appendDefs l (d::r)) (.cons (c.lengthDefs r)
        (.cons (c.actualCode t h) (.cons (c.invokeCode r.length xs)
          (.cons (c.specCode d.classifier xs) .nil))))))
  | @unfoldDef l r d g xs ps eq t =>
    subst env
    exact proveStep (.unfoldAlias _ _ _ _ _ _ _ _ _ _ _ _)
      (.cons good (.cons (c.appendDefs l (d::r)) (.cons (c.lengthDefs r)
        (.cons (c.actualCode t h) (.cons (c.invokeCode r.length xs)
          (.cons (c.specCode d.classifier xs) (.cons ((substitution c d.body).2 0 xs) .nil)))))))
  | @congrDef l r d g xs ys ps eq t =>
    subst env
    exact proveStep (.compareAlias _ _ _ _ _ _ _ _ _ _ _ _ _)
      (.cons good (.cons (c.appendDefs l (d::r)) (.cons (c.lengthDefs r)
        (.cons (c.parallelCode t h) (.cons (c.invokeCode r.length xs)
          (.cons (c.invokeCode r.length ys) (.cons (c.specCode d.classifier xs) .nil)))))))

theorem goodCode {env : Env} (h : Good env) : c.FiniteProof (c.ok (c.defs env)) := by
  induction h with
  | nil => exact proveStep .noDefs .nil
  | cons d _ a b ih => exact proveStep (.addDef _ _ _ _) (.cons ih (.cons (c.extendProof ih a) (.cons (c.extendProof ih b) .nil)))
end Alphabet

theorem adequacy : Expected.adequacy.{u} := by
  intro M _ E Z c
  refine ⟨?_,?_,?_⟩
  · rintro j ⟨p⟩
    exact accept Z (c.derivation base (proveStep .fullMode .nil) (proveStep .noDefs .nil)
      (fun _ _ => .inl rfl) (fun _ _ => .inl rfl) (fun _ _ h => False.elim h) p)
  · rintro j ⟨p⟩
    exact accept Z (c.derivation fragment (proveStep .smallMode .nil) (proveStep .noDefs .nil)
      (fun _ h => .inr h) (fun _ h => .inr h) (fun _ _ h => False.elim h) p)
  · intro e h
    exact ⟨accept Z (c.goodCode h),fun _ p => accept Z (c.extendProof (c.goodCode h) p)⟩
end PC2D1.FND04.TCodes
