import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMAnalyticTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMProjection
import Batteries.Tactic.OpenPrivate

/-! # Analytic predicates as projections of trees (FND05-D03-11)

We work in arbitrary Henkin worlds for ACA₀ and use fullComplete via viaFull.
All quantified strings and indices are model numbers. Definability is required
both for the single family of trees and for the witness graphs. We prove the
arithmetic normal form by induction on formulas in both polarities. -/
namespace PC2D1.FND05.RMAnalyticTree
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMProjection Function RMTrees
open RMLogic.Derivation
open Arithmetic (zero succ add mul)
open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {w : World}
local notation "M" => World.Num w
local notation "R" => Env w

/-- An arithmetic definition on number environments. Set parameters are names
in the world. DefF represents a graph after arbitrary variable renamings. -/
def DefP (P : R → Prop) := ∃ a : Formula, a.IsArithmetic ∧ ∀ r, S w r a ↔ P r
def DefF (f : R → M) := ∀ (σ : Nat → Nat) (i : Nat), DefP (w := w)
  (fun r => r i = f (r ∘ σ))

variable {P Q : Env w → Prop} {f g : Env w → w.Num}
theorem DefP.neg (h : DefP P) : DefP (fun r => ¬ P r) := by
  obtain ⟨a,d,e⟩ := h
  exact ⟨a.neg,d,by simp [sNeg,e]⟩
theorem DefP.imp (h : DefP P) (k : DefP Q) : DefP (fun r => P r → Q r) := by
  obtain ⟨a,d,e⟩ := h
  obtain ⟨b,c,l⟩ := k
  exact ⟨a.imp b,⟨d,c⟩,by simp [sImp,e,l]⟩
theorem DefP.and (h : DefP P) (k : DefP Q) : DefP (fun r => P r ∧ Q r) := by
  simpa using (h.imp k.neg).neg
theorem DefP.or (h : DefP P) (k : DefP Q) : DefP (fun r => P r ∨ Q r) := by
  simpa [imp_iff_not_or] using h.neg.imp k
theorem DefP.iff (h : DefP P) (k : DefP Q) : DefP (fun r => P r ↔ Q r) := by
  simpa only [iff_iff_implies_and_implies] using (h.imp k).and (k.imp h)
theorem DefP.congr (h : DefP P) (e : ∀ r, P r ↔ Q r) : DefP Q :=
  (show P = Q from funext fun r => propext (e r)) ▸ h

def shift (r : R) : R := r ∘ Nat.succ
theorem dex {B : R → M → Prop} (h : DefP (w := w) (fun r => B (shift r) (r 0))) :
    DefP (fun r => ∃ x, B r x) := by
  obtain ⟨a,d,e⟩ := h
  let σ := fun i => v (i-1)
  refine ⟨(Formula.ex 0 a).subst σ id,?_,?_⟩
  · have ar (b : Formula) (db : b.IsArithmetic) (τ : Nat → Tm) :
        (b.subst τ id).IsArithmetic := by
      induction b generalizing τ <;> simp only [Formula.subst,Formula.IsArithmetic] at * <;> aesop
    exact ar _ d _
  intro r
  have z : S w r ((Formula.ex 0 a).subst σ id) ↔ S w (fun i => r (i-1)) (.ex 0 a) :=
    w.alpha (substComp ..)
  rw [z,sEx]
  apply exists_congr
  intro x
  simp only [e,update_self,show shift (update (fun i => r (i-1)) 0 x) = r by funext i; simp [shift]]

theorem dall {B : R → M → Prop} (h : DefP (w := w) (fun r => B (shift r) (r 0))) :
    DefP (fun r => ∀ x, B r x) := by
  simpa using (dex (B := fun r x => ¬ B r x) h.neg).neg

theorem DefF.pre (h : DefF f) (σ : Nat → Nat) : DefF (fun r => f (r ∘ σ)) :=
  fun τ i => h (τ ∘ σ) i
theorem DefF.up (h : DefF f) : DefF (fun r => f (shift r)) := h.pre _
theorem dv (i : Nat) : DefF (w := w) (fun r => r i) :=
  fun σ j => ⟨.equal (v j) (v (σ i)),trivial,by simp [sEq]⟩
theorem bindF {B : R → M → Prop} (h : DefF f)
    (k : DefP (w := w) (fun r => B (shift r) (r 0))) : DefP (fun r => B r (f r)) :=
  (dex (B := fun r x => x = f r ∧ B r x) ((h Nat.succ 0).and k)).congr (by simp)
theorem DefF.eq (h : DefF f) (k : DefF g) : DefP (fun r => f r = g r) :=
  bindF (B := fun r x => x = g r) h (k Nat.succ 0)
theorem DefF.mem (j : Nat) (h : DefF f) : DefP (fun r => belongs w j (f r)) :=
  bindF (B := fun _ x => belongs w j x) h ⟨.mem (v 0) j,trivial,by simp [sMem]⟩
theorem binP {A : M → M → Prop} (h : DefF f) (k : DefF g)
    (p : DefP (w := w) (fun r => A (r 1) (r 0))) : DefP (fun r => A (f r) (g r)) :=
  bindF (B := fun r x => A x (g r)) h (bindF (B := fun r y => A (r 0) y) k.up p)
theorem DefF.lt (h : DefF f) (k : DefF g) : DefP (fun r => f r < g r) :=
  binP (A := (· < ·)) h k ⟨TwoSort.lt (v 1) (v 0),by trivial,by simp [sLt]⟩
theorem DefF.le (h : DefF f) (k : DefF g) : DefP (fun r => f r ≤ g r) :=
  k.lt h |>.neg.congr (by simp)
theorem binF {A : M → M → M} (h : DefF f) (k : DefF g)
    (p : ∀ i, DefP (w := w) (fun r => r (i+2) = A (r 1) (r 0))) :
    DefF (fun r => A (f r) (g r)) := by
  intro σ i
  apply bindF (B := fun r x => r i = A x (g (r ∘ σ))) (h.pre σ)
  exact bindF (B := fun r y => r (i+1) = A (r 0) y) (k.pre σ).up (p i)
theorem DefF.pair (h : DefF f) (k : DefF g) : DefF (fun r => pairN w (f r) (g r)) :=
  binF (A := pairN w) h k fun i => ⟨.equal (v (i+2)) (RM.pair (v 1) (v 0)),trivial,by simp [sEq,ep]⟩
theorem DefF.add (h : DefF f) (k : DefF g) : DefF (fun r => f r + g r) :=
  binF (A := (· + ·)) h k fun i =>
    ⟨.equal (v (i+2)) (Arithmetic.add (v 1) (v 0)),trivial,by simp [sEq,ea]⟩
theorem DefF.mul (h : DefF f) (k : DefF g) : DefF (fun r => f r * g r) :=
  binF (A := (· * ·)) h k fun i =>
    ⟨.equal (v (i+2)) (Arithmetic.mul (v 1) (v 0)),trivial,by
      have e (r : R) (a b) : E w r (Arithmetic.mul a b) = E w r a * E w r b := w.eMul ..
      simp [sEq,e]⟩
abbrev CA (w : World) := Closed w Formula.IsArithmetic
theorem dcst (ca : CA w) (x : M) : DefF (w := w) (fun _ => x) := by
  obtain ⟨j,e⟩ := ca (.equal (v 0) (v 1)) trivial 0 (fun _ => x)
  simp [sEq] at e
  exact fun _ i => ((dv i).mem j).congr fun r => e _
theorem hasOf (ca : CA w) {A : M → Prop}
    (h : DefP (w := w) (fun r => A (r 0))) : Has w A := by
  obtain ⟨a,d,e⟩ := h
  exact moveHas w (ca a d 0 (fun _ => 0)) (by simp [e])



theorem DefF.read {i : Env w → w.Num} (b : DefF f) (d : DefF g) (j : DefF i) :
    DefF (fun r => entry w (f r) (g r) (i r)) := by
  intro σ n
  apply DefP.congr (P := fun r => ∃ q, r n = r n ∧
    f (r ∘ σ) = q * (1 + (i (r ∘ σ) + 1)*g (r ∘ σ)) + r n ∧
    r n < 1 + (i (r ∘ σ) + 1)*g (r ∘ σ))
  · apply dex
    have oneF : DefF (w := w) (fun _ => 1) :=
      fun _ m => ⟨.equal (v m) one,trivial,by simp [sEq]⟩
    have t := oneF.add (((j.pre σ).up.add oneF).mul (d.pre σ).up)
    exact ((dv (n+1)).eq (dv (n+1))).and (((b.pre σ).up.eq
      (((dv 0).mul t).add (dv (n+1)))).and ((dv (n+1)).lt t))
  · intro r
    simp only [← entryIff,World.Rem,World.md,true_and]

local macro "arithD" : tactic => `(tactic|
  repeat' first
    | assumption
    | apply DefP.and
    | apply DefP.or
    | apply DefP.iff
    | apply DefP.neg
    | apply DefP.imp
    | apply dex
    | apply dall
    | apply DefF.mem
    | apply DefF.eq
    | apply DefF.lt
    | apply DefF.le
    | apply DefF.pair
    | apply DefF.read
    | apply DefF.add
    | apply DefF.mul
    | apply dv
    | apply DefF.up
    | apply dcst; assumption)

theorem indCA (ca : CA w) {A : M → Prop} (d : DefP (w := w) (fun r => A (r 0)))
    (b : A 0) (s : ∀ i, A i → A (i+1)) : ∀ n, A n := by
  obtain ⟨j,h⟩ := hasOf ca (A := A) d
  exact inductionS w (fun _ => 0) 0 (.mem (v 0) j) (sd (.mem ..)) A (by simp [sMem,h]) b s

theorem leastCA (ca : CA w) {A : M → Prop} (d : DefP (w := w) (fun r => A (r 0)))
    (h : ∃ n, A n) : ∃ n, A n ∧ ∀ i, A i → n ≤ i := by
  obtain ⟨j,e⟩ := hasOf ca (A := A) d
  by_contra bad
  have all : ∀ n, ∀ i, i < n → ¬ A i := by
    apply indCA ca (A := fun n => ∀ i, i < n → ¬ A i)
    · simp only [← e]
      arithD
    · exact fun i l => ((w.nn i).not_gt l).elim
    intro n ih i l hi
    rcases below w l with a|rfl
    · exact ih i a hi
    exact bad ⟨i,hi,fun z hz => le_of_not_gt fun g => ih z g hz⟩
  obtain ⟨i,hi⟩ := h
  exact all (i+1) i ((w.discrete ..).mp le_rfl) hi

def Agree (l b d u t : M) := ∀ i, i < l → entry w b d i = entry w u t i
def code (l b d : M) := pairN w l (pairN w b d)
def Canon (l b d : M) := ∀ u t, Agree l b d u t → code l b d ≤ code l u t

theorem canonExists (ca : CA w) (l b d : M) : ∃ u t, Canon l u t ∧ Agree l b d u t := by
  let A := fun n => ∃ u t, n = code l u t ∧ Agree l b d u t
  have da : DefP (w := w) (fun r => A (r 0)) := by
    unfold A code Agree
    arithD
  obtain ⟨_,⟨u,t,rfl,a⟩,k⟩ := leastCA ca (A := A) da ⟨_,b,d,rfl,fun _ _ => rfl⟩
  exact ⟨u,t,fun y z g => k _ ⟨y,z,rfl,fun i h => (a i h).trans (g i h)⟩,a⟩


def DE (e : R → R) := ∀ j, DefF (w := w) (fun r => e r j)
def Uniform (f : R → M → M) := ∀ (e : R → R), DE e → ∀ i, DefF i →
  DefF (w := w) (fun r => f (e r) (i r))
theorem DE.pre {e : Env w → Env w} (h : DE e) (σ : Nat → Nat) :
    DE (w := w) (fun r => e (r ∘ σ)) := fun i => (h i).pre σ
theorem DE.up {e : Env w → Env w} (h : DE e) :
    DE (w := w) (fun r => e (shift r)) := h.pre _
theorem DE.update {e : Env w → Env w} (h : DE e) (j : Nat) (k : DefF f) :
    DE (fun r => Function.update (e r) j (f r)) := by
  intro i
  by_cases a : i = j
  · simpa [a] using k
  · simpa [a] using h i

open Classical in
def pack (a : M → M → M) (z : M) : M :=
  if h : ∃ p : M × M, z = pairN w p.1 p.2 then a h.choose.1 h.choose.2 else 0
theorem packAt (a : M → M → M) (x y : M) : pack a (pairN w x y) = a x y := by
  have h : ∃ p : M × M, pairN w x y = pairN w p.1 p.2 := ⟨(x,y),rfl⟩
  rw [pack,dite_eq_left h]
  obtain ⟨e,k⟩ := pInj w h.choose_spec
  exact congrArg₂ a e.symm k.symm
theorem packD (ca : CA w) {a : R → M → M → M}
    (h : ∀ (σ : Nat → Nat) (x y : R → M), DefF x → DefF y →
      DefF (w := w) (fun r => a (r ∘ σ) (x r) (y r))) (k : DefF f) :
    DefF (fun r => pack (a r) (f r)) := by
  intro σ i
  refine DefP.congr (P := fun r =>
    (∃ x y, f (r ∘ σ) = pairN w x y ∧ r i = a (r ∘ σ) x y) ∨
    ((¬ ∃ x y, f (r ∘ σ) = pairN w x y) ∧ r i = 0)) ?_ ?_
  · apply DefP.or
    · apply dex
      apply dex
      exact (((k.pre σ).up.up).eq ((dv 1).pair (dv 0))).and
        ((dv (i+2)).eq (h (fun n => σ n + 2) _ _ (dv 1) (dv 0)))
    · have := k.pre σ
      arithD
      exact this.up.up
  intro r
  dsimp only
  by_cases e : ∃ x y, f (r ∘ σ) = pairN w x y
  · obtain ⟨x,y,b⟩ := e
    rw [b,packAt]
    constructor
    · rintro (⟨u,t,l,m⟩|⟨l,_⟩)
      · obtain ⟨rfl,rfl⟩ := pInj w l
        exact m
      exact (l ⟨x,y,rfl⟩).elim
    exact fun m => .inl ⟨x,y,rfl,m⟩
  · have t : ¬ ∃ p : M × M, f (r ∘ σ) = pairN w p.1 p.2 :=
      fun ⟨p,g⟩ => e ⟨_,_,g⟩
    rw [pack,dite_eq_right t]
    exact ⟨fun l => l.elim (fun ⟨_,_,b,_⟩ => (e ⟨_,_,b⟩).elim) And.right,
      fun l => .inr ⟨e,l⟩⟩

def Least (A : M → Prop) (x : M) := (A x ∧ ∀ y, A y → x ≤ y) ∨ ((¬ ∃ y, A y) ∧ x = 0)
/-- Choose the least successful move, with default zero. The graph remains
arithmetic under any definable change of the preceding number environment. -/
theorem skolem (ca : CA w) {A : R → M → Prop}
    (d : ∀ e, DE e → ∀ i, DefF i → DefP (w := w) (fun r => A (e r) (i r))) :
    ∃ u : R → M, (∀ e, DE e → DefF (w := w) (fun r => u (e r))) ∧
      ∀ r, Least (A r) (u r) := by
  have ex (r : R) : ∃ x, Least (A r) x := by
    by_cases h : ∃ x, A r x
    · obtain ⟨x,k⟩ := leastCA ca (A := A r) (d (fun _ => r) (fun _ => dcst ca _) _ (dv 0)) h
      exact ⟨x,.inl k⟩
    exact ⟨0,.inr ⟨h,rfl⟩⟩
  choose u hu using ex
  refine ⟨u,?_,hu⟩
  intro e he σ i
  refine DefP.congr (P := fun r => Least (A (e (r ∘ σ))) (r i)) ?_ ?_
  · have t := he.pre σ
    exact ((d _ t _ (dv i)).and (dall (B := fun r y => A (e (r ∘ σ)) y → r i ≤ y)
      ((d _ t.up _ (dv 0)).imp ((dv (i+1)).le (dv 0))))).or
      ((dex (B := fun r y => A (e (r ∘ σ)) y) (d _ t.up _ (dv 0))).neg.and
        ((dv i).eq (dcst ca 0)))
  intro r
  constructor
  · intro a
    rcases a with ⟨p,l⟩|⟨p,l⟩ <;> rcases hu (e (r ∘ σ)) with ⟨q,k⟩|⟨q,k⟩
    · exact le_antisymm (l _ q) (k _ p)
    · exact (q ⟨_,p⟩).elim
    · exact (p ⟨_,q⟩).elim
    exact l.trans k.symm
  · intro a
    rw [a]
    exact hu _


abbrev Obs (w : World) := w.Num → w.Num → Prop
def DR (H : R → Obs w) := ∀ (σ : Nat → Nat) (x y : R → M), DefF x → DefF y →
  DefP (w := w) (fun r => H (r ∘ σ) (x r) (y r))
theorem DR.pre {H : Env w → Obs w} (h : DR H) (σ : Nat → Nat) :
    DR (w := w) (fun r => H (r ∘ σ)) := fun τ => h (τ ∘ σ)
def Ev (p : M → Prop) := ∃ n, ∀ i, n ≤ i → p i
theorem Ev.map {p q : w.Num → Prop} (h : Ev p) (k : ∀ i, p i → q i) : Ev q := by
  obtain ⟨n,a⟩ := h
  exact ⟨n,fun i b => k i (a i b)⟩
theorem Ev.both {p q : w.Num → Prop} (h : Ev p) (k : Ev q) : Ev (fun i => p i ∧ q i) := by
  obtain ⟨n,a⟩ := h
  obtain ⟨m,b⟩ := k
  exact ⟨max n m,fun i l => ⟨a i (le_trans (le_max_left ..) l),b i (le_trans (le_max_right ..) l)⟩⟩
def Gr (f : M → M) : Obs w := fun i x => x = f i
open Classical in
def bit (w : World) (j : Nat) (x : w.Num) : w.Num := if belongs w j x then 1 else 0
def bits (w : World) (τ : Nat → Nat) := fun i => Gr (bit w (τ i))
def Lim (H : M → Obs w) (G : Obs w) := ∀ i x, G i x → Ev (fun n => H n i x)
def Sub (H G : Obs w) := ∀ i x, H i x → G i x

abbrev Pred (w : World) := (Nat → Nat) → Env w → Prop
/-- An open failure test for an arithmetic matrix. The two kinds of observations
are set bits and number moves. A missing observation never forces an answer.
Monotonicity makes failures persistent. The fail field gives eventual detection
when every true observation becomes permanently available. The witness field
uses a uniform arithmetic function of the number environment, so universal
moves can be handled without an internal countable choice principle. -/
structure Cert (A : Pred w) where
  bad : R → (Nat → Obs w) → Obs w → Prop
  ar : ∀ τ e, DE e → DefP (w := w) (fun r => A τ (e r))
  test : ∀ e, DE e → ∀ (X : R → Nat → Obs w), (∀ j, DR (fun r => X r j)) →
    ∀ H, DR H → DefP (w := w) (fun r => bad (e r) (X r) (H r))
  mono : ∀ r X Y H K, (∀ j, Sub (X j) (Y j)) → Sub H K → bad r X H → bad r Y K
  witness : ∀ τ, ∃ f, Uniform f ∧ ∀ r, A τ r → ¬ bad r (bits w τ) (Gr (f r))
  fail : ∀ τ r (f : M → M) (X : M → Nat → Obs w) H,
    (∀ j, Lim (fun n => X n j) (bits w τ j)) → Lim H (Gr f) →
    ¬ A τ r → Ev (fun n => bad r (X n) (H n))

variable {A B : Pred w}
def branch (H : Obs w) (x : M) : Obs w := fun y => H (pairN w x y)
theorem DR.branch {H : Env w → Obs w} (h : DR H) (k : DefF f) :
    DR (fun r => RMAnalyticTree.branch (H r) (f r)) :=
  fun σ _ _ a b => h σ _ _ ((k.pre σ).pair a) b

def Cert.all (ca : CA w) (i : Nat) (c : Cert A) :
    Cert (w := w) (fun τ r => ∀ x, A τ (update r i x)) where
  bad r X H := ∃ x, c.bad (update r i x) X (branch H x)
  ar τ e h := dall (B := fun r x => A τ (update (e r) i x)) (c.ar τ _ (h.up.update i (dv 0)))
  test := by
    intro e he X hx H hh
    apply dex
    exact c.test _ (he.up.update i (dv 0)) (fun r => X (shift r))
      (fun j => (hx j).pre Nat.succ) _ ((hh.pre Nat.succ).branch (dv 0))
  mono := by
    rintro r X Y H K a b ⟨x,l⟩
    exact ⟨x,c.mono _ _ _ _ _ a (fun _ => b _) l⟩
  witness := by
    intro τ
    obtain ⟨u,hu,k⟩ := c.witness τ
    refine ⟨fun r => pack (fun x => u (update r i x)),?_,?_⟩
    · intro e he j hj
      exact packD ca (a := fun r x => u (update (e r) i x))
        (fun σ x y p q => hu _ ((he.pre σ).update i p) y q) hj
    rintro r t ⟨x,l⟩
    apply k _ (t x)
    exact c.mono _ _ _ _ _ (fun _ _ _ q => q) (by intro y z; simp [branch,Gr,packAt]) l
  fail := by
    intro τ r f X H a b h
    obtain ⟨x,hx⟩ := not_forall.mp h
    exact (c.fail τ _ (fun y => f (pairN w x y)) X (fun n => branch (H n) x)
      a (fun _ _ l => b _ _ l) hx).map fun _ l => ⟨x,l⟩


theorem pn (x y : M) : pairN w x y ≠ 0 :=
  ne_of_gt ((w.discrete ..).mp (by rw [zero_add]; exact le_add_of_nonneg_left (w.nn _)))

/-- Slot zero tells us the move. Only after seeing it do we inspect the
corresponding branch of the suffix test. -/
def Cert.ex (ca : CA w) (i : Nat) (c : Cert A) :
    Cert (w := w) (fun τ r => ∃ x, A τ (update r i x)) where
  bad r X H := ∃ x, H 0 x ∧ c.bad (update r i x) X (branch H x)
  ar τ e h := dex (B := fun r x => A τ (update (e r) i x)) (c.ar τ _ (h.up.update i (dv 0)))
  test := by
    intro e he X hx H hh
    apply dex
    apply DefP.and
    · exact hh Nat.succ _ _ (dcst ca 0) (dv 0)
    exact c.test _ (he.up.update i (dv 0)) (fun r => X (shift r))
      (fun j => (hx j).pre Nat.succ) _ ((hh.pre Nat.succ).branch (dv 0))
  mono := by
    rintro r X Y H K a b ⟨x,l,m⟩
    exact ⟨x,b _ _ l,c.mono _ _ _ _ _ a (fun _ => b _) m⟩
  witness := by
    intro τ
    obtain ⟨u,hu,k⟩ := c.witness τ
    obtain ⟨t,ht,g⟩ := skolem ca (A := fun r x => A τ (update r i x))
      (fun e h _ l => c.ar τ _ (h.update i l))
    let p := fun r => pack (fun x => u (update r i x))
    refine ⟨fun r => update (p r) 0 (t r),?_,?_⟩
    · intro e he j hj
      have d := packD ca (a := fun r x => u (update (e r) i x))
        (fun σ x y a b => hu _ ((he.pre σ).update i a) y b) hj
      intro σ n
      have z := hj.pre σ
      have v := (ht _ he).pre σ
      exact DefP.congr ((((z.eq (dcst ca 0)).and ((dv n).eq v))).or
        ((z.eq (dcst ca 0)).neg.and (d σ n))) (by
          intro r
          by_cases b : j (r ∘ σ) = 0 <;> simp [b,p])
    rintro r h ⟨x,l,m⟩
    simp only [Gr,update_self] at l
    subst x
    have a := (g r).elim And.left (fun z => (z.1 h).elim)
    exact k _ a (c.mono _ _ _ _ _ (fun _ _ _ q => q)
      (by intro y z; simp [branch,Gr,p,pn,packAt]) m)
  fail := by
    intro τ r f X H a b h
    have l := c.fail τ (update r i (f 0)) (fun y => f (pairN w (f 0) y)) X
      (fun n => branch (H n) (f 0)) a (fun _ _ t => b _ _ t) (fun e => h ⟨_,e⟩)
    exact ((b 0 _ rfl).both l).map fun _ t => ⟨_,t⟩

open Classical in
def splitF (u v : M → M) (x : M) := if x = 0 then u else v

def Cert.combine (ca : CA w) (b : Bool) (c : Cert A) (d : Cert B) :
    Cert (w := w) (fun τ r => if b then A τ r ∧ B τ r else A τ r ∨ B τ r) where
  bad r X H := if b then c.bad r X (branch H 0) ∨ d.bad r X (branch H 1)
    else c.bad r X (branch H 0) ∧ d.bad r X (branch H 1)
  ar := by
    intro τ e he
    cases b
    · exact (c.ar τ e he).or (d.ar τ e he)
    exact (c.ar τ e he).and (d.ar τ e he)
  test := by
    intro e he X hx H hh
    have p := c.test _ he _ hx _ (hh.branch (dcst ca 0))
    have q := d.test _ he _ hx _ (hh.branch (dcst ca 1))
    cases b
    · exact p.and q
    exact p.or q
  mono := by
    intro r X Y H K a l
    have p := c.mono r X Y (branch H 0) (branch K 0) a (fun _ => l _)
    have q := d.mono r X Y (branch H 1) (branch K 1) a (fun _ => l _)
    cases b
    · exact And.imp p q
    exact Or.imp p q
  witness := by
    intro τ
    obtain ⟨u,hu,k⟩ := c.witness τ
    obtain ⟨v,hv,g⟩ := d.witness τ
    refine ⟨fun r => pack (splitF (u r) (v r)),?_,?_⟩
    · intro e he j hj
      apply packD ca (a := fun r => splitF (u (e r)) (v (e r))) _ hj
      intro σ x y a l ρ n
      have z := (a.pre ρ).eq (dcst ca 0)
      exact DefP.congr ((z.and (hu _ (he.pre σ) y l ρ n)).or
        (z.neg.and (hv _ (he.pre σ) y l ρ n))) (by
          intro r
          by_cases h : x (r ∘ ρ) = 0 <;> simp [splitF,h])
    intro r
    have t (x : M) : branch (Gr (pack (splitF (u r) (v r)))) x =
        Gr (splitF (u r) (v r) x) := by funext i y; simp [branch,Gr,packAt]
    cases b <;> simp only [t,splitF,one_ne_zero,ite_false,ite_true,Bool.false_eq_true] <;>
      specialize k r <;> specialize g r <;> tauto
  fail := by
    intro τ r f X H a l
    have p := c.fail τ r (fun y => f (pairN w 0 y)) X (fun n => branch (H n) 0) a
      (fun _ _ h => l _ _ h)
    have q := d.fail τ r (fun y => f (pairN w 1 y)) X (fun n => branch (H n) 1) a
      (fun _ _ h => l _ _ h)
    cases b
    · exact fun h => (p fun e => h (.inl e)).both (q fun e => h (.inr e))
    intro h
    by_cases z : A τ r
    · exact (q fun e => h ⟨z,e⟩).map fun _ => Or.inr
    exact (p z).map fun _ => Or.inl


def Sat (w : World) (a : Formula) : Pred w := fun τ r => S w r (a.subst v τ)

theorem satAll (a : Formula) (i : Nat) (τ : Nat → Nat) (r : R) :
    Sat w (.all i a) τ r ↔ ∀ x, Sat w a τ (update r i x) := by
  have fix : Formula.binder i ((a.fv.erase i).biUnion fun j => (v j).varFinset) = i := by
    simp [Formula.binder,v,FirstOrder.Language.Term.varFinset]
  unfold Sat
  rw [Formula.subst,fix,show update v i (FirstOrder.Language.Term.var i) = v from update_eq_self i v,sAll]

variable (W : Full ACA0)
theorem satSet (a : Formula) (i : Nat) (τ : Nat → Nat) (r : Env W.toWorld) :
    Sat W.toWorld (.exSet i a) τ r ↔ ∃ j, Sat W.toWorld a (update τ i j) r := by
  let k := Formula.binder i ((a.fs.erase i).image τ)
  have freshK (z) (hz : z ∈ a.fs) (h : z ≠ i) : τ z ≠ k := by
    have t : τ z ∈ (a.fs.erase i).image τ := Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨h,hz⟩,rfl⟩
    unfold k Formula.binder
    split
    · exact (freshGt _ _ t).ne
    · exact fun e => by subst_vars; grind
  change S _ _ (.exSet k (a.subst v (update τ i k))) ↔ _
  rw [sExistsSet]
  apply exists_congr
  intro j
  have eq : ((a.subst v (update τ i k)).instSet k j).Alpha (a.subst v (update τ i j)) := by
    refine Eq.trans (substComp ..) (substCongr _ _ _ _ _ _ rfl (by intros; rfl) ?_)
    intro z hz
    by_cases e : z = i <;> simp [e]
    exact update_of_ne (freshK z hz e) _ _
  exact W.alpha (substCongr _ _ _ _ _ _ eq (by intros; rfl) (by intros; rfl))

theorem setExt (w : World) (i j : Nat) :
    w.holds (.setEq i j) ↔ ∀ x, belongs w i x ↔ belongs w j x := by
  constructor
  · intro e x
    have sym : w.holds (.setEq j i) :=
      w.elim₂ ⟨.replaceSet (i+1) (.setEq (i+1) i) i j _ _ (by simp [Formula.Alpha,Formula.instSet,Formula.subst]) (by simp [Formula.Alpha,Formula.instSet,Formula.subst])⟩ e (w.sound ⟨.reflSet i⟩)
    have sub (a b) (h : w.holds (.setEq a b)) : belongs w a x → belongs w b x := by
      apply w.elim₂ _ h
      exact ⟨.replaceSet 0 (.mem (rep w x) 0) a b _ _
        (by simp [Formula.instSet,Formula.subst,Formula.Alpha,tid])
        (by simp [Formula.instSet,Formula.subst,Formula.Alpha,tid])⟩
    exact ⟨sub _ _ e,sub _ _ sym⟩
  intro h
  let τ := update (update id 0 i) 1 j
  have d : Derives RCA0 (.imp (.all 0 (.iff (.mem (v 0) 0) (.mem (v 0) 1))) (.setEq 0 1)) :=
    RMLogic.specializeClosure ⟨.premise extensionality (.inl (.inl (.inr rfl)))⟩
  have t := sound w (fun _ => 0) (RMLogic.parameters v τ d)
  apply (sImp ..).mp t
  change Sat w (.all 0 _) τ _
  rw [satAll]
  simpa [Sat,show (v 0).subst v = v 0 from rfl,Formula.iff,Formula.conj,Formula.subst,sNeg,sImp,sMem,τ,iff_iff_implies_and_implies] using h

theorem termD (ca : CA w) {e : R → R} (he : DE e) (t : Tm) :
    DefF (fun r => E w (e r) t) := by
  induction t with
  | var i => simpa only [v,ev] using (show DefF (fun r => E w (e r) (v i)) by simpa using he i)
  | @func n op args ih =>
    cases op with
    | zero =>
      rw [show args = Fin.elim0 from funext fun i => Fin.elim0 i]
      change DefF (fun r => E w (e r) zero)
      simp only [ez]
      exact dcst ca _
    | succ =>
      rw [show args = fun _ => args 0 from funext fun i => congrArg args (Subsingleton.elim _ _)]
      change DefF (fun r => E w (e r) (succ (args 0)))
      simp only [es]
      exact (ih 0).add (dcst ca _)
    | add | mul =>
      have a : args = fun i => if i.val = 0 then args 0 else args 1 := by
        funext i
        split
        · exact congrArg args (Fin.ext (by simp; omega))
        · exact congrArg args (Fin.ext (by simp; omega))
      rw [a]
      first
      | change DefF (fun r => E w (e r) (add (args 0) (args 1)))
        simp only [ea]
        exact (ih 0).add (ih 1)
      | change DefF (fun r => E w (e r) (mul (args 0) (args 1)))
        have em (r : R) (s t) : E w r (mul s t) = E w r s * E w r t := w.eMul ..
        simp only [em]
        exact (ih 0).mul (ih 1)


theorem bitD (ca : CA w) (j : Nat) (h : DefF f) : DefF (fun r => bit w j (f r)) := by
  intro σ i
  have e := (h.pre σ).mem j
  exact DefP.congr ((e.and ((dv i).eq (dcst ca 1))).or
    (e.neg.and ((dv i).eq (dcst ca 0)))) (by
      intro r
      by_cases t : belongs w j (f (r ∘ σ)) <;> simp [bit,t])

theorem baseCert (ca : CA w) (a : R → Prop)
    (d : ∀ e, DE e → DefP (w := w) (fun r => a (e r))) :
    Nonempty (Cert (w := w) (fun _ r => a r)) :=
  ⟨{ bad := fun r _ _ => ¬ a r
     ar := fun _ => d
     test := fun e h _ _ _ _ => (d e h).neg
     mono := fun _ _ _ _ _ _ _ => id
     witness := fun _ => ⟨fun _ _ => 0,fun _ _ _ _ => dcst ca _,fun _ h k => k h⟩
     fail := fun _ _ _ _ _ _ _ h => ⟨0,fun _ _ => h⟩ }⟩

theorem memCert (ca : CA w) (t : Tm) (j : Nat) (b : M) :
    Nonempty (Cert (w := w) (fun τ r => bit w (τ j) (E w r t) = b)) :=
  ⟨{ bad := fun r X _ => ∃ z, X j (E w r t) z ∧ z ≠ b
     ar := fun _ _ h => (bitD ca _ (termD ca h t)).eq (dcst ca b)
     test := by
       intro e h X hx H hh
       apply dex
       exact (hx j Nat.succ _ _ (termD ca h.up t) (dv 0)).and (((dv 0).eq (dcst ca b)).neg)
     mono := by
       rintro _ _ _ _ _ h _ ⟨z,k,v⟩
       exact ⟨z,h _ _ _ k,v⟩
     witness := by
       intro τ
       refine ⟨fun _ _ => 0,fun _ _ _ _ => dcst ca _,?_⟩
       rintro r h ⟨z,k,v⟩
       exact v (Eq.trans k h)
     fail := fun _ r _ _ _ a _ h =>
       (a j (E w r t) _ rfl).map fun _ k => ⟨_,k,h⟩ }⟩

def Both (A : Pred w) := Nonempty (Cert A) ∧ Nonempty (Cert (w := w) (fun τ r => ¬ A τ r))
theorem Both.of (h : Both A) (e : ∀ τ r, A τ r ↔ B τ r) : Both B :=
  (show A = B from funext fun τ => funext fun r => propext (e τ r)) ▸ h
theorem Both.neg (h : Both A) : Both (w := w) (fun τ r => ¬ A τ r) :=
  ⟨h.2,by simpa using h.1⟩
theorem Both.imp (ca : CA w) (h : Both A) (k : Both B) :
    Both (w := w) (fun τ r => A τ r → B τ r) := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := h
  obtain ⟨⟨c⟩,⟨d⟩⟩ := k
  constructor
  · simpa [imp_iff_not_or] using (show Nonempty _ from ⟨Cert.combine ca false b c⟩)
  · simpa using (show Nonempty _ from ⟨Cert.combine ca true a d⟩)
theorem Both.all (ca : CA w) (i : Nat) (h : Both A) :
    Both (w := w) (fun τ r => ∀ x, A τ (update r i x)) := by
  obtain ⟨⟨a⟩,⟨b⟩⟩ := h
  exact ⟨⟨a.all ca i⟩,by simpa using (show Nonempty _ from ⟨b.ex ca i⟩)⟩
theorem bothMem (ca : CA w) (t : Tm) (j : Nat) :
    Both (w := w) (fun τ r => belongs w (τ j) (E w r t)) := by
  constructor
  · simpa [bit] using memCert ca t j 1
  · simpa [bit] using memCert ca t j 0

theorem certify (ca : CA w) (a : Formula) (d : a.IsArithmetic) : Both (Sat w a) := by
  induction a with
  | equal t u =>
    have h : Both (w := w) (fun _ r => E w r t = E w r u) :=
      ⟨baseCert ca _ (fun _ k => (termD ca k t).eq (termD ca k u)),
       baseCert ca _ (fun _ k => ((termD ca k t).eq (termD ca k u)).neg)⟩
    exact h.of (by simp [Sat,Formula.subst,show ∀ t : Tm, t.subst v = t from fun _ => tid _,sEq])
  | mem t j =>
    exact (bothMem ca t j).of (by simp [Sat,Formula.subst,show t.subst v = t from tid _,sMem])
  | setEq i j =>
    have p := bothMem ca (v 0) i
    have q := bothMem ca (v 0) j
    have b := (Both.imp ca (Both.imp ca p q) (Both.imp ca q p).neg).neg
    apply (Both.all ca 0 b).of
    intro τ r
    change _ ↔ w.holds (.setEq (τ i) (τ j))
    simp [setExt,iff_iff_implies_and_implies]
  | neg a ih => exact (ih d).neg.of (by simp [Sat,Formula.subst,sNeg])
  | imp a b h k => exact (Both.imp ca (h d.1) (k d.2)).of (by simp [Sat,Formula.subst,sImp])
  | all i a ih => exact (Both.all ca i (ih d)).of fun _ _ => (satAll ..).symm
  | allSet => contradiction


def Internal (f : M → M) := ∀ i : R → M, DefF i → DefF (fun r => f (i r))
theorem Internal.branch {u : w.Num → w.Num} (h : Internal u) (ca : CA w) (x : M) :
    Internal (fun y => u (pairN w x y)) := fun _ k => h _ ((dcst ca x).pair k)
theorem Gr.branch (u : M → M) (x : M) :
    branch (Gr u) x = Gr (fun y => u (pairN w x y)) := rfl

/-- After adding set quantifiers we only require a separate internal
witness for each true instance. The test itself remains uniform. -/
structure Search (A : Pred w) where
  bad : R → (Nat → Obs w) → Obs w → Prop
  test : ∀ e, DE e → ∀ (X : R → Nat → Obs w), (∀ j, DR (fun r => X r j)) →
    ∀ H, DR H → DefP (w := w) (fun r => bad (e r) (X r) (H r))
  mono : ∀ r X Y H K, (∀ j, Sub (X j) (Y j)) → Sub H K → bad r X H → bad r Y K
  witness : ∀ τ r, A τ r → ∃ f, Internal f ∧ ¬ bad r (bits w τ) (Gr f)
  fail : ∀ τ r (f : M → M) (X : M → Nat → Obs w) H, Internal f →
    (∀ j, Lim (fun n => X n j) (bits w τ j)) → Lim H (Gr f) →
    ¬ A τ r → Ev (fun n => bad r (X n) (H n))

def Cert.search (ca : CA w) (c : Cert A) : Search A where
  bad := c.bad
  test := c.test
  mono := c.mono
  witness := by
    intro τ r h
    obtain ⟨u,d,e⟩ := c.witness τ
    exact ⟨u r,d (fun _ => r) (fun _ => dcst ca _),e _ h⟩
  fail := fun τ r f X H _ => c.fail τ r f X H

theorem bitsUpdate (w : World) (τ : Nat → Nat) (i j : Nat) :
    bits w (update τ i j) = update (bits w τ) i (Gr (bit w j)) := by
  funext k
  by_cases h : k = i <;> simp [h,bits]

/-- Branch zero contains the set bits and branch one contains the remaining
package. In the reverse direction comprehension recovers the set from its bits. -/
def Search.set {a : Formula} (i : Nat) (c : Search (Sat W.toWorld a)) : Search (Sat W.toWorld (.exSet i a)) where
  bad r X H := (∃ y z, branch H 0 y z ∧ z ≠ 0 ∧ z ≠ 1) ∨
    c.bad r (update X i (branch H 0)) (branch H 1)
  test := by
    have ca : CA W.toWorld := ofScheme W Set.subset_union_right
    intro e he X hx H hh
    have b := hh.branch (dcst ca 0)
    apply DefP.or
    · apply dex
      apply dex
      exact (b (fun n => n+2) _ _ (dv 1) (dv 0)).and
        (((dv 0).eq (dcst ca 0)).neg.and ((dv 0).eq (dcst ca 1)).neg)
    apply c.test _ he _ _ _ (hh.branch (dcst ca 1))
    intro j
    by_cases t : j = i
    · simpa [t] using b
    simpa [t] using hx j
  mono := by
    intro r X Y H K h k
    apply Or.imp
    · rintro ⟨y,z,p,l⟩
      exact ⟨y,z,k _ _ p,l⟩
    apply c.mono _ _ _ _ _ _ (fun _ => k _)
    intro j
    by_cases t : j = i
    · simp only [t,update_self]
      exact fun _ => k _
    simpa [t] using h j
  witness := by
    have ca : CA W.toWorld := ofScheme W Set.subset_union_right
    intro τ r l
    obtain ⟨j,h⟩ := (satSet W _ _ _ _).mp l
    obtain ⟨u,du,k⟩ := c.witness _ _ h
    rw [bitsUpdate] at k
    let v := bit W.toWorld j
    let f := pack (splitF v u)
    have e (x) : branch (Gr f) x = Gr (splitF v u x) := by
      funext y z
      simp [branch,Gr,f,packAt]
    refine ⟨f,?_,?_⟩
    · intro g dg
      apply packD ca (a := fun _ => splitF v u) _ dg
      intro σ x y a b ρ n
      have z := (a.pre ρ).eq (dcst ca 0)
      exact DefP.congr ((z.and (bitD ca j b ρ n)).or (z.neg.and (du y b ρ n))) (by
        intro r
        by_cases h : x (r ∘ ρ) = 0 <;> simp [splitF,h,v])
    simp only [e,splitF,one_ne_zero,ite_false,ite_true]
    rintro (⟨y,z,p,q,t⟩|m)
    · change z = bit _ _ _ at p
      unfold bit at p
      split at p
      · exact t p
      exact q p
    exact k m
  fail := by
    have ca : CA W.toWorld := ofScheme W Set.subset_union_right
    intro τ r f X H df hx hh l
    let v := fun y => f (pairN W.toWorld 0 y)
    by_cases inv : ∃ y, v y ≠ 0 ∧ v y ≠ 1
    · obtain ⟨y,p⟩ := inv
      exact (hh (pairN _ 0 y) _ rfl).map fun _ e => .inl ⟨y,_,e,p⟩
    obtain ⟨j,b⟩ := hasOf ca (A := fun y => v y = 1)
      ((df.branch ca 0 _ (dv 0)).eq (dcst ca 1))
    have ev : bit W.toWorld j = v := by
      funext y
      unfold bit
      rw [b]
      split
      · exact Eq.symm (by assumption)
      exact Eq.symm (by by_contra p; exact inv ⟨y,p,by assumption⟩)
    have lim : ∀ k, Lim (fun n => update (X n) i (branch (H n) 0) k)
        (bits W.toWorld (update τ i j) k) := by
      rw [bitsUpdate,ev]
      intro k
      by_cases e : k = i
      · simp only [e,update_self]
        exact fun y z t => hh (pairN _ 0 y) z t
      simpa [e] using hx k
    exact (c.fail _ r _ (fun n => update (X n) i (branch (H n) 0))
      (fun n => branch (H n) 1) (df.branch ca 1) lim
      (fun y z t => hh (pairN _ 1 y) z t)
      (fun t => l ((satSet W _ _ _ _).mpr ⟨j,t⟩))).map fun _ => Or.inr

theorem searchExists (a : Formula) (h : Analytic a) : Nonempty (Search (Sat W.toWorld a)) := by
  obtain ⟨us,b,d,rfl⟩ := h
  induction us with
  | nil =>
    have ca : CA W.toWorld := ofScheme W Set.subset_union_right
    exact ⟨(certify ca b d).1.some.search ca⟩
  | cons i _ ih => exact ⟨ih.some.set W i⟩


open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
theorem satFixed {a : Formula} {τ : Nat → Nat} (r : R)
    (h : ∀ i ∈ a.fs, τ i = i) : Sat w a τ r ↔ S w r a := by
  have eq := substCongr a a v v τ id rfl (by intros; rfl) h
  rw [show v = (FirstOrder.Language.Term.var : Nat → Tm) from rfl,unchanged] at eq
  exact w.alpha (substCongr _ _ _ _ _ _ eq (by intros; rfl) (by intros; rfl))

section
variable (r : Env w) (τ : Nat → Nat)
theorem satAnd (a b : Formula) : Sat w (.conj a b) τ r ↔ Sat w a τ r ∧ Sat w b τ r := sAnd ..
theorem satImp (a b : Formula) : Sat w (.imp a b) τ r ↔ (Sat w a τ r → Sat w b τ r) := sImp ..
theorem satIff (a b : Formula) : Sat w (.iff a b) τ r ↔ (Sat w a τ r ↔ Sat w b τ r) := sIff ..
theorem satEx (i : Nat) (a : Formula) : Sat w (.ex i a) τ r ↔ ∃ x, Sat w a τ (update r i x) := by
  have n (b : Formula) (s : R) : Sat w b.neg τ s ↔ ¬ Sat w b τ s := sNeg ..
  simp [Formula.ex,n,satAll]
theorem satMem (i : Nat) (t : Tm) : Sat w (.mem t i) τ r ↔ belongs w (τ i) (E w r t) := by
  simp [Sat,Formula.subst,show t.subst v = t from tid _,sMem]
theorem satEq (s t : Tm) : Sat w (.equal s t) τ r ↔ E w r s = E w r t := by
  simp [Sat,Formula.subst,show ∀ t : Tm, t.subst v = t from fun _ => tid _,sEq]
theorem satBA (i : Nat) (t : Tm) (a : Formula) :
    Sat w (boundedAll false i t a) τ r ↔ ∀ x, x ≤ E w (update r i x) t → Sat w a τ (update r i x) := by
  change Sat w (.all i (.imp (le (v i) t) a)) τ r ↔ _
  simp only [satAll,satImp,satFixed (a := le (v i) t) (τ := τ) _
    (by simp [le,Arithmetic.le,HilbertSyntax.Formula.ex,ofArithmetic,Formula.fs]),sLe,ev,update_self]
theorem satAL (i : Nat) (t : Tm) (a : Formula) :
    Sat w (boundedAll true i t a) τ r ↔ ∀ x, x < E w (update r i x) t → Sat w a τ (update r i x) := by
  change Sat w (.all i (.imp (lt (v i) t) a)) τ r ↔ _
  simp only [satAll,satImp,satFixed (a := lt (v i) t) (τ := τ) _
    (by simp [lt,Arithmetic.lt,Arithmetic.le,HilbertSyntax.Formula.ex,ofArithmetic,Formula.fs]),sLt,ev,update_self]
theorem satRead (b d i x : Tm) : Sat w (read b d i x) τ r ↔
    E w r x = entry w (E w r b) (E w r d) (E w r i) := by
  apply Iff.trans _ (sRead ..)
  apply satFixed
  simp [RMRecords.read,residue,division,boundedEx,comparison,Arithmetic.comparison,
    lt,le,Arithmetic.lt,Arithmetic.le,HilbertSyntax.Formula.ex,ofArithmetic,Formula.fs,
    Formula.ex,Formula.conj]
theorem eIdle (t : Tm) {s : Finset Nat} (h : t.varFinset ⊆ s) (n : Nat) (x : M) :
    E w (update r (fresh s+n) x) t = E w r t := by
  unfold E
  rw [Function.comp_update]
  exact w.eUpd _ _ _ _ (fun l => by have := freshGt s _ (h l); omega)

theorem satAgree (l b d u t : Tm) : Sat w (agrees l b d u t) τ r ↔
    Agree (E w r l) (E w r b) (E w r d) (E w r u) (E w r t) := by
  let s := l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ u.varFinset ∪ t.varFinset
  have h (a : Tm) (ha : a.varFinset ⊆ s) (r : R) (x : M) :
      E w (update r (fresh s) x) a = E w r a := eIdle _ _ ha 0 _
  have k (a : Tm) (ha : a.varFinset ⊆ s) (r : R) (x : M) :
      E w (update r (fresh s+1) x) a = E w r a := eIdle _ _ ha 1 _
  have sub (a : Tm) (e : a = l ∨ a = b ∨ a = d ∨ a = u ∨ a = t) : a.varFinset ⊆ s := by
    intro j hj
    simp only [s,Finset.mem_union]
    grind
  unfold agrees
  generalize hs : l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ u.varFinset ∪ t.varFinset = z
  change s = z at hs
  subst z
  simp only [satAL,satBA,satImp,satRead,ev,update_self,update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)),
    k b (sub _ (by tauto)),k d (sub _ (by tauto)),k u (sub _ (by tauto)),k t (sub _ (by tauto)),
    h l (sub _ (by tauto)),h b (sub _ (by tauto)),h d (sub _ (by tauto)),h u (sub _ (by tauto)),h t (sub _ (by tauto))]
  exact ⟨fun p i g => p i g _ (remEntry ..).le rfl,fun p i g y _ a => a.trans (p i g)⟩


theorem satCanon (l b d : Tm) : Sat w (canonical l b d) τ r ↔
    Canon (E w r l) (E w r b) (E w r d) := by
  let s := l.varFinset ∪ b.varFinset ∪ d.varFinset
  have h (a : Tm) (ha : a.varFinset ⊆ s) (r : R) (x : M) :
      E w (update r (fresh s) x) a = E w r a := eIdle _ _ ha 0 _
  have k (a : Tm) (ha : a.varFinset ⊆ s) (r : R) (x : M) :
      E w (update r (fresh s+1) x) a = E w r a := eIdle _ _ ha 1 _
  have sub (a : Tm) (e : a = l ∨ a = b ∨ a = d) : a.varFinset ⊆ s := by
    intro j hj
    simp only [s,Finset.mem_union]
    grind
  have sl (r : R) (x y : Tm) : Sat w (le x y) τ r ↔ E w r x ≤ E w r y :=
    (satFixed _ (by simp [le,Arithmetic.le,HilbertSyntax.Formula.ex,ofArithmetic,Formula.fs])).trans (sLe ..)
  unfold canonical
  generalize hs : l.varFinset ∪ b.varFinset ∪ d.varFinset = z
  change s = z at hs
  subst z
  simp only [satBA,satImp,satAgree,sl,recordCode,ep,ev,update_self,update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)),
    k l (sub _ (by tauto)),k b (sub _ (by tauto)),k d (sub _ (by tauto)),
    h l (sub _ (by tauto)),h b (sub _ (by tauto)),h d (sub _ (by tauto))]
  constructor
  · intro p u t a
    apply le_of_not_gt
    intro g
    have m := le_trans (pBound w _ _).2 g.le
    exact g.not_ge (p u (le_trans (pBound w _ _).1 m) t (le_trans (pBound w _ _).2 m) a)
  exact fun p u _ t _ => p u t

theorem satTree (j : Nat) : Sat w (tree j) τ r ↔
    ∀ z, belongs w (τ j) z → ∃ l b d, z = code l b d ∧ Canon l b d ∧
      ∀ i, i ≤ l → ∃ u t, (Canon i u t ∧ belongs w (τ j) (code i u t)) ∧ Agree i b d u t := by
  simp [tree,node,satAll,satImp,satMem,satEx,satAnd,satEq,recordCode,ep,code,satCanon,satBA,satAgree]

theorem satPath (j g : Nat) : Sat w (path j g) τ r ↔
    (∀ x, ∃ y, edge w (τ g) x y ∧ ∀ z, edge w (τ g) x z → z = y) ∧
    ∀ l, ∃ b d, (Canon l b d ∧ belongs w (τ j) (code l b d)) ∧
      ∀ i, i < l → edge w (τ g) i (entry w b d i) := by
  have evv (r : R) (n : Nat) : E w r (.var n) = r n := ev ..
  have rd (b d i : M) (P : M → Prop) : (∀ y, y ≤ b → y = entry w b d i → P y) ↔ P (entry w b d i) :=
    ⟨fun h => h _ (remEntry ..).le rfl,by rintro h _ _ rfl; exact h⟩
  simp [path,totalGraph,functionOn,node,satAll,satEx,satImp,satMem,satEq,satAnd,recordCode,ep,
    graphAt,pairMem,edge,code,satCanon,satBA,satAL,satRead,evv,rd]
end


theorem records (ca : CA w) {u : M → M} (h : Internal u) (l : M) :
    ∃ b d, Canon l b d ∧ ∀ i, i < l → entry w b d i = u i := by
  let P := fun n => ∃ b d, ∀ i, i < n → entry w b d i = u i
  have a : ∀ n, P n := by
    apply indCA ca (A := P)
    · unfold P
      arithD
      exact h _ (dv 0)
    · exact ⟨0,0,fun i p => ((w.nn i).not_gt p).elim⟩
    rintro n ⟨b,d,e⟩
    obtain ⟨B,D,g,k⟩ := RMGraphs.push w b d n (u n)
    refine ⟨B,D,?_⟩
    intro i p
    rcases below w p with l|rfl
    · exact (g i l).trans (e i l)
    exact k
  obtain ⟨b,d,e⟩ := a l
  obtain ⟨y,z,c,t⟩ := canonExists ca l b d
  exact ⟨y,z,c,fun i p => (t i p).symm.trans (e i p)⟩

theorem graphOf (ca : CA w) {u : M → M} (h : Internal u) :
    ∃ j, ∀ x y, edge w j x y ↔ y = u x := by
  have p : DefP (w := w) (fun r => ∃ x, r 0 = pairN w x (u x)) := by
    apply dex
    exact (dv 1).eq ((dv 0).pair (h _ (dv 0)))
  obtain ⟨j,k⟩ := hasOf ca (A := fun z => ∃ x, z = pairN w x (u x)) p
  refine ⟨j,?_⟩
  intro x y
  rw [edge,k]
  constructor
  · rintro ⟨z,t⟩
    obtain ⟨rfl,e⟩ := pInj w t
    exact e
  rintro rfl
  exact ⟨x,rfl⟩

theorem internalOf {u : M → M} {j : Nat} (h : ∀ x y, edge w j x y ↔ y = u x) :
    Internal u := fun _ d σ n =>
  (((d.pre σ).pair (dv n)).mem j).congr fun _ => h _ _


def seen (l b d : M) : Obs w := fun i x => i < l ∧ x = entry w b d i

/-- Always admit the root. At every positive length run the arithmetic failure
test on all visible observations. This also tests a matrix with no universal
moves, even when its failure needs no observations. -/
def Good (c : Search A) (r : R) (l b d : M) :=
  l = 0 ∨ ¬ c.bad r (bits w id) (seen l b d)

def Member (c : Search A) (r : R) (z : M) :=
  ∃ l b d, z = code l b d ∧ Canon l b d ∧ Good c r l b d

theorem memberCode (c : Search A) (r : R) (l b d : M) :
    Member c r (code l b d) ↔ Canon l b d ∧ Good c r l b d := by
  constructor
  · rintro ⟨i,u,t,e,h⟩
    obtain ⟨rfl,k⟩ := pInj w e
    obtain ⟨rfl,rfl⟩ := pInj w k
    exact h
  exact fun h => ⟨l,b,d,rfl,h⟩

theorem memberD (ca : CA w) (c : Search A) {e : R → R} (h : DE e) (k : DefF f) :
    DefP (fun r => Member c (e r) (f r)) := by
  unfold Member
  apply dex
  apply dex
  apply dex
  apply DefP.and
  · exact k.up.up.up.eq ((dv 2).pair ((dv 1).pair (dv 0)))
  apply DefP.and
  · unfold Canon Agree code
    arithD
  apply DefP.or
  · exact (dv 2).eq (dcst ca _)
  apply DefP.neg
  apply c.test _ h.up.up.up
  · intro j σ x y dx dy
    exact dy.eq (bitD ca j dx)
  intro σ x y dx dy
  exact (dx.lt (dv (σ 2))).and (dy.eq ((dv (σ 1)).read (dv (σ 0)) dx))

/-- One comprehension on paired indices and canonical record codes. -/
theorem family (ca : CA w) (c : Search A) (r : R) (x : Nat) :
    ∃ j, ∀ n z, belongs w j (pairN w n z) ↔ Member c (update r x n) z := by
  let P := fun u => ∃ n z, u = pairN w n z ∧ Member c (update r x n) z
  have d : DefP (w := w) (fun s => P (s 0)) := by
    unfold P
    apply dex
    apply dex
    apply DefP.and
    · exact (dv 2).eq ((dv 1).pair (dv 0))
    have h : DE (w := w) (fun _ => r) := fun _ => dcst ca _
    exact memberD ca c (h.update x (dv 1)) (dv 0)
  obtain ⟨j,e⟩ := hasOf ca (A := P) d
  refine ⟨j,?_⟩
  intro n z
  rw [e]
  constructor
  · rintro ⟨i,y,a,b⟩
    obtain ⟨rfl,rfl⟩ := pInj w a
    exact b
  exact fun h => ⟨n,z,rfl,h⟩

theorem treeOf (ca : CA w) (c : Search A) (r : R) (τ : Nat → Nat) (j : Nat)
    (h : ∀ z, belongs w (τ j) z ↔ Member c r z) : Sat w (tree j) τ r := by
  rw [satTree]
  intro z hz
  obtain ⟨l,b,d,rfl,k,g⟩ := (h z).mp hz
  refine ⟨l,b,d,rfl,k,?_⟩
  intro i hi
  obtain ⟨u,t,a,p⟩ := canonExists ca i b d
  refine ⟨u,t,⟨a,(h _).mpr ⟨_,_,_,rfl,a,?_⟩⟩,p⟩
  rcases g with e|m
  · exact Or.inl (le_antisymm (e ▸ hi) (w.nn i))
  right
  apply mt (c.mono _ _ _ _ _ (fun _ _ _ q => q) _) m
  exact fun y z q => ⟨lt_of_lt_of_le q.1 hi,q.2.trans (p y q.1).symm⟩

theorem rootCanon (w : World) : Canon (0 : w.Num) 0 0 := by
  intro u t _
  have mono (x y a b : w.Num) (h : x ≤ a) (k : y ≤ b) : pairN w x y ≤ pairN w a b := by
    have l := add_le_add h k
    exact add_le_add_left (add_le_add (mul_le_mul l l (w.nn _) (w.nn _)) h) _
  exact mono _ _ _ _ le_rfl (mono _ _ _ _ (w.nn _) (w.nn _))

theorem rootOf (c : Search A) (r : R) (τ : Nat → Nat) (j : Nat)
    (h : ∀ z, belongs w (τ j) z ↔ Member c r z) :
    Sat w (node j zero zero zero) τ r := by
  simp only [node,satAnd,satCanon,satMem,recordCode,ep,ez,h]
  exact ⟨rootCanon w,0,0,0,rfl,rootCanon w,Or.inl rfl⟩


theorem forward (ca : CA w) (c : Search A) (r : R) (τ : Nat → Nat) (j g : Nat)
    (ne : j ≠ g) (h : ∀ z, belongs w (τ j) z ↔ Member c r z)
    (a : A id r) : ∃ k, Sat w (path j g) (update τ g k) r := by
  obtain ⟨u,du,good⟩ := c.witness _ _ a
  obtain ⟨k,hk⟩ := graphOf ca du
  refine ⟨k,?_⟩
  simp only [satPath,update_self,update_of_ne ne,h,hk,memberCode]
  refine ⟨fun x => ⟨u x,rfl,fun _ l => l⟩,?_⟩
  intro l
  obtain ⟨b,d,e,p⟩ := records ca du l
  refine ⟨b,d,⟨e,e,Or.inr ?_⟩,p⟩
  exact mt (c.mono _ _ _ _ _ (fun _ _ _ q => q)
    (fun i _ q => q.2.trans (p i q.1))) good

theorem backward (c : Search A) (r : R) (τ : Nat → Nat) (j g : Nat)
    (h : ∀ z, belongs w (τ j) z ↔ Member c r z) (a : Sat w (path j g) τ r) :
    A id r := by
  rw [satPath] at a
  obtain ⟨tot,levels⟩ := a
  choose u hu ku using tot
  have eg (x y) : edge w (τ g) x y ↔ y = u x := ⟨ku x y,fun e => e.symm ▸ hu x⟩
  by_contra no
  let H : M → Obs w := fun l i y => i < l ∧ y = u i
  have lim : Lim H (Gr u) := by
    intro i y e
    exact ⟨i+1,fun n t => ⟨(w.discrete ..).mp t,e⟩⟩
  obtain ⟨n,bad⟩ := c.fail id r u (fun _ => bits w id) H (internalOf eg)
    (fun _ _ _ e => ⟨0,fun _ _ => e⟩) lim no
  have big : n < n+1 := (w.discrete ..).mp le_rfl
  obtain ⟨b,d,⟨_,node⟩,p⟩ := levels (n+1)
  have good := ((memberCode ..).mp ((h _).mp node)).2
  rcases good with l|m
  · exact (w.nn n).not_gt (l ▸ big)
  exact m (c.mono _ _ _ _ _ (fun _ _ _ q => q)
    (fun i y q => ⟨q.1,q.2.trans ((eg ..).mp (p i q.1)).symm⟩) (bad _ big.le))

theorem columnOf (ca : CA w) (j : Nat) (x : M) : Has w (fun z => belongs w j (pairN w x z)) :=
  hasOf ca (A := fun z => belongs w j (pairN w x z)) (((dcst ca x).pair (dv 0)).mem j)

theorem analyticTree : Expected.analyticTree := by
  intro x a ha
  apply viaFull Set.subset_union_left
  intro U r
  have ca : CA U.toWorld := ofScheme U Set.subset_union_right
  obtain ⟨c⟩ := searchExists U a ha
  obtain ⟨j,hj⟩ := family ca c r x
  have eq : S U.toWorld r (representation x a) ↔ Sat U.toWorld (representation x a) id r :=
    (satFixed _ (fun _ _ => rfl)).symm
  rw [eq]
  dsimp only [representation]
  rw [satSet U]
  refine ⟨j,?_⟩
  rw [satAll]
  intro n
  obtain ⟨t,ht⟩ := columnOf ca j n
  rw [satSet U]
  refine ⟨t,?_⟩
  let y := fresh a.fs
  let τ := update (update id y j) (y+1) t
  let s := update r x n
  have col (z) : belongs U.toWorld (τ (y+1)) z ↔ Member c s z := by
    simp only [τ,update_self]
    exact (ht z).trans (hj n z)
  rw [satAnd,satAnd,satAnd,satIff,satSet U]
  refine ⟨?_,treeOf ca c s τ _ col,rootOf c s τ _ col,?_⟩
  · simp [satAll,satIff,satMem,column,pairMem,ep,ht]
  have fixed : Sat U.toWorld a τ s ↔ Sat U.toWorld a id s := by
    refine (satFixed _ ?_).trans (satFixed _ (fun _ _ => rfl)).symm
    intro i hi
    have l : i < y := freshGt _ _ hi
    simp [τ,l.ne,show i ≠ y+1 by omega]
  have ne : y+1 ≠ y+2 := by omega
  constructor
  · exact fun e => forward ca c s τ _ _ ne col (fixed.mp e)
  rintro ⟨k,p⟩
  exact fixed.mpr (backward c s (update τ (y+2) k) (y+1) (y+2)
    (by rw [update_of_ne ne]; exact col) p)

end
end PC2D1.FND05.RMAnalyticTree



