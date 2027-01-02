import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ScottExtraction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_07
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.ScottExtraction
open Presentation EffectiveSyntax ScottFamily C04_07 Oracle Computable
open private questions_pr scan from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_07
noncomputable section
universe u v
variable {L : Language.{u,v}} {k n m : ℕ}
set_option maxHeartbeats 1200000
abbrev V (k n : ℕ) := Fin k ⊕ Fin n
def tag : V k n → ℕ := Sum.elim (fun i => Nat.pair 0 i.val) (fun j => Nat.pair 1 j.val)
def neg (x : ℕ) := node 7 x (node 4 0 0)
def both (x y : ℕ) := neg (node 7 x (neg y))
def yes := neg (node 4 0 0)
def many (l : ℕ) (f : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ) yes (fun i r => both r (f i)) l
def close (l c : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) c (fun _ r => neg (node 8 0 (neg r))) l

section
variable (S : Signature L) [A : L.Structure ℕ]
def Good (c : ℕ) (P : (V k n → ℕ) → (Fin m → ℕ) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula (V k n) m, φ.IsQF ∧ fc S tag φ = c ∧
    ∀ v w, φ.Realize v w ↔ P v w

variable {S} {c d : ℕ} {P Q : (V k n → ℕ) → (Fin m → ℕ) → Prop}
lemma Good.congr (h : Good S c P) (e : ∀ v w, P v w ↔ Q v w) : Good S c Q := by
  obtain ⟨φ,hφ,hc,hr⟩ := h
  exact ⟨φ,hφ,hc,fun v w => (hr v w).trans (e v w)⟩

lemma Good.and (h : Good S c P) (g : Good S d Q) :
    Good S (both c d) (fun v w => P v w ∧ Q v w) := by
  obtain ⟨φ,hφ,rfl,hr⟩ := h
  obtain ⟨ψ,hψ,rfl,hs⟩ := g
  exact ⟨φ ⊓ ψ,(hφ.imp (hψ.imp .falsum)).imp .falsum,rfl,
    fun v w => BoundedFormula.realize_inf.trans (and_congr (hr v w) (hs v w))⟩

lemma Good.not (h : Good S c P) : Good S (neg c) (fun v w => ¬ P v w) := by
  obtain ⟨φ,hφ,rfl,hr⟩ := h
  exact ⟨φ.not,hφ.imp .falsum,rfl,
    fun v w => BoundedFormula.realize_not.trans (not_congr (hr v w))⟩

lemma goodYes : Good S yes (fun (_ : V k n → ℕ) (_ : Fin m → ℕ) => True) :=
  ⟨⊤,BoundedFormula.IsQF.imp .falsum .falsum,rfl,fun _ _ => by simp⟩

lemma goodMany (l : ℕ) (f : ℕ → ℕ)
    (R : Fin l → (V k n → ℕ) → (Fin m → ℕ) → Prop)
    (h : ∀ i, Good S (f i.val) (R i)) :
    Good S (many l f) (fun v w => ∀ i, R i v w) := by
  induction l with
  | zero => exact goodYes.congr (by simp)
  | succ l ih =>
    apply ((ih (fun i => R i.castSucc) (fun i => h i.castSucc)).and (h (Fin.last l))).congr
    intro v w
    exact ⟨fun a => Fin.lastCases a.2 a.1,fun a => ⟨fun i => a _,a _⟩⟩

lemma close_eq (l c : ℕ) : close (l+1) c = close l (neg (node 8 0 (neg c))) := by
  induction l with
  | zero => rfl
  | succ l ih => exact congrArg (fun r => neg (node 8 0 (neg r))) ih

omit A in
lemma close_spec {φ : L.BoundedFormula (V k n) m} (h : φ.IsExistential) :
    φ.exs.IsExistential ∧ fc S tag φ.exs = close m (fc S tag φ) := by
  induction m with
  | zero => exact ⟨h,rfl⟩
  | succ m ih => rw [close_eq]; exact ih h.ex

def ix (l i : ℕ) : Fin (l+1) := ⟨i % (l+1),Nat.mod_lt _ (by omega)⟩
def liftCode (l : ℕ) := edit (fun i => bound (i % (l+1))) (fun i => bound (l+1+i))

lemma goodAtom (l : ℕ) (p : L.Formula ℕ) (hp : p.IsAtomic) :
    Good S (liftCode l (form S p)) (fun (_ : V k n → ℕ) w => p.Realize (w ∘ ix l)) := by
  let σ : ℕ → V k n ⊕ Fin (l+1) := fun i => .inr (ix l i)
  refine ⟨BoundedFormula.relabel σ p,(hp.relabel σ).isQF,?_,?_⟩
  · symm
    apply edit_fc S _ _ σ
    intro j i
    cases i <;> simp [vc,BoundedFormula.relabelAux,σ,ix]
  · intro v w
    have aux (x y : Fin 0 → ℕ) : BoundedFormula.Realize p (w ∘ ix l) x ↔ BoundedFormula.Realize p (w ∘ ix l) y := by rw [Subsingleton.elim x y]
    rw [BoundedFormula.realize_relabel]
    exact aux _ _
end

def dist (m : ℕ) := many m fun i => many i fun j => neg (node 5 (bound i) (bound j))
def link (b i j : ℕ) := node 5 (free (Nat.pair b i)) (bound j)
def lit (valid : ℕ → Bool) (l : ℕ) (q : ℕ × Bool) :=
  bif valid q.1 then bif q.2 then liftCode l q.1 else neg (liftCode l q.1) else yes
def matrix (valid : ℕ → Bool) (k l : ℕ) (xs : List ℕ) (ts : List Trace) :=
  both (dist (l+1)) (both (many k fun i => link 0 i i)
    (both (many xs.length fun i => link 1 i (xs.getD i 0))
      (many (questions ts).length fun i => lit valid l ((questions ts).getD i default))))

section
variable {S : Signature L} [A : L.Structure ℕ]
lemma goodEq (x y : V k n ⊕ Fin m) :
    Good S (node 5 (vc tag x) (vc tag y))
      (fun v w => Sum.elim v w x = Sum.elim v w y) :=
  ⟨.equal (.var x) (.var y),.of_isAtomic (.equal _ _),rfl,fun _ _ => Iff.rfl⟩

lemma goodDist : Good S (dist m) (fun (_ : V k n → ℕ) (w : Fin m → ℕ) =>
    Function.Injective w) := by
  have h := goodMany (S := S) m (fun i => many i fun j => neg (node 5 (bound i) (bound j)))
    (fun i (_ : V k n → ℕ) (w : Fin m → ℕ) => ∀ j : Fin i.val,
      w i ≠ w ⟨j.val,lt_trans j.isLt i.isLt⟩)
    (fun i => goodMany i.val _ (fun j _ w => w i ≠ w ⟨j.val,lt_trans j.isLt i.isLt⟩)
      (fun j => (goodEq (.inr i) (.inr ⟨j.val,lt_trans j.isLt i.isLt⟩)).not))
  apply h.congr
  intro v w
  constructor
  · intro a i j he
    rcases lt_trichotomy i.val j.val with e|e|e
    · exact (a j ⟨_,e⟩ he.symm).elim
    · exact Fin.ext e
    · exact (a i ⟨_,e⟩ he).elim
  · intro a i j he
    have := congrArg Fin.val (a he)
    exact (Nat.ne_of_lt j.isLt) this.symm

variable {valid : ℕ → Bool}
lemma goodLit (hv : ∀ c, valid c = true ↔ ∃ p, Atom S c p) (l : ℕ) (q : ℕ × Bool) :
    Good S (lit valid l q) (fun (_ : V k n → ℕ) w =>
      ∀ p, Atom S q.1 p → (p.Realize (w ∘ ix l) ↔ q.2 = true)) := by
  unfold lit
  cases h : valid q.1 with
  | false =>
    apply goodYes.congr
    exact fun _ _ => iff_of_true trivial (fun p hp => by
      have := (hv _).mpr ⟨p,hp⟩
      simp [h] at this)
  | true =>
    obtain ⟨p,hp⟩ := (hv _).mp h
    have g := goodAtom (k := k) (n := n) (S := S) l p hp.2
    rw [hp.1] at g
    cases e : q.2
    · apply g.not.congr
      intro v w
      simp only [Bool.false_eq_true,iff_false]
      exact ⟨fun a r hr => (same_atom hp hr) ▸ a,fun a => a p hp⟩
    · apply g.congr
      intro v w
      simp only [iff_true]
      exact ⟨fun a r hr => (same_atom hp hr) ▸ a,fun a => a p hp⟩

lemma getVal {α : Type} (xs : List α) (i : Fin xs.length) (z : α) :
    xs.getD i.val z = xs.get i := by simp [List.getD,i.isLt]

lemma ix_val (i : Fin (m+1)) : ix m i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma goodMatrix (hv : ∀ c, valid c = true ↔ ∃ p, Atom S c p)
    (l : ℕ) (xs : List ℕ) (ts : List Trace) (hk : k ≤ l+1)
    (hx : ∀ x ∈ xs, x < l+1) :
    Good S (matrix valid k l xs ts) (fun (v : V k xs.length → ℕ) w =>
      Realizes S A (l+1) ts (w ∘ ix l) ∧
      (∀ i, v (.inl i) = w (Fin.castLE hk i)) ∧
      ∀ i, v (.inr i) = w (ix l (xs.get i))) := by
  have par := goodMany (S := S) k (fun i => link 0 i i)
    (fun i (v : V k xs.length → ℕ) w => v (.inl i) = w (Fin.castLE hk i))
    (fun i => goodEq (.inl (.inl i)) (.inr (Fin.castLE hk i)))
  have tup := goodMany (S := S) xs.length (fun i => link 1 i (xs.getD i 0))
    (fun i (v : V k xs.length → ℕ) w => v (.inr i) = w (ix l (xs.get i))) (by
      intro i
      rw [getVal]
      have e : ix l (xs.get i) = ⟨xs.get i,hx _ (List.get_mem ..)⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (hx _ (List.get_mem ..)))
      rw [e]
      exact goodEq (.inl (.inr i)) (.inr ⟨_,hx _ (List.get_mem ..)⟩))
  let qs := questions ts
  have lits := goodMany (S := S) qs.length (fun i => lit valid l (qs.getD i default))
    (fun i (_ : V k xs.length → ℕ) w => ∀ p, Atom S (qs.get i).1 p →
      (p.Realize (w ∘ ix l) ↔ (qs.get i).2 = true)) (by
        intro i
        rw [getVal]
        exact goodLit hv l _)
  apply (goodDist.and (par.and (tup.and lits))).congr
  intro v w
  simp only [Realizes,Function.comp_apply,ix_val]
  constructor
  · rintro ⟨hi,hp,ht,hl⟩
    refine ⟨⟨hi,?_⟩,hp,ht⟩
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
    exact hl i
  · rintro ⟨⟨hi,hl⟩,hp,ht⟩
    exact ⟨hi,hp,ht,fun i => hl _ (List.get_mem ..)⟩
end

section
variable {D : Type} [Primcodable D] {x y : D → ℕ}
lemma nd (i : ℕ) (a : Computable x) (b : Computable y) :
    Computable (fun d => node i (x d) (y d)) :=
  node_pr.to_comp.comp ((const i).pair (a.pair b))
lemma ng (a : Computable x) : Computable (fun d => neg (x d)) :=
  nd 7 a (const _)
lemma bt (a : Computable x) (b : Computable y) :
    Computable (fun d => both (x d) (y d)) := ng (nd 7 a (ng b))
lemma mn {f : D → ℕ → ℕ} (a : Computable x) (b : Computable₂ f) :
    Computable (fun d => many (x d) (f d)) :=
  nat_rec (h := fun d z => both z.2 (f d z.1)) a (const yes)
    (bt (snd.comp snd) (b.comp fst (fst.comp snd))).to₂
lemma cl (a : Computable x) (b : Computable y) :
    Computable (fun d => close (x d) (y d)) :=
  nat_rec (h := fun _ z => neg (node 8 0 (neg z.2))) a b
    (ng (nd 8 (const 0) (ng (snd.comp snd)))).to₂
lemma lk (i : ℕ) (a : Computable x) (b : Computable y) :
    Computable (fun d => link i (x d) (y d)) :=
  nd 5 (free_comp.comp (Primrec₂.natPair.to_comp.comp (const i) a)) (bound_comp.comp b)
lemma liftComp : Computable₂ liftCode :=
  edit_comp (bound_comp.comp (Primrec.nat_mod.to_comp.comp snd (succ.comp fst))).to₂
    (bound_comp.comp (Primrec.nat_add.to_comp.comp (succ.comp fst) snd)).to₂
lemma litComp {valid : ℕ → Bool} (hv : Computable valid) : Computable₂ (lit valid) := by
  have a : Computable (fun d : ℕ × ℕ × Bool => liftCode d.1 d.2.1) :=
    liftComp.comp fst (fst.comp snd)
  exact (cond (hv.comp (fst.comp snd)) (cond (snd.comp snd) a (ng a)) (const yes)).to₂
lemma distComp : Computable dist := by
  apply mn Computable.id
  change Computable (fun d : ℕ × ℕ => many d.2 fun j => neg (node 5 (bound d.2) (bound j)))
  apply mn snd
  exact (ng (nd 5 (bound_comp.comp (snd.comp fst)) (bound_comp.comp snd))).to₂
end

abbrev Data := ℕ × List ℕ × List Trace
def output (valid : ℕ → Bool) (k : ℕ) (d : Data) :=
  Nat.pair d.2.1.length (close (d.1+1) (matrix valid k d.1 d.2.1 d.2.2))

lemma outputComp {valid : ℕ → Bool} (hv : Computable valid) (k : ℕ) :
    Computable (output valid k) := by
  have xs : Computable (fun d : Data => d.2.1) := fst.comp snd
  have qs : Computable (fun d : Data => questions d.2.2) :=
    questions_pr.to_comp.comp (snd.comp snd)
  have a : Computable (fun d : Data => d.1+1) := succ.comp fst
  apply Primrec₂.natPair.to_comp.comp (list_length.comp xs)
  apply cl a
  apply bt (distComp.comp a)
  apply bt (mn (const k) (lk 0 snd snd).to₂)
  apply bt (mn (list_length.comp xs) (lk 1 snd
    ((Primrec.list_getD 0).to_comp.comp (xs.comp fst) snd)).to₂)
  exact mn (list_length.comp qs) ((litComp hv).comp (fst.comp fst)
    ((Primrec.list_getD default).to_comp.comp (qs.comp fst) snd)).to₂

def Eligible (S : Signature L) (e k : ℕ) (d : Data) :=
  Candidate S e (d.1+1) d.2.2 ∧ k ≤ d.1+1 ∧
  (∀ x ∈ d.2.1, x < d.1+1) ∧ (d.2.2.map Prod.fst = List.range k ++ d.2.1)

lemma eligibleComp (S : Signature L) (e k : ℕ) :
    ∃ test : Data → Bool, Computable test ∧ ∀ d, test d = true ↔ Eligible S e k d := by
  obtain ⟨check,hc,ec⟩ := (effective S).2
  have lt : Computable (fun z : Data × ℕ => decide (z.2 < z.1.1+1)) :=
    (Primrec.nat_lt.comp .snd (Primrec.succ.comp (Primrec.fst.comp .fst))).decide.to_comp
  obtain ⟨b,hb,eb⟩ := scan (fst.comp snd) lt
  have hk : Computable (fun d : Data => decide (k ≤ d.1+1)) :=
    (Primrec.nat_le.comp (.const k) (Primrec.succ.comp .fst)).decide.to_comp
  have he : Computable (fun d : Data => decide (d.2.2.map Prod.fst = List.range k ++ d.2.1)) :=
    (Primrec.eq.comp (Primrec.list_map (Primrec.snd.comp .snd) (Primrec.fst.comp .snd).to₂)
      (Primrec.list_append.comp (.const _) (Primrec.fst.comp .snd))).decide.to_comp
  refine ⟨_,Primrec.and.to_comp.comp (hc.comp ((const e).pair
    ((succ.comp fst).pair (snd.comp snd)))) (Primrec.and.to_comp.comp hk
    (Primrec.and.to_comp.comp hb he)),?_⟩
  intro d
  simp only [Bool.and_eq_true,ec,eb,decide_eq_true_eq,Eligible]

variable {S : Signature L} {e : ℕ} {valid : ℕ → Bool} {A : L.Structure ℕ}
def Witness (S : Signature L) (A : L.Structure ℕ) (d : Data)
    (v : V k n → ℕ) : Prop :=
  ∃ w : Fin (d.1+1) → ℕ, Realizes S A (d.1+1) d.2.2 (w ∘ ix d.1) ∧
    (∀ i, v (.inl i) = w (ix d.1 i.val)) ∧
    ∀ i, v (.inr i) = w (ix d.1 (d.2.1.getD i.val 0))

def Printed (S : Signature L) (A : L.Structure ℕ) (valid : ℕ → Bool)
    (d : Data) (φ : L.Formula (V k n)) : Prop :=
  letI := A
  code S φ = output valid k d ∧ φ.IsExistential ∧ ∀ v, φ.Realize v ↔ Witness S A d v

def family (S : Signature L) (A : L.Structure ℕ) (valid : ℕ → Bool) (e k : ℕ) : Family L k :=
  fun n φ => ∃ d, Eligible S e k d ∧ d.2.1.length = n ∧ Printed S A valid d φ

lemma printed (hv : ∀ c, valid c = true ↔ ∃ p, Atom S c p)
    (A : L.Structure ℕ) {d : Data} (h : Eligible S e k d) (hn : d.2.1.length = n) :
    ∃ φ : L.Formula (V k n), Printed S A valid d φ := by
  letI := A
  subst n
  obtain ⟨ψ,hψ,hc,hr⟩ := goodMatrix hv d.1 d.2.1 d.2.2 h.2.1 h.2.2.1
  obtain ⟨he,eq⟩ := close_spec (S := S) hψ.isExistential
  refine ⟨ψ.exs,?_,he,?_⟩
  · change Nat.pair _ (fc S tag ψ.exs) = _
    rw [eq,hc]
    rfl
  · intro v
    rw [BoundedFormula.realize_exs]
    apply exists_congr
    intro w
    rw [hr]
    have hh (i : Fin k) : ix d.1 i.val = Fin.castLE h.2.1 i :=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt h.2.1))
    simp only [hh,getVal]
    rfl

lemma enumFamily (hv : ∀ c, valid c = true ↔ ∃ p, Atom S c p)
    (hc : Computable valid) (A : L.Structure ℕ) (e k : ℕ) :
    enumerable S (family S A valid e k) := by
  obtain ⟨t,ht,et⟩ := eligibleComp S e k
  let readD (s : ℕ) := (Encodable.decode (α := Data) s).getD default
  have hd : Computable readD := Primrec.option_getD_default.to_comp.comp Computable.decode
  refine ⟨fun s => bif t (readD s) then output valid k (readD s) + 1 else 0,
    cond (ht.comp hd) (succ.comp ((outputComp hc k).comp hd)) (const 0),?_⟩
  intro c
  constructor
  · rintro ⟨s,hs⟩
    cases h : t (readD s) with
    | false => simp [h] at hs
    | true =>
      simp only [h,Bool.cond_true,Nat.succ.injEq] at hs
      have a := (et _).mp h
      obtain ⟨φ,hφ⟩ := printed hv A a rfl
      exact ⟨_,φ,⟨_,a,rfl,hφ⟩,hφ.1.trans hs⟩
  · rintro ⟨n,φ,⟨d,h,_,hφ⟩,rfl⟩
    exact ⟨Encodable.encode d,by simp only [readD,Encodable.encodek,Option.getD_some,(et _).mpr h,Bool.cond_true,hφ.1]⟩

abbrev Perm := ℕ ≃ ℕ

def goodClass (S : Signature L) (A : L.Structure ℕ) (e : ℕ) : Set Perm :=
  {g | ∃ f : Iso (pullback A g) A, computes e (diagramOf S A g)
    (fun i => (@Language.Equiv.toEquiv L ℕ ℕ (pullback A g) A f) i)}

def DenseAbove (S : Signature L) (A : L.Structure ℕ) (e : ℕ) (p : Fin k ↪ ℕ) :=
  ∀ (l : ℕ) (q : Fin l ↪ ℕ) (h : k ≤ l), (∀ i, q (Fin.castLE h i) = p i) →
    ∃ g, g ∈ goodClass S A e ∧ g ∈ Presentation.cylinder q

def pullIso (A : L.Structure ℕ) (g : Perm) : Iso (pullback A g) A :=
  letI := A
  @Language.Equiv.symm L ℕ ℕ A (pullback A g) (_root_.Equiv.inducedStructureEquiv (L := L) g.symm)

lemma getMem (xs : List ℕ) (i : ℕ) (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [getVal xs ⟨i,hi⟩]
  exact List.get_mem ..

lemma transport {p : Fin k ↪ ℕ} (hd : DenseAbove S A e p)
    {d : Data} (h : Eligible S e k d) (hn : d.2.1.length = n)
    {a : Fin n → ℕ} (hw : Witness S A d (Sum.elim p a)) :
    ∃ f : Iso A A, ∀ z ∈ io d.2.2,
      (∀ i : Fin k, z.1 = i.val → f (p i) = z.2) ∧
      ∀ i : Fin n, z.1 = d.2.1.getD i.val 0 → f (a i) = z.2 := by
  obtain ⟨w,hr,hp,ha⟩ := hw
  have hs := C04_07.sound S A e _ _ _ h.1 hr
  let q : Fin (d.1+1) ↪ ℕ := ⟨_,hs.1⟩
  obtain ⟨g,⟨G,hG⟩,hg⟩ := hd _ q h.2.1 (fun i => (hp i).symm)
  have hio := (hs.2 g hg).2.1
  let f : Iso A A := @Language.Equiv.comp L ℕ ℕ A (pullback A g) ℕ A G
    (@Language.Equiv.symm L ℕ ℕ (pullback A g) A (pullIso A g))
  have val (z : ℕ × ℕ) (hz : z ∈ io d.2.2) (hlt : z.1 < d.1+1) :
      f (w (ix d.1 z.1)) = z.2 := by
    have eq : g z.1 = w (ix d.1 z.1) := hg ⟨_,hlt⟩
    rw [← eq]
    change (@Language.Equiv.toEquiv L ℕ ℕ (pullback A g) A G) (g.symm (g z.1)) = _
    rw [g.symm_apply_apply]
    exact Part.mem_unique (hG _) (hio z hz)
  refine ⟨f,fun z hz => ⟨?_,?_⟩⟩
  · intro i hi
    have eq : p i = w (ix d.1 z.1) := hi.symm ▸ hp i
    rw [eq]
    exact val z hz (hi.symm ▸ lt_of_lt_of_le i.isLt h.2.1)
  · intro i hi
    have eq : a i = w (ix d.1 z.1) := hi.symm ▸ ha i
    rw [eq]
    exact val z hz (hi.symm ▸ h.2.2.1 _ (getMem _ _ (hn.symm ▸ i.isLt)))

lemma input_mem {d : Data} (h : Eligible S e k d) {x : ℕ}
    (hx : x ∈ List.range k ++ d.2.1) : ∃ z ∈ io d.2.2, z.1 = x := by
  apply List.mem_map.mp
  rw [io,List.map_map]
  exact h.2.2.2.symm ▸ hx

lemma orbit {p : Fin k ↪ ℕ} (hd : DenseAbove S A e p)
    {d : Data} (h : Eligible S e k d) (hn : d.2.1.length = n)
    {a b : Fin n → ℕ} (ha : Witness S A d (Sum.elim p a))
    (hb : Witness S A d (Sum.elim p b)) :
    ∃ f : Iso A A, (∀ i, f (p i) = p i) ∧ ∀ i, f (a i) = b i := by
  obtain ⟨f,hf⟩ := transport hd h hn ha
  obtain ⟨g,hg⟩ := transport hd h hn hb
  letI := A
  refine ⟨C04_01.through f g,?_,?_⟩
  · intro i
    obtain ⟨z,hz,eq⟩ := input_mem h (List.mem_append_left _ (List.mem_range.mpr i.isLt))
    change g.symm (f (p i)) = _
    rw [(hf z hz).1 i eq,← (hg z hz).1 i eq,g.symm_apply_apply]
  · intro i
    obtain ⟨z,hz,eq⟩ := input_mem h (List.mem_append_right _
      (getMem d.2.1 i.val (hn.symm ▸ i.isLt)))
    change g.symm (f (a i)) = _
    rw [(hf z hz).2 i eq,← (hg z hz).2 i eq,g.symm_apply_apply]

lemma restrictRealizes {ts : List Trace} {g : Perm} {l : ℕ}
    (hc : Candidate S e (l+1) ts) (hr : Realizes S A (l+1) ts g) :
    Realizes S A (l+1) ts ((fun i : Fin (l+1) => g i.val) ∘ ix l) := by
  letI := A
  constructor
  · simpa only [Function.comp_apply,ix_val] using hr.1
  · intro q hq p hp
    refine (local_truth p _ g ?_).trans (hr.2 q hq p hp)
    intro i hi
    exact congrArg g (Nat.mod_eq_of_lt ((hc.2.2 q hq).2 p hp i hi))

lemma coverage {p : Fin k ↪ ℕ} (hd : DenseAbove S A e p)
    (hv : ∀ c, valid c = true ↔ ∃ r, Atom S c r) (a : Fin n → ℕ) :
    letI := A
    ∃ φ ∈ family S A valid e k n, φ.Realize (Sum.elim p a) := by
  letI := A
  obtain ⟨g,⟨G,hG⟩,hg⟩ := hd k p le_rfl (fun _ => rfl)
  let xs := List.ofFn fun i => g.symm (a i)
  have hn : xs.length = n := List.length_ofFn
  let F := @Language.Equiv.toEquiv L ℕ ℕ (pullback A g) A G
  let ys := (List.range k ++ xs).map fun i => (i,F i)
  have hy : ∀ z ∈ ys, z.2 ∈ phi e (diagramOf S A g) z.1 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact hG i
  obtain ⟨m,ts,hm,hio,hc,hr⟩ := C04_07.complete S A g e (k + upper xs + 1) ys hy
  cases m with
  | zero => omega
  | succ l =>
    have hk : k ≤ l+1 := by omega
    have hx (x) (h : x ∈ xs) : x < l+1 := by
      have := upper_bound h
      omega
    let d : Data := (l,xs,ts)
    have hel : Eligible S e k d := by
      refine ⟨hc,hk,hx,?_⟩
      have eq := congrArg (List.map Prod.fst) hio
      simpa [io,List.map_map,ys,Function.comp_def,d] using eq
    obtain ⟨φ,hφ⟩ := printed hv A hel hn
    refine ⟨φ,⟨d,hel,hn,hφ⟩,(hφ.2.2 _).mpr ⟨fun i => g i.val,restrictRealizes hc hr,?_,?_⟩⟩
    · intro i
      change p i = g (i.val % (l+1))
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hk)]
      exact (hg i).symm
    · intro i
      change a i = g (xs.getD i.val 0 % (l+1))
      rw [Nat.mod_eq_of_lt (hx _ (getMem _ _ (hn.symm ▸ i.isLt)))]
      simp [xs,List.getD,i.isLt]

theorem extract {p : Fin k ↪ ℕ} (hA : fullComputable S A)
    (hd : DenseAbove S A e p) : hasCEScott S A p := by
  obtain ⟨valid,hc,hv⟩ := (effective S).1
  refine ⟨family S A valid e k,hA,enumFamily hv hc A e k,?_,?_,?_⟩
  · rintro n φ ⟨d,_,_,hφ⟩
    exact hφ.2.1
  · intro n a
    exact coverage hd hv a
  · rintro n φ ⟨d,h,hn,hφ⟩ a b ha hb
    exact orbit hd h hn ((hφ.2.2 _).mp ha) ((hφ.2.2 _).mp hb)

theorem relative : Expected.relative := by
  rintro L S A ⟨hA,h⟩
  have cover (g : Perm) : ∃ i, g ∈ goodClass S A i := by
    obtain ⟨f,e,he⟩ := h _ ⟨pullIso A g⟩
    exact ⟨e,f,he⟩
  obtain ⟨e,k,p,hd⟩ := C04_07.density (_root_.Equiv.refl ℕ) (goodClass S A) cover
  exact ⟨k,p,extract (e := e) (p := p) hA hd⟩

theorem uniform : Expected.uniform := by
  rintro L S A ⟨hA,e,h⟩
  let p : Fin 0 ↪ ℕ := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  apply extract (e := e) (p := p) hA
  intro l q _ _
  obtain ⟨g,hg⟩ := DenseClass.extendPrefix (_root_.Equiv.refl ℕ) q
  exact ⟨g,h _ ⟨pullIso A g⟩,hg⟩

end
end PC2D1.FND05.ScottExtraction
