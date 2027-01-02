import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.AffineNormalize
import Mathlib.Tactic.Ring

namespace PC2D1.FND05.Affine

def mulTerm (h : ℕ) (neg : Bool) (t : Term) : Term :=
  t.map fun p => (cond neg (!p.1) p.1, h * p.2.1, p.2.2)

theorem value_mul (y : Env) (h : ℕ) (neg : Bool) (t : Term) :
    value y (mulTerm h neg t) = signed neg (h * value y t) := by
  induction t with
  | nil => cases neg <;> simp [value, mulTerm, signed]
  | cons p t ih =>
    change value y (_ :: mulTerm h neg t) = _
    simp only [value, List.map_cons, List.sum_cons] at *
    rw [ih]
    cases neg <;> cases hp : p.1 <;> simp [signed] <;> ring

def bound (L : ℕ) (a : Atom) : Bound :=
  let (s,n,m,t) := a
  let h := L / n
  if n = 0 then (2,m,t)
  else (if m = 0 then cond s 0 1 else 3, h*m-1, mulTerm h (!s) t)

def factor (a : Atom) := if a.2.1 = 0 then 1 else a.2.1

theorem bound_ok (y : Env) (x : ℤ) (L : ℕ) (a : Atom)
    (hl : 0 < L) (hd : factor a ∣ L) :
    checkBound y (L*x) (bound L a) ↔ holds y x a := by
  obtain ⟨s,n,m,t⟩ := a
  by_cases hn : n = 0
  · simp [bound, hn, checkBound, holds, signed]
  simp [factor, hn] at hd
  let h := L / n
  have hp : 0 < h := Nat.div_pos (Nat.le_of_dvd hl hd) (by omega)
  have hi : 0 < (h : ℤ) := by omega
  have e : (L : ℤ)*x = (h : ℤ)*(n*x) := by
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]
  by_cases hm : m = 0
  · have he := Int.mul_le_mul_left (b := signed s (n*x) + value y t) (c := 0) hi
    rw [mul_zero, mul_add] at he
    cases s <;> simp [bound, hn, hm, checkBound, value_mul, holds, test, signed, e, h] at * <;> omega
  have hc : ((↑(h*m-1) : ℤ) + 1) = (h : ℤ)*m := by
    have := Nat.mul_pos hp (show 0 < m by omega)
    rw [← Nat.cast_mul]; omega
  have he := Int.mul_dvd_mul_iff_left (b := (m : ℤ))
    (c := signed s (n*x) + value y t) hi.ne'
  rw [mul_add] at he
  simp only [holds, test, ite_eq_right hm, ← he, bound, ite_eq_right hn, checkBound, value_mul, e]
  rw [hc]
  cases s
  · simp [signed, h]
  · rw [← Int.dvd_neg (a := (h : ℤ)*m) (b := (h : ℤ)*(n*x) - _)]
    simp [signed, h, sub_eq_add_neg, add_comm]

theorem residues (m : ℕ) (v : ℤ) (hm : 0 < m) :
    (∃ i ∈ List.range (m-1), (m : ℤ) ∣ v - ((i : ℤ)+1)) ↔ ¬ (m : ℤ) ∣ v := by
  have hp : 0 < (m : ℤ) := by omega
  constructor
  · rintro ⟨i,hi,hd⟩ h
    have e := Int.dvd_sub h hd
    rw [sub_sub_cancel, Int.dvd_iff_emod_eq_zero] at e
    rw [List.mem_range] at hi
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
  · intro h
    rw [Int.dvd_iff_emod_eq_zero] at h
    have := Int.emod_nonneg v hp.ne'
    have := Int.emod_lt_of_pos v hp
    refine ⟨(v % (m : ℤ)).toNat - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [show (↑((v % (m : ℤ)).toNat - 1) : ℤ) + 1 = v % m by omega,
      Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]

def opposite (L : ℕ) (a : Atom) : DNF :=
  let (s,n,m,t) := a
  if m = 0 then [[bound L (!s,n,0,(false,1,0) :: mulTerm 1 true t)]]
  else (List.range (m-1)).map fun i => [bound L (s,n,m,(true,i+1,0) :: t)]

@[simp] theorem value_const (y : Env) (s : Bool) (n : ℕ) (t : Term) :
    value y ((s,n,0)::t) = signed s n + value y t := by simp [value]

theorem opposite_ok (y : Env) (x : ℤ) (L : ℕ) (a : Atom)
    (hl : 0 < L) (hd : factor a ∣ L) :
    sat y (L*x) (opposite L a) ↔ ¬ holds y x a := by
  obtain ⟨s,n,m,t⟩ := a
  have hb (b : Bool) (k : ℕ) (u : Term) := bound_ok y x L (b,n,k,u) hl hd
  by_cases hm : m = 0
  · simp only [opposite, ite_eq_left hm, sat, List.mem_singleton, exists_eq_left,
      forall_eq, hb, holds, test, value_const, value_mul]
    cases s <;> simp [signed] <;> omega
  simp only [opposite, ite_eq_right hm, sat, List.mem_map, exists_exists_and_eq_and,
    List.mem_singleton, forall_eq, hb, holds, test, value_const]
  rw [← residues m _ (by omega)]
  simp [signed, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

def meet (d e : DNF) : DNF :=
  d.flatMap fun c => e.map fun b => c ++ b

theorem meet_ok (y : Env) (z : ℤ) (d e : DNF) :
    sat y z (meet d e) ↔ sat y z d ∧ sat y z e := by
  simp only [sat, meet, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_,⟨c,hc,b,hb,rfl⟩,h⟩
    exact ⟨⟨c,hc,fun a ha => h a (List.mem_append.mpr (.inl ha))⟩,⟨b,hb,fun a ha => h a (List.mem_append.mpr (.inr ha))⟩⟩
  · rintro ⟨⟨c,hc,h⟩,⟨b,hb,k⟩⟩
    exact ⟨_,⟨c,hc,b,hb,rfl⟩,fun a ha => (List.mem_append.mp ha).elim (h a) (k a)⟩

theorem join_ok (y : Env) (z : ℤ) (d e : DNF) :
    sat y z (d ++ e) ↔ sat y z d ∨ sat y z e := by
  simp [sat, or_and_right, exists_or]

abbrev Table := List (DNF × DNF)
def wire (s : Table) (i : ℕ) := s.getD i ([],[[]])

def step (L : ℕ) (g : Gate) (s : Table) : DNF × DNF :=
  let a := g.2.1
  let p := wire s g.2.2.1
  let q := wire s g.2.2.2
  cond g.1 ([[bound L a]], opposite L a) (p.2 ++ q.2, meet p.1 q.1)

def table (L : ℕ) (f : Formula) : Table :=
  f.foldr (fun g s => step L g s :: s) []

def scale (f : Formula) : ℕ := f.foldr (fun g l => factor g.2.1 * l) 1

def normalize (f : Formula) := (scale f, (wire (table (scale f) f) 0).1)

theorem scale_pos (f : Formula) : 0 < scale f := by
  induction f with
  | nil => exact Nat.one_pos
  | cons g f ih =>
    exact Nat.mul_pos (show 0 < factor g.2.1 by unfold factor; split <;> omega) ih

theorem table_ok (y : Env) (x : ℤ) (L : ℕ) (hl : 0 < L)
    (f : Formula) (hd : scale f ∣ L) (i : ℕ) :
    (sat y (L*x) (wire (table L f) i).1 ↔ (run y x f).getD i False) ∧
    (sat y (L*x) (wire (table L f) i).2 ↔ ¬ (run y x f).getD i False) := by
  induction f generalizing i with
  | nil => simp [wire, table, run, sat, List.getD]
  | cons g f ih =>
    change factor g.2.1 * scale f ∣ L at hd
    have ha := dvd_trans (dvd_mul_right _ _) hd
    specialize ih (dvd_trans (dvd_mul_left _ _) hd)
    cases i with
    | succ i => exact ih i
    | zero =>
      obtain ⟨b,a,j,k⟩ := g
      change (sat y (L*x) (step L (b,a,j,k) (table L f)).1 ↔
        (if b then holds y x a else ¬ ((run y x f).getD j False ∧ (run y x f).getD k False))) ∧
        (sat y (L*x) (step L (b,a,j,k) (table L f)).2 ↔
        ¬ (if b then holds y x a else ¬ ((run y x f).getD j False ∧ (run y x f).getD k False)))
      cases b
      · simp [step, join_ok, meet_ok, (ih j).1, (ih j).2, (ih k).1, (ih k).2, ← imp_iff_not_or]
      · simp only [step, Bool.cond_true, ite_true, opposite_ok y x L a hl ha]
        simp only [sat, List.mem_singleton, exists_eq_left, forall_eq, bound_ok y x L a hl ha, iff_self, and_self]

open Primrec

theorem mulTerm_pr : Primrec (fun p : ℕ × Bool × Term => mulTerm p.1 p.2.1 p.2.2) := by
  unfold mulTerm
  refine list_map (snd.comp snd) ?_
  unfold Primrec₂
  exact pair (Primrec.cond (fst.comp (snd.comp fst)) (Primrec.not.comp (fst.comp snd))
    (fst.comp snd)) (pair (nat_mul.comp (fst.comp fst) (fst.comp (snd.comp snd)))
      (snd.comp (snd.comp snd)))

theorem bound_pr : Primrec₂ bound := by
  have s : Primrec (fun p : ℕ × Atom => p.2.1) := fst.comp snd
  have n : Primrec (fun p : ℕ × Atom => p.2.2.1) := fst.comp (snd.comp snd)
  have m : Primrec (fun p : ℕ × Atom => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have t : Primrec (fun p : ℕ × Atom => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have h := nat_div.comp fst n
  exact Primrec.ite (Primrec.eq.comp n (const 0)) (pair (const 2) (pair m t))
    (pair (Primrec.ite (Primrec.eq.comp m (const 0))
      (Primrec.cond s (const 0) (const 1)) (const 3))
      (pair (nat_sub.comp (nat_mul.comp h m) (const 1))
        (mulTerm_pr.comp (pair h (pair (Primrec.not.comp s) t)))))

theorem single_pr {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Primrec f) : Primrec (fun a => [f a]) :=
  list_cons.comp hf (const [])

theorem opposite_pr : Primrec₂ opposite := by
  have s : Primrec (fun p : ℕ × Atom => p.2.1) := fst.comp snd
  have n : Primrec (fun p : ℕ × Atom => p.2.2.1) := fst.comp (snd.comp snd)
  have m : Primrec (fun p : ℕ × Atom => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have t : Primrec (fun p : ℕ × Atom => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  unfold Primrec₂ opposite
  refine Primrec.ite (Primrec.eq.comp m (const 0)) ?_ ?_
  · exact single_pr (single_pr (bound_pr.comp fst (pair (Primrec.not.comp s)
      (pair n (pair (const 0) (list_cons.comp (const (false,1,0))
        (mulTerm_pr.comp (pair (const 1) (pair (const true) t)))))))))
  · refine list_map (list_range.comp (nat_sub.comp m (const 1))) ?_
    exact (single_pr (bound_pr.comp (fst.comp fst) (pair (s.comp fst)
      (pair (n.comp fst) (pair (m.comp fst) (list_cons.comp
        (pair (const true) (pair (succ.comp snd) (const 0))) (t.comp fst))))))).to₂

theorem meet_pr : Primrec₂ meet := by
  unfold Primrec₂ meet
  refine list_flatMap fst ?_
  unfold Primrec₂
  refine list_map (snd.comp fst) ?_
  exact (list_append.comp (snd.comp fst) snd).to₂

theorem wire_pr : Primrec₂ wire := list_getD ([],[[]])

theorem step_pr : Primrec (fun p : ℕ × Gate × Table => step p.1 p.2.1 p.2.2) := by
  have g : Primrec (fun p : ℕ × Gate × Table => p.2.1) := fst.comp snd
  have s : Primrec (fun p : ℕ × Gate × Table => p.2.2) := snd.comp snd
  have a := fst.comp (snd.comp g)
  have p := wire_pr.comp s (fst.comp (snd.comp (snd.comp g)))
  have q := wire_pr.comp s (snd.comp (snd.comp (snd.comp g)))
  exact Primrec.cond (fst.comp g)
    (pair (single_pr (single_pr (bound_pr.comp fst a))) (opposite_pr.comp fst a))
    (pair (list_append.comp (snd.comp p) (snd.comp q))
      (meet_pr.comp (fst.comp p) (fst.comp q)))

theorem table_pr : Primrec₂ table := by
  unfold Primrec₂ table
  refine list_foldr (h := fun (p : ℕ × Formula) (q : Gate × Table) => step p.1 q.1 q.2 :: q.2) snd (const ([] : Table)) ?_
  exact (list_cons.comp (step_pr.comp (pair (fst.comp fst) snd)) (snd.comp snd)).to₂

theorem factor_pr : Primrec factor := by
  have n : Primrec (fun a : Atom => a.2.1) := fst.comp snd
  exact Primrec.ite (Primrec.eq.comp n (const 0)) (const 1) n

theorem scale_pr : Primrec scale := by
  unfold scale
  refine list_foldr (h := fun (_ : Formula) (q : Gate × ℕ) => factor q.1.2.1 * q.2) Primrec.id (const 1) ?_
  exact (nat_mul.comp (factor_pr.comp (fst.comp (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂

theorem normalize_pr : Primrec normalize :=
  pair scale_pr (fst.comp (wire_pr.comp (table_pr.comp scale_pr Primrec.id) (const 0)))

theorem normalization : Normalization := by
  refine ⟨normalize, normalize_pr, fun f => ⟨scale_pos f, fun y => ?_⟩⟩
  have he (x : ℤ) : eval y x f ↔ normal y ((normalize f).1 * x) (normalize f) :=
    ((table_ok y x (scale f) (scale_pos f) f dvd_rfl 0).1.symm).trans
      ⟨fun h => ⟨dvd_mul_right _ _, h⟩, And.right⟩
  refine ⟨he, ?_, ?_⟩
  · rintro ⟨x,hx⟩
    exact ⟨_, (he x).mp hx⟩
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := hz.1
    exact ⟨x,(he x).mpr hz⟩

end PC2D1.FND05.Affine
