import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MultiplicationReader
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.NonstandardSeparator
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PowerFactors
import Mathlib.Computability.RE

namespace PC2D1.FND05.MultiplicationReader
open FND04 Arithmetic HilbertSyntax PABase PARecordExist NonstandardSeparator Enumeration
open Graph FiniteRecords PowerFactors
set_option maxHeartbeats 1000000

variable [s : (lang []).Structure ℕ]

theorem search (ht : Computable₂ times) (c : ℕ) (m : ℕ → ℕ) (hm : Computable m)
    (hex : ∀ n, ∃ y r, hit c (m n) y r) :
    ∃ f : ℕ → ℕ × ℕ, Computable f ∧ ∀ n, hit c (m n) (f n).1 (f n).2 := by
  have hp : Computable₂ repeatMul :=
    (Computable.nat_rec (h := fun p : ℕ × ℕ => fun q : ℕ × ℕ => times q.2 p.1)
      .snd (.const (num 1)) (ht.comp (.comp .snd .snd) (.comp .fst .fst)).to₂).to₂
  let P := fun n k : ℕ => hit c (m n) k.unpair.1 k.unpair.2
  have h : ∀ n, ∃ k, P n k := by
    intro n
    obtain ⟨y,r,e⟩ := hex n
    exact ⟨Nat.pair y r,by simpa [P] using e⟩
  have check : PrimrecPred (fun t : ℕ × ℕ × ℕ => t.1 < t.2.1 ∧ t.2.2 = c) :=
    (Primrec.nat_lt.comp .fst (.comp .fst .snd)).and
      (Primrec.eq.comp (.comp .snd .snd) (.const c))
  have hc : ComputablePred (fun t : ℕ × ℕ => P t.1 t.2) := by
    let a : ℕ × ℕ → ℕ × ℕ := fun t => t.2.unpair
    have ha : Computable a := Computable.unpair.comp .snd
    have hy := Computable.fst.comp ha
    have hr := Computable.snd.comp ha
    have hd : Computable (fun t : ℕ × ℕ => m t.1) := hm.comp .fst
    exact (check.decide.to_comp.comp (hr.pair (hd.pair
      (ht.comp (hp.comp hy hd) (hp.comp (.const (num 2)) hr))))).computablePred
  classical
  exact ⟨_, Computable.unpair.comp (Computable.find (P := P) hc h), fun n => Nat.find_spec (h n)⟩

theorem times_eq (x y : ℕ) : times x y = B x y := by simp [times,eb,ev]
theorem numZ : num 0 = Z := by simp [num,numeral,ez]
theorem numS (n : ℕ) : num (n+1) = S (num n) := by simp [num,numeral,es]
theorem numOne : num 1 = S Z := by rw [numS,numZ]
theorem numTwo : num 2 = S (S Z) := by rw [numS,numOne]

variable [pa : Fact (Hilbert.Models PA ℕ)]
include pa

theorem below (x : ℕ) : ∀ n : ℕ, R x (num n) ↔ ∃ j < n, x = num j := by
  intro n
  induction n with
  | zero =>
    rw [numZ]
    exact ⟨fun h => (excl h (botD x)).elim, by simp⟩
  | succ n ih =>
    rw [numS,R,succD]
    constructor
    · intro h
      rcases splitD h with h|h
      · obtain ⟨j,hj,e⟩ := ih.mp h
        exact ⟨j,by omega,e⟩
      exact ⟨n,by omega,h⟩
    · rintro ⟨j,hj,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
      · exact weakR (ih.mpr ⟨j,l,e⟩)
      rw [e]
      exact reflD _

abbrev presentation (s : (lang []).Structure ℕ) (h : @Hilbert.Models _ PA ℕ s inferInstance) :
    Model := ⟨ℕ,s,inferInstance,⟨h⟩⟩

local notation "M" => presentation s pa.out
local notation "E" => powM (N := M)

theorem repeated (x n : ℕ) : repeatMul x n = E x (num n) := by
  induction n with
  | zero =>
    rw [numZ,powZ]
    exact numOne
  | succ n ih =>
    rw [numS,powS]
    change times (repeatMul x n) x = B _ _
    rw [times_eq,ih]

omit pa s in
theorem record {N : Model} (u : N) :
    sat (fun i => if i = 0 then u else powM dbl u) doubling := by
  have h := (powerIff dbl u _).mpr rfl
  obtain ⟨b,d,⟨a,ha,rfl⟩,step,last⟩ := h
  simp [doubling,exn,conjn,alln,impn,ltn,readSat,ev,es,ez,eb,two]
  refine ⟨b,d,ha,?_,last⟩
  intro i hi
  obtain ⟨x,y,hx,hy,rfl⟩ := step i hi
  exact ⟨x,hx,hy⟩

local notation "C" => powM (N := M) dbl

theorem positiveNum {m : ℕ} (hm : 0 < m) : R Z (num m) :=
  (below Z m).mpr ⟨0,hm,numZ.symm⟩

theorem hit_iff (u m y r : ℕ) :
    hit (C u) m y r ↔ r < m ∧ B (E y (num m)) (C (num r)) = C u := by
  rw [hit,times_eq,repeated,repeated,numTwo]

theorem success (u m : ℕ) (hm : 0 < m) : ∃ y r, hit (C u) m y r := by
  obtain ⟨q,_,t,_,e,ht⟩ := hasDiv _ (positiveNum hm) u
  obtain ⟨r,hr,rfl⟩ := (below t m).mp ht
  refine ⟨C q,r,(hit_iff ..).mpr ⟨hr,?_⟩⟩
  rw [e,powSum,powProduct]
  rfl

theorem correct (u m y r : ℕ) (hm : 0 < m) (h : hit (C u) m y r) :
    test u (num m) ↔ r = 0 := by
  obtain ⟨hr,e⟩ := (hit_iff ..).mp h
  have hr' := (below (num r) m).mpr ⟨r,hr,rfl⟩
  obtain ⟨z,_,hz⟩ := recover (N := M) u (num m) (num r) y (positiveNum hm) hr' e
  simp only [test,eb,ev,ite_true,show (1 : ℕ) ≠ 0 by decide,ite_false]
  constructor
  · rintro ⟨q,hq⟩
    have h0 : PABase.Div u (num m) q Z := ⟨by rw [az,hq],positiveNum hm⟩
    have eq : num r = Z := (uniqueDiv hz h0).2
    cases r with
    | zero => rfl
    | succ r => rw [numS] at eq; exact (nz _ eq).elim
  · rintro rfl
    have eq : u = A (B z (num m)) (num 0) := hz.1
    rw [numZ,az] at eq
    exact ⟨z,eq⟩

omit pa s in
theorem reader : expected := by
  intro s h ht u
  let _ : Fact (Hilbert.Models PA ℕ) := ⟨h⟩
  refine ⟨powM (N := presentation s h) dbl u, record (N := presentation s h) u, ?_⟩
  intro m hm pos
  obtain ⟨f,hf,hitf⟩ := search ht _ m hm (fun n => success u _ (pos n))
  refine ⟨⟨f,hf,hitf⟩,fun n y r => correct u _ y r (pos n),?_⟩
  have bit : Primrec (fun r : ℕ => if r = 0 then 1 else (0 : ℕ)) :=
    Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 0)
  refine ⟨_,bit.to_comp.comp (Computable.snd.comp hf),fun n => ?_⟩
  have iff' : n ∈ {k | test u (num (m k))} ↔ (f n).2 = 0 :=
    correct u _ _ _ (pos n) (hitf n)
  exact ⟨fun hn => ite_eq_left (iff'.mp hn),fun hn => ite_eq_right (mt iff'.mpr hn)⟩

end PC2D1.FND05.MultiplicationReader
