import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.AdditionReader
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.NonstandardSeparator
import Mathlib.Computability.RE

namespace PC2D1.FND05.AdditionReader
open FND04 Arithmetic PABase NonstandardSeparator Enumeration

section
variable [(lang []).Structure ℕ]

theorem plus_eq (x y : ℕ) : plus x y = A x y := by
  simp only [plus,ea,ev,ite_true,show (1 : ℕ) ≠ 0 by decide,ite_false]

theorem zero_eq : num 0 = (Z : ℕ) := by rw [num,numeral,ez]
theorem succ_eq (n : ℕ) : num (n+1) = S (num n) := by rw [num,numeral,es]; rfl

variable [hPA : Fact (Hilbert.Models PA ℕ)]
include hPA

theorem bounded (x d : ℕ) : R x (num d) ↔ ∃ r < d, x = num r := by
  induction d with
  | zero =>
    rw [zero_eq]
    exact ⟨fun h => (excl h (botD x)).elim, by simp⟩
  | succ d ih =>
    rw [succ_eq]
    change D (S x) (S (num d)) ↔ _
    rw [succD]
    constructor
    · intro h
      rcases splitD h with l|e
      · obtain ⟨r,hr,hx⟩ := ih.mp l
        exact ⟨r,Nat.lt_succ_of_lt hr,hx⟩
      · exact ⟨d,Nat.lt_succ_self _,e⟩
    · rintro ⟨r,hr,rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with l|rfl
      · exact weakR (ih.mpr ⟨r,l,rfl⟩)
      · exact reflD _

theorem positiveNum {d : ℕ} (hd : 0 < d) : R (Z : ℕ) (num d) :=
  (bounded _ _).mpr ⟨0,hd,zero_eq.symm⟩

theorem multiple (x k : ℕ) : copies plus (num 0) x k = B x (num k) := by
  induction k with
  | zero => rw [zero_eq,bz]; rfl
  | succ k ih =>
    change plus (copies plus (num 0) x k) x = _
    rw [plus_eq,ih,succ_eq,bsu]

theorem countOnes (k : ℕ) : copies plus (num 0) (num 1) k = num k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change plus (copies plus (num 0) (num 1) k) (num 1) = _
    rw [plus_eq,ih,succ_eq k,succ_eq 0,zero_eq,asu,az]

theorem existsHit (u d : ℕ) (hd : 0 < d) :
    ∃ c, hit plus (num 0) (num 1) u d c := by
  obtain ⟨q,_,x,_,e,l⟩ := hasDiv _ (positiveNum hd) u
  obtain ⟨r,hr,rfl⟩ := (bounded x d).mp l
  refine ⟨Nat.pair q r,?_⟩
  rw [hit,Nat.unpair_pair,multiple,countOnes,plus_eq]
  exact ⟨hr,e⟩

theorem hitCorrect {u d c : ℕ} (hd : 0 < d)
    (h : hit plus (num 0) (num 1) u d c) :
    (Nat.unpair c).2 = 0 ↔ test u (num d) := by
  rw [hit,multiple,countOnes,plus_eq] at h
  simp only [test,eb,ev,ite_true,show (1 : ℕ) ≠ 0 by decide,ite_false]
  obtain ⟨l,e⟩ := h
  constructor
  · intro hz
    rw [hz,zero_eq,az] at e
    exact ⟨_,e⟩
  · rintro ⟨p,hp⟩
    have div₁ : PABase.Div u (num d) (Nat.unpair c).1 (num (Nat.unpair c).2) :=
      ⟨e,(bounded _ _).mpr ⟨_,l,rfl⟩⟩
    have div₂ : PABase.Div u (num d) p Z := ⟨by rw [az,hp],positiveNum hd⟩
    have eq := (uniqueDiv div₁ div₂).2
    by_contra ne
    have lt := positiveNum (Nat.pos_of_ne_zero ne)
    rw [eq] at lt
    exact excl lt (reflD _)
end

theorem computableCopies {op : ℕ → ℕ → ℕ} (hop : Computable₂ op) (z : ℕ) :
    Computable₂ (copies op z) := by
  exact Computable.nat_rec (h := fun a : ℕ × ℕ => fun b : ℕ × ℕ => op b.2 a.1)
    .snd (.const z) (hop.comp (.comp .snd .snd) (.comp .fst .fst)).to₂

theorem computableHit {op : ℕ → ℕ → ℕ} (hop : Computable₂ op) (z o u : ℕ)
    {m : ℕ → ℕ} (hm : Computable m) :
    ComputablePred (fun a : ℕ × ℕ => hit op z o u (m a.1) a.2) := by
  have hq : Computable (fun a : ℕ × ℕ => (Nat.unpair a.2).1) :=
    Computable.fst.comp (Computable.unpair.comp .snd)
  have hr : Computable (fun a : ℕ × ℕ => (Nat.unpair a.2).2) :=
    Computable.snd.comp (Computable.unpair.comp .snd)
  have hc := computableCopies hop z
  have he := hop.comp (hc.comp hq (hm.comp .fst)) (hc.comp (.const o) hr)
  have hl := Primrec.nat_lt.decide.to_comp.comp hr (hm.comp .fst)
  have hu := Primrec.eq.decide.to_comp.comp (.const u) he
  refine ComputablePred.computable_iff.mpr ⟨_,Primrec.and.to_comp.comp hl hu,?_⟩
  funext a
  simp [hit]

theorem reader : Spec.reader := by
  intro s h hplus u m hm pos
  haveI : Fact (Hilbert.Models PA ℕ) := ⟨h⟩
  let P := fun n => hit plus (num 0) (num 1) u (m n)
  letI : DecidableRel P := fun n c => by unfold P hit; infer_instance
  have ex : ∀ n, ∃ c, P n c := fun n => existsHit u _ (pos n)
  let f := fun n => Nat.find (ex n)
  have hf : Computable f :=
    Computable.find (P := P) (computableHit hplus _ _ u hm) ex
  have ok (n : ℕ) : (Nat.unpair (f n)).2 = 0 ↔ test u (num (m n)) :=
    hitCorrect (pos n) (Nat.find_spec (ex n))
  refine ⟨⟨f,hf,fun n => ⟨Nat.find_spec (ex n),fun _ => Nat.find_min (ex n),ok n⟩⟩,?_⟩
  have hr := Computable.snd.comp (Computable.unpair.comp hf)
  have hb := Primrec.eq.decide.to_comp.comp hr (.const 0)
  refine ⟨_,Computable.cond hb (.const 1) (.const 0),fun n => ?_⟩
  change (test u (num (m n)) → _) ∧ (¬ test u (num (m n)) → _)
  rw [← ok]
  constructor <;> intro hn <;> simp [hn]

end PC2D1.FND05.AdditionReader
