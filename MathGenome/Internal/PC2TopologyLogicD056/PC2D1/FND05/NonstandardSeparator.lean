import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.NonstandardSeparator
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.QSeparation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PARecordExist

namespace PC2D1.FND05.NonstandardSeparator
open FND04 Arithmetic HilbertSyntax PABase PARecordExist PAUnits Enumeration Function
set_option maxHeartbeats 2000000

section
attribute [local instance] PAUnits.modelRing
attribute [local simp] ez es ea eb ev eqn impn alln exn conjn negn ltn readSat
variable {M : Type} [(lang []).Structure M] [Nonempty M] [hm : Fact (Hilbert.Models PA M)]
include hm

def HoldsAt (a : F) (i : M) := sat (fun _ => i) a

def Ready (a : F) (k : M) :=
  ∃ b d p u : M, Read b d Z 1 ∧ Read b d k p ∧ R Z p ∧
    ∀ i, R i k → ∃ x, Read b d i x ∧ Read b d (S i) (x*S x) ∧
      DivBy (S x) p ∧ (HoldsAt a i → Cong u 0 (S x)) ∧ (¬ HoldsAt a i → Cong u 1 (S x))

theorem stage_iff (a : F) (ρ : ℕ → M) :
    sat ρ (stage a) ↔ Ready a (ρ 0) := by
  simp [Ready,stage, divides, congruent, one, subSat, -and_imp]
  rfl

theorem extendRecord (b d j u : M) :
    ∃ d' b', (∀ i, R i j → ∀ w, Read b d i w → Read b' d' i w) ∧ Read b' d' j u := by
  simpa using appendM (fun i => if i = 2 then j else if i = 20 then b else if i = 21 then d else u)

theorem retain {u r m p : M} (t : M) (hp : DivBy m p) (h : Cong u r m) :
    Cong (u+p*t) r m := by
  obtain ⟨q,rfl⟩ := hp
  obtain ⟨x,y,e⟩ := h
  refine ⟨x,y+q*t,?_⟩
  calc
    _ = u+x*m+q*t*m := by ring
    _ = _ := by rw [e]; ring

theorem plusOne (x : M) : S x = x+1 := by
  change S x = A x (S Z)
  rw [asu,az]

theorem nextStage (a : F) (k : M) (h : Ready a k) : Ready a (S k) := by
  classical
  obtain ⟨b,d,p,u,h0,hk,hp,old⟩ := h
  obtain ⟨d',b',keep,last⟩ := extendRecord b d (S k) (p*S p)
  have inv : UnitM p (S p) := by
    refine ⟨p,1,p,?_⟩
    rw [plusOne]; ring
  obtain ⟨t,ht⟩ := adjust (positive (nz p)) inv u (if HoldsAt a k then 0 else 1)
  have pp : R Z (p*S p) := by
    have l := timesR (positive (nz p)) hp
    rw [zb] at l
    exact l
  refine ⟨b',d',p*S p,u+p*t,keep _ (succD.mpr (botD k)) _ h0,last,pp,?_⟩
  intro i hi
  rcases splitD (succD.mp hi) with lt|rfl
  · obtain ⟨x,hx,hy,dv,hg,hn⟩ := old i lt
    refine ⟨x,keep _ (transD lt (weakR (show R k (S k) from reflD _))) _ hx,
      keep _ (succD.mpr lt) _ hy,?_,fun g => retain t dv (hg g),fun g => retain t dv (hn g)⟩
    rw [mul_comm]
    exact dvdScale _ dv
  · exact ⟨p,keep _ (reflD _) _ hk,last,⟨p,rfl⟩,
      fun g => by simpa [g] using ht,fun g => by simpa [g] using ht⟩

theorem readyAll (a : F) : ∀ k : M, Ready a k := by
  refine ind (stage a) 0 (fun _ => (Z : M)) (Ready a) (by intro m; rw [stage_iff,update_self]) ?_ ?_
  · obtain ⟨d,b,_,h⟩ := extendRecord (Z : M) Z Z 1
    exact ⟨b,d,1,0,h,h,reflD _,fun i hi => (excl hi (botD i)).elim⟩
  · exact nextStage a

omit hm in
theorem internal : Spec.internal := by
  intro a
  apply prove
  intro N _ _ _ ρ
  exact (stage_iff a ρ).mpr (readyAll a _)
end

def partialProduct : ℕ → ℕ := Nat.rec 1 (fun _ x => x * (x+1))
def modulusAt (n : ℕ) := partialProduct n + 1

theorem productStep (n : ℕ) : partialProduct (n+1) = partialProduct n * modulusAt n := rfl

theorem productPositive (n : ℕ) : 0 < partialProduct n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [productStep]; exact Nat.mul_pos ih (Nat.succ_pos _)

theorem productEq (n : ℕ) :
    partialProduct n = ∏ i ∈ Finset.range n, modulusAt i := by
  induction n with
  | zero => rw [Finset.prod_range_zero]; rfl
  | succ n ih => rw [productStep, Finset.prod_range_succ, ih]

theorem modulusPR : Primrec modulusAt :=
  Primrec.succ.comp (Primrec.nat_rec₁ (f := fun _ x : ℕ => x*(x+1)) 1
    (Primrec.nat_mul.comp .snd (Primrec.succ.comp .snd)).to₂)

section
attribute [local instance] PAUnits.modelRing
variable {M : Type} [(lang []).Structure M] [Nonempty M] [hm : Fact (Hilbert.Models PA M)]
include hm

theorem realizeNat (ρ : ℕ → M) (n : ℕ) :
    (numeral (P := []) n).realize ρ = (n : M) := by
  induction n with
  | zero => rw [numeral,ez,Nat.cast_zero]; rfl
  | succ n ih => rw [numeral,es,ih,plusOne,Nat.cast_succ]

theorem standardBelow (k : M) (hk : ∀ n : ℕ, k ≠ (n : M)) (n : ℕ) : R (n : M) k := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact positive (by change k ≠ (0 : M); simpa using hk 0)
  | succ n ih =>
    rw [Nat.cast_succ,← plusOne]
    apply (splitD ih).resolve_right
    intro h
    apply hk (n+1)
    rw [Nat.cast_succ,← plusOne,h]

theorem standardMod (n : ℕ) : (modulusAt n : M) = S (partialProduct n : M) := by
  rw [modulusAt,Nat.cast_succ,plusOne]

theorem modulusNeOne (n : ℕ) : (modulusAt n : M) ≠ 1 := by
  rw [standardMod]
  intro e
  have h : (partialProduct n : M) = Z := inj e
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (productPositive n).ne'
  rw [hj,Nat.cast_succ,← plusOne] at h
  exact nz _ h

theorem residueZero {u m : M} (h : Cong u 0 m) : DivBy m u := by
  obtain ⟨x,y,e⟩ := h
  rw [zero_add] at e
  exact dvdDiff ⟨y,e⟩ ⟨x,rfl⟩

theorem residueOne {u m : M} (hm1 : m ≠ 1) (h : Cong u 1 m) : ¬ DivBy m u := by
  obtain ⟨x,y,e⟩ := h
  rintro ⟨q,hq⟩
  apply hm1
  apply dvdOne
  apply dvdDiff (b := y*m) _ ⟨y,rfl⟩
  exact ⟨q+x,by rw [← e,hq,add_mul]⟩

theorem diagonalFormula :
    ∃ a : F, ∀ n : ℕ, (n ∈ A₀ → HoldsAt a (n : M)) ∧
      (n ∈ A₁ → ¬ HoldsAt a (n : M)) := by
  obtain ⟨h0,h1,hd⟩ := C02_06.diagonal
  obtain ⟨a,_,ha⟩ := QSeparation.separation _ _ h0 h1 hd
  have hQ : Hilbert.Models (Q []) M := fun s hs => hm.out s (.inl hs)
  refine ⟨a,fun n => ?_⟩
  let η : ℕ → M := fun _ => n
  have eq : sat η (a.inst 1 (numeral n)) ↔ HoldsAt a (n : M) := by
    rw [instn,realizeNat]
    have h : update η 1 (n : M) = η := update_eq_self 1 η
    rw [h]; rfl
  exact ⟨fun h => eq.mp (Hilbert.sound ((ha n).1 h) M hQ η),
    fun h g => (negn η _).mp (Hilbert.sound ((ha n).2 h) M hQ η) (eq.mpr g)⟩

theorem modelSeparator (ρ : ℕ → M) (k : M)
    (hk : ∀ n, k ≠ (numeral (P := []) n).realize ρ) :
    ∃ u : M, Separator A₀ A₁ {n | ∃ q : M,
      u = B q ((numeral (P := []) (modulusAt n)).realize ρ)} := by
  have below := standardBelow k (fun n => by rw [← realizeNat ρ]; exact hk n)
  obtain ⟨a,ha⟩ := diagonalFormula (M := M)
  obtain ⟨b,d,p,u,h0,_,_,entries⟩ := readyAll a k
  have products (n : ℕ) : Read b d (n : M) (partialProduct n : M) := by
    induction n with
    | zero =>
      change Read b d ((0 : ℕ) : M) ((1 : ℕ) : M)
      rw [Nat.cast_zero,Nat.cast_one]
      exact h0
    | succ n ih =>
      obtain ⟨x,hx,hy,_⟩ := entries _ (below n)
      rw [sameRead hx ih] at hy
      rw [Nat.cast_succ,← plusOne,productStep,Nat.cast_mul,standardMod]
      exact hy
  have atNum (n : ℕ) : DivBy ((numeral (P := []) (modulusAt n)).realize ρ) u ↔
      HoldsAt a (n : M) := by
    obtain ⟨x,hx,_,_,yes,no⟩ := entries _ (below n)
    rw [sameRead hx (products n),← standardMod] at yes no
    rw [realizeNat]
    exact ⟨fun h => by_contra fun g => residueOne (modulusNeOne n) (no g) h,
      fun h => residueZero (yes h)⟩
  exact ⟨u,fun n h => (atNum n).mpr ((ha n).1 h),
    Set.disjoint_left.mpr fun {n} h g => (ha n).2 g ((atNum n).mp h)⟩
end

theorem separator : Spec.separator := by
  refine ⟨modulusAt,modulusPR,modulusPR.to_comp,rfl,?_,?_,?_⟩
  · intro j
    rw [← productEq, modulusAt, Nat.add_comm (partialProduct _)]
  · intro n
    exact Nat.succ_lt_succ (productPositive n)
  · intro s hm
    rintro ⟨k,hk⟩
    haveI := Fact.mk hm
    obtain ⟨u,h⟩ := modelSeparator (fun _ => (0 : ℕ)) k hk
    refine ⟨u,?_⟩
    have et (d : ℕ) : test u d ↔ ∃ q, u = B q d := by
      simp only [test,eb,ev,ite_true,show (1 : ℕ) ≠ 0 by decide,ite_false]
    simp only [et]
    exact h

end PC2D1.FND05.NonstandardSeparator
