import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciHeatTerms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

noncomputable section
namespace IndexGeometry.GEO12.RicciWiring
open Geometry RicciBounds Function
variable {M : Manifold} {x : M} {k m : ℕ}

section Raise
variable {a b c : ℕ}
def skip : Fin a ⊕ Fin b → Fin (a+1) ⊕ Fin b :=
  Sum.elim (fun i => .inl i.succ) Sum.inr

def liftBoth {d : ℕ} (e : (Fin a ⊕ Fin b) ≃ (Fin c ⊕ Fin d)) :
    Fin (a+1) ⊕ Fin b → Fin (c+1) ⊕ Fin d :=
  Sum.elim (Fin.cons (.inl 0) (fun i => skip (e (.inl i)))) (fun i => skip (e (.inr i)))

lemma lift_skip {d : ℕ} (e : (Fin a ⊕ Fin b) ≃ (Fin c ⊕ Fin d)) (j : Fin a ⊕ Fin b) :
    liftBoth e (skip j) = skip (e j) := by cases j <;> rfl

lemma lift_cancel {d : ℕ} (e : (Fin a ⊕ Fin b) ≃ (Fin c ⊕ Fin d)) (j) :
    liftBoth e.symm (liftBoth e j) = j := by
  have aux (i) : liftBoth e.symm (liftBoth e (skip i)) = skip i := by
    rw [lift_skip,lift_skip,Equiv.symm_apply_apply]
  rcases j with j|j
  · cases j using Fin.cases with
    | zero => rfl
    | succ j => exact aux (.inl j)
  · exact aux (.inr j)

def raiseLeft {d : ℕ} (e : (Fin a ⊕ Fin b) ≃ (Fin c ⊕ Fin d)) :
    (Fin (a+1) ⊕ Fin b) ≃ (Fin (c+1) ⊕ Fin d) :=
  ⟨liftBoth e,liftBoth e.symm,lift_cancel e,lift_cancel e.symm⟩

lemma skip_arg (p : Tangent M x) (v : Slots x c) (w : Slots x 4) (j : Fin c ⊕ Fin 4) :
    Sum.elim (Fin.cons p v : Slots x (c+1)) w (skip j) = Sum.elim v w j := by
  cases j <;> rfl
end Raise
section Wiring

def swapOut (i : Fin k) (j : Fin 4) : Equiv.Perm (Fin k ⊕ Fin 4) :=
  Equiv.swap (.inl i) (.inr j)

lemma swapOut_eval (i : Fin k) (j : Fin 4) (v : Slots x k) (w : Slots x 4) :
    Sum.elim v w ∘ swapOut i j =
    Sum.elim (update v i (w j)) (update w j (v i)) := by
  funext l
  rcases l with a|b
  · by_cases h : a = i
    · subst a; simp [swapOut]
    simp [swapOut,h,Equiv.swap_apply_of_ne_of_ne]
  · by_cases h : b = j
    · subst b; simp [swapOut]
    simp [swapOut,h,Equiv.swap_apply_of_ne_of_ne]

def wire4k (i : Fin k) (j : Fin 4) (σ : Equiv.Perm (Fin 4)) :
    (Fin 4 ⊕ Fin k) ≃ (Fin k ⊕ Fin 4) :=
  ((Equiv.sumCongr σ (Equiv.refl (Fin k))).trans (Equiv.sumComm ..)).trans (swapOut i j)

def wire5k (i : Fin k) (σ : Equiv.Perm (Fin 5)) :
    (Fin 5 ⊕ Fin k) ≃ (Fin (k+1) ⊕ Fin 4) :=
  (Equiv.sumCongr σ (Equiv.refl (Fin k))).trans
    (raiseLeft (wire4k i 2 (Equiv.refl _)))

lemma wire4k_eval (i : Fin k) (j : Fin 4) (σ : Equiv.Perm (Fin 4))
    (v : Slots x k) (w : Slots x 4) :
    Sum.elim v w ∘ wire4k i j σ =
    Sum.elim (update w j (v i) ∘ σ) (update v i (w j)) := by
  funext l
  have h := congrFun (swapOut_eval i j v w)
    (((Equiv.sumCongr σ (Equiv.refl (Fin k))).trans (Equiv.sumComm ..)) l)
  cases l <;> exact h

lemma wire5k_eval (i : Fin k) (σ : Equiv.Perm (Fin 5))
    (p : Tangent M x) (v : Slots x k) (w : Slots x 4) :
    Sum.elim (Fin.cons p v : Slots x (k+1)) w ∘ wire5k i σ =
    Sum.elim ((Fin.cons p (update w 2 (v i)) : Slots x 5) ∘ σ) (update v i (w 2)) := by
  have he := wire4k_eval i 2 (Equiv.refl _) v w
  let e := wire4k i 2 (Equiv.refl _)
  have f (l : Fin 5) :
      Sum.elim (Fin.cons p v : Slots x (k+1)) w (raiseLeft e (.inl l)) =
      (Fin.cons p (update w 2 (v i)) : Slots x 5) l := by
    cases l using Fin.cases with
    | zero => rfl
    | succ r => exact (skip_arg p v w (e (.inl r))).trans (congrFun he (.inl r))
  funext l
  rcases l with a|b
  · exact f (σ a)
  · exact (skip_arg p v w (e (.inr b))).trans (congrFun he (.inr b))
end Wiring

private def outerWire (i : Fin (k+1)) :=
  (wire4k i 2 (Equiv.swap 0 1)).trans (swapOut 0 1)

private def innerWire (i : Fin k) :=
  (wire4k i.succ 2 (Equiv.refl _)).trans (swapOut 0 0)

variable (p : Tangent M x) (v : Slots x k) (a b r s : Tangent M x)

private lemma outer_eval (i : Fin (k+1)) :
    Sum.elim (Fin.cons p v : Slots x (k+1)) ![a,b,r,s] ∘ outerWire i =
      Sum.elim ![p,a,(Fin.cons b v : Slots x (k+1)) i,s]
        (update (Fin.cons b v : Slots x (k+1)) i r) := by
  change (Sum.elim (Fin.cons p v : Slots x (k+1)) ![a,b,r,s] ∘ swapOut 0 1) ∘
    wire4k i 2 (Equiv.swap 0 1) = _
  rw [swapOut_eval, Fin.update_cons_zero, wire4k_eval]
  apply congrArg₂ Sum.elim
  · funext j
    fin_cases j <;> rfl
  · rfl

private lemma rate_eval (i : Fin k) :
    Sum.elim (Fin.cons p v : Slots x (k+1)) ![a,b,r,s] ∘ wire5k i (Equiv.swap 0 1) =
      Sum.elim ![a,p,b,v i,s] (update v i r) := by
  rw [wire5k_eval]
  apply congrArg₂ Sum.elim
  · funext j
    fin_cases j <;> rfl
  · rfl

private lemma inner_eval (i : Fin k) :
    Sum.elim (Fin.cons p v : Slots x (k+1)) ![a,b,r,s] ∘ innerWire i =
      Sum.elim ![p,b,v i,s] (Fin.cons a (update v i r) : Slots x (k+1)) := by
  change (Sum.elim (Fin.cons p v : Slots x (k+1)) ![a,b,r,s] ∘ swapOut 0 0) ∘
    wire4k i.succ 2 (Equiv.refl _) = _
  rw [swapOut_eval, Fin.update_cons_zero, wire4k_eval, ← Fin.cons_update]
  apply congrArg₂ Sum.elim
  · funext j
    fin_cases j <;> rfl
  · rfl

section
variable (g : RiemannianMetric M) (y : M)

private lemma trace_sum {n : ℕ} (F : Fin n → Tangent M y → Tangent M y → ℝ) :
    traceMetric g y (fun u w => ∑ i, F i u w) = ∑ i, traceMetric g y (F i) := by
  simp only [traceMetric, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma trace_add (F H : Tangent M y → Tangent M y → ℝ) :
    traceMetric g y (fun u w => F u w + H u w) = traceMetric g y F + traceMetric g y H := by
  simp only [traceMetric, mul_add, Finset.sum_add_distrib]

private lemma trace_neg (F : Tangent M y → Tangent M y → ℝ) :
    traceMetric g y (fun u w => -F u w) = -traceMetric g y F := by
  simp only [traceMetric, mul_neg, Finset.sum_neg_distrib]
end

private def outerTerm (i : Fin (4+(m+1))) : Term (m+1) :=
  ⟨0,m+1,Nat.zero_add _, -1, outerWire (k := 4+m) i⟩

private def rateTerm (i : Fin (4+m)) : Term (m+1) :=
  ⟨1,m,Nat.add_comm 1 m, -1, wire5k i (Equiv.swap 0 1)⟩

private def innerTerm (i : Fin (4+m)) : Term (m+1) :=
  ⟨0,m+1,Nat.zero_add _, -1, innerWire i⟩

theorem heatTerms : heatTermsSpec := by
  intro m
  refine ⟨List.ofFn (outerTerm (m := m)) ++
    (List.ofFn (rateTerm (m := m)) ++ List.ofFn (innerTerm (m := m))), ?_⟩
  intro M g x p v
  simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn]
  simp only [comp_apply, outerTerm, rateTerm, innerTerm]
  simp only [Term.eval, neg_one_mul]
  simp only [outer_eval p v, rate_eval p v, inner_eval p v]
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp only [sub_eq_add_neg, trace_add, trace_neg, trace_sum,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_add]
  rfl
end IndexGeometry.GEO12.RicciWiring
