import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Prenex

namespace JointGeometry.OrderedRing.Formula

open Specs.GEO13_Prenex

/-- A quantifier prefix followed by a quantifier-free matrix. -/
abbrev IsPrenex : PrenexType := @PrenexShape

/-- Compute a prenex formula in the same free coordinates and with the same coefficient type. -/
def toPrenex : ConversionType := @convert

universe u v w

variable {A : Type u} {B : Type v} {R : Type w} {n m : ℕ}

private theorem pullRight_of_isQF (b : Bool) {φ ψ : Formula A n} (h : ψ.IsQF) :
    pullRight b φ ψ = join b φ ψ := by
  cases ψ <;> first | rfl | simp [IsQF, isQF] at h

private theorem pull_of_isQF (b : Bool) {φ ψ : Formula A n} (h : φ.IsQF) :
    pull b φ ψ = pullRight b φ ψ := by
  cases φ <;> first | rfl | simp [IsQF, isQF] at h

private theorem negate_of_isQF {φ : Formula A n} (h : φ.IsQF) :
    negate φ = .neg φ := by
  cases φ <;> first | rfl | simp [IsQF, isQF] at h

private theorem isQF_join (b : Bool) {φ ψ : Formula A n} (hφ : φ.IsQF) (hψ : ψ.IsQF) :
    (join b φ ψ).IsQF := by
  unfold IsQF at hφ hψ
  cases b <;> simp [join, IsQF, isQF, hφ, hψ]

theorem isPrenex_replace {φ : Formula A n} (c : A → Term B m)
    (s : Fin n → Term B m) (h : φ.IsPrenex) : (φ.replace c s).IsPrenex := by
  induction h generalizing m with
  | matrix h => exact .matrix ((isQF_replace _ _ _).2 h)
  | ex _ ih => exact .ex (ih _ _)
  | all _ ih => exact .all (ih _ _)

private theorem prenex_pullRight (b : Bool) {φ ψ : Formula A n}
    (hφ : φ.IsQF) (hψ : PrenexShape ψ) : PrenexShape (pullRight b φ ψ) := by
  induction hψ with
  | matrix hψ => rw [pullRight_of_isQF b hψ]; exact .matrix (isQF_join b hφ hψ)
  | ex _ ih => exact .ex (ih ((isQF_replace _ _ _).2 hφ))
  | all _ ih => exact .all (ih ((isQF_replace _ _ _).2 hφ))

private theorem prenex_pull (b : Bool) {φ ψ : Formula A n}
    (hφ : PrenexShape φ) (hψ : PrenexShape ψ) : PrenexShape (pull b φ ψ) := by
  induction hφ with
  | matrix hφ => rw [pull_of_isQF b hφ]; exact prenex_pullRight b hφ hψ
  | ex _ ih => exact .ex (ih (isPrenex_replace _ _ hψ))
  | all _ ih => exact .all (ih (isPrenex_replace _ _ hψ))

private theorem prenex_negate {φ : Formula A n} (h : PrenexShape φ) :
    PrenexShape (negate φ) := by
  induction h with
  | matrix h => rw [negate_of_isQF h]; exact .matrix h
  | ex _ ih => exact .all ih
  | all _ ih => exact .ex ih

theorem toPrenex_isPrenex (φ : Formula A n) : φ.toPrenex.IsPrenex := by
  induction φ with
  | atom | falsum | verum => exact .matrix rfl
  | neg φ ih => exact prenex_negate ih
  | conj φ ψ ihφ ihψ => exact prenex_pull true ihφ ihψ
  | disj φ ψ ihφ ihψ => exact prenex_pull false ihφ ihψ
  | ex φ ih => exact .ex ih
  | all φ ih => exact .all ih

section Interpretation

variable [Ring R] [LT R]

private theorem interpret_weaken (φ : Formula A n) (c : A → R) (x : Fin n → R) (t : R) :
    (φ.rename Fin.castSucc).interpret c (Fin.snoc x t) ↔ φ.interpret c x := by
  simpa only [rename, subst, Term.eval, Function.comp_apply, Fin.snoc_castSucc] using
    (interpret_replace φ Term.const (Term.var ∘ Fin.castSucc) c (Fin.snoc x t))

private theorem interpret_join (b : Bool) (φ ψ : Formula A n) (c : A → R) (x : Fin n → R) :
    (join b φ ψ).interpret c x ↔
      if b then φ.interpret c x ∧ ψ.interpret c x else φ.interpret c x ∨ ψ.interpret c x := by
  cases b <;> exact Iff.rfl

private theorem interpret_pullRight (b : Bool) (φ ψ : Formula A n) (c : A → R) (x : Fin n → R) :
    (pullRight b φ ψ).interpret c x ↔ (join b φ ψ).interpret c x := by
  induction ψ with
  | atom | falsum | verum | neg | conj | disj => exact Iff.rfl
  | ex ψ ih =>
      have h := exists_congr (fun t : R => ih (φ.rename Fin.castSucc) (Fin.snoc x t))
      refine h.trans ?_
      cases b <;> simp only [interpret_join, Bool.false_eq_true, ↓reduceIte, interpret,
        interpret_weaken, exists_or, exists_const, exists_and_left]
  | all ψ ih =>
      have h := forall_congr' (fun t : R => ih (φ.rename Fin.castSucc) (Fin.snoc x t))
      refine h.trans ?_
      cases b <;> simp only [interpret_join, Bool.false_eq_true, ↓reduceIte, interpret,
        interpret_weaken, forall_or_left, forall_and, forall_const]

private theorem interpret_pull (b : Bool) (φ ψ : Formula A n) (c : A → R) (x : Fin n → R) :
    (pull b φ ψ).interpret c x ↔ (join b φ ψ).interpret c x := by
  induction φ with
  | atom | falsum | verum | neg | conj | disj => exact interpret_pullRight b _ ψ c x
  | ex φ ih =>
      have h := exists_congr (fun t : R => ih (ψ.rename Fin.castSucc) (Fin.snoc x t))
      refine h.trans ?_
      cases b <;> simp only [interpret_join, Bool.false_eq_true, ↓reduceIte, interpret,
        interpret_weaken, exists_or, exists_const, exists_and_right]
  | all φ ih =>
      have h := forall_congr' (fun t : R => ih (ψ.rename Fin.castSucc) (Fin.snoc x t))
      refine h.trans ?_
      cases b <;> simp only [interpret_join, Bool.false_eq_true, ↓reduceIte, interpret,
        interpret_weaken, forall_or_right, forall_and, forall_const]

private theorem interpret_negate (φ : Formula A n) (c : A → R) (x : Fin n → R) :
    (negate φ).interpret c x ↔ ¬ φ.interpret c x := by
  induction φ with
  | atom | falsum | verum | neg | conj | disj => exact Iff.rfl
  | ex φ ih => simp only [negate, interpret, ih, not_exists]
  | all φ ih => simp only [negate, interpret, ih, Classical.not_forall]

theorem interpret_toPrenex (φ : Formula A n) (c : A → R) (x : Fin n → R) :
    φ.toPrenex.interpret c x ↔ φ.interpret c x := by
  unfold toPrenex
  induction φ with
  | atom | falsum | verum => exact Iff.rfl
  | neg φ ih => simp only [convert, interpret_negate, interpret, ih]
  | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ =>
      simp only [convert, interpret_pull, interpret_join, Bool.false_eq_true, ↓reduceIte,
        interpret, ihφ, ihψ]
  | ex φ ih => exact exists_congr (fun t => ih (Fin.snoc x t))
  | all φ ih => exact forall_congr' (fun t => ih (Fin.snoc x t))

end Interpretation

variable [CommRing A] [Ring R] [LT R]

theorem realize_toPrenex (φ : Formula A n) (ι : A →+* R) (x : Fin n → R) :
    φ.toPrenex.realize ι x ↔ φ.realize ι x :=
  interpret_toPrenex φ ι x

theorem realize_toPrenex_subst (φ : Formula A n) (s : Fin n → Term A m)
    (ι : A →+* R) (x : Fin m → R) :
    (φ.subst s).toPrenex.realize ι x ↔ φ.realize ι (fun i => (s i).eval ι x) :=
  (realize_toPrenex (φ.subst s) ι x).trans (realize_subst φ s ι x)

theorem realize_toPrenex_rename (φ : Formula A n) (r : Fin n → Fin m)
    (ι : A →+* R) (x : Fin m → R) :
    (φ.rename r).toPrenex.realize ι x ↔ φ.realize ι (x ∘ r) :=
  (realize_toPrenex (φ.rename r) ι x).trans (realize_rename φ r ι x)

theorem realize_vacuous_binders (φ : Formula A n) (ι : A →+* R) (x : Fin n → R) :
    ((φ.rename Fin.castSucc).ex.realize ι x ↔ φ.realize ι x) ∧
    ((φ.rename Fin.castSucc).all.realize ι x ↔ φ.realize ι x) := by
  constructor
  · exact (exists_congr (interpret_weaken φ ι x)).trans (exists_const R)
  · exact (forall_congr' (interpret_weaken φ ι x)).trans (forall_const R)

end JointGeometry.OrderedRing.Formula
