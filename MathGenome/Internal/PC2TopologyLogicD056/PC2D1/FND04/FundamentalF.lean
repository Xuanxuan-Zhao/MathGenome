import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FundamentalF
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C02_06
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.FundamentalF
open Poly CandidateOps Filter
open private substAbs substTabs evSub noM noT noA setAt sv sa tv mv tsi from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C02_06
universe u
variable {O : Type u} {n k : Nat}

def interpret := @interp

private theorem evalCandidate (ρ : Env O) (h : ∀ X, Candidate (ρ X))
    (A : TypeTree O n) (b : Fin n → Set (Tm O)) (hb : ∀ i, Candidate (b i)) :
    Candidate (eval ρ b A) := by
  induction A with
  | atom => exact candidateSN
  | var x => cases x with
    | free X => exact h X
    | bound i => exact hb i
  | arr _ _ ih jh => exact candidateArrow (ih b hb) (jh b hb)
  | all _ ih =>
    rw [eval]
    apply candidateQuant
    intro B R
    apply ih
    intro i
    cases i using Fin.cases with
    | zero => exact R.property
    | succ j => exact hb j

theorem candidate (ρ : Env O) (h : ∀ X, Candidate (ρ X)) (A : Ty O) :
    Candidate (interp ρ A) := evalCandidate ρ h A _ (fun i => Fin.elim0 i)

private theorem evalSupport (ρ τ : Env O) (A : TypeTree O n) (b : Fin n → Set (Tm O))
    (h : ∀ X, occurs X A → ρ X = τ X) : eval ρ b A = eval τ b A := by
  induction A with
  | atom => rfl
  | var x => cases x with
    | free X => exact h X rfl
    | bound => rfl
  | arr _ _ ih jh =>
    exact congrArg₂ arrow (ih b fun X hx => h X (.inl hx)) (jh b fun X hx => h X (.inr hx))
  | all _ ih =>
    simp only [eval]
    apply congrArg quant
    funext B R
    exact ih _ h

theorem support (ρ τ : Env O) (A : Ty O) (h : ∀ X, occurs X A → ρ X = τ X) :
    interp ρ A = interp τ A := evalSupport ρ τ A _ h

private theorem shiftEval (ρ : Env O) (b : Fin n → Set (Tm O)) (R : Set (Tm O))
    (x : Name n) : eval ρ (Fin.cases R b) (.var x.shift) = eval ρ b (.var x) := by
  cases x <;> rfl

private theorem evalRename (ρ τ : Env O) (A : TypeTree O n)
    (b : Fin n → Set (Tm O)) (c : Fin k → Set (Tm O)) (f : Name n → Name k)
    (h : ∀ x, eval τ c (.var (f x)) = eval ρ b (.var x)) :
    eval τ c (A.rename f) = eval ρ b A := by
  induction A generalizing k with
  | atom => rfl
  | var x => exact h x
  | arr _ _ ih jh => exact congrArg₂ arrow (ih b c f h) (jh b c f h)
  | all _ ih =>
    simp only [TypeTree.rename, eval]
    apply congrArg quant
    funext B R
    apply ih
    intro x
    cases x with
    | free X => exact (shiftEval τ c R.val _).trans (h (.free X))
    | bound i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (shiftEval τ c R.val _).trans (h (.bound j))

theorem forallInterp (ρ : Env O) (X : Nat) (A : Ty O) :
    interp ρ (Ty.forallTy X A) = quant fun _ R => interp (replace ρ X R.val) A := by
  simp only [interp, Ty.forallTy, eval]
  apply congrArg quant
  funext B R
  apply evalRename
  intro x
  cases x with
  | bound i => exact Fin.elim0 i
  | free Y => by_cases e : Y = X <;> simp [Name.close, e, eval, replace]

private theorem evalSub (ρ : Env O) (X : Nat) (B : Ty O) (A : TypeTree O n)
    (b : Fin n → Set (Tm O)) :
    eval ρ b (A.subst (tyOne X B)) = eval (replace ρ X (interp ρ B)) b A := by
  induction A with
  | atom => rfl
  | var x => cases x with
    | bound => rfl
    | free Y =>
      by_cases e : Y = X
      · simp only [TypeTree.subst, tyOne, e, ↓reduceIte, eval, replace]
        unfold interp
        apply evalRename
        intro x
        cases x with
        | free => rfl
        | bound i => exact Fin.elim0 i
      · simp [TypeTree.subst, tyOne, e, TypeTree.rename, Name.embed, eval, replace]
  | arr _ _ ih jh => exact congrArg₂ arrow (ih b) (jh b)
  | all _ ih =>
    simp only [TypeTree.subst, eval]
    apply congrArg quant
    funext B R
    exact ih _

theorem semanticSubst (ρ : Env O) (X : Nat) (A B : Ty O) :
    interp ρ (A.subst (tyOne X B)) = interp (replace ρ X (interp ρ B)) A :=
  evalSub ρ X B A _

private theorem occursMem {s : Fragment} {Δ : Delta} {X : Nat} {A : TypeTree O n}
    (ha : A.Formed s Δ) (hx : occurs X A) : X ∈ Δ := by
  induction A with
  | atom => cases hx
  | var x => cases x with
    | bound => cases hx
    | free Y => exact (show Y = X from hx) ▸ (show Y ∈ Δ from ha)
  | arr _ _ ih jh =>
    rw [TypeTree.Formed] at ha
    rw [occurs] at hx
    exact hx.elim (ih ha.1) (jh ha.2)
  | all _ ih =>
    rw [TypeTree.Formed] at ha
    exact ih ha.2 hx

-- Only images used by the body matter, even for infinite assignments.
private theorem instLam (θ : Nat → Ty O) (σ : Nat → Tm O) (x : Nat) (M N : Tm O) :
    ∀ᶠ y in atTop, (M.subst θ (setAt σ x (mv O y))).subst (tv O) (tmOne y N) =
      M.subst θ (setAt σ x N) := by
  simp only [C02_06.subst_comp, tsi]
  apply evSub
  · intro z
    exact Eventually.of_forall fun _ => rfl
  intro z
  exact (noM (σ z) N).mono fun y h => by
    by_cases e : z = x
    · simp only [setAt, e, ↓reduceIte, sv, tmOne]
    · simp only [setAt, e, ↓reduceIte, h]

private theorem instTabs (θ : Nat → Ty O) (σ : Nat → Tm O) (X : Nat) (M : Tm O) (B : Ty O) :
    ∀ᶠ y in atTop, (M.subst (setAt θ X (tv O y)) σ).subst (tyOne y B) (mv O) =
      M.subst (setAt θ X B) σ := by
  simp only [C02_06.subst_comp]
  apply evSub
  · intro z
    exact (noA (θ z) B).mono fun y h => by
      by_cases e : z = X
      · simp only [setAt, e, ↓reduceIte, sa, tyOne]
      · simp only [setAt, e, ↓reduceIte, h]
  intro z
  exact noT (σ z) B

theorem fundamental {s : Fragment} {Δ : Delta} {Γ : Gamma O} {M : Tm O} {C : Ty O}
    (d : HasType s Δ Γ M C) (ρ : Env O) (θ : Nat → Ty O) (σ : Nat → Tm O)
    (hr : ∀ X, Candidate (ρ X)) (hs : ∀ x A, (x,A) ∈ Γ → σ x ∈ interp ρ A) :
    M.subst θ σ ∈ interp ρ C := by
  induction d generalizing ρ θ σ with
  | @lookup Δ Γ x A _ hx =>
    change (mv O x).subst θ σ ∈ _
    rw [sv]
    exact hs x A hx
  | @app Δ Γ M N A B _ _ ih jh =>
    rw [TermTree.subst]
    have h : M.subst θ σ ∈ arrow (interp ρ A) (interp ρ B) := ih ρ θ σ hr hs
    exact h _ (jh ρ θ σ hr hs)
  | @tapp Δ Γ X M A B _ _ _ _ ih =>
    have h := ih ρ θ σ hr hs
    rw [forallInterp] at h
    rw [TermTree.subst, semanticSubst]
    exact h (B.subst θ) ⟨interp ρ B, candidate ρ hr B⟩
  | @lam Δ Γ x A M B _ fresh _ _ ih =>
    change _ ∈ arrow (interp ρ A) (interp ρ B)
    intro N hn
    obtain ⟨y, hy, he⟩ := ((substAbs θ σ x A M).and (instLam θ σ x M N)).exists
    rw [hy]
    apply C02_06.termExpansion (candidate ρ hr B) _ _ _ _ ((candidate ρ hr A).sn hn)
    rw [he]
    apply ih ρ θ _ hr
    intro z D hz
    rcases List.mem_cons.mp hz with eq | mem
    · cases eq
      simpa [setAt] using hn
    · have ne : z ≠ x := by
        rintro rfl
        exact fresh (List.mem_map.mpr ⟨_, mem, rfl⟩)
      simpa [setAt, ne] using hs z D mem
  | @tabs Δ Γ X M A _ ctx fresh _ ih =>
    rw [forallInterp]
    intro B R
    obtain ⟨y, hy, he⟩ := ((substTabs θ σ X M).and (instTabs θ σ X M B)).exists
    have hr' : ∀ Z, Candidate (replace ρ X R.val Z) := by
      intro Z
      unfold replace
      split
      · exact R.property
      · exact hr Z
    rw [hy]
    apply C02_06.typeExpansion (candidate _ hr' A)
    rw [he]
    apply ih _ _ _ hr'
    intro z D hz
    rw [support _ ρ D]
    · exact hs z D hz
    intro Z ho
    have ne : Z ≠ X := by
      rintro rfl
      exact fresh (occursMem (ctx.2.2 (z,D) hz) ho)
    exact ite_eq_right ne

end PC2D1.FND04.FundamentalF
