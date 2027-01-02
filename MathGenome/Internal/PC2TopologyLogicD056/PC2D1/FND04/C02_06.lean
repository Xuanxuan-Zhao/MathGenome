import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CandidateOps
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Logic.Relation

namespace PC2D1.FND04.C02_06
open Poly CandidateOps
universe u
variable {O : Type u} {n m k l p q : Nat}

theorem candidateSN : Candidate {M : Tm O | SN M} := CandidateOps.candidateSN
theorem candidateArrow {R S : Set (Tm O)} (hr : Candidate R) (hs : Candidate S) :
    Candidate (arrow R S) := CandidateOps.candidateArrow hr hs
theorem candidateQuant (S : Ty O → {R : Set (Tm O) // Candidate R} → Set (Tm O))
    (hs : ∀ B R, Candidate (S B R)) : Candidate (quant S) := CandidateOps.candidateQuant S hs

private theorem lift_comp (f : Name n → Name k) (g : Name k → Name p) :
    Name.lift g ∘ Name.lift f = Name.lift (g ∘ f) := by
  funext x
  have aux (a : Name k) : Name.lift g a.shift = (g a).shift := by
    cases a <;> simp [Name.lift, Name.shift]
  cases x with
  | free => exact aux _
  | bound i => cases i using Fin.cases <;> simp [Name.lift]; exact aux _

private theorem trr (A : TypeTree O n) (f : Name n → Name k) (g : Name k → Name p) :
    (A.rename f).rename g = A.rename (g ∘ f) := by
  induction A generalizing k p <;> simp [TypeTree.rename, *, lift_comp]

private theorem mrr (M : TermTree O n m) (f : Name n → Name k) (g : Name m → Name l)
    (a : Name k → Name p) (b : Name l → Name q) :
    (M.rename f g).rename a b = M.rename (a ∘ f) (b ∘ g) := by
  induction M generalizing k l p q <;> simp [TermTree.rename, *, trr, lift_comp]

private theorem lift_id : Name.lift (id : Name n → Name n) = id := by
  funext x
  cases x with
  | free => rfl
  | bound i => cases i using Fin.cases <;> simp [Name.lift, Name.shift]

private theorem tri (A : TypeTree O n) : A.rename id = A := by
  induction A <;> simp [TypeTree.rename, lift_id, *]
private theorem mri (M : TermTree O n m) : M.rename id id = M := by
  induction M <;> simp [TermTree.rename, lift_id, tri, *]

private theorem zeroext {α : Type u} {f g : Name 0 → α}
    (h : ∀ x, f (.free x) = g (.free x)) : f = g := by
  funext x
  cases x with
  | free => apply h
  | bound i => exact Fin.elim0 i

private theorem emb0 : (Name.embed : Name 0 → Name 0) = id := zeroext fun _ => rfl

-- Extend a substitution by a new variable, shifting the old images.
private def up {α β : Type u} (z : β) (s : α → β) (f : Name n → α) : Name (n+1) → β
  | .free x => s (f (.free x))
  | .bound i => Fin.cases z (fun j => s (f (.bound j))) i

private def ut (f : Name n → TypeTree O k) :=
  up (TypeTree.var (.bound 0)) (TypeTree.rename Name.shift) f
private def um (g : Name m → TermTree O k l) :=
  up (TermTree.var (.bound 0)) (TermTree.rename id Name.shift) g

private def tb {n k} (f : Name n → TypeTree O k) : TypeTree O n → TypeTree O k
  | .var x => f x
  | .atom o => .atom o
  | .arr A B => .arr (tb f A) (tb f B)
  | .all A => .all (tb (ut f) A)

private def mb {n m k l} (f : Name n → TypeTree O k) (g : Name m → TermTree O k l) :
    TermTree O n m → TermTree O k l
  | .var x => g x
  | .lam A M => .lam (tb f A) (mb f (um g) M)
  | .app M N => .app (mb f g M) (mb f g N)
  | .tabs M => .tabs (mb (ut f) (TermTree.rename Name.shift id ∘ g) M)
  | .tapp M A => .tapp (mb f g M) (tb f A)

private theorem up_pre {α β : Type u} (z : β) (s : α → β) (f : Name k → α)
    (a : Name n → Name k) : up z s f ∘ Name.lift a = up z s (f ∘ a) := by
  have h (x : Name k) : up z s f x.shift = s (f x) := by cases x <;> simp [up, Name.shift]
  funext x
  cases x with
  | free => exact h _
  | bound i => cases i using Fin.cases <;> simp [Name.lift, up]; exact h _

private theorem tbr (A : TypeTree O n) (a : Name n → Name k) (f : Name k → TypeTree O p) :
    tb f (A.rename a) = tb (f ∘ a) A := by
  induction A generalizing k p <;> simp [TypeTree.rename, tb, *, ut, up_pre]

private theorem mbr (M : TermTree O n m) (a : Name n → Name k) (b : Name m → Name l)
    (f : Name k → TypeTree O p) (g : Name l → TermTree O p q) :
    mb f g (M.rename a b) = mb (f ∘ a) (g ∘ b) M := by
  induction M generalizing k l p q <;>
    simp [TermTree.rename, mb, *, tbr, ut, um, up_pre, Function.comp_assoc]

private theorem shift_lift (a : Name n → Name k) :
    Name.lift a ∘ Name.shift = Name.shift ∘ a := by
  funext x
  cases x <;> simp [Name.shift, Name.lift]

private theorem utr (f : Name n → TypeTree O k) (a : Name k → Name p) :
    TypeTree.rename (Name.lift a) ∘ ut f = ut (TypeTree.rename a ∘ f) := by
  funext x
  cases x with
  | free => simp [ut, up, trr, shift_lift]
  | bound i => cases i using Fin.cases <;> simp [ut, up, trr, shift_lift, TypeTree.rename, Name.lift]

private theorem umr (g : Name m → TermTree O k l) (a : Name k → Name p) (b : Name l → Name q) :
    TermTree.rename a (Name.lift b) ∘ um g = um (TermTree.rename a b ∘ g) := by
  funext x
  cases x with
  | free => simp [um, up, mrr, shift_lift]
  | bound i => cases i using Fin.cases <;> simp [um, up, mrr, shift_lift, TermTree.rename, Name.lift]

private theorem trb (A : TypeTree O n) (f : Name n → TypeTree O k) (a : Name k → Name p) :
    (tb f A).rename a = tb (TypeTree.rename a ∘ f) A := by
  induction A generalizing k p <;> simp [tb, TypeTree.rename, *, utr]

private theorem mrb (M : TermTree O n m) (f : Name n → TypeTree O k)
    (g : Name m → TermTree O k l) (a : Name k → Name p) (b : Name l → Name q) :
    (mb f g M).rename a b = mb (TypeTree.rename a ∘ f) (TermTree.rename a b ∘ g) M := by
  induction M generalizing k l p q <;> simp [mb, TermTree.rename, *, trb, utr, umr]
  congr 1
  funext x
  simp [mrr, shift_lift]

private abbrev tv (O : Type u) (x : Nat) : Ty O := .var (.free x)
private abbrev mv (O : Type u) (x : Nat) : Tm O := .var (.free x)
private def et (θ : Nat → Ty O) : Name n → TypeTree O n
  | .free x => (θ x).rename Name.embed
  | .bound i => .var (.bound i)
private def em (σ : Nat → Tm O) : Name m → TermTree O n m
  | .free x => (σ x).rename Name.embed Name.embed
  | .bound i => .var (.bound i)

private theorem se : Name.shift ∘ (Name.embed : Name 0 → Name n) = Name.embed :=
  zeroext fun _ => rfl
private theorem uet (θ : Nat → Ty O) : ut (et (n := n) θ) = et θ := by
  funext x
  cases x with
  | free => simp [ut, up, et, trr, se]
  | bound i => cases i using Fin.cases <;> simp [ut, up, et, TypeTree.rename, Name.shift]
private theorem uem (σ : Nat → Tm O) : um (em (n := n) (m := m) σ) = em σ := by
  funext x
  cases x with
  | free => simp [um, up, em, mrr, se]
  | bound i => cases i using Fin.cases <;> simp [um, up, em, TermTree.rename, Name.shift]
private theorem sem (σ : Nat → Tm O) :
    TermTree.rename Name.shift id ∘ em (n := n) (m := m) σ = em σ := by
  funext x
  cases x <;> simp [em, mrr, se, TermTree.rename]

private theorem ts (θ : Nat → Ty O) (A : TypeTree O n) : A.subst θ = tb (et θ) A := by
  induction A with
  | var x => cases x <;> rfl
  | _ => simp [TypeTree.subst, tb, uet, *]
private theorem ms (θ : Nat → Ty O) (σ : Nat → Tm O) (M : TermTree O n m) :
    M.subst θ σ = mb (et θ) (em σ) M := by
  induction M with
  | var x => cases x <;> rfl
  | _ => simp [TermTree.subst, mb, ts, uet, uem, sem, *]

private theorem et0 (θ : Nat → Ty O) (x : Nat) : et (n := 0) θ (.free x) = θ x := by
  simp [et, emb0, tri]
private theorem em0 (σ : Nat → Tm O) (x : Nat) : em (n := 0) (m := 0) σ (.free x) = σ x := by
  simp [em, emb0, mri]

private theorem tse (θ : Nat → Ty O) (A : Ty O) :
    (A.rename (Name.embed (n := n))).subst θ = (A.subst θ).rename Name.embed := by
  rw [ts, tbr, ts, trb]
  congr 1
  apply zeroext
  intro x
  simp only [Function.comp_apply, Name.embed, et0]
  rfl
private theorem mse (θ : Nat → Ty O) (σ : Nat → Tm O) (M : Tm O) :
    (M.rename (Name.embed (n := n)) (Name.embed (n := m))).subst θ σ =
      (M.subst θ σ).rename Name.embed Name.embed := by
  rw [ms, mbr, ms, mrb]
  congr 1 <;> apply zeroext <;> intro x <;>
    simp only [Function.comp_apply, Name.embed, et0, em0] <;> rfl

private theorem tss (θ φ : Nat → Ty O) (A : TypeTree O n) :
    (A.subst θ).subst φ = A.subst (fun x => (θ x).subst φ) := by
  induction A with
  | var x => cases x <;> simp [TypeTree.subst, tse]
  | _ => simp [TypeTree.subst, *]

theorem subst_comp (θ φ : Nat → Ty O) (σ τ : Nat → Tm O) (M : TermTree O n m) :
    (M.subst θ σ).subst φ τ =
      M.subst (fun x => (θ x).subst φ) (fun x => (σ x).subst φ τ) := by
  induction M with
  | var x => cases x <;> simp [TermTree.subst, mse]
  | _ => simp [TermTree.subst, tss, *]

private theorem tsi (A : TypeTree O n) : A.subst (tv O) = A := by
  induction A with
  | var x => cases x <;> rfl
  | _ => simp [TypeTree.subst, *]
private theorem msi (M : TermTree O n m) : M.subst (tv O) (mv O) = M := by
  induction M with
  | var x => cases x <;> rfl
  | _ => simp [TermTree.subst, tsi, *]

open Filter

-- Each tree queries only finitely many entries of its environments.
private def Agree {α β : Type*} (f g : Nat → α → β) :=
  ∀ x, ∀ᶠ i in atTop, f i x = g i x

private theorem Agree.map {α β γ : Type*} {f g : Nat → α → β} (h : Agree f g)
    (s : β → γ) : Agree (fun i => s ∘ f i) (fun i => s ∘ g i) :=
  fun x => (h x).mono fun _ e => congrArg s e

private theorem Agree.up' {α β : Type u} {f g : Nat → Name n → α} (h : Agree f g)
    (z : β) (s : α → β) : Agree (fun i => up z s (f i)) (fun i => up z s (g i)) := by
  intro x
  cases x with
  | free x => exact (h (.free x)).mono fun _ e => congrArg s e
  | bound i =>
    cases i using Fin.cases with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ j => exact (h (.bound j)).mono fun _ e => congrArg s e

private theorem evt (A : TypeTree O n) {f g : Nat → Name n → TypeTree O k}
    (h : Agree f g) : ∀ᶠ i in atTop, tb (f i) A = tb (g i) A := by
  induction A generalizing k with
  | var x => exact h x
  | atom => exact Eventually.of_forall fun _ => rfl
  | arr _ _ i j => exact ((i h).and (j h)).mono fun _ e => congrArg₂ TypeTree.arr e.1 e.2
  | all _ i => exact (i (h.up' (TypeTree.var (.bound 0)) (TypeTree.rename Name.shift))).mono fun _ e => congrArg TypeTree.all e

private theorem evm (M : TermTree O n m) {f g : Nat → Name n → TypeTree O k}
    {s t : Nat → Name m → TermTree O k l} (h : Agree f g) (r : Agree s t) :
    ∀ᶠ i in atTop, mb (f i) (s i) M = mb (g i) (t i) M := by
  induction M generalizing k l with
  | var x => exact r x
  | app _ _ i j => exact ((i h r).and (j h r)).mono fun _ e => congrArg₂ TermTree.app e.1 e.2
  | tapp _ A i => exact ((i h r).and (evt A h)).mono fun _ e => congrArg₂ TermTree.tapp e.1 e.2
  | lam A _ i =>
    exact ((evt A h).and (i h (r.up' (TermTree.var (.bound 0)) (TermTree.rename id Name.shift)))).mono
      fun _ e => congrArg₂ TermTree.lam e.1 e.2
  | tabs _ i =>
    exact (i (h.up' (TypeTree.var (.bound 0)) (TypeTree.rename Name.shift))
      (r.map (TermTree.rename Name.shift id))).mono fun _ e => congrArg TermTree.tabs e

private theorem same {α β : Type*} (f : α → β) : Agree (fun _ => f) (fun _ => f) :=
  fun _ => Eventually.of_forall fun _ => rfl

private theorem agree0 {α : Type u} {f g : Nat → Name 0 → α}
    (h : ∀ x, ∀ᶠ i in atTop, f i (.free x) = g i (.free x)) : Agree f g := by
  intro x
  cases x with
  | free => apply h
  | bound i => exact Fin.elim0 i

private theorem freshM (M : Tm O) :
    ∀ᶠ y in atTop, M.rename id (Name.close y) = M.rename id Name.shift := by
  rw [← msi M, ms]
  simp only [mrb]
  apply evm _ (same _)
  apply agree0
  intro x
  exact (eventually_gt_atTop x).mono fun y h => by
    simp [em0, mv, TermTree.rename, Name.close, h.ne, Name.shift]

private theorem freshT (M : Tm O) :
    ∀ᶠ y in atTop, M.rename (Name.close y) id = M.rename Name.shift id := by
  rw [← msi M, ms]
  simp only [mrb]
  apply evm
  · apply agree0
    intro x
    exact (eventually_gt_atTop x).mono fun y h => by
      simp [et0, tv, TypeTree.rename, Name.close, h.ne, Name.shift]
  apply agree0
  intro x
  exact (eventually_gt_atTop x).mono fun y h => by
    simp [em0, mv, TermTree.rename, Name.close, h.ne, Name.shift]

private theorem freshA (A : Ty O) :
    ∀ᶠ y in atTop, A.rename (Name.close y) = A.rename Name.shift := by
  rw [← tsi A, ts]
  simp only [trb]
  apply evt
  apply agree0
  intro x
  exact (eventually_gt_atTop x).mono fun y h => by
    simp [et0, tv, TypeTree.rename, Name.close, h.ne, Name.shift]

private def setAt {α : Type u} (f : Nat → α) (x : Nat) (v : α) (z : Nat) :=
  if z = x then v else f z

private theorem sv (θ : Nat → Ty O) (σ : Nat → Tm O) (x : Nat) :
    (mv O x).subst θ σ = σ x := by simp [mv, TermTree.subst, emb0, mri]
private theorem sa (θ : Nat → Ty O) (x : Nat) : (tv O x).subst θ = θ x := by
  simp [tv, TypeTree.subst, emb0, tri]

private theorem substAbs (θ : Nat → Ty O) (σ : Nat → Tm O) (x : Nat) (A : Ty O) (M : Tm O) :
    ∀ᶠ y in atTop, (Tm.abs x A M).subst θ σ =
      Tm.abs y (A.subst θ) (M.subst θ (setAt σ x (mv O y))) := by
  simp only [Tm.abs, TermTree.subst, TermTree.lam.injEq, true_and]
  simp only [ms, mbr, mrb,
    Function.comp_id]
  apply evm
  · apply agree0
    intro z
    exact Eventually.of_forall fun _ => by simp [et, emb0, tri]
  apply agree0
  intro z
  exact (freshM (σ z)).mono fun y h => by
    by_cases e : z = x
    · simp [Name.close, e, Name.embed, setAt, mv, TermTree.rename, em]
    · simp only [Function.comp_apply, Name.close, ite_eq_right e, em0, setAt, h]
      rw [em, emb0, show (Name.embed : Name 0 → Name 1) = Name.shift from zeroext fun _ => rfl]

private theorem substTabs (θ : Nat → Ty O) (σ : Nat → Tm O) (x : Nat) (M : Tm O) :
    ∀ᶠ y in atTop, (Tm.typeAbs x M).subst θ σ =
      Tm.typeAbs y (M.subst (setAt θ x (tv O y)) σ) := by
  simp only [Tm.typeAbs, TermTree.subst, TermTree.tabs.injEq]
  simp only [ms, mbr, mrb,
    Function.comp_id]
  apply evm
  · apply agree0
    intro z
    exact (freshA (θ z)).mono fun y h => by
      by_cases e : z = x
      · simp [Name.close, e, Name.embed, setAt, tv, TypeTree.rename, et]
      · simp only [Function.comp_apply, Name.close, ite_eq_right e, et0, setAt, h]
        rw [et, show (Name.embed : Name 0 → Name 1) = Name.shift from zeroext fun _ => rfl]
  apply agree0
  intro z
  exact (freshT (σ z)).mono fun y h => by
    simp only [Function.comp_apply, em0, h]
    rw [em, emb0, show (Name.embed : Name 0 → Name 1) = Name.shift from zeroext fun _ => rfl]

private theorem evSub (M : Tm O) {θ φ : Nat → Nat → Ty O} {σ τ : Nat → Nat → Tm O}
    (h : Agree θ φ) (r : Agree σ τ) :
    ∀ᶠ i in atTop, M.subst (θ i) (σ i) = M.subst (φ i) (τ i) := by
  simp only [ms]
  apply evm <;> apply agree0 <;> intro x <;> simp only [et0, em0]
  · exact h x
  · exact r x

private theorem noM (M N : Tm O) :
    ∀ᶠ y in atTop, M.subst (tv O) (tmOne y N) = M := by
  suffices ∀ᶠ y in atTop, M.subst (tv O) (tmOne y N) = M.subst (tv O) (mv O) by
    simpa only [msi] using this
  apply evSub _ (same _)
  intro z
  exact (eventually_gt_atTop z).mono fun _ h => ite_eq_right h.ne

private theorem noT (M : Tm O) (B : Ty O) :
    ∀ᶠ y in atTop, M.subst (tyOne y B) (mv O) = M := by
  suffices ∀ᶠ y in atTop, M.subst (tyOne y B) (mv O) = M.subst (tv O) (mv O) by
    simpa only [msi] using this
  apply evSub _ _ (same _)
  intro z
  exact (eventually_gt_atTop z).mono fun _ h => ite_eq_right h.ne

private theorem noA (A B : Ty O) : ∀ᶠ y in atTop, A.subst (tyOne y B) = A := by
  suffices ∀ᶠ y in atTop, A.subst (tyOne y B) = A.subst (tv O) by simpa only [tsi] using this
  simp only [ts]
  apply evt
  apply agree0
  intro z
  simp only [et0]
  exact (eventually_gt_atTop z).mono fun _ h => ite_eq_right h.ne

private theorem rootM (θ : Nat → Ty O) (σ : Nat → Tm O) (x : Nat) (M N : Tm O) :
    ∀ᶠ y in atTop, (M.subst (tv O) (tmOne x N)).subst θ σ =
      (M.subst θ (setAt σ x (mv O y))).subst (tv O) (tmOne y (N.subst θ σ)) := by
  simp only [subst_comp]
  apply evSub
  · intro z
    exact Eventually.of_forall fun _ => by simp only [sa, tsi]
  intro z
  exact (noM (σ z) (N.subst θ σ)).mono fun y h => by
    by_cases e : z = x
    · simp only [setAt, tmOne, e, ↓reduceIte, sv]
    · dsimp only; rw [show tmOne x N z = mv O z from ite_eq_right e, sv, setAt, ite_eq_right e, h]

private theorem rootT (θ : Nat → Ty O) (σ : Nat → Tm O) (x : Nat) (M : Tm O) (B : Ty O) :
    ∀ᶠ y in atTop, (M.subst (tyOne x B) (mv O)).subst θ σ =
      (M.subst (setAt θ x (tv O y)) σ).subst (tyOne y (B.subst θ)) (mv O) := by
  simp only [subst_comp]
  apply evSub
  · intro z
    exact (noA (θ z) (B.subst θ)).mono fun y h => by
      by_cases e : z = x
      · simp only [setAt, tyOne, e, ↓reduceIte, sa]
      · dsimp only; rw [show tyOne x B z = tv O z from ite_eq_right e, sa, setAt, ite_eq_right e, h]
  intro z
  simp only [sv]
  exact (noT (σ z) (B.subst θ)).mono fun _ h => h.symm

theorem substStep {M N : Tm O} (e : Step M N) (θ : Nat → Ty O) (σ : Nat → Tm O) :
    Step (M.subst θ σ) (N.subst θ σ) := by
  induction e generalizing θ σ with
  | beta x A M N =>
    obtain ⟨y,h,r⟩ := ((substAbs θ σ x A M).and (rootM θ σ x M N)).exists
    rw [TermTree.subst, h, r]
    exact .beta _ _ _ _
  | typeBeta x M B =>
    obtain ⟨y,h,r⟩ := ((substTabs θ σ x M).and (rootT θ σ x M B)).exists
    rw [TermTree.subst, h, r]
    exact .typeBeta _ _ _
  | @lam x A M N _ ih =>
    obtain ⟨y,h,r⟩ := ((substAbs θ σ x A M).and (substAbs θ σ x A N)).exists
    rw [h,r]
    exact .lam _ _ (ih _ _)
  | @tabs x M N _ ih =>
    obtain ⟨y,h,r⟩ := ((substTabs θ σ x M).and (substTabs θ σ x N)).exists
    rw [h,r]
    exact .tabs _ (ih _ _)
  | left _ _ ih => exact .left _ (ih θ σ)
  | right _ _ ih => exact .right _ (ih θ σ)
  | tapp _ _ ih => exact .tapp _ (ih θ σ)

-- Open the innermost pointer with a name fresh for all the images used.
private theorem openM (M : TermTree O n (m+1)) (f : Name n → Ty O) (g : Name m → Tm O) :
    ∀ᶠ y in atTop, mb f (um g) M =
      (mb f (up (mv O y) id g) M).rename id (Name.close y) := by
  simp only [mrb]
  apply evm
  · intro x
    exact Eventually.of_forall fun _ => (tri (f x)).symm
  intro x
  cases x with
  | free z => exact (freshM (g (.free z))).mono fun _ e => e.symm
  | bound i =>
    cases i using Fin.cases with
    | zero => exact Eventually.of_forall fun y => by simp [um, up, mv, TermTree.rename, Name.close]
    | succ j => exact (freshM (g (.bound j))).mono fun _ e => e.symm

private theorem openT (M : TermTree O (n+1) m) (f : Name n → Ty O) (g : Name m → Tm O) :
    ∀ᶠ y in atTop, mb (ut f) (TermTree.rename Name.shift id ∘ g) M =
      (mb (up (tv O y) id f) g M).rename (Name.close y) id := by
  simp only [mrb]
  apply evm
  · intro x
    cases x with
    | free z => exact (freshA (f (.free z))).mono fun _ e => e.symm
    | bound i =>
      cases i using Fin.cases with
      | zero => exact Eventually.of_forall fun y => by simp [ut, up, tv, TypeTree.rename, Name.close]
      | succ j => exact (freshA (f (.bound j))).mono fun _ e => e.symm
  intro x
  exact (freshT (g x)).mono fun _ e => e.symm

open Relation
private theorem manyMap (F : Tm O → Tm O) (h : ∀ {M N}, Step M N → Step (F M) (F N))
    {M N : Tm O} (e : ReflTransGen Step M N) : ReflTransGen Step (F M) (F N) := by
  induction e with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (h s)

private theorem manyBind (M : TermTree O n m) (f : Name n → Ty O) (g r : Name m → Tm O)
    (h : ∀ x, ReflTransGen Step (g x) (r x)) :
    ReflTransGen Step (mb f g M) (mb f r M) := by
  induction M with
  | var x => exact h x
  | app M N i j =>
    exact (manyMap (fun P => .app P (mb f g N)) (Step.left _) (i f g r h)).trans
      (manyMap (fun P => .app (mb f r M) P) (Step.right _) (j f g r h))
  | tapp M A i => exact manyMap (fun P => .tapp P (tb f A)) (Step.tapp _) (i f g r h)
  | lam A M i =>
    obtain ⟨y,e,d⟩ := ((openM M f g).and (openM M f r)).exists
    rw [mb, mb, e, d]
    apply manyMap (Tm.abs y (tb f A)) (Step.lam _ _)
    apply i
    intro x
    cases x with
    | free => apply h
    | bound j => cases j using Fin.cases with
      | zero => exact .refl
      | succ a => exact h (.bound a)
  | tabs M i =>
    obtain ⟨y,e,d⟩ := ((openT M f g).and (openT M f r)).exists
    rw [mb, mb, e, d]
    exact manyMap (Tm.typeAbs y) (Step.tabs _) (i _ _ _ h)

theorem substMany (M : Tm O) (θ : Nat → Ty O) (σ τ : Nat → Tm O)
    (h : ∀ x, ReflTransGen Step (σ x) (τ x)) :
    ReflTransGen Step (M.subst θ σ) (M.subst θ τ) := by
  rw [ms, ms]
  apply manyBind
  intro x
  cases x with
  | free x => rw [em0, em0]; exact h x
  | bound i => exact Fin.elim0 i

-- Contract using the pointer itself. This makes inversion independent
-- of the name chosen by a Step.lam or Step.tabs derivation.
private def cut (F N : Tm O) : Tm O :=
  match F with
  | .lam _ M => mb (et (tv O)) (up N id (em (mv O))) M
  | _ => F

private def tcut (F : Tm O) (B : Ty O) : Tm O :=
  match F with
  | .tabs M => mb (up B id (et (tv O))) (em (mv O)) M
  | _ => F

private theorem cut_abs (x : Nat) (A : Ty O) (M N : Tm O) :
    cut (Tm.abs x A M) N = M.subst (tv O) (tmOne x N) := by
  simp only [cut, Tm.abs, mbr, Function.comp_id, ms]
  congr 1
  apply zeroext
  intro z
  by_cases h : z = x <;> simp [Name.close, h, up, em0, tmOne, mv]

private theorem tcut_abs (x : Nat) (M : Tm O) (B : Ty O) :
    tcut (Tm.typeAbs x M) B = M.subst (tyOne x B) (mv O) := by
  simp only [tcut, Tm.typeAbs, mbr, Function.comp_id, ms]
  congr 1
  apply zeroext
  intro z
  by_cases h : z = x <;> simp [Name.close, h, up, et0, tyOne, tv]

private def Lam (F : Tm O) := ∃ x A M, F = Tm.abs x A M
private def Tabs (F : Tm O) := ∃ x M, F = Tm.typeAbs x M

private theorem bodyStep {F G : Tm O} (a : Lam F) (s : Step F G) (N : Tm O) :
    Lam G ∧ Step (cut F N) (cut G N) := by
  cases s with
  | @lam x A M M' e =>
    rw [cut_abs, cut_abs]
    exact ⟨⟨x,A,M',rfl⟩, substStep e _ _⟩
  | _ => obtain ⟨_,_,_,h⟩ := a; cases h

private theorem typeBodyStep {F G : Tm O} (a : Tabs F) (s : Step F G) (B : Ty O) :
    Tabs G ∧ Step (tcut F B) (tcut G B) := by
  cases s with
  | @tabs x M M' e =>
    rw [tcut_abs, tcut_abs]
    exact ⟨⟨x,M',rfl⟩, substStep e _ _⟩
  | _ => obtain ⟨_,_,h⟩ := a; cases h

private theorem argStep {F N P : Tm O} (a : Lam F) (s : Step N P) :
    ReflTransGen Step (cut F N) (cut F P) := by
  obtain ⟨x,A,M,rfl⟩ := a
  rw [cut_abs, cut_abs]
  apply substMany
  intro y
  by_cases e : y = x
  · simp only [tmOne, e, ↓reduceIte]
    exact .single s
  · simp only [tmOne, ite_eq_right e]
    exact .refl

private theorem manyClosed {S : Set (Tm O)} (hs : Candidate S) {M N : Tm O}
    (h : M ∈ S) (s : ReflTransGen Step M N) : N ∈ S := by
  induction s with
  | refl => exact h
  | tail _ e ih => exact hs.closed ih e

-- Induct first on reductions of the argument (which may be erased),
-- then on reductions of the contractum for the body steps.
private theorem expandApp {S : Set (Tm O)} (hs : Candidate S) {F N : Tm O}
    (a : Lam F) (hn : SN N) (h : cut F N ∈ S) : TermTree.app F N ∈ S := by
  have acc := snAcc hn
  clear hn
  induction acc generalizing F with
  | intro N _ argIH =>
    generalize eq : cut F N = C at h
    have acc := snAcc (hs.sn h)
    induction acc generalizing F with
    | intro C _ bodyIH =>
      subst C
      apply hs.expand (by trivial)
      intro P s
      cases s with
      | beta => rw [cut_abs] at h; exact h
      | left _ e =>
        obtain ⟨b,t⟩ := bodyStep a e N
        exact bodyIH _ t b rfl (hs.closed h t)
      | right _ e =>
        exact argIH _ e a (manyClosed hs h (argStep a e))

private theorem expandTapp {S : Set (Tm O)} (hs : Candidate S) {F : Tm O} {B : Ty O}
    (a : Tabs F) (h : tcut F B ∈ S) : TermTree.tapp F B ∈ S := by
  generalize eq : tcut F B = C at h
  have acc := snAcc (hs.sn h)
  induction acc generalizing F with
  | intro C _ ih =>
    subst C
    apply hs.expand (by trivial)
    intro P s
    cases s with
    | typeBeta => rw [tcut_abs] at h; exact h
    | tapp _ e =>
      obtain ⟨b,t⟩ := typeBodyStep a e B
      exact ih _ t b rfl (hs.closed h t)

theorem termExpansion {S : Set (Tm O)} (hs : Candidate S)
    (x : Nat) (A : Ty O) (M N : Tm O) (hn : SN N)
    (h : M.subst (fun X => .var (.free X)) (tmOne x N) ∈ S) :
    TermTree.app (Tm.abs x A M) N ∈ S := by
  apply expandApp hs ⟨x,A,M,rfl⟩ hn
  rw [cut_abs]
  exact h

theorem typeExpansion {S : Set (Tm O)} (hs : Candidate S)
    (X : Nat) (M : Tm O) (B : Ty O)
    (h : M.subst (tyOne X B) (fun x => .var (.free x)) ∈ S) :
    TermTree.tapp (Tm.typeAbs X M) B ∈ S := by
  apply expandTapp hs ⟨X,M,rfl⟩
  rw [tcut_abs]
  exact h

end PC2D1.FND04.C02_06
