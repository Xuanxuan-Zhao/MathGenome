import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CandidateOps
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Finite.Prod
import Mathlib.Order.WellFounded
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

namespace PC2D1.FND04.CandidateOps
open Poly
universe u
variable {O : Type u} {n m k l : Nat}
namespace Interface
def Candidate := @PC2D1.FND04.CandidateOps.Candidate
def arrow := @PC2D1.FND04.CandidateOps.arrow
def quant := @PC2D1.FND04.CandidateOps.quant
def LengthFrom := @PC2D1.FND04.CandidateOps.LengthFrom
end Interface

/- Weighted depth bounds the entire successor set, independently of the
names chosen to present a step. Closing a name gives it weight zero. -/
private def nw (a : Nat → Nat) : Name n → Nat
  | .free x => a x
  | .bound _ => 0

private def tw (w : O → Nat) (a : Nat → Nat) {n} : TypeTree O n → Nat
  | .var x => nw a x + 1
  | .atom o => w o + 1
  | .arr A B => max (tw w a A) (tw w a B) + 1
  | .all A => tw w a A + 1

private def wt (w : O → Nat) (a b : Nat → Nat) {n m} : TermTree O n m → Nat
  | .var x => nw b x + 1
  | .lam A M => max (tw w a A) (wt w a b M) + 1
  | .app M N => max (wt w a b M) (wt w a b N) + 1
  | .tabs M => wt w a b M + 1
  | .tapp M A => max (wt w a b M) (tw w a A) + 1

variable (w : O → Nat) (a b : Nat → Nat)
private def pull (a : Nat → Nat) (f : Name n → Name k) (x : Nat) := nw a (f (.free x))
private def OK (f : Name n → Name k) := ∀ i, ∃ j, f (.bound i) = .bound j
private theorem liftOK {f : Name n → Name k} (h : OK f) : OK (Name.lift f) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨0, rfl⟩
  | succ j =>
    obtain ⟨r, e⟩ := h j
    exact ⟨r.succ, by simp [Name.lift, e, Name.shift]⟩

private theorem pullLift (f : Name n → Name k) : pull a (Name.lift f) = pull a f := by
  funext x
  simp only [pull, Name.lift]
  cases f (.free x) <;> rfl

private theorem nwRen {f : Name n → Name k} (h : OK f) (x : Name n) :
    nw a (f x) = nw (pull a f) x := by
  cases x with
  | free => rfl
  | bound i => obtain ⟨j,e⟩ := h i; rw [e]; rfl

private theorem twRen (A : TypeTree O n) {f : Name n → Name k} (h : OK f) :
    tw w a (A.rename f) = tw w (pull a f) A := by
  induction A generalizing k with
  | atom => rfl
  | var => simp [TypeTree.rename, tw, nwRen a h]
  | arr _ _ i j => simp [TypeTree.rename, tw, i h, j h]
  | all _ i => simp [TypeTree.rename, tw, i (liftOK h), pullLift]

private theorem wtRen (M : TermTree O n m) {f : Name n → Name k} {g : Name m → Name l}
    (h : OK f) (j : OK g) :
    wt w a b (M.rename f g) = wt w (pull a f) (pull b g) M := by
  induction M generalizing k l with
  | var => simp [TermTree.rename, wt, nwRen b j]
  | lam _ _ i => simp [TermTree.rename, wt, twRen w a _ h, i h (liftOK j), pullLift]
  | app _ _ i r => simp [TermTree.rename, wt, i h j, r h j]
  | tabs _ i => simp [TermTree.rename, wt, i (liftOK h) j, pullLift]
  | tapp _ _ i => simp [TermTree.rename, wt, i h j, twRen w a _ h]

private theorem ok0 (f : Name 0 → Name k) : OK f := fun i => Fin.elim0 i

variable {c d : Nat → Nat} {r : Nat} {θ : Nat → Ty O} {σ : Nat → Tm O}
private theorem twSub (ht : ∀ x, tw w a (θ x) ≤ c x + 1 + r) (A : TypeTree O n) :
    tw w a (A.subst θ) ≤ tw w c A + r := by
  induction A with
  | var x =>
    cases x with
    | free x =>
      simp only [TypeTree.subst, twRen w a _ (ok0 _), tw, nw]
      exact ht x
    | bound => simp [TypeTree.subst, tw, nw]
  | _ => simp only [TypeTree.subst, tw]; omega

private theorem wtSub (ht : ∀ x, tw w a (θ x) ≤ c x + 1 + r)
    (hs : ∀ x, wt w a b (σ x) ≤ d x + 1 + r) (M : TermTree O n m) :
    wt w a b (M.subst θ σ) ≤ wt w c d M + r := by
  induction M with
  | var x =>
    cases x with
    | free x =>
      simp only [TermTree.subst, wtRen w a b _ (ok0 _) (ok0 _), wt, nw]
      exact hs x
    | bound => simp [TermTree.subst, wt, nw]
  | lam A _ _ | tapp _ A _ =>
    have := twSub w a ht A
    simp only [TermTree.subst, wt]; omega
  | _ => simp only [TermTree.subst, wt]; omega

private theorem stepBound {M N : Tm O} (h : Step M N) :
    wt w a b N ≤ 2 * wt w a b M := by
  induction h generalizing a b with
  | beta x A M N =>
    have t : ∀ X, tw w a (.var (.free X) : Ty O) ≤ a X + 1 + wt w a b N := by
      intro X; simp [tw, nw]
    have s : ∀ y, wt w a b (tmOne x N y) ≤ pull b (Name.close x) y + 1 + wt w a b N := by
      intro y
      by_cases e : y = x
      · simp only [tmOne, ite_eq_left e]; omega
      · simp [tmOne, e, pull, Name.close, nw, wt]
    have := wtSub w a b t s M
    simp only [Tm.abs, wt, wtRen w a b _ (ok0 _) (ok0 _)]
    change _ ≤ 2 * (max (max (tw w a A) (wt w a (pull b (Name.close x)) M) + 1) (wt w a b N) + 1)
    omega
  | typeBeta X M B =>
    have t : ∀ Y, tw w a (tyOne X B Y) ≤ pull a (Name.close X) Y + 1 + tw w a B := by
      intro Y
      by_cases e : Y = X
      · simp only [tyOne, ite_eq_left e]; omega
      · simp [tyOne, e, pull, Name.close, nw, tw]
    have s : ∀ y, wt w a b (.var (.free y) : Tm O) ≤ b y + 1 + tw w a B := by
      intro y; simp [wt, nw]
    have := wtSub w a b t s M
    simp only [Tm.typeAbs, wt, wtRen w a b _ (ok0 _) (ok0 _)]
    change _ ≤ 2 * (max (wt w (pull a (Name.close X)) b M + 1) (tw w a B) + 1)
    omega
  | lam x _ _ ih =>
    simp only [Tm.abs, wt, wtRen w a b _ (ok0 _) (ok0 _)]
    specialize ih (pull a (id : Name 0 → Name 0)) (pull b (Name.close x))
    omega
  | tabs X _ ih =>
    simp only [Tm.typeAbs, wt, wtRen w a b _ (ok0 _) (ok0 _)]
    specialize ih (pull a (Name.close X)) (pull b (id : Name 0 → Name 0))
    omega
  | left _ _ ih | right _ _ ih | tapp _ _ ih =>
    specialize ih a b
    simp only [wt]; omega

private theorem namesFinite (n r : Nat) : {x : Name n | nw id x ≤ r}.Finite := by
  apply (((Set.finite_univ (α := Fin (r+1))).image (fun i => Name.free (n := n) i.val)).union
    (Set.finite_univ.image (@Name.bound n))).subset
  intro x hx
  cases x with
  | free x => exact Or.inl ⟨⟨x, Nat.lt_succ_of_le hx⟩, trivial, rfl⟩
  | bound i => exact Or.inr ⟨i, trivial, rfl⟩

private theorem typesFinite (r : Nat) (hw : {o | w o ≤ r}.Finite) (n : Nat) :
    {A : TypeTree O n | tw w id A ≤ r}.Finite := by
  induction r generalizing n with
  | zero =>
    apply Set.finite_empty.subset
    intro A h
    cases A <;> simp [tw] at h
  | succ r ih =>
    have h' : {o | w o ≤ r}.Finite := hw.subset fun _ h => Nat.le_succ_of_le h
    apply ((((h'.image TypeTree.atom).union ((namesFinite n r).image TypeTree.var)).union
      (Set.Finite.image2 TypeTree.arr (ih h' n) (ih h' n))).union
      ((ih h' (n+1)).image TypeTree.all)).subset
    intro A h
    cases A <;> simp only [Set.mem_ofPred_eq, tw, Nat.succ_le_succ_iff, max_le_iff] at h
    case atom o => exact Or.inl (Or.inl (Or.inl ⟨o,h,rfl⟩))
    case var x => exact Or.inl (Or.inl (Or.inr ⟨x,h,rfl⟩))
    case arr A B => exact Or.inl (Or.inr ⟨A,h.1,B,h.2,rfl⟩)
    case all A => exact Or.inr ⟨A,h,rfl⟩

private theorem termsFinite (r : Nat) (hw : {o | w o ≤ r}.Finite) (n m : Nat) :
    {M : TermTree O n m | wt w id id M ≤ r}.Finite := by
  induction r generalizing n m with
  | zero =>
    apply Set.finite_empty.subset
    intro M h
    cases M <;> simp [wt] at h
  | succ r ih =>
    have h' : {o | w o ≤ r}.Finite := hw.subset fun _ h => Nat.le_succ_of_le h
    have t := typesFinite w r h' n
    apply (((((namesFinite m r).image TermTree.var).union
      (Set.Finite.image2 TermTree.lam t (ih h' n (m+1)))).union
      (Set.Finite.image2 TermTree.app (ih h' n m) (ih h' n m))).union
      ((ih h' (n+1) m).image TermTree.tabs)).union
      (Set.Finite.image2 TermTree.tapp (ih h' n m) t) |>.subset
    intro M h
    cases M <;> simp only [Set.mem_ofPred_eq, wt, Nat.succ_le_succ_iff, max_le_iff] at h
    case var x => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x,h,rfl⟩)))
    case lam A M => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨A,h.1,M,h.2,rfl⟩)))
    case app M N => exact Or.inl (Or.inl (Or.inr ⟨M,h.1,N,h.2,rfl⟩))
    case tabs M => exact Or.inl (Or.inr ⟨M,h,rfl⟩)
    case tapp A M => exact Or.inr ⟨M,h.1,A,h.2,rfl⟩

private def Supported (f : (O → Nat) → Nat) : Prop :=
  ∃ s : Set O, s.Finite ∧ ∀ w, (∀ o ∈ s, w o = 0) → f w = f (fun _ => 0)

private theorem constantSupport (i : Nat) : Supported (O := O) (fun _ => i) :=
  ⟨∅, Set.finite_empty, fun _ _ => rfl⟩

private theorem combine {f g : (O → Nat) → Nat} (h : Supported f) (j : Supported g) :
    Supported (fun w => max (f w) (g w) + 1) := by
  obtain ⟨s,hs,es⟩ := h
  obtain ⟨t,ht,et⟩ := j
  refine ⟨s ∪ t, hs.union ht, fun v hv => ?_⟩
  dsimp only
  rw [es v (fun o ho => hv o (Or.inl ho)), et v (fun o ho => hv o (Or.inr ho))]

private theorem inc {f : (O → Nat) → Nat} (h : Supported f) :
    Supported (fun w => f w + 1) := by
  obtain ⟨s,hs,e⟩ := h
  exact ⟨s,hs,fun v hv => congrArg Nat.succ (e v hv)⟩

private theorem typeSupport (A : TypeTree O n) : Supported (fun v => tw v id A) := by
  induction A with
  | atom o => exact ⟨{o}, Set.finite_singleton o, fun v hv => congrArg Nat.succ (hv o rfl)⟩
  | var x => exact constantSupport (nw id x + 1)
  | arr _ _ i j => exact combine i j
  | all _ i => exact inc i

private theorem termSupport (M : TermTree O n m) : Supported (fun v => wt v id id M) := by
  induction M with
  | var x => exact constantSupport (nw id x + 1)
  | lam A _ i => exact combine (typeSupport A) i
  | app _ _ i j => exact combine i j
  | tabs _ i => exact inc i
  | tapp _ A i => exact combine i (typeSupport A)

theorem finiteSteps (M : Tm O) : {N | Step M N}.Finite := by
  classical
  obtain ⟨s,hs,e⟩ := termSupport M
  let D := 2 * wt (fun _ => 0) id id M
  let v := fun o => if o ∈ s then 0 else D+1
  have hv : {o | v o ≤ D}.Finite := by
    apply hs.subset
    intro o ho
    by_contra h
    simp [v,h] at ho
    omega
  apply (termsFinite v D hv 0 0).subset
  intro N h
  have bnd := stepBound v id id (show Step M N from h)
  dsimp only at e
  rw [e v (by intro o ho; simp [v,ho])] at bnd
  exact bnd

theorem snAcc {M : Tm O} (h : SN M) : Acc (fun N M => Step M N) M :=
  Classical.byContradiction fun hn => h (not_acc_iff_exists_descending_chain.mp hn)

theorem lengthsFinite {M : Tm O} (h : SN M) : {k | LengthFrom M k}.Finite := by
  have acc := snAcc h
  clear h
  induction acc with
  | intro M _ ih =>
    have hf := (finiteSteps M).biUnion (t := fun N => {k | LengthFrom N k})
      (fun N hN => ih N hN)
    apply ((hf.image Nat.succ).insert 0).subset
    intro k hk
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      obtain ⟨N,hN,hk⟩ := (show ∃ N, Step M N ∧ LengthFrom N k from hk)
      exact Or.inr ⟨k, Set.mem_iUnion₂.mpr ⟨N,hN,hk⟩,rfl⟩

theorem longest {M : Tm O} (h : SN M) :
    ∃ i, LengthFrom M i ∧ ∀ k, LengthFrom M k → k ≤ i := by
  let s := (lengthsFinite h).toFinset
  have mem (k) : k ∈ s ↔ LengthFrom M k := Set.Finite.mem_toFinset _
  have hs : s.Nonempty := ⟨0,(mem 0).mpr trivial⟩
  exact ⟨s.max' hs, (mem _).mp (s.max'_mem hs), fun k hk => s.le_max' k ((mem k).mpr hk)⟩

theorem variable_mem {R : Set (Tm O)} (h : Candidate R) (x : Nat) :
    TermTree.var (.free x) ∈ R :=
  h.expand trivial (by intro N s; cases s)

theorem candidateSN : Candidate {M : Tm O | SN M} where
  sn h := h
  closed := by
    intro M N h e
    rintro ⟨f,hf,hs⟩
    apply h
    refine ⟨fun i => Nat.casesOn i M f, rfl, ?_⟩
    intro i
    cases i with
    | zero => change Step M (f 0); rw [hf]; exact e
    | succ i => exact hs i
  expand := by
    intro M _ h
    rintro ⟨f,rfl,hs⟩
    exact h _ (hs 0) ⟨fun i => f (i+1),rfl,fun i => hs (i+1)⟩

theorem snOfMap (F : Tm O → Tm O) (liftStep : ∀ {M N}, Step M N → Step (F M) (F N))
    {M : Tm O} (h : SN (F M)) : SN M := by
  rintro ⟨f,rfl,hs⟩
  exact h ⟨fun i => F (f i),rfl,fun i => liftStep (hs i)⟩

theorem candidateArrow {R S : Set (Tm O)} (hr : Candidate R) (hs : Candidate S) :
    Candidate (arrow R S) where
  sn := by
    intro M h
    let x : Tm O := .var (.free 0)
    exact snOfMap (fun L => .app L x) (Step.left x) (hs.sn (h x (variable_mem hr 0)))
  closed := by
    intro M L h e N hn
    exact hs.closed (h N hn) (.left N e)
  expand := by
    intro M hm h N hn
    have acc := snAcc (hr.sn hn)
    induction acc with
    | intro N _ ih =>
      apply hs.expand (by trivial)
      intro P e
      cases e with
      | beta => cases hm
      | left _ s => exact h _ s N hn
      | right _ s => exact ih _ s (hr.closed hn s)

theorem candidateQuant (S : Ty O → {R : Set (Tm O) // Candidate R} → Set (Tm O))
    (hs : ∀ B R, Candidate (S B R)) : Candidate (quant S) where
  sn := by
    intro M h
    let B : Ty O := .var (.free 0)
    let R : {R : Set (Tm O) // Candidate R} := ⟨_,candidateSN⟩
    exact snOfMap (fun L => .tapp L B) (Step.tapp B) ((hs B R).sn (h B R))
  closed := by
    intro M L h e B R
    exact (hs B R).closed (h B R) (.tapp B e)
  expand := by
    intro M hm h B R
    apply (hs B R).expand (by trivial)
    intro P e
    cases e with
    | typeBeta => cases hm
    | tapp _ s => exact h _ s B R

end PC2D1.FND04.CandidateOps
