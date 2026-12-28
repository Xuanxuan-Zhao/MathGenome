import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Machines
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin

namespace JointFoundations.FND03
namespace Control
abbrev Row (S A : Type) := S → A → Bool ⊕ (S × A × Fin 3)
def move (p : ℕ) (d : Fin 3) := if d = 0 then p - 1 else if d = 1 then p else p + 1
variable {S A B U : Type}

inductive Run (f : Row S A) :
    S → ℕ → (ℕ → A) → ℕ → S → ℕ → (ℕ → A) → Prop where
  | refl (s p t) : Run f s p t 0 s p t
  | cons {s p t r x d n z q u} :
      f s (t p) = .inr (r,x,d) →
      Run f r (move p d) (Function.update t p x) n z q u →
      Run f s p t (n+1) z q u

def Returns (f : Row S A) (s : S) (p : ℕ) (t : ℕ → A) (n : ℕ) (b : Bool) :=
  ∃ z q u, Run f s p t n z q u ∧ f z (u q) = .inl b

def seq (f : Row S A) (g : Row U A) (k : Bool → U) : Row (S ⊕ U) A
  | .inl s, a => match f s a with
    | .inl b => .inr (.inr (k b),a,1)
    | .inr (r,x,d) => .inr (.inl r,x,d)
  | .inr s, a => match g s a with
    | .inl b => .inl b
    | .inr (r,x,d) => .inr (.inr r,x,d)

def track (f : Row S A) : Row S (A × B) := fun s ab =>
  match f s ab.1 with
  | .inl b => .inl b
  | .inr (r,x,d) => .inr (r,(x,ab.2),d)

def scan (test : A → Bool) (edit : A → A) : Row Unit A :=
  fun _ a => if test a then .inr ((),edit a,2) else .inl true

def poly (f : ℕ → ℕ) := ∃ c k : ℕ, ∀ n, f n ≤ c * (n+1)^k

/-- Carry a bit rightwards, stopping just after filling the first blank. -/
def insertBit : Row (Option Bool) (Option Bool)
  | none, _ => .inl true
  | some b, x => .inr (x,some b,2)

/-- The clock indexes binary choices, including those used to guess table entries. -/
inductive Path (f : Bool → Row S A) (σ : ℕ → Bool) (s : S) (t : ℕ → A) :
    ℕ → S → ℕ → (ℕ → A) → Prop where
  | start : Path f σ s t 0 s 0 t
  | next {n r p u z x d} : Path f σ s t n r p u →
      f (σ n) r (u p) = .inr (z,x,d) →
      Path f σ s t (n+1) z (move p d) (Function.update u p x)

def Matches (f : Bool → Row S A) (s : S) (read : Option Bool → A)
    (T : Machine) (w : Word) (σ : ℕ → Bool) (r : ℕ → Config T) :=
  ∀ n z p u, Path f σ s (fun i => read w[i]?) n z p u →
    ((r n).state ≠ 0 ∧ (r n).state ≠ 1) ∧
    ∀ b, f (σ n) z (u p) = .inl b → (r (n+1)).state = if b then 0 else 1

def restart (f : Row S A) (s : S) : Row S A := fun z x =>
  match f z x with
  | .inl true => .inr (s,x,1)
  | y => y
end Control
end JointFoundations.FND03

open JointFoundations.FND03 JointFoundations.FND03.Control
namespace Specs.JointFoundations.FND03
/-- Increment a unary state index without losing any following fields.
The prefix may contain arbitrary earlier rows. -/
def renumberField_type : Prop :=
  ∀ (pre rest : Word) (j : ℕ),
    let w := pre ++ fieldBits j ++ rest
    let v := pre ++ fieldBits (j+1) ++ rest
    Run insertBit (some true) pre.length (fun i => w[i]?)
      ((fieldBits j ++ rest).length + 1) none (w.length + 1) (fun i => v[i]?)
def compileBinary_type : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (f : Bool → Row S A)
    (s : S) (read : Option Bool → A), ∃ T : Machine, ∀ w,
    (∀ σ, ∃ r, branch_value T w r ∧ Matches f s read T w σ r) ∧
    (∀ r, branch_value T w r → ∃ σ, Matches f s read T w σ r)

def loopRun_type : Prop :=
  ∀ {S A : Type} (f : Row S A) (s : S) (p : ℕ → ℕ) (t : ℕ → ℕ → A)
    (cost : ℕ → ℕ) (N : ℕ),
    (∀ i, i < N → ∃ z, Run f s (p i) (t i) (cost i) z (p (i+1)) (t (i+1)) ∧
      f z (t (i+1) (p (i+1))) = .inl true) →
    Run (restart f s) s (p 0) (t 0) (∑ i ∈ Finset.range N, (cost i + 1)) s (p N) (t N)

/-- The first track marks the extent, the second is read-only and the third is
the destination. The update can copy, overwrite, or combine the two tables. -/
def tablePass_type : Prop :=
  ∀ {A B : Type} (op : A → B → B) (a : ℕ → A) (b : ℕ → B) (n : ℕ),
    let t := fun i => (decide (i < n),a i,b i)
    let f := scan (fun x : Bool × A × B => x.1)
      (fun x => (x.1,x.2.1,op x.2.1 x.2.2))
    let u := fun i => (decide (i < n),a i,if i < n then op (a i) (b i) else b i)
    Run f () 0 t n () n u ∧ f () (u n) = .inl true


def compileControl_type : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] (f : Row S A) (s : S)
    (read : Option Bool → A), ∃ T : Machine, deterministic_value T ∧
      (∀ w n b, Returns f s 0 (fun i => read w[i]?) n b →
        ∀ r, branch_value T w r → (r (n+1)).state = if b then 0 else 1) ∧
      ∀ w n z q u, Run f s 0 (fun i => read w[i]?) n z q u →
        ∀ r, branch_value T w r → ¬ halting_value T (r n)

def sequenceRun_type : Prop :=
  ∀ {S U A : Type} (f : Row S A) (g : Row U A) (k : Bool → U)
    s p t n z q u b m c, Run f s p t n z q u → f z (u q) = .inl b →
    Returns g (k b) q u m c → Returns (seq f g k) (.inl s) p t (n+m+1) c

def trackRun_type : Prop :=
  ∀ {S A B : Type} (f : Row S A) (v : ℕ → B) s p t n z q u,
    Run f s p t n z q u →
    Run (track f) s p (fun i => (t i,v i)) n z q (fun i => (u i,v i))

def scanRun_type : Prop :=
  ∀ {A : Type} (test : A → Bool) (edit : A → A) (p n : ℕ) (t : ℕ → A),
    (∀ i, p ≤ i → i < p+n → test (t i) = true) →
    Run (scan test edit) () p t n () (p+n)
      (fun i => if p ≤ i ∧ i < p+n then edit (t i) else t i)

def blankInit_type : Prop :=
  ∀ T : Machine, deterministic_value T → ∀ w : Word,
    ∃ M : Machine, deterministic_value M ∧ (accepts_value M [] ↔ accepts_value T w)

def dovetail_type : Prop :=
  ∀ P : Word → Prop, recursivelyEnumerable_value P →
    recursivelyEnumerable_value (fun w => ¬ P w) → machineDecidable_value P

def polyOps_type : Prop :=
  (∀ c, poly (fun _ => c)) ∧ poly id ∧
  ∀ f g, poly f → poly g →
    poly (fun n => f n + g n) ∧ poly (fun n => f n * g n) ∧ poly (f ∘ g) ∧
    ∀ h : ℕ → ℕ → ℕ, (∀ n i, i < f n → h n i ≤ g n) →
      poly (fun n => ∑ i ∈ Finset.range (f n), h n i)

end Specs.JointFoundations.FND03
