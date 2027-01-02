import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ChangeBase
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchLimit

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth PC2D1.FND06.ChangeBase
universe u
namespace PC2D1.FND06.Iteration
noncomputable section

structure Stage where
  X : Type u
  ne : Nonempty X
  r : X → X → Prop

instance (S : Stage) : Nonempty S.X := S.ne

/-- Comparison by isomorphism with a proper initial segment. -/
def Smaller {S T : Stage.{u}} (a : S.X) (b : T.X) :=
  ∃ c, T.r c b ∧ ∃ e : Below S.r a ≃ Below T.r c,
    ∀ x y, S.r x.val y.val ↔ T.r (e x).val (e y).val

/-- Regularity and strong limit use only graphs belonging to the supplier. -/
def Inaccessible (S : Stage) (a : S.X) :=
  IsOrdinal S.r a ∧ (∃ w, Core.Omega.leastInductive S.r w ∧ S.r w a) ∧
  (∀ d, S.r d a → ∀ f, Core.graphOn S.r f d →
    (∀ i y, S.r i d → Core.graphValue S.r f i y → S.r y a) →
    ∃ b, S.r b a ∧ ∀ i y, S.r i d → Core.graphValue S.r f i y → S.r y b) ∧
  ∀ d, S.r d a → ¬ ∃ f, Core.graphOn S.r f a ∧
    (∀ i y, S.r i a → Core.graphValue S.r f i y → ∀ z, S.r z y → S.r z d) ∧
    ∀ i j y, S.r i a → S.r j a → Core.graphValue S.r f i y →
      Core.graphValue S.r f j y → i = j

variable {S P T : Stage.{u}}
/-- Membership of a supplier subset in the supplier's own ultrapower.
Every member must be a seed, and the seeds present must be exactly x. -/
def Present {M : Type u} {B : Base M M} (E : Short B) (x : M) :=
  ∃ (I : Fn B) (y : Rep B), (∀ i, value I i = ground i) ∧
    ∀ z, atom E B.s z y ↔ ∃ a : B.Lg, B.r a.val x ∧ atom E Eq z (I,a)

def Missing {M : Type u} {B : Base M M} (E : Short B) (d : M) :=
  ∃ x, (∀ z, B.r z x → B.r z d) ∧ ¬ Present E x

/-- The bijective change of presentation of the quotient (e.g. collapse)
is specified by its action on satisfaction in the membership language. -/
structure Active (S P T : Stage.{u}) where
  B : Base S.X P.X
  supply : B.r = S.r
  parent : B.s = P.r
  agree : Agree B
  E : Extender (supplier B)
  F : Short B
  uses : Uses E.toShort F
  fragment : Fragment B
  rank : Rep B → Ordinal.{u}
  repr : Ult F rank ≃ T.X
  iso : ∀ {n} (p : TupleForm n) s, Core.truth (edge F rank) p s ↔
    Core.truth T.r p (repr ∘ s)
  const : P.X → Fn B
  constant : ∀ x i, value (const x) i = x

def Active.map (A : Active S P T) (x : P.X) : T.X :=
  A.repr (name A.F A.rank (A.const x,⟨A.B.κ,A.B.lt⟩))

def Active.Nice (A : Active S P T) :=
  Inaccessible S A.B.support ∧ Missing A.E.toShort A.B.support ∧
    ∀ d, S.r d A.B.support → ¬ Missing A.E.toShort d

/-- n is the supplying time and k the parent time. -/
inductive Step (n : ℕ) : ℕ → Stage.{u} → Stage.{u} → Stage.{u} → Type (u+1)
  | pad (M) : Step n n M M M
  | use {k S P T} (h : k ≤ n) (a : Active S P T) : Step n k S P T

variable {n k : ℕ}
def Step.map : Step n k S P T → P.X → T.X
  | .pad _ => id
  | .use _ a => a.map

def Step.data : Step n k S P T → Option (Active S P T)
  | .pad _ => none
  | .use _ a => some a

/-- D is the initial segment of edge times. Entries beyond it are unused. -/
structure Tree (D : ℕ → Prop) where
  M : ℕ → Stage.{u}
  parent : ℕ → ℕ
  step : ∀ n, D n → Step n (parent n) (M n) (M (parent n)) (M (n+1))

abbrev FiniteTree (last : ℕ) := Tree (fun n => n < last)
abbrev OmegaTree := Tree (fun _ => True)

namespace Tree
variable {D : ℕ → Prop} (t : Tree.{u} D)
abbrev Act (i : ℕ) := Active (t.M i) (t.M (t.parent i)) (t.M (i+1))
def At (i : ℕ) (a : t.Act i) := ∃ h, (t.step i h).data = some a

def Nice :=
  (∀ i a, t.At i a → a.Nice) ∧
  ∀ i j, i < j → ∀ a b, t.At i a → t.At j b →
    Smaller (S := t.M i) (T := t.M j) a.B.support b.B.support

def Marked :=
  ∀ j b, t.At j b → t.parent j < j →
    ∃ i, t.parent j ≤ i ∧ i < j ∧ ∃ a, t.At i a ∧
      (∀ l, t.parent j ≤ l → l < i → ∀ c, ¬ t.At l c) ∧
      Smaller (S := t.M j) (T := t.M i) b.B.κ a.B.support

inductive Link (t : Tree.{u} D) : ∀ i j, ((t.M i).X → (t.M j).X) → Prop
  | step (n : ℕ) (h : D n) : Link t (t.parent n) (n+1) (t.step n h).map
end Tree

structure Branch (t : OmegaTree.{u}) where
  b : ℕ → ℕ
  root : b 0 = 0
  inc : StrictMono b
  cofinal : ∀ n, ∃ i, n ≤ b i
  f : ∀ i, (t.M (b i)).X → (t.M (b (i+1))).X
  link : ∀ i, t.Link (b i) (b (i+1)) (f i)

namespace Branch
variable {t : OmegaTree.{u}} (p : Branch t)
abbrev stage (i) := t.M (p.b i)
def move {i j : ℕ} (h : i ≤ j) : (p.stage i).X → (p.stage j).X :=
  Nat.leRec (motive := fun k _ => (p.stage i).X → (p.stage k).X)
    id (fun k _ g => p.f k ∘ g) h

def Result :=
  ∃ c : BranchLimit.Chain.{u}, ∃ e : ∀ i, (p.stage i).X ≃ c.M i,
    (∀ i x y, c.E i (e i x) (e i y) ↔ (p.stage i).r x y) ∧
    (∀ {i j} (h : i ≤ j) x, c.j h (e i x) = e j (p.move h x)) ∧
    (∀ i, SetTheory.elementary (p.stage i).r c.edge (c.ι i ∘ e i)) ∧
    (∀ {i j} (h : i ≤ j) x, c.ι j (e j (p.move h x)) = c.ι i (e i x)) ∧
    ((∃ (m : ℕ → ℕ) (h : StrictMono m), (∀ k, ∃ i, k ≤ m i) ∧
      ∃ a : ∀ i, (p.stage (m i)).X, (∀ i, Core.isOrdSet (p.stage (m i)).r (a i)) ∧
        ∀ i, (p.stage (m (i+1))).r (a (i+1)) (p.move (h (Nat.lt_succ_self i)).le (a i))) →
      ¬ WellFounded c.edge)
end Branch
namespace Expected
def FiniteTreeType := ℕ → Type (u+1)
def FiniteTreeValue := @PC2D1.FND06.Iteration.FiniteTree.{u}
def OmegaTreeType := Type (u+1)
def OmegaTreeValue := @PC2D1.FND06.Iteration.OmegaTree.{u}
def NiceType := ∀ {D : ℕ → Prop}, Tree.{u} D → Prop
def NiceValue := @PC2D1.FND06.Iteration.Tree.Nice.{u}
def MarkedType := ∀ {D : ℕ → Prop}, Tree.{u} D → Prop
def MarkedValue := @PC2D1.FND06.Iteration.Tree.Marked.{u}
def BranchType := OmegaTree.{u} → Type u
def BranchValue := @PC2D1.FND06.Iteration.Branch.{u}
def follow : Prop := ∀ (t : OmegaTree.{u}) (p : Branch t), p.Result
def elementary : Prop := ∀ {n k} {S P T : Stage.{u}} (a : Step n k S P T),
  SetTheory.elementary P.r T.r a.map
end Expected
end
end PC2D1.FND06.Iteration
