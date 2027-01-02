import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09a3

open JointFoundations.FND02 PC2D1.FND06.Iteration
universe u
namespace PC2D1.FND06.PadCompression
noncomputable section

variable (t : OmegaTree.{u})
def Used (n : ℕ) := ∃ a, t.At n a

inductive Route (t : OmegaTree.{u}) :
    ∀ i j, ((t.M i).X → (t.M j).X) → Prop
  | nil (i) : Route t i i id
  | cons {i j k f g} : t.Link i j f → Route t j k g → Route t i k (g ∘ f)

def Descends (x : ∀ i, (t.M i).X) :=
  (∀ i, Core.isOrdSet (t.M i).r (x i)) ∧
  ∀ i j f, Route t i j f → i < j → (t.M j).r (x j) (f (x i))

/-- Reindex an active edge without changing any of its data. -/
def reindex {S P T S' P' T' : Stage.{u}} (a : Active S P T)
    (s : S = S') (p : P = P') (q : T = T') : Active S' P' T' :=
  s ▸ p ▸ q ▸ a

structure Blocks where
  first : ℕ → ℕ
  block : ℕ → ℕ
  zero : first 0 = 0
  inc : StrictMono first
  bounds : ∀ n, first (block n) ≤ n ∧ n < first (block n + 1)
  active : ∀ n, Used t n ↔ ∃ i, first (i+1) = n+1
  same : ∀ n, t.M n = t.M (first (block n))
  step : ∀ i, Active (t.M (first i))
    (t.M (first (block (t.parent (first (i+1)-1))))) (t.M (first (i+1)))
  retained : ∀ i n, first (i+1) = n+1 → ∀ a, t.At n a →
    ∃ (s : t.M n = t.M (first i))
      (p : t.M (t.parent n) = t.M (first (block (t.parent (first (i+1)-1)))))
      (q : t.M (n+1) = t.M (first (i+1))), step i = reindex a s p q
  le : ∀ i, block (t.parent (first (i+1)-1)) ≤ i

variable {t}
def Blocks.tree (B : Blocks t) : OmegaTree.{u} where
  M i := t.M (B.first i)
  parent i := B.block (t.parent (B.first (i+1)-1))
  step i _ := .use (B.le i) (B.step i)

/-- The canonical tag quotient, with the branch composition laws supplied
as proofs to keep this specification independent of the implementation. -/
structure Laws (p : Branch t) : Prop where
  refl : ∀ i x, p.move (le_refl i) x = x
  comp : ∀ {i j k} (h : i ≤ j) (g : j ≤ k) x, p.move g (p.move h x) = p.move (h.trans g) x
  elem : ∀ {i j} (h : i ≤ j), SetTheory.elementary (p.stage i).r (p.stage j).r (p.move h)

def diagram (p : Branch t) (h : Laws p) : BranchLimit.Chain.{u} where
  M i := (p.stage i).X
  inhabitedStage i := (p.stage i).ne
  E i := (p.stage i).r
  j g := p.move g
  refl := h.refl
  comp := h.comp
  elem := h.elem

def Lift (B : Blocks t) (p : Branch B.tree) :=
  ∃ (q : Branch t) (m : ℕ → ℕ) (_ : StrictMono m)
    (e : ∀ i, q.b (m i) = B.first (p.b i))
    (hp : Laws p) (hq : Laws q)
    (F : (diagram p hp).Limit ≃ (diagram q hq).Limit),
    (∀ x y, (diagram p hp).edge x y ↔ (diagram q hq).edge (F x) (F y)) ∧
    ∀ i x, F ((diagram p hp).ι i x) =
      (diagram q hq).ι (m i) (cast (congrArg (fun j => (t.M j).X) (e i).symm) x)

namespace Expected
def compress : Prop := ∀ (t : OmegaTree.{u}), t.Nice → t.Marked →
  (∀ n, ∃ k, n ≤ k ∧ Used t k) →
  ∃ B : Blocks t, B.tree.Nice ∧ B.tree.Marked ∧
    (∀ x, Descends t x → Descends B.tree (fun i => x (B.first i))) ∧
    ∀ p, Lift B p

def tail : Prop := ∀ (t : OmegaTree.{u}) (N : ℕ), (∀ n, N ≤ n → ¬ Used t n) →
  ∃ (q : Branch t) (i : ℕ) (h : Laws q),
    (∀ k, q.b (i+k) = N+k) ∧ Function.Bijective ((diagram q h).ι i) ∧
    ∀ x y, (diagram q h).edge ((diagram q h).ι i x) ((diagram q h).ι i y) ↔
      (q.stage i).r x y
end Expected
end
end PC2D1.FND06.PadCompression
