import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Products
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
open CategoryTheory P202Specs.SingularChains
open P202Specs.AlexanderWhitney (postSimplex)
universe w
namespace IndexGeometry.TOP05.OddDiagonalSpec
set_option backward.isDefEq.respectTransparency false
open ProductSpec
variable {X Y : TopCat.{w}} {n : ℕ}

abbrev Cell (X : TopCat.{w}) := Σ n, Simplex X n
abbrev Word (X : TopCat.{w}) := List (Cell X)
/-- Direct sum over arities and total degrees, in the free simplex basis. -/
abbrev Tensor (X : TopCat.{w}) := Word X →₀ ℤ
def degree (l : Word X) := (l.map Sigma.fst).sum
def pureWord (l : Word X) : Tensor X := Finsupp.single l 1
def extend {A B : Type*} [AddCommGroup B] (f : A → B) : (A →₀ ℤ) →ₗ[ℤ] B :=
  Finsupp.linearCombination ℤ f

def piece (X : TopCat.{w}) (k m : ℕ) : Submodule ℤ (Tensor X) :=
  Finsupp.supported ℤ ℤ {l | l.length = k ∧ degree l = m}

def push (f : X ⟶ Y) : Tensor X →ₗ[ℤ] Tensor Y :=
  Finsupp.lmapDomain ℤ ℤ (List.map (fun a : Cell X => (⟨a.1,postSimplex f _ a.2⟩ : Cell Y)))

def prepend (a : Cell X) : Module.End ℤ (Tensor X) :=
  Finsupp.lmapDomain ℤ ℤ (List.cons a)

def firstD (l : Word X) : Cell X → Tensor X
  | ⟨0,_⟩ => 0
  | ⟨m+1,s⟩ => extend (fun z => pureWord (⟨m,z⟩ :: l))
      (boundary ℤ ℤ X m (Finsupp.single s 1))

def boundaryWord : Word X → Tensor X
  | [] => 0
  | a :: l => firstD l a + (-1 : ℤ)^a.1 • prepend a (boundaryWord l)

def dT (X : TopCat.{w}) : Module.End ℤ (Tensor X) := extend boundaryWord

def rotateWord : Word X → Tensor X
  | [] => pureWord []
  | a :: l => (-1 : ℤ)^(a.1 * degree l) • pureWord (l ++ [a])

def t (X : TopCat.{w}) : Module.End ℤ (Tensor X) := extend rotateWord

def step {V : Type*} [AddCommGroup V] (p r : ℕ) (T : Module.End ℤ V) : Module.End ℤ V :=
  if r % 2 = 0 then T - 1 else ∑ i ∈ Finset.range p, T^i

def appendCell (m : ℕ) : Tensor X →ₗ[ℤ] Chains ℤ X m →ₗ[ℤ] Tensor X :=
  extend fun l => extend fun s => pureWord (l ++ [⟨m,s⟩])

def awIter (X : TopCat.{w}) : ℕ → ∀ n, Co X n (Tensor X)
  | 0, n => extend fun s => pureWord [⟨n,s⟩]
  | k+1, n => ∑ i : P202Specs.AlexanderWhitney.Diagonal n,
      cup (appendCell i.val.2) i.property (awIter X k i.val.1) LinearMap.id

/-- Unsigned coordinate pairing. Normalizing scalars are applied separately. -/
def evalCell {p : ℕ} (a : Co X n (ZMod p)) (c : Cell X) : ZMod p :=
  if h : c.1 = n then a (Finsupp.single (h ▸ c.2) 1) else 0

def evaluate {p : ℕ} (a : Co X n (ZMod p)) : Tensor X →ₗ[ℤ] ZMod p :=
  extend fun l => (l.map (evalCell a)).prod

abbrev Model (n : ℕ) : TopCat.{w} := SimplexCategory.toTop.obj (SimplexCategory.mk n)
abbrev Family := ∀ n, Tensor (Model.{w} n)
def value (x : Family.{w}) (s : Simplex X n) := push s.down (x n)
def realize (x : Family.{w}) (X : TopCat.{w}) (n : ℕ) : Co X n (Tensor X) :=
  extend (value x)

def homogeneous (k r : ℕ) (x : Family.{w}) : Prop :=
  ∀ n, x n ∈ piece _ k (n+r)

def cofaces (n : ℕ) : Tensor (Model.{w} n) →ₗ[ℤ] Tensor (Model.{w} (n+1)) :=
  ∑ i : Fin (n+2), (-1 : ℤ)^i.val • push (SimplexCategory.toTop.map (SimplexCategory.δ i))

def diff (r : ℕ) (x : Family.{w}) : Family.{w}
  | 0 => dT _ (x 0)
  | n+1 => dT _ (x (n+1)) - (-1 : ℤ)^r • cofaces n (x n)

def coeff (p r : ℕ) (x : Family.{w}) : Family.{w} :=
  fun n => step p r (t _) (x n)

def start (p : ℕ) : Family.{w} := fun n =>
  awIter (Model n) (p-1) n (Finsupp.single (ULift.up (𝟙 _)) 1)

structure Diagonal (p : ℕ) where
  D : ℕ → Family.{w}
  graded : ∀ r, homogeneous p r (D r)
  initial : D 0 = start p
  chain : diff 0 (D 0) = 0
  higher : ∀ r, diff (r+1) (D (r+1)) = coeff p r (D r)

def existence : Prop := ∀ p : ℕ, Nat.Prime p → Odd p → Nonempty (Diagonal.{w} p)

def comparison : Prop := ∀ p : ℕ, Nat.Prime p → Odd p → ∀ A B : Diagonal.{w} p,
  ∃ H : ℕ → Family.{w}, (∀ r, homogeneous p (r+1) (H r)) ∧
    diff 1 (H 0) = A.D 0 - B.D 0 ∧
    ∀ r, diff (r+2) (H (r+1)) = A.D (r+1) - B.D (r+1) - coeff p r (H r)

def lifting : Prop := ∀ k r (x : Family.{w}), homogeneous k r x → diff r x = 0 →
  (∃ z ∈ piece (Model 0) k (r+1), dT _ z = x 0) →
  ∃ y : Family.{w}, homogeneous k (r+1) y ∧ diff (r+1) y = x

def naturality : Prop := ∀ (x : Family.{w}) {X Y : TopCat.{w}} (f : X ⟶ Y)
  (n : ℕ) (s : Simplex X n), value x (postSimplex f n s) = push f (value x s)

def evaluation : Prop := ∀ p : ℕ, Nat.Prime p → Odd p → ∀ (A : Diagonal.{w} p)
  (X : TopCat.{w}) (n : ℕ),
  realize (A.D 0) X n = awIter X (p-1) n ∧
  ∀ r (z : Chains ℤ X (n+1)), dT X (realize (A.D (r+1)) X (n+1) z) -
    (-1 : ℤ)^(r+1) • realize (A.D (r+1)) X n (boundary ℤ ℤ X n z) =
    step p r (t X) (realize (A.D r) X (n+1) z)
end IndexGeometry.TOP05.OddDiagonalSpec
