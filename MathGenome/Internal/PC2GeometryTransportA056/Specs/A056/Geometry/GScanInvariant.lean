import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GScanAlgorithm

noncomputable section
namespace A056.GScan

abbrev Frame := E 2 ≃ₗ[ℝ] E 2
def X (f : Frame) (p : E 2) := f p 0
def Y (f : Frame) (p : E 2) := f p 1

def strictLex (a b : E 2) := a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1)
def slope (f : Frame) (a b : E 2) := (Y f b - Y f a) / (X f b - X f a)

/-- Consecutive slopes in traversal order, represented on a top-first stack. -/
def rising (f : Frame) : List (E 2) → Prop
  | c :: b :: a :: s => slope f a b < slope f b c ∧ rising f (b :: a :: s)
  | _ => True

/-- Closed polygonal path of the stack, including the singleton case. -/
def path : List (E 2) → Set (E 2)
  | [] => ∅
  | [a] => {a}
  | b :: a :: s => segment ℝ a b ∪ path (a :: s)

def lowerBoundary (f : Frame) (K : Set (E 2)) : Set (E 2) :=
  {p ∈ K | ∀ q ∈ K, X f q = X f p → Y f p ≤ Y f q}

def chainInvariant (f : Frame) (ps : List (E 2)) : Prop :=
  let vs := scan ps
  let K := convexHull ℝ {p | p ∈ ps}
  List.Sublist vs ps ∧ vs.Pairwise (fun a b => X f a < X f b) ∧
  rising f vs.reverse ∧ path vs.reverse = lowerBoundary f K ∧
  ∀ q ∈ K, ∃ p ∈ path vs.reverse, X f p = X f q ∧ Y f p ≤ Y f q

def preservesGeometry (f : Frame) : Prop :=
  (∀ a b c, turn (f a) (f b) (f c) = turn a b c) ∧
  ∀ S : Set (E 2), f '' (convexHull ℝ S).extremePoints ℝ =
    (convexHull ℝ (f '' S)).extremePoints ℝ

def invariantSpec : Prop :=
  ∀ ps : List (E 2), ps.Pairwise strictLex → ∀ δ : ℝ, 0 < δ →
  ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∃ f g : Frame,
    (∀ p, X f p = p 0 + ε * p 1 ∧ Y f p = p 1 ∧ g p = -f p) ∧
    preservesGeometry f ∧ preservesGeometry g ∧
    ps.Pairwise (fun a b => X f a < X f b) ∧
    (∀ qs, qs <+: ps → chainInvariant f qs) ∧
    (∀ qs, qs <+: ps.reverse → chainInvariant g qs)

end A056.GScan
