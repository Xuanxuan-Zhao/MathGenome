import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Max

noncomputable section
namespace FourVolumes.EQ02

/-- Only the restriction of the path to [a,b] matters. Both ends of
each edge use the same path, hence consecutive edges agree at the node.
Zero edges are possible precisely for a singleton interval. -/
structure PolygonData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) where
  n : ℕ
  node : Fin (n + 1) → ℝ
  first : node 0 = a
  last : node (Fin.last n) = b
  increasing : StrictMono node
  path : ℝ → E
  velocity : Fin n → E
  edge : ∀ i : Fin n, ∀ t ∈ Set.Icc (node i.castSucc) (node i.succ),
    path t = path (node i.castSucc) + (t - node i.castSucc) • velocity i

namespace Specs
universe u

def polygonType := (E : Type u) → [NormedAddCommGroup E] → [NormedSpace ℝ E] → ℝ → ℝ → Type u
def polygonValue : polygonType.{u} := @PolygonData.{u}

def meshType := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ}, PolygonData E a b → ℝ

/-- Include zero for the trivial subdivision. All actual steps are positive. -/
def meshValue : meshType.{u} := fun {_} [_] [_] {_ _} p =>
  let steps := Finset.univ.image (fun i : Fin p.n => p.node i.succ - p.node i.castSucc)
  (insert 0 steps).max' (Finset.insert_nonempty _ _)

def eulerType := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ}, PolygonData E a b → (ℝ → E → E) → Prop

def eulerValue : eulerType.{u} := fun {_} [_] [_] {_ _} p f =>
  ∀ i : Fin p.n, p.velocity i = f (p.node i.castSucc) (p.path (p.node i.castSucc))

def fieldType := ∀ {E : Type u} [NormedAddCommGroup E],
  Set (ℝ × E) → (ℝ → E → E) → ℝ → Prop

def fieldValue : fieldType.{u} := fun {_} [_] B f M =>
  IsCompact B ∧ ContinuousOn (Function.uncurry f) B ∧ 0 ≤ M ∧
    ∀ p ∈ B, ‖f p.1 p.2‖ ≤ M

def deltaType := ∀ {E : Type u} [NormedAddCommGroup E],
  Set (ℝ × E) → (ℝ → E → E) → ℝ → ℝ → ℝ

/-- On a compact box B with field bound M, take both samples in B.
The formula is independent of the proofs of the field hypotheses. -/
def deltaValue : deltaType.{u} := fun {_} [_] B f M δ =>
  sSup {r : ℝ | ∃ p ∈ B, ∃ q ∈ B, |p.1 - q.1| ≤ δ ∧
    ‖p.2 - q.2‖ ≤ M * δ ∧ r = ‖f p.1 p.2 - f q.1 q.2‖}

end Specs
end FourVolumes.EQ02
