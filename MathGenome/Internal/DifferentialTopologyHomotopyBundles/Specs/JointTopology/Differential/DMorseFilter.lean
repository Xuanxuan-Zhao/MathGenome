import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.MorseFilter
open SmoothManifolds ModelData MorseData HandleData Set
noncomputable section
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  (S : Manifold n a M) (f : M → ℝ)

/-- Consecutive regular sublevels, with a product step before every
single critical change and one final product step. -/
inductive Steps (bound : M → ℝ) (b : ℝ) : ℝ → List (M × ℕ) → Prop
  | finish {l} (lt : l < b) (left : IsRegularLevel S f l) (right : IsRegularLevel S f b)
      (free : ∀ x ∈ slab f l b, ¬ IsCritical S f x) : Steps bound b l []
  | next {l p k r tail} (pos : 0 < r) (small : r < bound p)
      (gap : l < f p - r) (inside : f p + r < b)
      (left : IsRegularLevel S f l) (lower : IsRegularLevel S f (f p - r))
      (free : ∀ x ∈ slab f l (f p - r), ¬ IsCritical S f x)
      (critical : IsCritical S f p) (index : HasIndex S f p k)
      (only : ∀ x ∈ slab f (f p - r) (f p + r), IsCritical S f x → x = p)
      (rest : Steps bound b (f p + r) tail) : Steps bound b l ((p,k) :: tail)

def Filtration (l b : ℝ) : Prop :=
  IsCompact (slab f l b) ∧ Disjoint (slab f l b) (boundary S) ∧
  ∀ bound : M → ℝ, (∀ p, IsCritical S f p → 0 < bound p) →
    ∃ L : List (M × ℕ), (L.map Prod.fst).Nodup ∧
      (∀ p, p ∈ L.map Prod.fst ↔ IsCritical S f p) ∧ Steps S f bound b l L

def Separated : Prop :=
  {p | IsCritical S f p}.Finite ∧ InjOn f {p | IsCritical S f p}

def closedType : Prop :=
  ∀ {n : ℕ},
  ∀ (W : Closed.{u} n) (g : W.X → ℝ), IsMorse W.smooth g → Separated W.smooth g →
    ∃ l b, sublevel g l = ∅ ∧ sublevel g b = univ ∧ level g b = ∅ ∧
      Filtration W.smooth g l b

variable {A B : Closed.{u} n} {C : Cobordism A B}

def EndFormula {D : Closed.{u} n} {W : Body.{u} (n+1)} {i : D.X → W.X}
    (J : Collar D.smooth W i) (g : W.X → ℝ) : Prop :=
  level g 0 = range i ∧ ∃ d : ℝ, 0 < d ∧
    ∀ z : D.X × Ico (0:ℝ) J.width, z.2.val < d → g (J.j z) = z.2.val

def Truncated {D : Closed.{u} n} {W : Body.{u} (n+1)} {i : D.X → W.X}
    (J : Collar D.smooth W i) (g : W.X → ℝ) (t : ℝ) : Prop :=
  t < J.width ∧ sublevel g t = J.j '' {z | z.2.val ≤ t} ∧
    ∀ z : D.X × Ico (0:ℝ) J.width, z.2.val ≤ t → g (J.j z) = z.2.val

def relativeType : Prop :=
  ∀ {n : ℕ},
  ∀ {A B : Closed.{u} n} {C : Cobordism A B} (J : Collared C) (g : C.W.X → ℝ),
    IsMorse C.W.smooth g → Separated C.W.smooth g →
    (∀ x, g x ∈ Icc (0:ℝ) 1) → EndFormula J.left g →
    EndFormula J.right (fun x => 1 - g x) →
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ t < 1 - t ∧
      Truncated J.left g t ∧ Truncated J.right (fun x => 1 - g x) t ∧
      Filtration C.W.smooth g t (1 - t)

end
end JointTopology.MorseFilter
