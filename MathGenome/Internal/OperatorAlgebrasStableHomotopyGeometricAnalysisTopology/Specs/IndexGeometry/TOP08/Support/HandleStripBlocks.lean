import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C05.Morse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleStripCancellation

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData
open scoped ContDiff

namespace Cancellation

section
variable {X : Type} [TopologicalSpace X]

def above (h : X → ℝ) (a : ℝ) (p q : X) :=
  connectedComponentIn (closure (connectedComponentIn {x | h x < a} p))ᶜ q

end

variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
  {C : BandChart U d v}

def H (A : BandMap f C u) (x : Core d u) := A.level (f x.val).val

structure Cuts (A : BandMap f C u) where
  t : ℤ → ℝ
  bounds : ∀ i : ℤ, 12 * (i : ℝ) < t i ∧ t i < 12 * (i : ℝ) + 1
  good : ∀ i, ∀ y ∈ range (Subtype.val ∘ f), A.level y = t i →
    Function.Surjective (fderiv ℝ A.level y)
  lo : ℤ → Core d u
  hi : ℤ → Core d u
  base : ∀ i, (C.toBand (lo i).val.val).2 = t i - 5 ∧ (C.toBand (hi i).val.val).2 = t i + 5
  close : ∀ x, dist (H A x) (C.toBand x.val.val).2 < 4
  uv : u < v

variable {A : BandMap f C u}
namespace Cuts
variable (D : Cuts A)

def upper (i : ℤ) := above (H A) (D.t i) (D.lo i) (D.hi i)
def block (i : ℤ) := closure (D.upper i) ∩ (D.upper (i+1))ᶜ

abbrev point (f : U → B) (x : Core d u) := (f x.val).val

variable (i : ℤ)
/-- Points at which changes are allowed. -/
def freePart := {x : Core d u | x ∈ D.block i ∧ d x.val < u ∧
    x ∉ frontier (D.upper i) ∧ x ∉ frontier (D.upper (i+1))}

def edits := (point f) '' D.freePart i

/-- All surviving critical points retain their germs from the normalized height. -/
structure Stage (base g : Plane → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ g (range (Subtype.val ∘ f))
  exterior : ∀ y ∉ D.edits i, g =ᶠ[𝓝 y] A.level
  survivor : ∀ y, fderiv ℝ g y = 0 → g =ᶠ[𝓝 y] base

def remaining (g : Plane → ℝ) :=
  {x : Core d u | x ∈ D.block i ∧ fderiv ℝ g (point f x) = 0}

/-- A normalized initial height. Distinctness is needed only within this
piece, since the function is being replaced independently on each piece. -/
structure Seed (b : Plane → ℝ) : Prop where
  start : D.Stage i b b
  morse : Tilt.MorseOn b (range (Subtype.val ∘ f))
  distinct : Tilt.Distinct b (point f '' D.block i)
  bounds : ∀ z ∈ D.edits i, b z ∈ Ioo (D.t i) (D.t (i+1))

end Cuts

namespace Pair
def model (h : ℝ → ℝ) (p : Plane) := h p.1 + p.2 ^ 2

/-- The rising end intervals straddle a height gap lying below the middle
descending part of the profile. -/
structure Profile (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  ends : ∀ t ∈ Icc (0 : ℝ) 3, t ≤ 1 ∨ 2 ≤ t → 0 < deriv h t
  gap : ∃ a b : ℝ, a < b ∧ (∀ t ∈ Icc (0 : ℝ) 1, h t ≤ a) ∧
    (∀ t ∈ Icc (0 : ℝ) 3, 2 ≤ t ∨ deriv h t ≤ 0 → b ≤ h t)

def area (v w : Plane) : ℝ := v.1 * w.2 - v.2 * w.1

structure Frame (α : ℝ → Plane) (E : Plane → Plane) (t : ℝ) : Prop where
  axis_eq : ∀ᶠ s in 𝓝 t, E (s,0) = α s
  smooth : ∀ᶠ y in 𝓝 ((t,0) : Plane), ContDiffAt ℝ ∞ E y
  normal : ∃ w, HasDerivAt (fun z : ℝ => E (t,z)) w 0 ∧ 0 < area (deriv α t) w

/-- A regular embedded arc that follows a coordinate axis near each of
its finitely many turning points. -/
structure Curve (g : Plane → ℝ) where
  α : ℝ → Plane
  h : ℝ → ℝ
  σ : ℝ
  nonzero : σ ≠ 0
  profile : Profile h
  smooth : ContDiff ℝ ∞ α
  regular : ∀ t ∈ Icc (0 : ℝ) 3, deriv α t ≠ 0
  simple : InjOn α (Icc 0 3)
  value : ∀ t ∈ Icc (0 : ℝ) 3, ∀ᶠ s in 𝓝 t, g (α s) = σ * h s
  finite : {t ∈ Icc (0 : ℝ) 3 | deriv h t = 0}.Finite
  chart : ∀ t ∈ Icc (0 : ℝ) 3, deriv h t = 0 → ∃ E : Plane → Plane,
    (∀ᶠ s in 𝓝 t, Frame α E s) ∧
    ∀ᶠ p in 𝓝 ((t,0) : Plane), g (E p) = σ * model h p

end Pair

def CurveExistence : Prop :=
  ∀ {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ} {C : BandChart U d v}
    (A : BandMap f C u), IsOpen U → IsEmbedding f → Continuous d → 0 < u →
    (∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
    Tilt.MorseOn A.level (range (Subtype.val ∘ f)) →
    Tilt.Distinct A.level (range (Subtype.val ∘ f)) →
    ∀ (D : Cuts A) (i : ℤ) (base : Plane → ℝ), D.Seed i base →
    ∀ g, D.Stage i base g → (D.remaining i g).Nonempty →
      ∃ P : Pair.Curve g, P.α '' Icc 0 3 ⊆ D.edits i ∧
        ∃ x ∈ D.remaining i g, Cuts.point f x ∈ P.α '' Icc 0 3


open Specs.D04.C05.Morse

/-- The coordinate space here unfolds the upstream abbreviation Quadratic.Coord. -/
def SaddleAt (g : Plane → ℝ) (x : Plane) : Prop :=
  ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) Plane,
    0 ∈ e.source ∧ e 0 = x ∧ ContDiffOn ℝ ∞ e e.source ∧
    ContDiffOn ℝ ∞ e.symm e.target ∧
    ∀ y ∈ e.source, g (e y) = g x + standardQuadratic 1 y

def Branches (g : Plane → ℝ) (V : Set Plane) (x : Plane) : Prop :=
  ∃ (σ l m c : ℝ) (S M : OpenPartialHomeomorph Plane Plane) (L R : ℝ → Plane),
    (σ = 1 ∨ σ = -1) ∧ l < m ∧ m < c ∧
    0 ∈ S.source ∧ ContDiffOn ℝ ∞ S S.source ∧ ContDiffOn ℝ ∞ S.symm S.target ∧
    0 ∈ M.source ∧ ContDiffOn ℝ ∞ M M.source ∧ ContDiffOn ℝ ∞ M.symm M.target ∧
    S 0 = x ∧ S 0 ∈ V ∧ M 0 ∈ V ∧
    (∀ᶠ p in 𝓝 (0 : Plane), g (S p) = σ * (c - p.1^2 + p.2^2)) ∧
    (∀ᶠ p in 𝓝 (0 : Plane), g (M p) = σ * (m + p.1^2 + p.2^2)) ∧
    (∀ h ∈ Ico l c, ContDiffAt ℝ ∞ L h ∧ L h ∈ V ∧
      ∀ᶠ h' in 𝓝 h, g (L h') = σ * h') ∧
    (∀ h ∈ Ioo m c, ContDiffAt ℝ ∞ R h ∧ R h ∈ V ∧
      ∀ᶠ h' in 𝓝 h, g (R h') = σ * h') ∧
    Disjoint (L '' Ico l c) (R '' Ioo m c) ∧
    (∀ᶠ h in 𝓝[<] c, L h = S (-Real.sqrt (c-h),0)) ∧
    (∀ᶠ h in 𝓝[<] c, R h = S (Real.sqrt (c-h),0)) ∧
    (∀ᶠ h in 𝓝[>] m, R h = M (Real.sqrt (h-m),0))

def reduce_to_curvesSpec : Prop := CurveExistence → strip_cancelSpec

end Cancellation
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
