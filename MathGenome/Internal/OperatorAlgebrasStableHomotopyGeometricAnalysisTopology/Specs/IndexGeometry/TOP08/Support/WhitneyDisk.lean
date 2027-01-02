import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Smooth
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open scoped Manifold ContDiff Topology
open Set IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Whitney
abbrev Plane := ℝ × ℝ
abbrev Block (p : ℕ) := EuclideanSpace ℝ (Fin p)
abbrev Strip (p : ℕ) := ℝ × Block p
abbrev Box (p q : ℕ) := Plane × Block p × Block q
def height (t : ℝ) := t ^ 2 - 1
def lens : Set Plane := {x | x.2 ∈ Icc (height x.1) 0}
def arc (g : ℝ → ℝ) (t : ℝ) : Plane := (t, g t)

variable {p q : ℕ} {M : Manifold}

def Patch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Manifold) (f : E → M) (U : Set E) : Prop :=
  ContMDiffOn 𝓘(ℝ,E) M.model ∞ f U ∧ Topology.IsEmbedding (U.domRestrict f) ∧
  ∀ x ∈ U, Function.Injective (mfderivWithin 𝓘(ℝ,E) M.model f U x)

/-- Local parametrizations of branches. Only these patches participate
in the move. Other preimages are excluded by the prescribed open W. -/
structure Sheet (M : Manifold) (p : ℕ) where
  U : Set (Strip p)
  opened : IsOpen U
  contains : ∀ t ∈ Icc (-1:ℝ) 1, (t,0) ∈ U
  f : Strip p → M
  embedded : Patch M f U

def Sheet.points (A : Sheet M p) := A.f '' A.U

def ArcContact (D : Plane → M) (A : Sheet M p) (g : ℝ → ℝ) : Prop :=
  D '' lens ∩ A.points = (D ∘ arc g) '' Icc (-1) 1 ∧
  ∀ t ∈ Icc (-1:ℝ) 1, D (arc g t) = A.f (t,0) ∧
    ∀ (v : Plane) (w : Block p),
      HEq (mfderivWithin 𝓘(ℝ,Plane) M.model D lens (arc g t) v)
        (mfderiv 𝓘(ℝ,Strip p) M.model A.f (t,0) (0,w)) → w = 0

/-- The patch represents a local sheet near the whole closed disk.
Restricting to a relatively compact strip around the arc ensures
that no remote part accumulates on the disk off this arc. -/
def Edge (D : Plane → M) (A : Sheet M p) (g : ℝ → ℝ) : Prop :=
  ArcContact D A g ∧ D '' lens ∩ closure A.points ⊆ A.points

/-- Compare the ordered crossing bases by a path of bases along A,
reversing exactly the longitudinal A coordinate at the second end.
This works without choosing a global orientation. -/
def Opposite (A : Sheet M p) (B : Sheet M q) : Prop :=
  ∃ F : ∀ t : ℝ, Strip p × Strip q →ₗ[ℝ] Tangent M (A.f (t,0)),
    (∀ t ∈ Icc (-1:ℝ) 1, Function.Bijective (F t)) ∧
    (∀ v, ContinuousOn (fun t => (⟨A.f (t,0), F t v⟩ : TangentBundle M.model M))
      (Icc (-1) 1)) ∧
    ∀ t ∈ ({-1,1} : Set ℝ),
      (∀ v : Strip p, F t (v,0) =
        mfderiv 𝓘(ℝ,Strip p) M.model A.f (t,0) (-t * v.1,v.2)) ∧
      ∀ w : Strip q, HEq (F t (0,w)) (mfderiv 𝓘(ℝ,Strip q) M.model B.f (t,0) w)

def Clean (D : Plane → M) (A : Sheet M p) (B : Sheet M q) (W : Set M) : Prop :=
  Patch M D lens ∧ Edge D A 0 ∧ Edge D B height ∧ Opposite A B ∧
  IsOpen W ∧ D '' lens ⊆ W ∧ W ⊆ M.model.interior M ∧
  W ∩ A.points ∩ B.points = (D ∘ arc 0) '' ({-1,1} : Set ℝ)

def Straight (D : Plane → M) (A : Sheet M p) (B : Sheet M q) (W : Set M)
    (e : OpenPartialHomeomorph (Box p q) M) : Prop :=
  ContMDiffOn 𝓘(ℝ,Box p q) M.model ∞ e e.source ∧
  ContMDiffOn M.model 𝓘(ℝ,Box p q) ∞ e.symm e.target ∧ e.target ⊆ W ∧
  (∀ x ∈ lens, e (x,0,0) = D x) ∧
  (∃ V : Set Plane, IsOpen V ∧ lens ⊆ V ∧ ∃ r : ℝ, 0 < r ∧
    V ×ˢ (Metric.ball 0 r ×ˢ Metric.ball 0 r) ⊆ e.source) ∧
  ∀ x ∈ e.source,
    (e x ∈ A.points ↔ x.1.2 = 0 ∧ x.2.2 = 0) ∧
    (e x ∈ B.points ↔ x.1.2 = height x.1.1 ∧ x.2.1 = 0)

/-- Apply Φ to A alone, leaving B unchanged even for two source
patches of one immersion. Its differential transports the framing. -/
def Move (A : Sheet M p) (B : Sheet M q) (W : Set M)
    (e : OpenPartialHomeomorph (Box p q) M) : Prop :=
  ∃ (Φ Ψ : ℝ × M → M) (K : Set M) (h : ℝ → ℝ) (ρ : Block p → ℝ),
    IsCompact K ∧ K ⊆ e.target ∧
    ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ Φ ∧
    ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ Ψ ∧
    ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ ρ ∧ ρ 0 = 1 ∧
    (∀ x, Φ (0,x) = x) ∧
    Disjoint ((fun x => Φ (1,x)) '' A.points) (W ∩ B.points) ∧
    ∀ u ∈ Icc (0:ℝ) 1,
      (∀ x, Ψ (u,Φ (u,x)) = x ∧ Φ (u,Ψ (u,x)) = x) ∧
      (∀ x ∉ K, Φ (u,x) = x) ∧
      ∀ t z, ((t,0),z,0) ∈ e.source →
        ((t,-u * h t * ρ z),z,0) ∈ e.source ∧
        Φ (u,e ((t,0),z,0)) = e ((t,-u * h t * ρ z),z,0)

end IndexGeometry.TOP08.Whitney

namespace Specs.IndexGeometry.TOP08.Whitney
open _root_.IndexGeometry.TOP08.Whitney
def cancellation : Prop :=
  ∀ {p q : ℕ} {M : Manifold}, 1 ≤ p → 2 ≤ q → M.dim = p + q + 2 →
    ∀ (D : Plane → M) (A : Sheet M p) (B : Sheet M q) (W : Set M),
      Clean D A B W → ∃ e, Straight D A B W e ∧ Move A B W e
end Specs.IndexGeometry.TOP08.Whitney
