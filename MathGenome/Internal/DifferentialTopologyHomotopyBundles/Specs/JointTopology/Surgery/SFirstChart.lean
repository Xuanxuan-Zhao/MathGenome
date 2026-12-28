import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAttachTransport

noncomputable section
namespace JointTopology.FirstChart
open HandleData SurgeryData RimData Set Filter Topology
open CancelData (Point Y P H firstRegion Width)
open scoped ContDiff
universe u

structure Axes (q : ℕ) where
  split : V (q+1) ≃L[ℝ] ℝ × V q
  norm : ∀ v, ‖v‖^2 = (split v).1^2 + ‖(split v).2‖^2

def axesType : Prop := ∀ q : ℕ, ∀ R : V (q+1) ≃ₗᵢ[ℝ] V (q+1),
  ∃ A : Axes q, ∀ v, (A.split v).1 = R v 0 ∧ ∀ i : Fin q, (A.split v).2 i = R v i.succ

variable {k q : ℕ} [NeZero k] [NeZero q]
def block (A : Axes q) (w : V k × V (q+1)) : Point k q :=
  let y := 3 + (A.split w.2).1
  (Real.sqrt y • w.1, y * (1 - ‖w.1‖^2), (A.split w.2).2)

def transverse (A : Axes q) (p : Point k q) := A.split.symm (Y p - 3, p.2.2)
def back (A : Axes q) (p : Point k q) := ((Real.sqrt (Y p))⁻¹ • p.1, transverse A p)
def side (A : Axes q) (w : V k × V (q+1) × ℝ) : Point k q :=
  (Real.sqrt (3 + (A.split w.2.1).1 - w.2.2) • w.1, w.2.2, (A.split w.2.1).2)
def recover (A : Axes q) (p : Point k q) :=
  (‖p.1‖⁻¹ • p.1, transverse A p, p.2.1)

def handleType : Prop := ∀ {k q : ℕ} [NeZero k] [NeZero q] (A : Axes q),
  (∀ w : V k × V (q+1), ‖w.2‖ ≤ 1 →
    ContDiffAt ℝ ∞ (block A) w ∧ Y (block A w) = 3 + (A.split w.2).1 ∧
    P (block A w) = 1 - ‖w.2‖^2 ∧ back A (block A w) = w ∧
    ((block A w).2.1 = 0 ↔ ‖w.1‖ = 1) ∧ (0 ≤ (block A w).2.1 ↔ ‖w.1‖ ≤ 1)) ∧
  (∀ p : Point k q, 0 ≤ P p → 0 < Y p ∧ ContDiffAt ℝ ∞ (back A) p ∧
    block A (back A p) = p ∧ ‖(back A p).2‖ ≤ 1 ∧
    (‖(back A p).1‖ ≤ 1 ↔ 0 ≤ p.2.1)) ∧
  range (fun w : Handle k (q+1) => block A (w.1.val,w.2.val)) =
    {p | 0 ≤ p.2.1 ∧ 0 ≤ P p}

def collarType : Prop := ∀ {d k q : ℕ} [NeZero k] [NeZero q] {L : Closed.{u} d}
    (a : Framing L k (q+1)) (A : Axes q),
  ∃ r : ℝ, ∃ hr : 1 < r, ∃ b : Wide k (q+1) r → L.X,
    Full L b ∧ (∀ p, b (includeWall hr p) = a.a p) ∧
    (∀ w : Wide k (q+1) r, ∀ t : ℝ, |t| < 1/2 →
      let z := (w.1.val,w.2.val,t)
      let p := side A z
      ContDiffAt ℝ ∞ (side A) z ∧ ContDiffAt ℝ ∞ (recover A) p ∧
      recover A p = z ∧ Y p = 3 + (A.split w.2.val).1 ∧
      P p = 1 - ‖w.2.val‖^2 ∧ p.2.1 = t ∧
      (t = 0 → p = block A (w.1.val,w.2.val))) ∧
    ∀ p : Point k q, p.1 ≠ 0 → ‖(recover A p).1‖ = 1 ∧ side A (recover A p) = p

def normals (p : Point k q) : Plane := (-p.2.1,P p)
def rimType : Prop := ∀ {k q : ℕ} [NeZero k] [NeZero q] (p : Point k q),
  normals p = 0 → ContDiffAt ℝ ∞ normals p ∧
    ∃ s : Plane → Point k q, s 0 = p ∧ ContDiffAt ℝ ∞ s 0 ∧
      (∀ᶠ y in 𝓝 (0 : Plane), normals (s y) = y) ∧
      Function.Surjective (fderiv ℝ normals p)

def roundType : Prop := ∀ {k q : ℕ} [NeZero k] [NeZero q] (r : DRound.Rounding)
    (e : Width), ContDiff ℝ ∞ (@H k q _ _ r e) ∧
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, e.val ≤ |x| → g x = -|x|) ∧
    ∀ p : Point k q, let a := -p.2.1; let b := P p
    (p ∈ firstRegion r e ↔ g (a-b) ≤ a+b) ∧
    ((p.2.1 ≤ 0 ∨ (0 ≤ p.2.1 ∧ 0 ≤ b)) → p ∈ firstRegion r e) ∧
    ((a,b) ∉ square (2*e.val) →
      (p ∈ firstRegion r e ↔ p.2.1 ≤ 0 ∨ (0 ≤ p.2.1 ∧ 0 ≤ b)))

end JointTopology.FirstChart
