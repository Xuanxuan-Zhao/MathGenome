import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSumArc
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCap

noncomputable section
namespace JointTopology.SumEmbedding
open SumArc Set Metric
open scoped ContDiff RealInnerProductSpace

abbrev Frame := ℂ →ₗᵢ[ℝ] E

def Normal (d : E) (A : Frame) : Prop := ∀ z, ⟪A z, d⟫ = 0

def Disk (S : Set E) (p d : E) (A : Frame) : Prop :=
  Normal d A ∧ ∃ a : ℝ, 0 < a ∧
    ∀ x ∈ ball p a, x ∈ S ↔ x - p ∈ range A

def Moves (d : E) (A B : Frame) (L : ℝ → Frame) : Prop :=
  ContDiff ℝ ∞ (fun x : ℝ × ℂ => L x.1 x.2) ∧
  (∀ t, Normal d (L t)) ∧ (∀ t ≤ 1/3, L t = A) ∧ (∀ t ≥ 2/3, L t = B)

def framesType : Prop := ∀ d A B, Normal d A → Normal d B → ∃ L, Moves d A B L

/-- Radial collars at both ends, with unchanged straight middle.
The last equation gives a smooth time coordinate from axial height and radius. -/
def Profile (r : ℝ) (h R : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ R ∧
  (∀ t, h t ∈ Icc (0:ℝ) 1 ∧ r ≤ R t) ∧
  (∀ t ≤ -r, h t = 0 ∧ R t = r-t) ∧
  (∀ t ≥ 1+r, h t = 1 ∧ R t = r+t-1) ∧
  (∀ t ∈ Icc r (1-r), h t = t ∧ R t = r) ∧
  ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ t, t = h t + k (h t) * (R t - r)

def tube (p d : E) (L : ℝ → Frame) (h R : ℝ → ℝ) (x : ℝ × ℂ) :=
  p + h x.1 • d + R x.1 • L (h x.1) x.2

def band (r : ℝ) := Icc (-2*r) (1+2*r) ×ˢ sphere (0 : ℂ) 1

/-- The embedded sum is the union of these two compact punctured pieces
and the annulus. The parametrization continues smoothly in both directions
as ordinary polar coordinates on the flat disks. -/
def Attached (S T : Set E) (p q : E) (r : ℝ) (f : ℝ × ℂ → E) : Prop :=
  ContDiff ℝ ∞ f ∧
  (∃ g : E → ℝ × ℂ, ∀ x ∈ band r, g (f x) = x ∧ ContDiffAt ℝ ∞ g (f x)) ∧
  (∀ x ∈ band r, (f x ∈ S \ ball p (3*r) ↔ x.1 = -2*r) ∧
    (f x ∈ T \ ball q (3*r) ↔ x.1 = 1+2*r))

def sumType : Prop :=
  ∀ (S T U V : Set E), ClosedSurface S → ClosedSurface T →
    IsOpen U → IsOpen V → S ⊆ U → T ⊆ V → Disjoint U V →
    ∃ p ∈ S, ∃ q ∈ T, ∃ (D F : E ≃ₜ E),
      FlatEnd S U p q D ∧ FlatEnd T V q p F ∧
      (∃ A, Disk (D '' S) p (q-p) A) ∧ (∃ B, Disk (F '' T) q (q-p) B) ∧
      ∀ A B, Disk (D '' S) p (q-p) A → Disk (F '' T) q (q-p) B →
      ∃ L, Moves (q-p) A B L ∧ ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ r < 1/8 ∧
        (∀ x ∈ ball p (4*r), x ∈ D '' S ↔ x-p ∈ range A) ∧
        (∀ x ∈ ball q (4*r), x ∈ F '' T ↔ x-q ∈ range B) ∧
        ∃ h R, Profile r h R ∧
          Attached (D '' S) (F '' T) p q r (tube p (q-p) L h R)

/-- After choosing the sign of the frame, the residual circle map is
positive. Interpolate it to the identity within any prescribed collar. -/
def twistType : Prop :=
  ∀ e, Cap.Positive e → ∀ a : ℝ, 0 < a →
    ∃ H : ℝ × ℝ → ℝ, ContDiff ℝ ∞ H ∧
      (∀ t, Cap.Lift (fun x => H (t,x))) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t ≤ δ, ∀ x : ℝ, e x = (H (t,x) : Cap.Circle)) ∧
      ∀ t ≥ a, ∀ x, H (t,x) = x
end JointTopology.SumEmbedding
