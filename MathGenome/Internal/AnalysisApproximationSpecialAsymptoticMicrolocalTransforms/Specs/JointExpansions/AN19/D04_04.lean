import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.IncidencePhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_02

noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.Incidence
open MicrolocalInverse
variable {l n : ℕ} {Y : Opens (E l)} {X : Opens (E n)}

def single (P : FioLimits.Patch Y X 1) : Bolker.Family Y X 1 :=
  ⟨fun _ => 1, fun _ => P⟩

/-- A two-sided microlocal inverse in scalar coordinates. The single global
chart covers the whole object patch and the scalar entry is exactly K. -/
def Parametrix (K : Kernel X) (z : E n × E n) : Prop :=
  ∃ (A : SmoothAtlas n) (i : A.Index), (∀ j, j = i) ∧ patch A i = X ∧
    ∃ (D : FrameBundle A 1) (P B : BundleKernel D D), IsScalarBundle D ∧
      HEq (P.val i i 0 0) K ∧
      BundleCalculus.Proper ((n : ℝ) - 1) B ∧
      ∃ G, BundleOpenCone A G ∧ z ∈ coneChart A G i ∧
        ∃ L R, Error B P L ∧ Error P B R ∧
          ∀ p ∈ G, BundleRapidAt L p ∧ BundleRapidAt R p

def WeightedPoint (F : Z l n → ℝ) (w : Z l n → ℂ) (z : E n × E n) : Prop :=
  ∃ y, F (y,z.1) = 0 ∧ w (y,z.1) ≠ 0 ∧
    ∃ t : ℝ, t ≠ 0 ∧ -(t • dx F (y,z.1)) = (Bolker.object z).2

def Expected.hypersurface : Prop :=
  ∀ {l n : ℕ} (Y : Opens (E l)) (X : Opens (E n)) (F : Z l n → ℝ)
    (w : Z l n → ℂ) (b : E l → ℝ) (c : E n → ℝ),
    ContDiffOn ℝ ∞ F (rectangle Y X) → ContDiffOn ℝ ∞ w (rectangle Y X) →
    HasCompactSupport w → tsupport w ⊆ rectangle Y X →
    (∀ z ∈ tsupport w, regular F z) →
    ContDiffOn ℝ ∞ b Y → (∀ y ∈ Y, 0 < b y) →
    ContDiffOn ℝ ∞ c X → (∀ x ∈ X, 0 < c x) →
    let g := halfWeight w b c
    ∃ V : Opens (Z l n), tsupport w ⊆ V ∧ V ≤ rectangle Y X ∧
      (∀ z ∈ V, regular F z) ∧
      ∃ (D : TestFunction V ℂ ⊤ →L[ℂ] ℂ) (P : FioLimits.Patch Y X 1),
        Pullback V F D ∧
        (∀ v : RectangleTest Y X, ∃ u : TestFunction V ℂ ⊤,
          (∀ z, u z = g z * v z) ∧ P.K v = D u) ∧
        P.Ω = cone V ∧ P.φ = phase F ∧ P.a = amp g ∧ P.order = order l n ∧
        twistedRelation P.Ω P.φ = relation V F ∧
        (Bolker.Hyp (single P) (relation V F) (order l n) →
          ∃ K : Kernel X, Bolker.Normal (single P) K ∧ IsClassicalPsi (1 - n : ℝ) K ∧
            ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 → WeightedPoint F w z →
              (∃ v : ℝ, 0 < v ∧ Change.PrincipalAt K (1 - n : ℝ) z.1 z.2 v) ∧
              KernelEllipticAt (1 - n : ℝ) K z ∧ Parametrix K z)
end JointExpansions.AN19.Incidence
