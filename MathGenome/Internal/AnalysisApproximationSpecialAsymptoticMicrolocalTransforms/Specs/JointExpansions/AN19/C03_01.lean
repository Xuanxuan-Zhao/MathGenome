import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConicData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MatrixEstimates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_06

noncomputable section
open TopologicalSpace
open scoped Matrix.Norms.L2Operator
open P102.U4 (SmoothChart)
namespace JointExpansions.AN19.Conic
open Coordinate Change AmplitudeReduction

def RapidAt {n : ℕ} (U : Set (E n)) (a : Sym n) (z : Base n) : Prop :=
  ∃ G, z ∈ G ∧ RapidOnCone U G a

def liftChart {n : ℕ} (F : E n → E n) (z : Base n) : Base n :=
  (F z.1, dualInv (fderiv ℝ F z.1) z.2)

namespace Expected
def RapidAtType := {n : ℕ} → Set (E n) → Sym n → Base n → Prop
def liftChartType := {n : ℕ} → (E n → E n) → Base n → Base n

def scalar : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : Sym n} {z : Base n},
    EllipticAt U m a z ↔ MatrixEllipticAt (r := 1) U m (fun w _ _ => a w) z

def principal : Prop :=
  ∀ {n r : ℕ} {U : Set (E n)} {m : ℝ} {a p : Base n → Mat r r},
    IsOpen U → (∀ i j, PrincipalHomogeneous U m (fun w => a w i j) (fun w => p w i j)) →
    ∀ z : Base n, z.1 ∈ U → z.2 ≠ 0 → (MatrixEllipticAt U m a z ↔ IsUnit (p z))

def scalarPrincipal : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a p : Sym n},
    PrincipalHomogeneous U m a p → ∀ z : Base n, z.1 ∈ U → z.2 ≠ 0 →
      (EllipticAt U m a z ↔ p z ≠ 0)

def inverseBounds : Prop :=
  (∀ {r : ℕ} (A : Mat r r) (c : ℝ), 0 < c →
    (LeastSingularValueGe A c ↔ IsUnit A ∧ ‖Ring.inverse A‖ ≤ c⁻¹)) ∧
  MatrixEstimates.Expected.stability ∧ MatrixEstimates.Expected.inverseEstimates

def perturbation : Prop :=
  ∀ {n r : ℕ} {U : Set (E n)} {m : ℝ} {a b : Base n → Mat r r},
    EntrywiseSym (IsSymbol U m) a → EntrywiseSym (IsSymbol U m) b →
    EntrywiseSym (IsSymbol U (m-1)) (a-b) →
    ∀ z, MatrixEllipticAt U m a z ↔ MatrixEllipticAt U m b z

def ellipticChange : Prop :=
  ∀ {n r : ℕ} {U V : Opens (E n)} (F : SmoothChart U V)
    {T S : E n → Mat r r}, Frames V T → Frames V S →
    ∀ {m : ℝ} {a b : Base n → Mat r r}, EntrywiseSym (IsSymbol U m) a →
    (∀ i j, (fun w => b w i j) ∈ LeadingSymbol V m
      (fun w => ((T w.1)⁻¹ * a (liftChart F.toFun w) * S w.1) i j)) →
    ∀ z : Base n, z.1 ∈ V → z.2 ≠ 0 →
      (MatrixEllipticAt U m a (liftChart F.toFun z) ↔ MatrixEllipticAt V m b z)

def representative : Prop :=
  ∀ {n : ℕ} {U V : Opens (E n)} {m : ℝ} {K : Kernel U} {a : Sym n},
    HasLocalLeftSymbol V m K a → ∀ z : Base n, z.1 ∈ V →
      (KernelRapidAt K z ↔ RapidAt V a z) ∧
      (KernelEllipticAt m K z ↔ EllipticAt V m a z)

def rapidOpen : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (K : Kernel U), OpenCone U {z | KernelRapidAt K z}

def smoothEmpty : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {K : Kernel U}, IsSmoothingKernel K →
    kernelMicrosupport K = ∅

/-- Full local expansion for the conjugated operator, with simultaneous
decay of the diagonal terms on a smaller cone when the input is rapid. -/
def expansion : Prop :=
  ∀ {n p q : ℕ} {U V : Opens (E n)} (F : SmoothChart U V)
    {T : E n → Mat p p} {S : E n → Mat q q}, Frames V T → Frames V S →
    ∀ half (m : ℝ) (K : MatrixKernel U p q) L, EntrywiseKernel (IsPsi m) K →
    Conjugate half F T S K L → ∀ (W : Opens (E n)) a, ComponentSymbol W m K a →
    ∀ z : Base n, z.1 ∈ V → F.toFun z.1 ∈ W → z.2 ≠ 0 →
    ∃ (D : Opens (E n)) (b : Base n → Mat p q), z.1 ∈ D ∧ D ≤ V ∧
      Set.MapsTo F.toFun D W ∧ Patch D F.toFun ∧ ComponentSymbol D m L b ∧
      ∀ i j, let d := transport F.toFun (framed half F.toFun a T S i j)
             (∀ N : ℕ, 0 < N → IsSymbol D (m-N)
               ((fun w => b w i j) - ∑ α ∈ indices n N, term α d)) ∧
             ((∀ k l, RapidAt W (fun w => a w k l) (liftChart F.toFun z)) →
               ∃ G, z ∈ G ∧ RapidOnCone D G (fun w => b w i j) ∧
                 ∀ α, RapidOnCone D G (term α d))

def rapidChange : Prop :=
  ∀ {n p q : ℕ} {U V : Opens (E n)} (F : SmoothChart U V)
    {T : E n → Mat p p} {S : E n → Mat q q}, Frames V T → Frames V S →
    ∀ half (m : ℝ) (K : MatrixKernel U p q) L, EntrywiseKernel (IsPsi m) K →
    Conjugate half F T S K L → ∀ z : Base n, z.1 ∈ V → z.2 ≠ 0 →
      ((∀ i j, KernelRapidAt (K i j) (liftChart F.toFun z)) ↔
       (∀ i j, KernelRapidAt (L i j) z))

def bundle : Prop :=
  (∀ {n p q : ℕ} {A : SmoothAtlas n} {D : FrameBundle A q} {R : FrameBundle A p}
    {m : ℝ} {K : BundleKernel D R}, IsBundlePsi m K →
    ∀ (z : PuncturedCotangent A) i (h : z.val.1 ∈ (A.chart i).source),
      BundleRapidAt K z ↔ ∀ j k, KernelRapidAt (diagonalKernel K i j k)
        (A.chart i z.val.1, z.val.2.coord i h)) ∧
  (∀ {n r : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A r}
    {m : ℝ} {K : BundleKernel D R}, IsBundlePsi m K →
    ∀ (z : PuncturedCotangent A) i (h : z.val.1 ∈ (A.chart i).source)
      (V : Opens (E n)) a, A.chart i z.val.1 ∈ V → V ≤ patch A i →
      ComponentSymbol V m (diagonalKernel K i) a →
      (BundleEllipticAt m K z ↔ MatrixEllipticAt V m a (A.chart i z.val.1, z.val.2.coord i h)))

end Expected
end JointExpansions.AN19.Conic
