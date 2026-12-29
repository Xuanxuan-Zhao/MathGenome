import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CoordinateAmplitude
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CoordinateSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ManifoldData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LocalMapping

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
open P102.U4 (SmoothChart)
namespace JointExpansions.AN19.Change
open Coordinate CompactSymbolTransform AmplitudeReduction LocalMapping
variable {n p q : ℕ} {U V : Opens (E n)}

def Reduced (V : Opens (E n)) (m : ℝ) (a : Amplitude n) (K : Kernel V) : Prop :=
  ∀ D ⊆ (V : Set _), IsCompact D → ∃ X b, IsCompact X ∧ X ⊆ V ∧ Supported X X m b ∧
    (∀ᶠ z in 𝓝ˢ (D ×ˢ D), ∀ ξ, b (z.1,z.2,ξ) = a (z.1,z.2,ξ)) ∧
    IsSymbol Set.univ m (symbol b) ∧
    (∀ N : ℕ, 0 < N → IsSymbol Set.univ (m - N) (remainder b N)) ∧
    (ClassicalAmplitude V m a → ClassicalSymbol Set.univ m (symbol b)) ∧
    ∀ u v : TestSpace V, tsupport u ⊆ D → tsupport v ⊆ D →
      kernelAction K u v = testPairing (Op (symbol b) u) v

def Frames (V : Opens (E n)) (S : E n → Mat p p) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (fun t => S t i j) V) ∧ ∀ t ∈ V, (S t).det ≠ 0

/-- Transport a kernel test to the old coordinates. For ordinary functions the
input determinant cancels against the density of the old kernel. -/
def Conjugate (half : Bool) (F : SmoothChart U V) (T : E n → Mat p p)
    (S : E n → Mat q q) (K : MatrixKernel U p q) (L : MatrixKernel V p q) : Prop :=
  ∀ i j (φ : KernelTest V), ∃ ψ : Fin p → Fin q → KernelTest U,
    (∀ c d, ⇑(ψ c d) = (kernelDomain U : Set _).indicator (fun z =>
      let t := F.invFun z.1
      let s := F.invFun z.2
      (T t)⁻¹ i c * S s d j * φ (t,s) *
      (if half then Real.sqrt (F.inverseJacobian z.1 * F.inverseJacobian z.2)
       else F.inverseJacobian z.1 : ℝ))) ∧
    L i j φ = ∑ c, ∑ d, K c d (ψ c d)

def ComponentSymbol (W : Opens (E n)) (m : ℝ) (K : MatrixKernel U p q)
    (a : Base n → Mat p q) : Prop :=
  ∀ i j, HasLocalLeftSymbol W m (K i j) (fun z => a z i j)

def PrincipalAt (K : Kernel U) (m : ℝ) (x ξ : E n) (c : ℂ) : Prop :=
  ∃ (W : Opens (E n)) (a b : Sym n), x ∈ W ∧ HasLocalLeftSymbol W m K a ∧
    PrincipalHomogeneous W m a b ∧ c = b (x,ξ)

def Pulls (F : SmoothChart U V) (u : DistributionSpace U) (v : DistributionSpace V) : Prop :=
  ∀ φ : TestSpace V, ∃ ψ : TestSpace U, (∀ y, ψ y = F.transportFunction φ y) ∧ v φ = u ψ

def LocalBound (F : SmoothChart U V) : Prop :=
  ∀ χ : TestSpace V, ∃ ψ : TestSpace U, ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ u v, Pulls F u v → memLocalSobolev s u →
      MemLp (sobolevWeight s (localizedFourier v χ)) 2 (euclideanVolume n) ∧
      localSobolevSeminorm s χ v ≤ C * localSobolevSeminorm s ψ u

namespace Expected

def reduction : Prop :=
  ∀ {n : ℕ} {V : Opens (E n)} {m : ℝ} {a : Amplitude n} {K : Kernel V},
    IsAmplitude V m a → IsAmplitudeKernel a K → Reduced V m a K

def transportLaw : Prop :=
  Coordinate.Expected.patches ∧ Coordinate.Expected.scalarLaw ∧ Coordinate.Expected.frameLaw ∧
  reduction

def conjugation : Prop :=
  ∀ {n p q : ℕ} {U V : Opens (E n)} (F : SmoothChart U V)
    {T : E n → Mat p p} {S : E n → Mat q q}, Frames V T → Frames V S →
    ∀ half (m : ℝ) (K : MatrixKernel U p q), EntrywiseKernel (IsPsi m) K →
    (∃ L, Conjugate half F T S K L) ∧ ∀ L, Conjugate half F T S K L →
      EntrywiseKernel (IsPsi m) L ∧
      (EntrywiseKernel ProperlySupported K → EntrywiseKernel ProperlySupported L) ∧
      (EntrywiseKernel (IsClassicalPsi m) K → EntrywiseKernel (IsClassicalPsi m) L) ∧
      ∀ t ∈ V, ∀ (W : Opens (E n)) a, F.toFun t ∈ W → ComponentSymbol W m K a →
        ∃ (D : Opens (E n)) (b : Base n → Mat p q), t ∈ D ∧ D ≤ V ∧ Set.MapsTo F.toFun D W ∧
          ComponentSymbol D m L b ∧ ∀ i j,
          (fun z => b z i j) ∈ LeadingSymbol D m (fun z =>
            ((T z.1)⁻¹ * a (F.toFun z.1,dualInv (fderiv ℝ F.toFun z.1) z.2) * S z.1) i j)

def framePrincipal : Prop :=
  ∀ {n p q : ℕ} {U V : Opens (E n)} (F : SmoothChart U V)
    {T : E n → Mat p p} {S : E n → Mat q q}, Frames V T → Frames V S →
    ∀ half (m : ℝ) (K : MatrixKernel U p q) L, EntrywiseKernel (IsClassicalPsi m) K →
    Conjugate half F T S K L → ∀ t ∈ V, ∀ ζ : E n, ζ ≠ 0 →
    ∃ B : Mat p q, ∀ i j,
      (∀ c, PrincipalAt (K i j) m (F.toFun t) (dualInv (fderiv ℝ F.toFun t) ζ) c ↔ c = B i j) ∧
      (∀ c, PrincipalAt (L i j) m t ζ c ↔ c = ((T t)⁻¹ * B * S t) i j)

def globalPrincipal : Prop :=
  ∀ {n : ℕ} {A : SmoothAtlas n} {B : FrameBundle A 1}, IsScalarBundle B →
    ∀ (m : ℝ) (K : BundleKernel B B), IsClassicalBundlePsi m K →
    ∃ σ : (x : A.Base) → AtlasCovector A x → ℂ, ∀ x ξ,
      (∀ i (hi : x ∈ (A.chart i).source), ξ.coord i hi ≠ 0 →
        ∀ c, PrincipalAt (diagonalKernel K i 0 0) m (A.chart i x) (ξ.coord i hi) c ↔ c = σ x ξ) ∧
      ∀ r : ℝ, 0 < r → ∀ η : AtlasCovector A x,
        (∀ i hi, η.coord i hi = r • ξ.coord i hi) → σ x η = (r ^ m : ℝ) • σ x ξ

def sobolev : Prop :=
  CoordinateSobolev.Expected.coordinates ∧
  ∀ {n : ℕ} {U V : Opens (E n)} (F : SmoothChart U V) (s : ℝ),
    LocalBound F ∧ LocalBound F.symm ∧
    ∀ u v, Pulls F u v → (memLocalSobolev s u ↔ memLocalSobolev s v)

def mapping : Prop :=
  ∀ {n : ℕ} {U V : Opens (E n)} (F : SmoothChart U V)
    {m : ℝ} {K : Kernel U}, IsProperPsi m K →
    (∃ A, DualAction K A) ∧ ∀ A, DualAction K A →
    ∀ χ : TestSpace V, ∃ ψ : TestSpace U, ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u v, Pulls F (A u) v → memLocalSobolev s u → memLocalSobolev (s-m) v ∧
        localSobolevSeminorm (s-m) χ v ≤ C * localSobolevSeminorm s ψ u

end Expected
end JointExpansions.AN19.Change
