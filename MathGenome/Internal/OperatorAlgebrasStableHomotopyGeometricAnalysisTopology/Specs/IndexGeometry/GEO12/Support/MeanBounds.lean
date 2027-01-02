import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Bernstein

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
open IndexGeometry.GEO12.Parabolic Set Filter
namespace IndexGeometry.GEO12.MeanBounds
variable {M : Manifold} {m : ℕ}

def Induced (F : ℝ → M → Ambient m) (I : Set ℝ) (g : ℝ → RiemannianMetric M) :=
  ∀ t ∈ I, ∀ x u v, (g t).g x u v = ⟪differential (F t) x u, differential (F t) x v⟫_ℝ

def LocalNormal (F : ℝ → M → Ambient m) (I : Set ℝ) (t : ℝ) (x : M)
    (N : ℝ → M → Ambient m) :=
  ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞
    (Function.uncurry N) (I ×ˢ univ) (t,x) ∧
  ∀ᶠ q in 𝓝[I ×ˢ univ] (t,x), unitNormal (F q.1) q.2 (N q.1 q.2)

abbrev Form (M : Manifold) (k : ℕ) := ∀ x : M, (Fin k → Tangent M x) → ℝ

def covD (g : RiemannianMetric M) {k : ℕ} (A : Form M k) : Form M (k+1) :=
  fun x V =>
    let W : Fin k → Tangent M x := Fin.tail V
    d (fun y => A y (fun i => extend x (W i) y)) x (V 0) -
      ∑ i, A x (Function.update W i (leviCivita g (extend x (W i)) x (V 0)))

def jet (g : RiemannianMetric M) (f N : M → Ambient m) : (k : ℕ) → Form M (2+k)
  | 0 => fun x V => flowSecondForm f x (N x) (V 0) (V 1)
  | k+1 => covD g (jet g f N k)

def pairing (g : RiemannianMetric M) (x : M) :
    (k : ℕ) → ((Fin k → Tangent M x) → ℝ) → ((Fin k → Tangent M x) → ℝ) → ℝ
  | 0, A, B => A Fin.elim0 * B Fin.elim0
  | k+1, A, B => traceMetric g x fun u v =>
    pairing g x k (fun V => A (Fin.cons u V)) (fun V => B (Fin.cons v V))

def energy (g : RiemannianMetric M) (f N : M → Ambient m) (k : ℕ) (x : M) :=
  pairing g x (2+k) (jet g f N k x) (jet g f N k x)

def BoundedForm (F : ℝ → M → Ambient m) (I : Set ℝ) :=
  ∃ B : ℝ, ∀ t ∈ I, ∀ x n, unitNormal (F t) x n →
    let b := basis x
    let G := (inducedGram (F t) x b)⁻¹
    let h := fun i j => flowSecondForm (F t) x n (b i) (b j)
    (∑ i, ∑ j, G i j * (∑ a, ∑ c, G a c * (h i a * h j c))) ≤ B

/-- The Laplacian is traced before raising, by metric compatibility. -/
def Evolution (F : ℝ → M → Ambient m) (I : Set ℝ) (g : ℝ → RiemannianMetric M) :=
  ∀ t ∈ I, ∀ x N, LocalNormal F I t x N → ∀ v : Tangent M x,
    let A := fun s => sharp (g s) x (fun w => flowSecondForm (F s) x (N s x) w v)
    let L := sharp (g t) x fun w => traceMetric (g t) x fun u z =>
      jet (g t) (F t) (N t) 2 x ![u,z,w,v]
    HasDerivWithinAt A (L + energy (g t) (F t) (N t) 0 x • A t) I t

/-- Bound the finite sum of cubic terms by a constant times its largest product. -/
def Cubic (T : ℝ) (g : ℝ → RiemannianMetric M) (y : ℕ → ℝ → M → ℝ) :=
  ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, ∀ x : M, ∃ d : ℝ,
    HasDerivWithinAt (fun r => y k r x) d (Iio t) t ∧
    ∃ a b c : ℕ, a+b+c = k ∧
    |d - laplacian (g t) (y k t) x + 2*y (k+1) t x| ≤
      C * Real.sqrt (y k t x) * Real.sqrt (y a t x) *
        Real.sqrt (y b t x) * Real.sqrt (y c t x)

def FixedBounds (F : ℝ → M → Ambient m) (T : ℝ) :=
  ∀ s : ℝ, 0 < s → ∀ a : M, ∀ K : Set (Model M), IsCompact K →
    K ⊆ (extChartAt M.model a).target → ∀ k : ℕ, ∃ B : ℝ,
    ∀ t ∈ Ico s T, ∀ z ∈ K,
      let e := (extChartAt M.model a).symm
      let f := F t ∘ e
      ‖iteratedFDeriv ℝ k f z‖ ≤ B ∧
      (∀ i j : Fin M.dim, ‖iteratedFDeriv ℝ k (fun p =>
        ⟪fderiv ℝ f p (Pi.single i 1), fderiv ℝ f p (Pi.single j 1)⟫_ℝ) z‖ ≤ B) ∧
      ∀ N : Model M → Ambient m, ContDiffAt ℝ ∞ N z →
        (∀ᶠ p in 𝓝 z, unitNormal (F t) (e p) (N p)) → ‖iteratedFDeriv ℝ k N z‖ ≤ B

def SmoothLimit (F : ℝ → M → Ambient m) (T : ℝ) :=
  ∃ f : M → Ambient m, hypersurface f ∧ ∀ a : M, ∀ k : ℕ,
    let e := extChartAt M.model a
    TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (F t ∘ e.symm))
      (iteratedFDeriv ℝ k (f ∘ e.symm)) (𝓝[<] T) e.target

end IndexGeometry.GEO12.MeanBounds

open IndexGeometry.GEO12 IndexGeometry.GEO12.MeanBounds
namespace Specs.IndexGeometry.GEO12.MeanBounds

def evolution : Prop :=
  ∀ {M : Manifold} {m : ℕ} {I : Set ℝ} {F : ℝ → M → Ambient m},
    smoothMCF I F → normalParametrization I F →
    ∃ g, Induced F I g ∧ Evolution F I g

def estimates : Prop :=
  ∀ {M : Manifold} {m : ℕ} {T : ℝ} {F : ℝ → M → Ambient m},
    closedMCF (Ico 0 T) F → normalParametrization (Ico 0 T) F →
    ∃ g y, Induced F (Ico 0 T) g ∧
      (∀ t ∈ Ico 0 T, ∀ x, (∃ N, LocalNormal F (Ico 0 T) t x N) ∧
        ∀ N, LocalNormal F (Ico 0 T) t x N → ∀ k, y k t x = energy (g t) (F t) (N t) k x) ∧
      Cubic T g y ∧ (BoundedForm F (Ico 0 T) → ∀ k s, 0 < s → TailBound (y k) s T)

def continuation : Prop :=
  ∀ {M : Manifold} {m : ℕ} {T : ℝ} {F : ℝ → M → Ambient m},
    closedMCF (Ico 0 T) F → normalParametrization (Ico 0 T) F →
    BoundedForm F (Ico 0 T) →
    (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x v,
      ‖differential (F 0) x v‖ ≤ C * ‖differential (F t) x v‖ ∧
      ‖differential (F t) x v‖ ≤ C * ‖differential (F 0) x v‖) ∧
    FixedBounds F T ∧ SmoothLimit F T

end Specs.IndexGeometry.GEO12.MeanBounds
