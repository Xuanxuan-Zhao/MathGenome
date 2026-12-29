import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ManifoldData

noncomputable section
open TopologicalSpace
namespace JointExpansions.AN19

def OpenCone : {n : ℕ} → Set (E n) → Set (E n × E n) → Prop :=
  fun U G => IsOpen G ∧ ∀ z ∈ G, z.1 ∈ U ∧ z.2 ≠ 0 ∧
    ∀ t : ℝ, 0 < t → (z.1, t • z.2) ∈ G

def Expected.OpenConeType := {n : ℕ} → Set (E n) → Set (E n × E n) → Prop

def ConicNeighborhood : {n : ℕ} → Set (E n) → E n × E n → Set (E n × E n) → Prop :=
  fun U z G => OpenCone U G ∧ z ∈ G

def Expected.ConicNeighborhoodType := {n : ℕ} → Set (E n) → E n × E n → Set (E n × E n) → Prop

def EllipticAt : {n : ℕ} → Set (E n) → ℝ → Sym n → E n × E n → Prop :=
  fun U m a z => IsSymbol U m a ∧ ∃ G, ConicNeighborhood U z G ∧
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ w ∈ G, R ≤ ‖w.2‖ →
      c * rho w.2 ^ m ≤ ‖a w‖

def Expected.EllipticAtType := {n : ℕ} → Set (E n) → ℝ → Sym n → E n × E n → Prop

/-- Lower bound on the infimum over unit vectors, vacuous in rank zero. -/
def LeastSingularValueGe : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → ℝ → Prop :=
  fun M b => ∀ v, ‖v‖ = 1 → b ≤ ‖Matrix.toEuclideanLin M v‖

def Expected.LeastSingularValueGeType := {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → ℝ → Prop

def MatrixEllipticAt : {n r : ℕ} → Set (E n) → ℝ → (E n × E n → Matrix (Fin r) (Fin r) ℂ) → E n × E n → Prop :=
  fun U m a z => EntrywiseSym (IsSymbol U m) a ∧
    ∃ G, ConicNeighborhood U z G ∧
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ w ∈ G, R ≤ ‖w.2‖ →
      LeastSingularValueGe (a w) (c * rho w.2 ^ m)

def Expected.MatrixEllipticAtType := {n r : ℕ} → Set (E n) → ℝ → (E n × E n → Matrix (Fin r) (Fin r) ℂ) → E n × E n → Prop

/-- Order estimates on rays through closed patches of the unit sphere. -/
def ConeBounds : {n : ℕ} → Set (E n × E n) → ℝ → Sym n → Prop :=
  fun {n} G s a => ∀ K D : Set (E n), IsCompact K → IsClosed D →
    (∀ ω ∈ D, ‖ω‖ = 1) → K ×ˢ D ⊆ G →
    ∀ α β, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ω ∈ D, ∀ t : ℝ, 0 < t →
      ‖mixed α β a (x, t • ω)‖ ≤ C * rho (t • ω) ^ (s - (∑ i, β i : ℕ))

def Expected.ConeBoundsType := {n : ℕ} → Set (E n × E n) → ℝ → Sym n → Prop

def RapidOnCone : {n : ℕ} → Set (E n) → Set (E n × E n) → Sym n → Prop :=
  fun U G a => (∃ m, IsSymbol U m a) ∧ OpenCone U G ∧
    ∀ s : ℝ, s < 0 → ConeBounds G s a

def Expected.RapidOnConeType := {n : ℕ} → Set (E n) → Set (E n × E n) → Sym n → Prop

def KernelEllipticAt : {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → E n × E n → Prop :=
  fun m K z => ∃ V a, HasLocalLeftSymbol V m K a ∧ EllipticAt V m a z

def Expected.KernelEllipticAtType := {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → E n × E n → Prop

/-- Use a local left quantization modulo a smooth kernel on a smaller square. -/
def KernelRapidAt : {n : ℕ} → {U : Opens (E n)} → Kernel U → E n × E n → Prop :=
  fun K z => ∃ V m a G, HasLocalLeftSymbol V m K a ∧ z ∈ G ∧ RapidOnCone V G a

def Expected.KernelRapidAtType := {n : ℕ} → {U : Opens (E n)} → Kernel U → E n × E n → Prop

def kernelMicrosupport : {n : ℕ} → {U : Opens (E n)} → Kernel U → Set (E n × E n) :=
  fun {_} {U} K => {z | z.1 ∈ U ∧ z.2 ≠ 0 ∧ ¬ KernelRapidAt K z}

def Expected.kernelMicrosupportType := {n : ℕ} → {U : Opens (E n)} → Kernel U → Set (E n × E n)

abbrev PuncturedCotangent : {n : ℕ} → (A : SmoothAtlas n) → Type :=
  fun A => {p : (Σ x : A.Base, AtlasCovector A x) //
    ∀ i h, p.2.coord i h ≠ 0}

def Expected.PuncturedCotangentType := {n : ℕ} → (A : SmoothAtlas n) → Type

def coneChart : {n : ℕ} → (A : SmoothAtlas n) → Set (PuncturedCotangent A) → A.Index → Set (E n × E n) :=
  fun A G i => {z | ∃ p ∈ G, ∃ h : p.val.1 ∈ (A.chart i).source,
    z = (A.chart i p.val.1, p.val.2.coord i h)}

def Expected.coneChartType := {n : ℕ} → (A : SmoothAtlas n) → Set (PuncturedCotangent A) → A.Index → Set (E n × E n)

/-- Openness and positive dilation invariance in every cotangent chart. -/
def BundleOpenCone : {n : ℕ} → (A : SmoothAtlas n) → Set (PuncturedCotangent A) → Prop :=
  fun A G => ∀ i, OpenCone (patch A i) (coneChart A G i)

def Expected.BundleOpenConeType := {n : ℕ} → (A : SmoothAtlas n) → Set (PuncturedCotangent A) → Prop

def BundleEllipticAt : {n r : ℕ} → {A : SmoothAtlas n} → {D R : FrameBundle A r} → ℝ → BundleKernel D R → PuncturedCotangent A → Prop :=
  fun {n r} {A} {_ _} m K p =>
    ∃ i, ∃ h : p.val.1 ∈ (A.chart i).source, ∃ (V : Opens (E n)),
    ∃ a : E n × E n → Matrix (Fin r) (Fin r) ℂ,
      V ≤ patch A i ∧
      (∀ j k, HasLocalLeftSymbol V m (diagonalKernel K i j k) (fun z => a z j k)) ∧
      MatrixEllipticAt V m a (A.chart i p.val.1, p.val.2.coord i h)

def Expected.BundleEllipticAtType := {n r : ℕ} → {A : SmoothAtlas n} → {D R : FrameBundle A r} → ℝ → BundleKernel D R → PuncturedCotangent A → Prop

/-- Finite entries may use separate smaller neighborhoods in the same chart. -/
def BundleRapidAt : {n r s : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A r} → {R : FrameBundle A s} → BundleKernel D R → PuncturedCotangent A → Prop :=
  fun {_ _ _} {A} {_ _} K p =>
    ∃ i, ∃ h : p.val.1 ∈ (A.chart i).source,
      ∀ j k, KernelRapidAt (diagonalKernel K i j k)
        (A.chart i p.val.1, p.val.2.coord i h)

def Expected.BundleRapidAtType := {n r s : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A r} → {R : FrameBundle A s} → BundleKernel D R → PuncturedCotangent A → Prop

def bundleMicrosupport : {n r s : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A r} → {R : FrameBundle A s} → BundleKernel D R → Set (PuncturedCotangent A) :=
  fun K => {p | ¬ BundleRapidAt K p}

def Expected.bundleMicrosupportType := {n r s : ℕ} → {A : SmoothAtlas n} → {D : FrameBundle A r} → {R : FrameBundle A s} → BundleKernel D R → Set (PuncturedCotangent A)

end JointExpansions.AN19
