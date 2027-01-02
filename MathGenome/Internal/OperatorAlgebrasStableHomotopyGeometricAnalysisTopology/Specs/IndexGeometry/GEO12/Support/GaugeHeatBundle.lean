import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Parabolic

noncomputable section
open scoped Matrix Manifold
open Set
namespace IndexGeometry.GEO12.GaugeHeat
open Gauge Geometry C606

def skew (r : ℕ) : Submodule ℝ (Mat r) where
  carrier := {A | Aᴴ = -A}
  zero_mem' := by simp
  add_mem' := by
    intro A B h k
    change Aᴴ = -A at h
    change Bᴴ = -B at k
    simp [h,k,add_comm]
  smul_mem' := by
    intro t A h
    change Aᴴ = -A at h
    simp [h]

variable {M : Manifold} {r : ℕ}

structure ModelData (P : Frames M r) (m : RiemannianMetric M) (V : M → Set M) where
  E : SmoothBundle M ℝ
  G : Parabolic.Systems.Background E
  metric : G.metric = m
  patch : ∀ a, E.patch a = V a
  subset : ∀ a, E.patch a ⊆ P.patch a ∩ (extChartAt M.model a).source
  decode : ∀ a x : M, E.fiber x →ₗ[ℝ] FormAt x (Mat r) 1
  injective : ∀ a x, x ∈ P.patch a → Function.Injective (decode a x)
  range_iff : ∀ a x, x ∈ P.patch a → ∀ F, F ∈ Set.range (decode a x) ↔
    ∀ v, (F v)ᴴ = -F v
  overlap : ∀ a b x, x ∈ P.patch a ∩ P.patch b → ∀ u v,
    decode b x u v = (P.τ a b x)ᴴ * decode a x u v * P.τ a b x
  tuple : (Fin E.rank → ℝ) ≃ₗ[ℝ] (Fin M.dim → ↥(skew r))
  eval : ∀ a x, x ∈ E.patch a → ∀ u i,
    decode a x u (fun _ => chartFrame a x i) = (tuple (E.coord a x u) i).val
  smooth : ∀ U, IsOpen U → ∀ s, E.SectionOn U s → ∀ a,
    SmoothOnForm (U ∩ P.patch a) (fun x => decode a x (s x))

def modelExists : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} (P : Frames M r) (m : RiemannianMetric M)
    (A₀ : LocalForms M r), Connection P A₀ → ∀ V : M → Set M,
    (∀ a, IsOpen (V a)) → (∀ a, a ∈ V a) →
    (∀ a, V a ⊆ P.patch a ∩ (extChartAt M.model a).source) →
    Nonempty (ModelData P m V)

end IndexGeometry.GEO12.GaugeHeat
