import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FioLimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MatchingPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MatchingDecay
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_04

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory Module
open scoped ContDiff
namespace JointExpansions.AN19.Composition
open Mixed Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {x y w n k d N : ℕ}
abbrev Axis (x : ℕ) := Cot (E x)
def GraphOn (D : Set (Axis y)) (F : Axis y → Axis x) :=
  {p : Axis x × Axis y | p.2 ∈ D ∧ p.1 = F p.2}

/-- Graph matching in the input coordinates of the two graphs. The
linearized matching map is (u,v) ↦ u - DG v. The projected tangent
on its kernel is (DF u,v). These computations work for any smooth
graphs, in particular for homogeneous canonical transformations. -/
def Expected.graph : Prop :=
  ∀ {x y w : ℕ} (D : Set (Axis y)) (H : Set (Axis w))
    (F : Axis y → Axis x) (G : Axis w → Axis y)
    (R : Set (Axis x × Axis y)) (T : Set (Axis y × Axis w)),
    R = GraphOn D F → T = GraphOn H G →
    {p : Axis x × Axis w | ∃ u, (p.1,u) ∈ R ∧ (u,p.2) ∈ T} =
      GraphOn (H ∩ G ⁻¹' D) (F ∘ G) ∧
    (∀ p ∈ GraphOn (H ∩ G ⁻¹' D) (F ∘ G),
      ∃! u, (p.1,u) ∈ R ∧ (u,p.2) ∈ T) ∧
    ∀ z ∈ H ∩ G ⁻¹' D,
      let A := (fderiv ℝ F (G z)).toLinearMap
      let B := (fderiv ℝ G z).toLinearMap
      let M := (LinearMap.id : Axis y →ₗ[ℝ] Axis y).coprod (-B)
      let P := (A.prodMap (LinearMap.id : Axis w →ₗ[ℝ] Axis w)).comp
        (LinearMap.ker M).subtype
      Function.Surjective M ∧ finrank ℝ (LinearMap.ker P) = 0 ∧
        LinearMap.range P = LinearMap.range ((A.comp B).prod LinearMap.id)

variable {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
  (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k)
  (L : Coordinates n k y) (b : E y)
  (S : Set (Point x w n k y)) (e : ℕ) (Λ : Set (Cot (E x × E w)))

def Relevant (q : Point x w n k y) : Prop :=
  left L b q ∈ P.Ω ∩ phaseEssentialSupport P.a ∧
  right L b q ∈ Q.Ω ∩ phaseEssentialSupport Q.a ∧
  ∀ h, equations L b P.φ Q.φ q h = 0

structure Data : Prop where
  volume : MeasurePreserving L
  cone : PhaseCone S
  legs : ∀ q ∈ S, left L b q ∈ P.Ω ∧ right L b q ∈ Q.Ω
  covers : ∀ q, Relevant P Q L b q → q ∈ S
  clean : CleanMatching L b P.φ Q.φ S e Λ

def Window (ψ : Point x w n k y → ℂ) : Prop :=
  angularLocalization S ψ ∧ ContDiffOn ℝ ∞ ψ {q | q.2 ≠ 0} ∧
  ∀ q ∈ S, ∀ r : ℝ, 0 < r → ψ (q.1,r • q.2) = ψ q

def product (χ : E (n+k+y) → ℂ) (ψ : Point x w n k y → ℂ)
    (q : Point x w n k y) :=
  χ q.2 * ψ q * ((radius (L q.2) ^ y)⁻¹ : ℝ) *
    P.a (left L b q) * Q.a (right L b q)

def Expected.cleanProduct : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k) L b S e Λ,
    Data P Q L b S e Λ →
    IsCleanPhase S (combined L b P.φ Q.φ) e Λ ∧
    ∀ χ ψ, SymbolCutoff χ → Window S ψ →
      classicalPhaseAmplitude Set.univ (phaseOrder (x+w) (n+k+y) (P.order+Q.order))
        (product P Q L b χ ψ) ∧ angularLocalization S (product P Q L b χ ψ)

/-- Mixed normal form for one summand. The base has been put in
volume-preserving Euclidean coordinates. Every supported critical
ray lies in the chart where inversion and the leading formula hold. -/
def NormalForm (Ω : Set (E d × E N)) (φ : E d × E N → ℝ)
    (Γ : Set (Cot (E d))) (e : ℕ) (a : E d × E N → ℂ) (m : ℝ) : Prop :=
  localizedCleanPhase ⊤ Ω φ e Γ (phaseOrder d N m) a ∧
  ∃ (I J : Submodule ℝ (E d)) (A : E d →L[ℝ] I) (B : E d →L[ℝ] J)
    (g : Coord I J → Cot (E d)) (O : Set (Coord I J)) (V : Set (Cot (E d)))
    (s : Coord I J → ℝ) (c : Coord I J → ℂ) (h : ℕ → Coord I J → ℂ),
    let π := project I J A
    IsCompl I J ∧ (∀ z, (A z : E d) + (B z : E d) = z) ∧
    IsOpen O ∧ IsOpen V ∧ Set.EqOn s (generating I J B g) O ∧
    ContDiffOn ℝ ∞ g O ∧ ContDiffOn ℝ ∞ s (Reduction.rays O) ∧
    (∀ q ∈ V ∩ Γ, π q ∈ O ∧ g (π q) = q) ∧
    (∀ p ∈ O, g p ∈ V ∩ Γ ∧ π (g p) = p ∧ p.2 ≠ 0 ∧
      (∀ r : ℝ, 0 < r → s (Reduction.scale p r) = r * s p) ∧
      ∀ v : Coord I J, fderiv ℝ s p v = (g p).2 v.1 - v.2 (B (g p).1)) ∧
    (∀ u ∈ criticalSet Ω φ ∩ tsupport a, ∃ r : ℝ, 0 < r ∧
        ((phaseLift φ u).1,r • (phaseLift φ u).2) ∈ V) ∧
    Reduction.Expansion O (phaseOrder d (finrank ℝ J) (m + e/2)) c h ∧
    Reduction.Inversion φ a O s c ∧
    ∃ a₀, Reduction.TopTerm ⊤ (phaseOrder d N m) a a₀ ∧
      ∀ p ∈ O, Reduction.Leading Ω φ e a₀ p (g p) (h 0 p)

def Split (K : RectangleTest U W →L[ℂ] ℂ) : Prop :=
  ∃ (D : E (x+w) ≃L[ℝ] (E x × E w)), MeasurePreserving D ∧
  ∃ (l : ℕ) (ψ : Fin l → Point x w n k y → ℂ) (χ : E (n+k+y) → ℂ)
    (r : E x × E w → ℂ),
    SymbolCutoff χ ∧ ContDiff ℝ ∞ r ∧
    (∀ q, Relevant P Q L b q → ∀ᶠ p in 𝓝 q, ∑ i, ψ i p = 1) ∧
    (∀ i, Window S (ψ i) ∧
      let F := fun q : E (x+w) × E (n+k+y) => (D q.1,q.2)
      NormalForm (F ⁻¹' S) (combined L b P.φ Q.φ ∘ F)
        ((fun p => (D.symm p.1,p.2.comp D.toContinuousLinearMap)) '' Λ)
        e (product P Q L b χ (ψ i) ∘ F) (P.order + Q.order)) ∧
    ∀ τ, FrequencyCutoff τ → ∀ v : RectangleTest U W,
      Tendsto (fun ε => ∫ z, (r z + ∑ i, phaseCutoffKernel (combined L b P.φ Q.φ)
        (product P Q L b χ (ψ i)) τ ε z) * v z) (𝓝[>] 0) (𝓝 (K v))

def Expected.compose : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k) L b S e Λ,
    Data P Q L b S e Λ →
    ∃ K : RectangleTest U W →L[ℂ] ℂ, Split P Q L b S e Λ K ∧
      ∀ v u, ∃ t : TestSpace V, (∀ f, FioLimits.pair f t = phaseAction Q.K u f) ∧
        K (productTest v u) = phaseAction P.K t v

/-- Order of the very same distribution as in compose, for arbitrary excess.
Each term has its own frequency dimension and nondegenerate phase on the
composed relation (in the untwisted coordinates of CleanMatching).
The smooth remainder accounts for all discarded frequencies and patches. -/
def Expected.kernelOrder : Prop :=
  ∀ {x y w n k} {U : Opens (E x)} {V : Opens (E y)} {W : Opens (E w)}
    (P : FioLimits.Patch U V n) (Q : FioLimits.Patch V W k) L b S e Λ,
    Data P Q L b S e Λ →
    ∀ K : RectangleTest U W →L[ℂ] ℂ, Split P Q L b S e Λ K →
    ∃ (l : ℕ) (T : Fin l → (RectangleTest U W →L[ℂ] ℂ)) (r : E x × E w → ℂ),
      ContDiff ℝ ∞ r ∧
      (∀ i, ∃ (N : ℕ) (Ω : Set ((E x × E w) × E N))
          (φ : (E x × E w) × E N → ℝ) (a : (E x × E w) × E N → ℂ),
        productPhaseKernel U W Ω φ (P.order + Q.order + (e : ℝ) / 2) a (T i) ∧
        phaseLift φ '' criticalSet Ω φ ⊆ Λ) ∧
      ∀ v : RectangleTest U W, K v = (∫ z, r z * v z) + ∑ i, T i v

end JointExpansions.AN19.Composition
