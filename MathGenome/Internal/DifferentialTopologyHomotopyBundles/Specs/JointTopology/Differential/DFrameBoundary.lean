import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDiskFill
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
namespace JointTopology.FrameBoundary
open SmoothManifolds ModelData TangentData OrientationData OrientationCoverData
  DifferentialData DoubleData DiskCollar PairData Set Filter Topology Module RegularLevelData
open scoped ContDiff

variable {d : ℕ}
abbrev W (d : ℕ) := World (d+1)
abbrev Columns (d : ℕ) := Fin d → W d
abbrev Idx (d : ℕ) := Fin (d+1) ⊕ Fin (d+1)

def normalMap (ψ : Plane → W d) (p : Plane) :=
  (LinearMap.range (fderiv ℝ ψ p).toLinearMap).mkQ

/-- Put the second leading vector immediately after the first by
rotating the positions [right 0, left 1, ..., left d] backwards. -/
def planeFirst (d : ℕ) : Equiv.Perm (Idx d) :=
  let τ : Equiv.Perm (Idx d) := Equiv.swap (.inl 0) (.inr 0)
  τ * (Equiv.sumCongr (finRotate (d+1))⁻¹ (1 : Equiv.Perm (Fin (d+1)))) * τ

def cols (x y : W d) (A B : Columns d) : Idx d → W d :=
  Sum.elim (Fin.cons x A) (Fin.cons y B)

def normalSign (e : Basis (Idx d) ℝ (W d)) (ψ : Plane → W d)
    (p : Plane) (A B : Columns d) : ℝ :=
  let D := fderiv ℝ ψ p
  Real.sign (e.toMatrix (cols (D (1,0)) (D (0,1)) A B ∘ planeFirst d)).det

variable {a : ModelKind} {M : Type} [TopologicalSpace M]
  {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)}

def standardCoords (T : Ambient (d+1)) (z : W d)
    (E : TangentSpace T z ≃ₗ[ℝ] W d) : Prop :=
  ∃ c ∈ T.smoothStructure.val, c.source = univ ∧ (∀ y, (c y).val = y) ∧
    IsChartCoordinates T z c E

def orientedSheet (T : Ambient (d+1)) (f : M → W d) (g : SmoothMaps L S)
    (w : unitInterval → Space S) (A : ℝ → Columns d) (t : unitInterval) : Prop :=
  let x := (w t).1
  ∃ (D : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x))
    (E : TangentSpace T (f x) ≃ₗ[ℝ] W d) (b : Basis (Fin (d+1)) ℝ (TangentSpace S x)),
    IsDifferential S T f x D ∧ standardCoords T (f x) E ∧
    IsPositive (w t).2 (exteriorPower.ιMulti ℝ (d+1) b) ∧
    (fun i => E (D (b i))) = Fin.cons (deriv (f ∘ arc g) t.val) (A t.val)

def along (T : Ambient (d+1)) (f : M → W d) (g : SmoothMaps L S)
    (γ : ℝ → Plane) (ψ : Plane → W d) (A : Plane → Columns d) : Prop :=
  ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ∃ K, sheetRange S T f (arc g t) K ∧
    (∀ i, A (γ t) i ∈ K) ∧ LinearIndependent ℝ (normalMap ψ (γ t) ∘ A (γ t)) ∧
    Submodule.span ℝ (range (normalMap ψ (γ t) ∘ A (γ t))) = K.map (normalMap ψ (γ t))

def cornerFrames (f : M → W d) (g h : SmoothMaps L S) (ψ : Plane → W d)
    (A B : Plane → Columns d) (r : ℝ) : Prop :=
  ∃ X Y : OpenPartialHomeomorph (DiskCollar.Block (d+1)) M,
    (r,0) ∈ X.source ∧ (r,0) ∈ Y.source ∧
    (∀ᶠ t in 𝓝 r, X (t,0) = arc g t ∧ Y (t,0) = arc h t) ∧
    let F := productMap f X Y (f (arc g r))
    (∀ᶠ q in 𝓝 ((r,0),(r,0)), ContDiffAt ℝ ∞ F q) ∧
    Function.Bijective (fderiv ℝ F ((r,0),(r,0))) ∧
    ∃ ε δ : Fin d → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, δ i = 1 ∨ δ i = -1) ∧
    ∀ᶠ p : Plane in 𝓝 (r,r),
      let q : DiskCollar.Block (d+1) × DiskCollar.Block (d+1) := ((p.1,0),(p.2,0))
      ψ (planar r p) = F q ∧ ∀ i,
        A (planar r p) i = ε i • fderiv ℝ F q ((0,Pi.single i 1),0) ∧
        B (planar r p) i = δ i • fderiv ℝ F q (0,(0,Pi.single i 1))

def boundaryType : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)},
    IsClosedManifold S → 2 ≤ d → HasStandardEuclideanChart L →
    HasStandardEuclideanChart T → ∀ {f : M → W d}, IsSmoothImmersion S T f →
    ∀ {g h : SmoothMaps L S} {U : Set Plane} {ψ : Plane → W d},
    Collar T f g h U ψ → ∀ {u v : unitInterval → Space S}, LiftArc g u → LiftArc h v →
    ∀ (o : DetData.SmoothOrientation T) (s : ℝ), s ≠ 0 →
    SignAt o f (u 0) (v 0) s → SignAt o f (u 1) (v 1) (-s) →
    ∃ (V : Set Plane) (A B : Plane → Columns d) (σ : ℝ),
      IsOpen V ∧ rim ⊆ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ A V ∧ ContDiffOn ℝ ∞ B V ∧
      (∀ p ∈ V, LinearIndependent ℝ (normalMap ψ p ∘ A p)) ∧
      along T f g alpha ψ A ∧ along T f h beta ψ B ∧
      (∀ t, orientedSheet T f g u (A ∘ alpha) t ∧ orientedSheet T f h v (B ∘ beta) t) ∧
      (∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), let p := beta t
        let C := normalMap ψ p ∘ Sum.elim (A p) (B p)
        LinearIndependent ℝ C ∧ Submodule.span ℝ (range C) = ⊤) ∧
      σ ≠ 0 ∧ ∀ r : ℝ, r = 0 ∨ r = 1 →
        cornerFrames f g h ψ A B r ∧
        (if r = 0 then s else -s) = (-1:ℝ)^d * Real.sign (deriv height r) * σ ∧
        ∃ (E : TangentSpace T (ψ (alpha r)) ≃ₗ[ℝ] W d)
          (e : Basis (Fin ((d+1)+(d+1))) ℝ (TangentSpace T (ψ (alpha r)))),
          standardCoords T (ψ (alpha r)) E ∧
          IsPositive (o.val (ψ (alpha r))) (exteriorPower.ιMulti ℝ _ e) ∧
          normalSign ((e.map E).reindex finSumFinEquiv.symm) ψ (alpha r)
            (A (alpha r)) (B (alpha r)) = σ
end JointTopology.FrameBoundary
