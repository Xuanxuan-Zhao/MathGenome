import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpBall
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpGaps
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Coef
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace LocalUniformity.TransportSpec

open SpRecordsSpec

universe u v w z

noncomputable section

variable {L : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold L k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {F : PositionBounds}

abbrev scale (G : ComparisonGraph X d V E F) := SpScaleSpec.N G.Y G.windows.length
abbrev position (G : ComparisonGraph X d V E F) := SpRelationSpec.position G.windows

/-- Coefficients in the single rescaled affine coordinate `(t - y) / r`. -/
def centeredHeight (b : Module.Basis (Fin d) ℝ L.Algebra) (y r : ℝ)
    (f : ℝ → L.G) : ℝ :=
  CoefSpec.height k b 1 (fun x => f (y + r * x))

/-- The derivative consequence of a centered coefficient bound. -/
def derivativeStatement : Prop :=
  ∀ k m : ℕ, ∀ C : ℝ, 0 ≤ C →
    ∃ K : ℝ, 0 < K ∧
    ∀ {L : NilpotentLieGroup.{u,v}} {d : ℕ} (X : FilteredNilmanifold L k)
      (b : Module.Basis (Fin d) ℝ L.Algebra) (f : ℝ → L.G) (y r M : ℝ),
      X.IsAdapted f → 1 ≤ r → centeredHeight (k := k) b y r f ≤ M →
      ∀ t, |t - y| ≤ C * r → ∀ j,
        |iteratedDeriv m (fun x => b.repr (L.log (f x)) j) t| ≤ K * M

/-- The shifts use the directed record orientation `(v,w,p,q)`. -/
def transportedGap (G : ComparisonGraph X d V E F) (R : V → ℝ) (e : E) : ℝ :=
  scale G * Real.log (((G.incidence.q e : ℝ) * R (G.incidence.src e)) /
    ((G.incidence.p e : ℝ) * R (G.incidence.dst e)))

/-- Transport in a symmetric retained graph, with structural exponents chosen
before the moving scale, graph, lift and ball. -/
def transportStatement : Prop := by
  classical
  exact ∀ (k d Csplit Cmodel : ℕ) (F : PositionBounds) (Cball : ℝ),
    0 < Cball →
    ∃ K : ℝ, 1 ≤ K ∧ ∃ D : ℕ,
    ∀ {L : NilpotentLieGroup.{u,v}} {V : Type w} {E : Type z} [Fintype V] [Fintype E]
      {X : FilteredNilmanifold L k} (G : ComparisonGraph X d V E F) (J : Lift G)
      (retained : Finset E) (root : V) (r : ℕ),
      let N := scale G
      let S := Real.log N
      let B := SpBallSpec.ball G.incidence retained root r
      let y := position G
      let H := liftLength J
      2 ≤ S → 1 ≤ r → (r : ℝ) ≤ Cball * S →
      (∀ e ∈ retained, G.incidence.reverse e ∈ retained) →
      GridDSpec.ControlledModel X G.lattice G.basis (S ^ Cmodel) →
      G.diameter ≤ S ^ Cmodel →
      ∀ (T₁ : V → ℝ → L.G) (edgeConstant : E → G.lattice),
        (∀ a, HasRescaledHeightAtMost X.toFilteredLieGroup G.basis H (N ^ Csplit) (T₁ a)) →
        (∀ e t, T₁ (G.incidence.src e) ((G.incidence.q e : ℝ) * t) =
          liftError J e t * T₁ (G.incidence.dst e) ((G.incidence.p e : ℝ) * t) * (edgeConstant e : L.G)) →
        ∃ (γ : G.lattice) (h₀ : ℝ → L.G) (R : V → ℝ) (P : V → ℝ → L.G)
          (κ : V → G.lattice) (A : E → ℝ → L.G),
          (∀ t, h₀ t = T₁ root (H * t) * (γ : L.G)⁻¹) ∧
          X.IsAdapted h₀ ∧ CoefSpec.height k G.basis 1 h₀ ≤ N ^ D ∧
          (∀ j, |G.basis.repr (L.log (h₀ (y root))) j| ≤ S ^ D) ∧
          (∀ j, |G.basis.repr (L.log (γ : L.G)) j| ≤ N ^ D) ∧
          R root = 1 ∧
          (∀ a ∈ B,
            K⁻¹ ≤ R a ∧ R a ≤ K ∧ |R a * y a - y root| ≤ K * r ∧
            |y root / R a - y a| ≤ K * r ∧
            X.IsAdapted (P a) ∧ centeredHeight (k := k) G.basis (y a) r (P a) ≤ S ^ D ∧
            ∀ t, T₁ a (H * t) = P a t * h₀ (R a * t) * (κ a : L.G)) ∧
          (∀ x : ℝ, ((B.filter (fun a => x ≤ y root / R a ∧ y root / R a ≤ x + 1)).card : ℝ)
            ≤ K * r) ∧
          ∀ e ∈ SpBallSpec.internalRecords G.incidence retained B,
            let s := transportedGap G R e
            let v := G.incidence.src e
            let w := G.incidence.dst e
            s = N * Real.log (((G.incidence.q e : ℝ) * (y root / R w)) /
              ((G.incidence.p e : ℝ) * (y root / R v))) ∧
            |s| ≤ K * r ∧ X.IsAdapted (A e) ∧
            centeredHeight (k := k) G.basis (y root) r (A e) ≤ S ^ D ∧
            ∀ t, h₀ (Real.exp (s / N) * t) =
              A e t * h₀ t * ((κ w * edgeConstant e * (κ v)⁻¹ : G.lattice) : L.G)

end

end LocalUniformity.TransportSpec
