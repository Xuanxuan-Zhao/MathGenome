import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftRotations

open Filter Set
open scoped Topology ENNReal

namespace Specs.YeChenExp.MShiftMultiplier

open CPuzzleDef CHeightDef MShiftProximity

/-- The boundary direction and multiplier for the common shift in §15.4. -/
def vanishing_width_shift_multiplier_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
    ∃ ε w C : ℝ, 0 < ε ∧ 0 < w ∧ 0 < C ∧
      ∃ a b T l h s : ℕ → ℕ, ∃ η : ℕ → ℝ,
        ThirdsSelection c Γ U m x q ε w C a b T l h ∧
        let F := Limits.freeFilter U
        let y := fun n => lagPoint c (x n) (q n)
        let V := fun n => lagPiece c Γ (x n) (q n) m
        let u := fun n j => (lagHeight c Γ (x n) (q n) m j).toReal
        let t := fun n => s n - T n
        Tendsto η F (𝓝 0) ∧
        (∀ᶠ n in F,
          l n + T n ≤ s n ∧ s n ≤ h n ∧
          PuzzleActive c Γ (x n) (q n) m (s n) ∧
          PuzzleActive c Γ (x n) (q n) m (t n) ∧
          0 < u n (s n) ∧ 0 ≤ η n ∧
          u n (t n) ≤ (1 + η n) * u n (s n) ∧
          puzzlePiece c Γ (m + t n) (y n (s n)) = V n (t n)) ∧
        Tendsto (fun n => Geometry.hyperbolicDistance (V n (t n)) (y n (t n)) (y n (s n)))
          F (𝓝 0) ∧
        ∃ χs ψs χt ψt : ℕ → ℂ → ℂ, ∃ K : ℝ, 0 < K ∧
          let D := Base.unitDisk
          let α := fun n j => (Real.exp (-u n j) : ℂ)
          let I := fun n z => ψt n (χs n z)
          let P := fun n z => ψt n ((Exp.f c)^[T n] (χs n z))
          (∀ᶠ n in F,
            IsLagRiemannPair c Γ (x n) (q n) m (s n) (χs n) (ψs n) ∧
            IsLagRiemannPair c Γ (x n) (q n) m (t n) (χt n) (ψt n) ∧
            ψs n 0 = α n (s n) ∧ ψt n 0 = α n (t n) ∧
            MapsTo (I n) D D ∧ MapsTo (P n) D D ∧
            I n 0 = ψt n (y n (s n)) ∧ P n 0 = 0 ∧
            I n (α n (s n)) = α n (t n) ∧
            P n (α n (s n)) = ψt n (Exp.a c (T n))) ∧
          Tendsto (fun n => α n (s n)) F (𝓝 1) ∧
          Tendsto (fun n => α n (t n)) F (𝓝 1) ∧
          Tendsto (fun n => P n (α n (s n))) F (𝓝 1) ∧
          (∀ᶠ n in F, 1 - ‖I n (α n (s n))‖ ^ 2 ≤ K * (1 - ‖α n (s n)‖ ^ 2) ∧
            1 - ‖P n (α n (s n))‖ ^ 2 ≤ K * (1 - ‖α n (s n)‖ ^ 2)) ∧
          Limits.HolomorphicConvergesOn F (fun _ => D) D I id ∧
          Limits.HolomorphicConvergesOn F (fun _ => D) D P id ∧
          Tendsto (fun n => deriv ((Exp.f c)^[T n]) (y n (s n))) F (𝓝 1)

end Specs.YeChenExp.MShiftMultiplier
