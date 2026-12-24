import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPatches

open Set Filter
open scoped Topology

namespace YeChenII.HiExitShiftSpec

open DiskSpec HiRescaledSpec LimitSpec RatdefsSpec

/-- A finite point of the complement of the rescaled source kernel is
approached by other points of that complement. -/
def rescaledKernel_compl_noIsolated_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    HasRescaledKernel h →
    (∀ᶠ n in freeFilter u,
      (h.levels.history n).source ∈ (D12Complex.sphereCoordinate h.sourceCoord).source) →
    ∀ y ∉ h.kernel, ∀ r > (0 : ℝ), ∃ z ∉ h.kernel, z ≠ y ∧ z ∈ disk y r

/-- The first exit of the continued affine image of a local relation.
In the positive scale setting its image admits the shifted level condition
with the very same lag, including either endpoint of the range of lags. -/
def rescaledLocalRelation_exitShift_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    {j : RescaledLag h} {V : Set ℂ} {T : ℂ → ℂ} (α : ℝ),
    HasRescaledHistory h →
    (h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) →
    IsRescaledLocalRelation j V T →
    let C := match h.terminal with
      | .positiveScale => h.positiveComponent α
      | .smallerScale .. => h.kernel
    ∀ (a : ℝ) (b : ℂ), a ≠ 0 → EqOn T (fun z => (a : ℂ) * z + b) V →
      V ⊆ C → MapsTo T V C →
      let L := fun z : ℂ => (a : ℂ) * z + b
      let Li := fun z : ℂ => (z - b) / (a : ℂ)
      (L '' C \ h.kernel).Nonempty →
      ∃ G : ℂ → ℂ, HasRescaledPrefixLimit j G ∧ EqOn G (h.F ∘ T) V ∧
        let H₁ := G ∘ Li
        ∃ x ∈ T '' V, ∃ y ∈ frontier h.kernel, ∃ p : Path x y,
          (∀ t, p t ∈ L '' C ∧ deriv H₁ (p t) ≠ 0) ∧
          (∀ t : unitInterval, t < 1 → p t ∈ h.kernel) ∧
          EqOn h.F H₁ (connectedComponentIn (h.kernel ∩ L '' C) x) ∧
          (h.terminal = .positiveScale →
            ∃ s > (0 : ℝ), ∃ k : RescaledLagSequence h, Quotient.mk _ k = j ∧
              ∀ᶠ n in freeFilter u,
                h.terminalChart n '' disk (H₁ y) s ⊆ (h.levels.history n).level (k.val n) ∧
                MapsTo (ratIterate f (k.val n))
                  (h.terminalChart n '' disk (H₁ y) s)
                  (h.terminalChart n '' disk 0 α))

end YeChenII.HiExitShiftSpec
