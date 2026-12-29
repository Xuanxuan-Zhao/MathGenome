import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

namespace FourVolumes.AN05.Expected

def holomorphicInverse : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → Cn n} {a : Cn n},
    HolomorphicMapOn f U → a ∈ U → Function.Bijective (fderiv ℂ f a) →
    ∃ V W : Set (Cn n), ∃ g : Cn n → Cn n,
      a ∈ V ∧ V ⊆ U ∧ f a ∈ W ∧ HolomorphicMapOn f V ∧ HolomorphicMapOn g W ∧
      Set.MapsTo f V W ∧ Set.MapsTo g W V ∧ Set.LeftInvOn g f V ∧ Set.RightInvOn g f W

/-- The coordinate identification e concatenates the two blocks in any complex
linear coordinates. The partial Jacobian acts on the second block alone. -/
def holomorphicImplicit : Prop :=
  ∀ {m k : ℕ} (e : (Cn m × Cn k) ≃L[ℂ] Cn (m+k))
    {U : Set (Cn (m+k))} {F : Cn m × Cn k → Cn k} {a : Cn m} {b : Cn k},
    HolomorphicMapOn (F ∘ e.symm) U → e (a,b) ∈ U → F (a,b) = 0 →
    Function.Bijective (fderiv ℂ (fun w => F (a,w)) b) →
    ∃ V : Set (Cn m), ∃ W : Set (Cn k), ∃ g : Cn m → Cn k,
      a ∈ V ∧ b ∈ W ∧ IsOpen W ∧ V ×ˢ W ⊆ e ⁻¹' U ∧ HolomorphicMapOn g V ∧
      g a = b ∧ Set.MapsTo g V W ∧ ∀ z ∈ V, ∀ w ∈ W, F (z,w) = 0 ↔ w = g z

end FourVolumes.AN05.Expected
