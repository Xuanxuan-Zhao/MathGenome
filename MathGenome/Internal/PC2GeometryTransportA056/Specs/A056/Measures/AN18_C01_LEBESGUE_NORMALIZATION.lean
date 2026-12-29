import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

namespace A056.LebesgueNormalizationSpec

def H_eq_euclideanVolume : Prop :=
  ∀ d : ℕ, H (X := E d) d = euclideanVolume d

def H_eq_lebesgueVolume : Prop :=
  ∀ {d : ℕ} (s : Set (E d)), H d s = lebesgueVolume d s

def H_affineIsometry_image : Prop :=
  ∀ {d n : ℕ} (f : E d →ᵃⁱ[ℝ] E n) (s : Set (E d)),
    H d (f '' s) = lebesgueVolume d s

def H_eq_planeVolume : Prop :=
  ∀ {d n : ℕ} (f : E d →ᵃⁱ[ℝ] E n) (s : Set (E n)),
    s ⊆ Set.range f → H d s = planeVolume f s

end A056.LebesgueNormalizationSpec
