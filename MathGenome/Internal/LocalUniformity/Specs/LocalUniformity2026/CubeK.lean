import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms

namespace LocalUniformity.CubeKSpec

universe u

def faceProductType := ∀ {G : Type u} [AddCommGroup G] {r : ℕ},
  (G → ℂ) → (Fin r → G) → G → ℂ

/-- The diagonal cube product with its shifts fixed. -/
noncomputable def faceProduct : faceProductType :=
  fun f h x => CubeSpec.cornerProduct (fun _ => f) x h

/-- Splitting a cube into two parallel faces gives a real, nonnegative mean. -/
def parallelFaceMeanStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] (r : ℕ) (f : G → ℂ),
    CubeSpec.groupCubeMean (j := r + 1) (fun _ => f) =
      (↑(finiteAverage Finset.univ (fun h : Fin r → G =>
        ‖finiteAverage Finset.univ (faceProduct f h)‖ ^ 2)) : ℂ)

def parallelFaceSquareStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] (r : ℕ) (_ : 1 ≤ r) (f : G → ℂ),
    finiteAverage Finset.univ (fun h : Fin r → G =>
      ‖finiteAverage Finset.univ (faceProduct f h)‖ ^ 2) =
        CubeSpec.groupGowers (r + 1) f ^ (2 ^ (r + 1) : ℕ)

def gowersOneStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] (f : G → ℂ),
    CubeSpec.groupGowers 1 f = ‖finiteAverage Finset.univ f‖

end LocalUniformity.CubeKSpec
