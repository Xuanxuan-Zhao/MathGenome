import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitProj

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open LinearAlgebraicGroups RepTheorySurvey.Invariants.Specs
open GeoVolumeTwo GeoVolumeTwo.GIT GeoVolumeTwo.GitProj GeoVolumeTwo.GitClosed
universe u

namespace Specs.GeoVolumeTwo.GIT03

/-- The stable quotient is expressed on the saturated open by restriction of
the good quotient. Relative closedness in a chart means the closure meets
the chart only in the orbit. Dimension at most zero tests finiteness of
the affine finite type geometric stabilizer. -/
def projectiveStable : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {H : HopfAlgebraCategory k}
    [Algebra.Smooth k H] {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (ρ : RationalAlgebraAction H R) (A : ℕ → AddSubgroup R) [GradedRing A]
    (h : Linearized ρ A), rationalLinearlyReductive H →
    ∀ (G : Grp (SchemeOver k)) (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G),
    smoothAffineGroup G →
    ∃ _ : GradedRing (gr ρ A),
    ∃ (p : source ρ A h ⟶ target ρ A h) (_ : ModObj G.X (source ρ A h)),
    glued ρ A h p ∧ induced ρ A h G e ∧ universal G p ∧
    ∃ (Z : Set (source ρ A h).left) (V : (target ρ A h).left.Opens),
      IsClosed Z ∧ invariantSet G.X Z ∧ (V : Set _) = (p.left '' Z)ᶜ ∧
      ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
        (x : FieldPoint (source ρ A h) K) (t : (Spec (.of K)).carrier),
        let T : SchemeOver k := Over.mk (fieldSpecMap k K)
        let O := orbit G.X x
        (x.left t ∈ Z ↔ 0 < schemeDimension (stabilizer G.X x).left) ∧
        (x.left t ∈ p.left ⁻¹ᵁ V ↔ schemeDimension (stabilizer G.X x).left ≤ 0 ∧
          ∃ (d : ℕ) (_ : 0 < d) (f : B ρ) (_ : f ∈ gr ρ A d),
            let U : (source ρ A h).left.Opens := (ss ρ A).ι ⁻¹ᵁ Proj.basicOpen A (f : R)
            x.left t ∈ U ∧ closure O ∩ ((snd T (source ρ A h)).left ⁻¹' (U : Set _)) ⊆ O) ∧
        (x.left t ∈ p.left ⁻¹ᵁ V → ∀ z : FieldPoint (source ρ A h) K,
          z ≫ p = x ≫ p → orbit G.X z = O)
end Specs.GeoVolumeTwo.GIT03
