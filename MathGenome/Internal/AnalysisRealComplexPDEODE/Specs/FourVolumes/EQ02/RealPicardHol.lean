import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ComplexBounds

open Set Metric FourVolumes.AN05 FourVolumes.EQ02.ComplexBounds
namespace FourVolumes.EQ02.RealPicard

abbrev state {n d : ℕ} (z : Cn (n+d)) : Cn n := fun i => z (i.castAdd d)
abbrev param {n d : ℕ} (z : Cn (n+d)) : Cn d := fun j => z (j.natAdd n)

def stepSpec : Prop :=
  ∀ {n d : ℕ} (U : Set (Point n d)) (f : ℝ → Cn n → Cn d → Cn n),
    IsOpen U → ContinuousOn (fun z => f z.1.1 z.1.2 z.2) U → Slices U f →
    ∀ w ∈ U, ∃ a b e h : ℝ, 0 < a ∧ 0 < b ∧ 0 < e ∧ 0 < h ∧
      ∀ s ∈ ball w.1.1 a,
        let J := Icc (s-h) (s+h)
        let V := {z : Cn (n+d) | state z ∈ ball w.1.2 b ∧ param z ∈ ball w.2 e}
        ∃ X : ℝ → Cn (n+d) → Cn n,
          (∀ z ∈ V, ClassicalIVP (DomainSlice U (param z)) (FieldSlice f (param z))
            J (fun t => X t z) s (state z)) ∧
          ContinuousOn (Function.uncurry X) (J ×ˢ V) ∧
          ∀ t ∈ J, HolomorphicMapOn (X t) V

end FourVolumes.EQ02.RealPicard
