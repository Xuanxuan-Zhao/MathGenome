import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LabeledUnion

namespace Specs.JointGeometry.LocalizeModel

open scoped Classical
open Set MvPolynomial RealAffine LabeledUnion JointGeometry.Nash

noncomputable section

abbrev ReciprocalModelType := ∀ {m : ℕ}, Set (Point m) → Poly m → Set (Point (m + 1))

/-- The real affine model obtained by adjoining one reciprocal coordinate. -/
def reciprocalModel {m : ℕ} (X : Set (Point m)) (q : Poly m) : Set (Point (m + 1)) :=
  {z | left (m := 1) z ∈ X ∧ right (n := m) z 0 * eval (left (m := 1) z) q = 1}

/-- Localize the normalization of the closure of a connected closed Nash graph.
The lift remembers all the graph coordinates via the normalization projection. -/
def LocalizedNormalization : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)}, IsAffineNashManifoldOfDim M d →
    IsConnected M → IsClosed M →
    let W := zariskiClosure (coordinates n '' M)
    let A := coordRing W
    ∃ hA : IsDomain A, letI := hA
    ∃ (m : ℕ) (π : Poly m →ₐ[ℝ] normalization A), Function.Surjective π ∧
      let I := RingHom.ker π.toRingHom
      let X := zeroLocus (I : Set (Poly m))
      ∃ (c : ℕ) (b : Finset (Poly m)),
        (c : WithBot ℕ∞) + ringKrullDim (normalization A) = m ∧
        (∀ g ∈ b, ∃ (f : Fin c → I) (j : Fin c ↪ Fin m),
          g = Matrix.det (fun a k => pderiv (j k) (f a).val)) ∧
        (∀ x : X, (¬ isNonsingularAt x) ↔ x.val ∈ zeroLocus (b : Set (Poly m))) ∧
        let q := if isNonsingular X then 1 else ∑ g ∈ b, g ^ 2
        let V := reciprocalModel X q
        isAlgebraic V ∧ isNonsingular V ∧
        (∃ e : V ≃ {x : X // isNonsingularAt x},
          ∀ z, (e z).val.val = left (m := 1) z.val) ∧
        (∃ E : coordRing V ≃ₐ[ℝ] Localization.Away (π q),
          ∀ p : Poly m, E (Ideal.Quotient.mk (vanishingIdeal V) (rename (Fin.castAdd 1) p)) =
            algebraMap (normalization A) (Localization.Away (π q)) (π p)) ∧
        ∃ (P : Fin n → Poly m) (O : Set (Euclidean m)) (U : Set (Euclidean (m + 1))),
          (∀ j, π (P j) = normalizationMap A
            (Ideal.Quotient.mk (vanishingIdeal W) (MvPolynomial.X j))) ∧
          IsOpen O ∧
          U = euclidean V ∩
            (fun z => (coordinates m).symm (left (m := 1) (coordinates (m + 1) z))) ⁻¹' O ∧
          IsClopen (Subtype.val ⁻¹' U : Set (euclidean V)) ∧
          IsSemialgebraic U ∧ zariskiClosure (coordinates (m + 1) '' U) = V ∧
          ∃ e : M ≃ U, IsNashDiffeomorphism e ∧
            ∀ z, (e.symm z).val = polynomialMap (fun j => rename (Fin.castAdd 1) (P j)) z.val

end

end Specs.JointGeometry.LocalizeModel
