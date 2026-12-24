import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Annulus

open Set
open D12Complex (sphereCoordinate)

noncomputable section

namespace YeChenII.ClPushSpec

open DiskSpec RatdefsSpec DegreeDefsSpec ClQuadSpec ClAnnulusdefsSpec

abbrev annulusContourComplement_type :=
  {d m : ℕ} → Rat d → (ℂ → S) → ℝ → Set S

/-- The open complement of the union of the transported contours. -/
def annulusContourComplement {d m : ℕ} (f : Rat d) (φ : ℂ → S) (s : ℝ) : Set S :=
  (⋃ j : Fin m, annulusCircle (annulusCycleChart f φ j) s)ᶜ

abbrev HasAnnulusQuadraticJumps_type :=
  ∀ {d m : ℕ} (f : Rat d) (φ : ℂ → S) (r R s : ℝ),
    SphereQuadraticDifferential (annulusContourComplement (m := m) f φ s) → Prop

/-- Both oriented side germs extend near each contour point. Their difference
is taken in a common coordinate and is the prescribed quadratic differential. -/
def HasAnnulusQuadraticJumps {d m : ℕ} (f : Rat d) (φ : ℂ → S) (r R s : ℝ)
    (q : SphereQuadraticDifferential (annulusContourComplement (m := m) f φ s)) : Prop :=
  ∀ (j : Fin m) (p : S), p ∈ annulusCircle (annulusCycleChart f φ j) s →
    ∃ (V : Set S) (hV : V ⊆ annulusCycleDomain f φ r R j)
      (qL qR : SphereQuadraticDifferential V),
      p ∈ V ∧ IsOpen V ∧ sphereQuadraticHolomorphic qL ∧ sphereQuadraticHolomorphic qR ∧
      (∀ (x : V) (hx : x.val ∈ annulusContourComplement (m := m) f φ s),
        (x.val ∈ annulusCircleLeft (annulusCycleChart f φ j) r s →
          qL.coefficient x = q.coefficient ⟨x.val, hx⟩) ∧
        (x.val ∈ annulusCircleRight (annulusCycleChart f φ j) s R →
          qR.coefficient x = q.coefficient ⟨x.val, hx⟩)) ∧
      ∀ x : V, qL.coefficient x - qR.coefficient x =
        (annulusCycleQuadratic f φ r R j).coefficient ⟨x.val, hV x.property⟩

/-- The ordinary fiber sum coincides off the contours with the given
differential, which supplies its holomorphic extension at the critical values. -/
def annulusQuadratic_push_eq_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
    {lambda : ℂ}, IsRotationAnnulusChart f U m r R φ ψ lambda →
    IsAnnulusContourRadius f m φ r R s →
    (∀ p ∈ criticalSet univ f.val, localDegree f.val p = 2) →
    ∀ (q : SphereQuadraticDifferential (annulusContourComplement (m := m) f φ s)),
      sphereQuadraticHolomorphic q →
      HasAnnulusQuadraticJumps f φ r R s q →
      (∀ x, x.val ∈ criticalSet univ f.val → q.coefficient x = 0) →
      ∀ (finiteFiber : ∀ y : annulusContourComplement (m := m) f φ s,
          {x : annulusContourComplement (m := m) f φ s | f.val x.val = y.val}.Finite)
        (y : annulusContourComplement (m := m) f φ s),
        y.val ∉ f.val '' criticalSet univ f.val →
          (sphereQuadraticPush f.val q finiteFiber).coefficient y = q.coefficient y

end YeChenII.ClPushSpec
