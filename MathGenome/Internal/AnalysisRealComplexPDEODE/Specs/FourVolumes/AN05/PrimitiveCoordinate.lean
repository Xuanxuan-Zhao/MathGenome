import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiniteBase
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_FINITE_QUOTIENT
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
open Filter Topology Polynomial
namespace FourVolumes.AN05.Expected

def primitiveCoordinate : Prop :=
  ∀ {n d : ℕ} {P : Ideal (Rn n)} [P.IsPrime] [_root_.IsDomain (Rn d)] (b : ProjectionBase P d)
    (ι : ProjectionK d →+* ProjectionL P),
    (∀ x, ι (algebraMap (ProjectionA d) (ProjectionK d) x) =
      algebraMap (ProjectionR P) (ProjectionL P) (projectionInclusion b x)) →
    (∀ F : Subfield (ProjectionL P), (∀ x, ι x ∈ F) →
      (∀ i : Fin n, d ≤ i.val →
        algebraMap (ProjectionR P) (ProjectionL P) (projectionCoordinate b i) ∈ F) →
      F = ⊤) →
    letI := ι.toAlgebra
    let j := algebraMap (ProjectionA d) (ProjectionK d)
    let r := algebraMap (ProjectionR P) (ProjectionL P)
    (∀ g : ProjectionL P, (ι.comp j).IsIntegralElem g →
      ∃ W : (ProjectionA d)[X], W.Monic ∧ W.map j = minpoly (ProjectionK d) g) ∧
    ∃ (θ : ProjectionR P) (Q : (ProjectionA d)[X]) (q : ℕ),
      (∃ (c : Fin n → ℂ) (t : Rn n), Ideal.Quotient.mk P t = θ ∧
        t.val = ((fun x => ∑ i : Fin n, if d ≤ i.val then c i * b.coords x i else 0) :
          Germ (𝓝 (0 : Cn n)) ℂ)) ∧
      (Function.Surjective ι → θ = 0) ∧
      Function.Injective (fun σ : ProjectionL P →ₐ[ProjectionK d]
        AlgebraicClosure (ProjectionK d) => σ (r θ)) ∧
      Q.Monic ∧ Q.map j = minpoly (ProjectionK d) (r θ) ∧ Q.natDegree = q ∧
      0 < q ∧ projectionDelta Q ≠ 0 ∧ (q = 1 → projectionDelta Q = 1) ∧
      (∀ g : ProjectionL P, ∃! v : Fin q → ProjectionK d,
        g = ∑ i, ι (v i) * r θ ^ i.val) ∧
      (∀ (g : ProjectionL P) (v : Fin q → ProjectionK d), (ι.comp j).IsIntegralElem g →
        g = ∑ i, ι (v i) * r θ ^ i.val →
        ∀ i, ∃ a, j a = j (projectionDelta Q) * v i)

end FourVolumes.AN05.Expected
