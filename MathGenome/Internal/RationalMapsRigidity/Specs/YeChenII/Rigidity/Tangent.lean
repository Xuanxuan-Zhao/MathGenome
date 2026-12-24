import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDimension
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Params

open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology

noncomputable section

namespace YeChenII.TangentSpec

open DiskSpec (S)
open RatdefsSpec ClSectionSpec ClParamdefsSpec

/-- Evaluate the two forms on the chosen representative of a source point. -/
def pairAt {d : ℕ} (M : HomogeneousPair d) (p : S) : ℂ × ℂ :=
  let xy := sphereRepresentative p
  (evalBinaryForm M.1 xy.1 xy.2, evalBinaryForm M.2 xy.1 xy.2)

abbrev pairLine_type := {d : ℕ} → HomogeneousPair d → HomogeneousPair d → ℂ → S → S

/-- The sphere maps from the coefficient line, with the usual total convention
for projective evaluation outside the admissible locus. -/
def pairLine : pairLine_type := fun M H s p =>
  let ab := pairAt (M + s • H) p
  projectivePoint ab.1 ab.2

abbrev pairVelocity_type := {d : ℕ} → (M : AdmissiblePair d) →
  HomogeneousPair d → SectionAlong (evalHomogeneousPair M)

/-- The coefficient of the variation in the finite chart, or the reciprocal
chart at a pole. -/
def pairVelocity : pairVelocity_type := fun M H p =>
  let ab := pairAt M.val p
  let δ := pairAt H p
  if ab.2 = 0 then (δ.2 * ab.1 - ab.2 * δ.1) / ab.1 ^ 2
  else (δ.1 * ab.2 - ab.1 * δ.2) / ab.2 ^ 2

abbrev chartPairDirection_type := {d : ℕ} → CoefficientIndex d →
  ParameterSpace (2 * d + 1) → HomogeneousPair d

/-- A normalized coefficient chart fixes the selected coefficient at one, so
its variation has zero in that slot. -/
def chartPairDirection : chartPairDirection_type :=
  fun {d} i v => (pairCoefficients d).symm (i.insertNth 0 (WithLp.ofLp v))

def pair_velocity_differentiation_type : Prop :=
  ∀ {d : ℕ} (M : AdmissiblePair d) (H : HomogeneousPair d),
    pairVelocity M H ∈ holomorphicSections (evalHomogeneousPair M) ∧
    (∀ p, D12Complex.PlaneSphereHolomorphicAt (fun s => pairLine M.val H s p) 0) ∧
    (∀ p, familyDerivative (pairLine M.val H) 0 p = pairVelocity M H p) ∧
    ∀ p, let ab := pairAt M.val p; let δ := pairAt H p
      (ab.2 ≠ 0 →
        sectionValueIn (evalHomogeneousPair M) .finite (pairVelocity M H) p =
          (δ.1 * ab.2 - ab.1 * δ.2) / ab.2 ^ 2) ∧
      (ab.1 ≠ 0 →
        sectionValueIn (evalHomogeneousPair M) .reciprocal (pairVelocity M H) p =
          (δ.2 * ab.1 - ab.2 * δ.1) / ab.1 ^ 2)

def pair_velocity_kernel_type : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (M : AdmissiblePair d) (H : HomogeneousPair d),
    pairVelocity M H = 0 ↔ ∃ a : ℂ, H = a • M.val

/-- The complex-linear identification is the derivative of the normalized
coefficient chart. Every tangent is attained by an affine holomorphic disk
inside any prescribed neighborhood in that chart. -/
def coefficient_chart_tangents_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d) (t : rationalChartDomain i),
    let f := (ratInCoefficientChart (by omega : 1 ≤ d) i t).val
    let M : AdmissiblePair d := ⟨(pairCoefficients d).symm (normalizedCoefficients i t.val),
      t.property⟩
    ∃ E : ParameterSpace (2 * d + 1) ≃ₗ[ℂ] holomorphicSections f,
      (∀ v, (E v).val = pairVelocity M (chartPairDirection i v)) ∧
      ∀ (Y : holomorphicSections f) (U : Set (ParameterSpace (2 * d + 1))),
        U ∈ 𝓝 t.val →
        ∃ r > (0 : ℝ), ∃ (b : ℂ → ParameterSpace (2 * d + 1)) (F : ℂ → S → S),
          (∀ s, b s = t.val + s • E.symm Y) ∧ Differentiable ℂ b ∧
          Set.MapsTo b (Metric.ball 0 r) (U ∩ rationalChartDomain i) ∧
          (∀ s : Metric.ball (0 : ℂ) r, ∃ hs : b s.val ∈ rationalChartDomain i,
            F s.val = (ratInCoefficientChart (by omega : 1 ≤ d) i ⟨b s.val, hs⟩).val) ∧
          (∀ s ∈ Metric.ball (0 : ℂ) r, ∀ p,
            D12Complex.PlaneSphereHolomorphicAt (fun τ => F τ p) s) ∧
          F 0 = f ∧ (∀ p, familyDerivative F 0 p = Y.val p)

end YeChenII.TangentSpec
