import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tubular

namespace JointTopology.Whitney
open SmoothManifolds ModelData BundleData BundleMetricData Bundle TubeData Set
noncomputable section
universe u v
variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}

/-- Use the open pieces of the original strata with their inherited charts
and tangent planes. Empty intersections are discarded. -/
def RestrictedWhitney (D : Stratification S X ι) (W : Set M) : Prop :=
  let P := fun j => W ∩ (D.piece j).carrier
  IsOpen W ∧ IsClosed {y : W | y.val ∈ X} ∧
  {j | (P j).Nonempty}.Finite ∧ (⋃ j, P j) = W ∩ X ∧
  (Pairwise fun i j => Disjoint (P i) (P j)) ∧
  (∀ i, IsLocallyClosed (P i)) ∧
  ∀ i j, i ≠ j → (P i ∩ closure (P j)).Nonempty →
    P i ⊆ closure (P j) \ P j ∧ (D.piece i).dim < (D.piece j).dim ∧
    ∀ a : (D.piece i).carrier, a.val ∈ W →
      ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
        ConditionA c (D.piece i) (D.piece j) a ∧ ConditionB c (D.piece i) (D.piece j) a

/-- Properness by compact tests contained in the open box.
The coordinate norm on Fin m → ℝ is the sup norm. -/
def PuncturedBox (D : Stratification S X ι) (i : ι) (A : Stratum S) (a : A.carrier)
    {r : ℕ} {J : Type u} {E : A.carrier → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle A.smooth r J E} {g : SmoothFiberMetric B}
    (t : Tube A.smooth S Subtype.val g) : Prop :=
  ∃ (U : Set A.carrier) (ε : ℝ), IsOpen U ∧ a ∈ U ∧ IsCompact (closure U) ∧
    (∃ j, closure U ⊆ B.baseSet j) ∧
    (∃ c ∈ A.smooth.smoothStructure.val, closure U ⊆ c.source ∧
      ∃ δ : ℝ, 0 < δ ∧ (fun x => (c x).val) '' U = Metric.ball (c a).val δ) ∧
    0 < ε ∧
    {z : TotalSpace (Euclidean r) E | z.proj ∈ closure U ∧ normSq g z ≤ ε} ⊆ disk g t.radius ∧
    let f := fun y : t.domain => (t.pi y, t.rho y)
    let W := Subtype.val '' (f ⁻¹' (U ×ˢ Ioo 0 ε))
    let K := {y : t.domain | t.pi y ∈ closure U ∧ t.rho y ≤ ε}
    Continuous f ∧ IsCompact K ∧ RestrictedWhitney D W ∧
    (∀ j, ∀ b : (D.piece j).carrier, ∀ h : b.val ∈ t.domain, (⟨b.val,h⟩ : t.domain) ∈ K →
      j = i ∨ (Incident X (D.piece i) (D.piece j) ∧ TubeSubmersionAt A (D.piece j) t b h)) ∧
    (∀ j, ∀ b : (D.piece j).carrier, ∀ h : b.val ∈ t.domain, b.val ∈ W →
      TubeSubmersionAt A (D.piece j) t b h) ∧
    ∀ C : Set (A.carrier × ℝ), IsCompact C → C ⊆ U ×ˢ Ioo 0 ε →
      IsCompact {y : t.domain | y.val ∈ X ∧ f y ∈ C}

/-- Equivalent Euclidean presentation on the same center. -/
def puncturedType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι), IsClosed X → IsWhitney D →
    ∀ (i : ι) (a : (D.piece i).carrier),
    ∃ (T : Manifold (D.piece i).dim .euclidean (D.piece i).carrier)
      (_ : IsSmooth (D.piece i).smooth T id) (_ : IsSmooth T (D.piece i).smooth id)
      (hT : IsBoundaryless T) (he : IsSmoothEmbedding T S Subtype.val),
    let A : Stratum S := ⟨(D.piece i).carrier,(D.piece i).nonempty,(D.piece i).locallyClosed,
      (D.piece i).dim,.euclidean,T,hT,he⟩
    ∃ (E : A.carrier → Type u) (_ : ∀ p, AddCommGroup (E p)) (_ : ∀ p, Module ℝ (E p))
      (_ : TopologicalSpace (TotalSpace (Euclidean (n - A.dim)) E))
      (B : SmoothVectorBundle A.smooth (n - A.dim) A.carrier E)
      (g : SmoothFiberMetric B) (t : Tube A.smooth S Subtype.val g), PuncturedBox D i A a t

end
end JointTopology.Whitney
