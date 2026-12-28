import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_9

namespace JointTopology.Control
open Whitney SmoothManifolds ModelData FiniteRegularityData Filter Topology Set
noncomputable section
universe u v w z t
variable {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
  {P : Type t} [TopologicalSpace P] {S : Manifold n k M} {X : Set M} {ι : Type v}

/-- The differential sends a to the value of b, in every chart pair. -/
def Push (R : Manifold n k M) (Q : Manifold m l P) (g : M → P)
    (x : M) (a : Tangent R x) (b : ∀ p, Tangent Q p) : Prop :=
  ∀ e, ∀ he : e ∈ R.smoothStructure.val, ∀ d, ∀ hd : d ∈ Q.smoothStructure.val,
    ∀ (hx : x ∈ e.source) (hy : g x ∈ d.source),
    ∃ r, tangentClass _ x e he hx r = a ∧
      tangentClass _ _ d hd hy (chartDerivative e d g x r) = b (g x)

def TubeEq {A B : Stratum S} (T : StratumTube.{u,w,z} A)
    (x : B.carrier) (h : x.val ∈ T.tube.domain) (a : Tangent B.smooth x)
    (b : ∀ p, Tangent A.smooth p) : Prop :=
  PairDerivative (B := B) T x h fun L src tgt =>
    ∃ r, src r = a ∧ tgt (L r).1 = b (T.tube.pi ⟨x.val,h⟩) ∧ (L r).2 = 0

def FieldAt (R : Manifold n k M) (a : ∀ p, Tangent R p) (x : M) : Prop :=
  ∀ e, ∀ he : e ∈ R.smoothStructure.val, x ∈ e.source →
    ∃ U : Set (Euclidean n), IsOpen U ∧ (e x).val ∈ U ∧
    ∃ V : Euclidean n → Euclidean n, ContDiffOn ℝ (⊤ : ℕ∞) V U ∧
      ∀ᶠ y in 𝓝 x, ∃ h : y ∈ e.source, tangentClass _ y e he h (V (e y).val) = a y

abbrev Earlier (D : Stratification S X ι) (d : ℕ) :=
  {i : ι // Lower D i ∧ (D.piece i).dim < d}

def baseLiftStepSpec : Prop :=
  ∀ {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    {P : Type t} [TopologicalSpace P] {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι) (T : System.{u,v,w,z} D)
    (Q : Manifold m l P) (f : X → P), CompatibleTubeData D T Q f →
    ∀ b, SmoothField Q b → ∀ (d : ℕ) (a : Fields D) (U : Earlier D d → Set M),
    (∀ j, (D.piece j).dim < d → SmoothField (D.piece j).smooth (a j) ∧
      ∀ x, Push (D.piece j).smooth Q (f ∘ inclusion D j) x (a j x) b) →
    (∀ i, IsOpen (U i) ∧ (D.piece i).carrier ⊆ U i ∧
      ∃ sub : U i ⊆ (T i i.property.1).tube.domain,
      ∀ j, (D.piece j).dim < d → Incident X (D.piece i) (D.piece j) →
        ∀ (x : (D.piece j).carrier) (h : x.val ∈ U i),
          TubeEq (B := D.piece j) (T i i.property.1) x (sub h) (a j x) (a i)) →
    ∃ C : Earlier D d → Set M,
      (∀ i : Earlier D d, (D.piece i).carrier ⊆ interior (C i) ∧ C i ⊆ U i ∧
        Disjoint (C i) (closure (D.piece i).carrier \ (D.piece i).carrier) ∧
        closure (C i) \ (closure (D.piece i).carrier \ (D.piece i).carrier) ⊆ C i) ∧
      (∀ i j : Earlier D d, i ≠ j → ¬ Incident X (D.piece i) (D.piece j) →
        ¬ Incident X (D.piece j) (D.piece i) → Disjoint (C i) (C j)) ∧
      (∀ i j : Earlier D d, Incident X (D.piece i) (D.piece j) →
        ∀ (y : (T j j.property.1).tube.domain), y.val ∈ C i ∩ C j →
          ((T j j.property.1).tube.pi y).val ∈ U i) ∧
      ∀ j, (D.piece j).dim = d → ∀ x : (D.piece j).carrier,
      ∃ V : Set (D.piece j).carrier, IsOpen V ∧ x ∈ V ∧
      ∃ s : ∀ y, Tangent (D.piece j).smooth y, ∀ y ∈ V,
        FieldAt (D.piece j).smooth s y ∧
        Push (D.piece j).smooth Q (f ∘ inclusion D j) y (s y) b ∧
        ∀ i, y.val ∈ C i → x.val ∈ C i ∧
          ∃ h, TubeEq (B := D.piece j) (T i i.property.1) y h (s y) (a i)
end
end JointTopology.Control
