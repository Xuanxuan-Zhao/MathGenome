import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeShrink
import Mathlib.Topology.Compactness.LocallyFinite

namespace JointTopology.RestrictContracts
open SmoothManifolds Whitney Control Set TubeData
noncomputable section
universe u v w z t
variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {P : Type t} [TopologicalSpace P]

def ambient (f : X → P) (B : Set P) : Set M :=
  (Subtype.val '' (f ⁻¹' B)ᶜ)ᶜ

def proper {Y : Type*} [TopologicalSpace Y] (f : Y → P) : Prop :=
  ∀ K : Set P, IsCompact K → IsCompact (f ⁻¹' K)

def base : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {X : Set M} {P : Type t} [TopologicalSpace P]
    (f : X → P) (B : Set P), IsClosed X → Continuous f → IsOpen B →
    IsOpen (ambient f B) ∧ X ∩ ambient f B = Subtype.val '' (f ⁻¹' B) ∧
    IsClosed {x : ambient f B | x.val ∈ X} ∧ Continuous (B.restrictPreimage f) ∧
    (proper f → proper (B.restrictPreimage f))

/-- Open parts use the original smooth charts, restricted at each retained point.
The Whitney tests even allow unrestricted sequences in the original pieces. -/
def pieces : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι) (V : Set M), IsOpen V →
    let A := fun i => V ∩ (D.piece i).carrier
    (⋃ i, A i) = V ∩ X ∧ Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    LocallyFinite (fun i => {x : ↥(V ∩ X) | x.val ∈ A i}) ∧
    (∀ i, IsLocallyClosed (A i) ∧ IsOpen {x : (D.piece i).carrier | x.val ∈ V}) ∧
    ∀ i j, i ≠ j → (A i ∩ relativeClosure (V ∩ X) (A j)).Nonempty →
      Incident X (D.piece i) (D.piece j) ∧
      A i ⊆ relativeClosure (V ∩ X) (A j) \ A j ∧
      (D.piece i).dim < (D.piece j).dim ∧
      (IsWhitney D → ∀ a : (D.piece i).carrier, a.val ∈ V →
        ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
        ConditionA c (D.piece i) (D.piece j) a ∧ ConditionB c (D.piece i) (D.piece j) a)

def finite : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    {P : Type t} [TopologicalSpace P] (D : Stratification S X ι)
    (f : X → P) (B : Set P), proper f → IsCompact (closure B) →
    {i | (ambient f B ∩ (D.piece i).carrier).Nonempty}.Finite

/-- Open subdisk in the original bundle and its exact chart image.
The tube maps and their smooth representatives are inherited by restriction. -/
def Cut {A : Stratum S} (T : StratumTube.{u,w,z} A) (V W : Set M) : Prop :=
  let C := {x : A.carrier | x.val ∈ V}
  ∃ s : A.carrier → ℝ, ContinuousOn s C ∧ (∀ x ∈ C, 0 < s x) ∧
    IsOpen (disk T.metric s) ∧ disk T.metric s ⊆ disk T.metric T.tube.radius ∧
    (∀ p ∈ disk T.metric s, p.proj ∈ C) ∧
    IsOpen W ∧ W ⊆ V ∧ W ⊆ T.tube.domain ∧ V ∩ A.carrier ⊆ W ∧
    ∀ y : T.tube.domain, y.val ∈ W ↔ (T.tube.chart.symm y).val ∈ disk T.metric s

def disks : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {A : Stratum S} (T : StratumTube.{u,w,z} A)
    (V : Set M), IsOpen V → ∃ W, Cut T V W

def controls : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    {P : Type t} [TopologicalSpace P] (D : Stratification S X ι)
    (T : System.{u,v,w,z} D) (f : X → P) (B : Set P),
    IsClosed X → Continuous f → IsOpen B → Compatible D T f →
    let V := ambient f B
    let A := fun i => V ∩ (D.piece i).carrier
    ∃ W : ∀ i, Lower D i → Set M,
      (∀ i h, Cut (T i h) V (W i h)) ∧
      (∀ i hi j, i ≠ j → ∀ x : (D.piece j).carrier, x.val ∈ W i hi →
        ∃ h : x.val ∈ (T i hi).tube.domain,
          (A i ∩ relativeClosure (V ∩ X) (A j)).Nonempty ∧
          PairDerivative (B := D.piece j) (T i hi) x h (fun L _ _ => Function.Surjective L)) ∧
      (∀ i hi (x : X), x.val ∈ W i hi → ∃ h : x.val ∈ (T i hi).tube.domain,
        f x ∈ B ∧ f x = f (inclusion D i ((T i hi).tube.pi ⟨x.val,h⟩))) ∧
      ∀ i hi j hj, i ≠ j → (A i ∩ relativeClosure (V ∩ X) (A j)).Nonempty →
        ∀ (x : X), x.val ∈ W i hi → x.val ∈ W j hj →
        ∃ (ha : x.val ∈ (T i hi).tube.domain) (hb : x.val ∈ (T j hj).tube.domain),
        ((T j hj).tube.pi ⟨x.val,hb⟩).val ∈ W i hi →
        ∃ h : ((T j hj).tube.pi ⟨x.val,hb⟩).val ∈ (T i hi).tube.domain,
          (T i hi).tube.pi ⟨_,h⟩ = (T i hi).tube.pi ⟨x.val,ha⟩ ∧
          (T i hi).tube.rho ⟨_,h⟩ = (T i hi).tube.rho ⟨x.val,ha⟩
end
end JointTopology.RestrictContracts
