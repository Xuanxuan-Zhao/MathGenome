import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_5

namespace JointTopology.Surgery.C8_7
open Whitney SmoothManifolds ModelData Filter Topology
noncomputable section

def half (n : ℕ) : Set (Euclidean (n+1)) := {x | 0 ≤ x 0}
def face (n : ℕ) : Set (Euclidean (n+1)) := {x | x 0 = 0}
def upper (n : ℕ) : Set (Euclidean (n+1)) := {x | 0 < x 0}

def cubic (x : Euclidean 2) : Euclidean 1 := fun _ => x 0 * (x 0 ^ 2 + x 1 ^ 2)

def slope : Plane 2 := Submodule.span ℝ {WithLp.toLp 2 (![1, -2] : Euclidean 2)}

def Standard {n : ℕ} (S : Manifold n .euclidean (Euclidean n))
    (c : ModelChart n .euclidean (Euclidean n)) : Prop :=
  c ∈ S.smoothStructure.val ∧ c.source = Set.univ ∧ ∀ x, (c x).val = x

def Pieces {n : ℕ} {S : Manifold (n+1) .euclidean (Euclidean (n+1))}
    (D : Stratification S (half n) Bool) : Prop :=
  (D.piece false).carrier = face n ∧ (D.piece true).carrier = upper n ∧
  (D.piece false).dim = n ∧ (D.piece true).dim = n+1 ∧ IsWhitney D

def exampleType : Prop :=
  ∃ (S : Manifold 2 .euclidean (Euclidean 2)) (T : Manifold 1 .euclidean (Euclidean 1))
    (c : ModelChart 2 .euclidean (Euclidean 2)) (d : ModelChart 1 .euclidean (Euclidean 1))
    (D : Stratification S (half 1) Bool) (E : Stratification T (half 0) Bool),
    Standard S c ∧ Standard T d ∧ Pieces D ∧ Pieces E ∧
    IsStratifiedMap D E cubic ∧ ¬ IsThomMap D E cubic ∧
    ∃ (r : (D.piece false).carrier → (E.piece false).carrier)
      (s : (D.piece true).carrier → (E.piece true).carrier)
      (a : (D.piece false).carrier) (b : ℕ → (D.piece true).carrier),
      (∀ x, (r x).val = cubic x.val) ∧ (∀ x, (s x).val = cubic x.val) ∧
      a.val = 0 ∧ (∀ i, 0 < (b i).val 0 ∧ (b i).val 0 = (b i).val 1) ∧
      Tendsto (fun i => (b i).val) atTop (𝓝 a.val) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v ∈ fiberPlane c (D.piece false) (E.piece false) r a ↔ v 0 = 0) ∧
      (∀ x : (D.piece true).carrier, x.val 0 = x.val 1 →
        fiberPlane c (D.piece true) (E.piece true) s x = slope) ∧
      PlaneLimit (fun i => fiberPlane c (D.piece true) (E.piece true) s (b i)) slope ∧
      ¬ fiberPlane c (D.piece false) (E.piece false) r a ≤ slope

end
end JointTopology.Surgery.C8_7
