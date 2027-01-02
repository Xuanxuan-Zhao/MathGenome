import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomTower
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

noncomputable section
namespace IndexGeometry.TOP05.JamesUnionSpec
open ThomTowerSpec P202Specs.Topology JointTopology.Homotopy
open scoped OnePoint

variable {X : Type} [TopologicalSpace X] {D : ℕ → Type} [∀ i, TopologicalSpace (D i)]

structure Union (f : ∀ i, C(D i,X)) where
  val : X
  mem : ∃ i, val ∈ Set.range (f i)

namespace Union
variable (f : ∀ i, C(D i,X))

def stage (i : ℕ) (a : D i) : Union f := ⟨f i a, i, a, rfl⟩

instance : TopologicalSpace (Union f) where
  IsOpen s := ∀ i, IsOpen (stage f i ⁻¹' s)
  isOpen_univ := fun _ => isOpen_univ
  isOpen_inter := fun _ _ h g i => (h i).inter (g i)
  isOpen_sUnion := by
    intro S h i
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion (fun s hs => h s hs i)

def incl (i : ℕ) : C(D i, Union f) :=
  ⟨stage f i, continuous_def.mpr fun _ h => h i⟩

def compare : C(Union f,X) :=
  ⟨val, continuous_def.mpr fun _ h i => h.preimage (f i).continuous⟩
end Union

variable {k : ℕ} {b : Target k}
abbrev JamesLimit (J : JamesMaps k b) := Union J.run

variable (p : C(G (k+1), Target k)) (J : JamesMaps k (p (base (k+1))))

def second (i : ℕ) : C(Pull p J i,Loops (k+1)) :=
  ⟨fun z => z.val.2, continuous_subtype_val.snd⟩

abbrev PullLimit := Union (second p J)

def Compatibility (j : PointedMap _ _ (base k) (base (k+1))) : Prop :=
  Union.compare J.run (Union.incl J.run 0 (Quot.mk _ (fun _ => ∞))) =
    Path.refl (p (base (k+1))) ∧
  (∃ e : Loops k ≃ₜ Pull p J 0, ∀ γ t,
    Union.compare (second p J) (Union.incl (second p J) 0 (e γ)) t = j.map (γ t)) ∧
  ∀ i, ∃ (a : C(James (Coord k) i, James (Coord k) (i+1)))
    (u : C(Pull p J i, Pull p J (i+1))),
    Topology.IsClosedEmbedding a ∧ Topology.IsClosedEmbedding u ∧
    (∀ x, a (Quot.mk _ x) = Quot.mk _ (Fin.cons ∞ x)) ∧
    (∀ x, Union.incl J.run (i+1) (a x) = Union.incl J.run i x) ∧
    (∀ z, (u z).val.1 = a z.val.1) ∧
    ∀ z, Union.incl (second p J) (i+1) (u z) = Union.incl (second p J) i z

def unionEquivalences : Prop :=
  jamesLayer → stages → cells → loopLifts → pullbackTower →
  ∀ k : ℕ, 1 ≤ k → ∀ (j : PointedMap _ _ (base k) (base (k+1)))
    (p : C(G (k+1), Target k)), C1_5.Spec.IsSerreFibration p →
    Topology.IsEmbedding j.map → Set.range j.map = {z | p z = p (base (k+1))} →
    ∀ J : JamesMaps k (p (base (k+1))),
      Compatibility p J j ∧
      IsWeakHomotopyEquivalence (Union.compare J.run) ∧
      IsWeakHomotopyEquivalence (Union.compare (second p J))

end IndexGeometry.TOP05.JamesUnionSpec
