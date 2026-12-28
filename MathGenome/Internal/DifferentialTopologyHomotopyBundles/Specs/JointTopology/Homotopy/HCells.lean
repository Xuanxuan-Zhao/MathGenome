import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CWTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCGMaps

noncomputable section
open P202.Cellular Set Topology
universe u
namespace JointTopology.Homotopy.HCells
open HCG
variable {ι : Type} [Fintype ι]

abbrev Chart := ∀ n : ℕ, Disk n ≃ₜ (Fin n → unitInterval)

def Good (q : Chart) : Prop :=
  ∀ n x, (∀ i, 0 < (q n x i : ℝ) ∧ (q n x i : ℝ) < 1) ↔ ‖x.val‖ < 1

def Blocks (q : Chart) (d : ι → ℕ) (n : ℕ)
    (e : (Σ i, Fin (d i)) ≃ Fin n) (h : Disk n ≃ₜ (∀ i, Disk (d i))) : Prop :=
  (∀ x i j, q (d i) (h x i) j = q n x (e ⟨i,j⟩)) ∧
  (∀ x, ‖x.val‖ = 1 ↔ ∃ i, ‖(h x i).val‖ = 1)

def Spec.disks : Prop :=
  ∃ q : Chart, Good q ∧ ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (n : ℕ)
    (e : (Σ i, Fin (d i)) ≃ Fin n), ∃ h, Blocks q d n e h

variable (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, CWStructure (X i)]

abbrev Tuple := ∀ i, Σ n, Cell (X i) n
abbrev Box := K (∀ i, X i)
abbrev dim (c : Tuple X) (i : ι) := (c i).1
abbrev Layer (n : ℕ) := {c : Tuple X // ∑ i, dim X c i = n}

def Spec.product : Prop :=
  ∀ {ι : Type} [Fintype ι] (X : ι → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, CWStructure (X i)] (q : Chart), Good q →
    ∀ (order : ∀ n (c : Layer X n), (Σ i, Fin (dim X c.val i)) ≃ Fin n),
    ∃ (_ : CWStructure (Box X)) (a : ∀ n, Layer X n ≃ Cell (Box X) n),
      (∀ n c, ∃ h, Blocks q (dim X c.val) n (order n c) h ∧
        ∀ z i, forgetK (characteristic (Box X) n (a n c) z) i =
          characteristic (X i) _ (c.val i).2 (h z i)) ∧
      (∀ n c x, x ∈ openCell (Box X) n (a n c) ↔
        ∀ i, forgetK x i ∈ openCell (X i) _ (c.val i).2) ∧
      ∀ A : ∀ i, Subcomplex (X i), ∃ B D : Subcomplex (Box X),
        (∀ x, x ∈ B.carrier ↔ ∃ i, forgetK x i ∈ (A i).carrier) ∧
        (∀ x, x ∈ D.carrier ↔ ∀ i, forgetK x i ∈ (A i).carrier) ∧
        ((∀ i, (A i).IsFinite) → D.IsFinite)

def Spec.ordering : Prop :=
  ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (n : ℕ), ∑ i, d i = n →
    Nonempty ((Σ i, Fin (d i)) ≃ Fin n)

def Spec.prism : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X],
    ∃ _ : CWStructure (Interval × X),
      (∀ k : ℤ, skeleton (Interval × X) k =
        ({0,1} ×ˢ skeleton X k) ∪ (univ ×ˢ skeleton X (k-1))) ∧
      ∀ (A : Subcomplex X) (S : Set Interval), S ⊆ {0,1} →
        ∃ B : Subcomplex (Interval × X), B.carrier =
          {p | p.1 ∈ S ∨ p.2 ∈ A.carrier}
end JointTopology.Homotopy.HCells
