import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesPositive
import Mathlib.Combinatorics.Enumerative.Composition

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.JamesCellDisksSpec
set_option backward.isDefEq.respectTransparency false

abbrev Disk (d : ℕ) := Metric.closedBall (0 : Fin d → ℝ) 1

def edge (d : ℕ) : Set (Disk d) := {x | ‖x.val‖ = 1}

def corner (d : ℕ) [NeZero d] : edge d :=
  ⟨⟨1, by simp [Metric.mem_closedBall]⟩, show ‖(1 : Fin d → ℝ)‖ = 1 by simp⟩

abbrev Rim (d : ℕ) [NeZero d] := based (edge d) (corner d)

def collapse (d : ℕ) : Setoid (Disk d) where
  r x y := x = y ∨ x ∈ edge d ∧ y ∈ edge d
  iseqv := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro x y (rfl|h)
      · exact .inl rfl
      · exact .inr h.symm
    · rintro x y z (rfl|h) h'
      · exact h'
      · rcases h' with rfl|h'
        · exact .inr h
        · exact .inr ⟨h.1,h'.2⟩

abbrev BallSphere (d : ℕ) [NeZero d] :=
  based (Quotient (collapse d)) (Quotient.mk _ (corner d).val)

def diskMap (d : ℕ) [NeZero d] : C(Disk d, BallSphere d) :=
  ⟨Quotient.mk (collapse d), continuous_quotient_mk'⟩

abbrev CellIndex (n d : ℕ) := {c : Composition n // c.length + d = 2*n}

def Sheets {d : ℕ} [NeZero d] (m : ℕ) (f : BasedMap (Rim (d+1)) (BallSphere d)) : Prop :=
  ∃ U : Fin m → Set (Rim (d+1)),
    (∀ i, IsOpen (U i)) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    (⋃ i, U i) = {x | f x ≠ (BallSphere d).point} ∧
    (∀ i, ∃ e : U i ≃ₜ {y : BallSphere d // y ≠ (BallSphere d).point},
      ∀ x, (e x).val = f x.val) ∧
    ∀ i j, ∃ e : Rim (d+1) ≃ₜ Rim (d+1),
      ContinuousMap.Homotopic (ContinuousMap.id _) ⟨e,e.continuous⟩ ∧
      e '' U i = U j ∧ ∀ x ∈ U i, f (e x) = f x

def Split (x y : List ℕ) (a : ℕ) : Prop :=
  ∃ u v b l r, 0 < l ∧ 0 < r ∧ b = l+r ∧
    x = u ++ b :: v ∧ y = u ++ l :: r :: v ∧ a = Nat.choose b l

abbrev stage {Q : BasedSpace.{0}} (X : Set Q) (h : Q.point ∈ X) :=
  based X ⟨Q.point,h⟩

structure Diagram (n : ℕ) (Q : BasedSpace.{0}) where
  X : ℕ → Set Q
  pt : ∀ k, Q.point ∈ X k
  closed : ∀ k, IsClosed (X k)
  mono : Monotone X
  start : X 0 = {Q.point}
  finish : ∀ k, 2*n-1 ≤ k → X k = Set.univ
  cg : ∀ k, IsCGWH (stage (X k) (pt k))
  rimCG : ∀ k, IsCGWH (Rim (k+1))
  sphereCG : ∀ k, IsCGWH (BallSphere (k+1))
  cell : ∀ k, CellIndex n (k+1) → C(Disk (k+1), X (k+1))
  a : ∀ k, CellIndex n (k+1) → BasedMap (Rim (k+1)) (stage (X k) (pt k))
  attach : ∀ k j (x : edge (k+1)), (cell k j x.val).val = (a k j x).val
  interiors : ∀ k, Set.BijOn
    (fun z : CellIndex n (k+1) × Disk (k+1) => (cell k z.1 z.2).val)
    {z | z.2 ∉ edge (k+1)} (X (k+1) \ X k)
  p : ∀ k, CellIndex n (k+1) → BasedMap (stage (X (k+1)) (pt (k+1))) (BallSphere (k+1))
  old : ∀ k j (x : X (k+1)), x.val ∈ X k → p k j x = (BallSphere (k+1)).point
  other : ∀ k i j, i ≠ j → ∀ x, p k i (cell k j x) = (BallSphere (k+1)).point
  own : ∀ k j x, p k j (cell k j x) = diskMap (k+1) x
  incidence : ∀ k i j, ∃ m, Sheets m ((p k i).comp (a (k+1) j)) ∧
    (∀ b, Split j.val.blocks i.val.blocks b → m = b) ∧
    (m ≠ 0 → Split j.val.blocks i.val.blocks m)

abbrev Cut (n : ℕ) := {A : Finset (Fin n) // A.Nonempty ∧ Aᶜ.Nonempty}

variable {n : ℕ} {i j : Fin n}
def Nested (g : Cut n → ℝ) : Prop :=
  ∀ A B, 0 < g A → 0 < g B → A.val ⊆ B.val ∨ B.val ⊆ A.val
def chamber (n : ℕ) := {g : Cut n → ℝ | (∀ A, 0 ≤ g A) ∧ Nested g ∧ ‖g‖ ≤ 1}
def Same (g : chamber n) (i j : Fin n) :=
  ∀ A : Cut n, g.val A = 1 → (i ∈ A.val ↔ j ∈ A.val)
def cuts (s : Equiv.Perm (Fin n)) : Equiv.Perm (Cut n) :=
  s.finsetCongr.subtypeEquiv (by
    intro A
    simp only [Equiv.finsetCongr_apply,Finset.Nonempty,Finset.mem_compl,
      Finset.mem_map_equiv]
    exact and_congr (s.symm.exists_congr_right).symm (s.symm.exists_congr_right).symm)

lemma cuts_mem (s : Equiv.Perm (Fin n)) (A : Cut n) (i : Fin n) :
    s i ∈ (cuts s A).val ↔ i ∈ A.val :=
  Finset.mem_map' s.toEmbedding
def reindex (s : Equiv.Perm (Fin n)) (g : chamber n) : chamber n := by
  refine ⟨g.val ∘ cuts s,fun A => g.property.1 _,?_,?_⟩
  · intro A B u v
    rcases g.property.2.1 (cuts s A) (cuts s B) u v with h|h
    · exact Or.inl fun i hi => (cuts_mem s B i).mp (h ((cuts_mem s A i).mpr hi))
    · exact Or.inr fun i hi => (cuts_mem s A i).mp (h ((cuts_mem s B i).mpr hi))
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun A =>
      (norm_le_pi_norm g.val (cuts s A)).trans g.property.2.2

def Shuffle (g : chamber n) (s : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, Same (reindex s g) i j → (s i < s j ↔ i < j)

abbrev Label (n : ℕ) := Fin n → Spaces.sphere 1

structure Chart (n : ℕ) (Q : BasedSpace.{0}) where
  chart : C(chamber n × Label n, Q)
  quotient : Topology.IsQuotientMap chart
  chart_base : ∀ g x, chart (g,x) = Q.point ↔ ∃ i, x i = (Spaces.sphere 1).point
  chart_eq : ∀ g h x y, (∀ i, x i ≠ (Spaces.sphere 1).point) →
    (chart (g,x) = chart (h,y) ↔ ∃ s, h = reindex s g ∧ y = x ∘ s ∧ Shuffle g s)

def result : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Q : BasedSpace.{0}, CompactSpace Q → T2Space Q →
    Chart n Q → Nonempty (Diagram n Q)

end IndexGeometry.TOP05.JamesCellDisksSpec
