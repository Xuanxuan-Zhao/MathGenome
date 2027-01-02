import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SaturatedPoints
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Modal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ModalFO

namespace PC2D1.FND04.D04_07
open Cardinal JointFoundations.FND03 ModalFO Modal
universe u v

theorem extension : Expected.extension.{u} := SaturatedPoints.extension

private theorem conjunction {ι : Type} (S : Set Atom) (A : ι → Formula)
    (M : Model.{u}) (a : M.W) (h : ∀ i, (A i).over S ∧ M.Sat a (A i)) (N : Model.{v}) (d : Finset ι) :
    ∃ B : Formula, B.over S ∧
      M.Sat a B ∧ ∀ b : N.W, N.Sat b B → ∀ i ∈ d, N.Sat b (A i) := by
  classical
  induction d using Finset.induction_on with
  | empty => exact ⟨.top, by simp [Formula.over, Formula.atoms], by simp [Model.Sat]⟩
  | @insert i d _ ih =>
    obtain ⟨B,hB,ha,e⟩ := ih
    refine ⟨.conj (A i) B, ?_, ?_⟩
    · intro p hp
      rw [Formula.atoms, Finset.mem_union] at hp
      exact hp.elim ((h i).1 p) (hB p)
    refine ⟨?_, ?_⟩
    · rw [Model.Sat]
      exact ⟨(h i).2, ha⟩
    intro b hb
    rw [Model.Sat] at hb
    rw [Finset.forall_mem_insert]
    exact ⟨hb.1, e b hb.2⟩

private theorem forth {S U : Set Atom} (sub : S ⊆ U)
    (M : Model.{u}) (Y : Type v) [Nonempty Y] [(lang U).Structure Y]
    (sat : IsSaturated (lang U) Y (ℵ_ 1 : Cardinal.{0}))
    (x : M.W) (y : Y) (agree : Model.Agree S M (readModel U Y) x y)
    (a : M.W) (ha : M.R x a) :
    ∃ b : Y, (readModel U Y).R y b ∧ Model.Agree S M (readModel U Y) a b := by
  let N := readModel U Y
  let Test := {A : Formula // A.over S ∧ M.Sat a A}
  -- Include the edge in each request. Top supplies a request even without atoms.
  let φ : Test → (lang U).Formula Bool := fun i =>
    (edge U).formula₂ (.var false) (.var true) ⊓ st U true i.val
  have spec (i : Test) (b : Y) :
      (φ i).Realize (fun t => if t then b else y) ↔ N.R y b ∧ N.Sat b i.val := by
    unfold φ
    rw [FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_rel₂,
      truthStructure U Y Bool true _ i.val (fun p hp => sub (i.property.1 p hp))]
    rfl
  have fin (d : Finset Test) : ∃ b : Y, ∀ i ∈ d,
      (φ i).Realize (fun t => if t then b else y) := by
    obtain ⟨B,hB,htrue,e⟩ := conjunction S (fun i : Test => i.val)
      M a (fun i => i.property) N d
    have hd : B.dia.over S := by simpa [Formula.dia, Formula.over, Formula.atoms] using hB
    have hx : M.Sat x B.dia := (M.sat_dia x B).mpr
      ⟨a,ha,htrue⟩
    obtain ⟨b,hb,h⟩ := (N.sat_dia y B).mp ((agree _ hd).mp hx)
    exact ⟨b,fun i hi => (spec i b).mpr ⟨hb,e b h i hi⟩⟩
  obtain ⟨b,h⟩ := SaturatedPoints.realizeAtPoint U Y sat y Test φ fin
  have all (i : Test) := (spec i b).mp (h i)
  let topTest : Test := ⟨.top, by simp [Formula.over, Formula.atoms], by simp [Model.Sat]⟩
  refine ⟨b,(all topTest).1,?_⟩
  intro A hA
  refine ⟨fun ht => (all ⟨A,hA,ht⟩).2, ?_⟩
  intro ht
  by_contra hn
  let neg : Test := ⟨.neg A, by simpa [Formula.over, Formula.atoms] using hA,
    by simpa [Model.Sat] using hn⟩
  have hnB : N.Sat b (.neg A) := (all neg).2
  simp only [Model.Sat] at hnB
  exact hnB ht

theorem matching : Expected.matching.{u,v} := by
  intro S T U st su X Y nx ny I J sx sy x y h
  refine ⟨?_, forth su (readModel T X) Y sy x y h, ?_⟩
  · intro p hp
    simpa only [Model.Sat] using h (.atom p) (by simpa [Formula.over, Formula.atoms] using hp)
  intro b hb
  obtain ⟨a,ha,e⟩ := forth st (readModel U Y) X sx y x (fun A hA => (h A hA).symm) b hb
  exact ⟨a,ha,fun A hA => (e A hA).symm⟩

end PC2D1.FND04.D04_07
