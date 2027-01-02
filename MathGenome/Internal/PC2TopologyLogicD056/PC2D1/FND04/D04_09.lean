import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BisimPullback
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ModalInvariant

namespace PC2D1.FND04.D04_09
open Modal ModalFO BisimPullback
universe u

private theorem conjOver {S : Set Atom} {A B : Formula} (a : A.over S) (b : B.over S) :
    (A.conj B).over S := by
  intro p hp
  rw [Formula.atoms, Finset.mem_union] at hp
  exact hp.elim (a p) (b p)

-- A theory closed under finite conjunctions can be tested one formula at a time.
private theorem realizeWith (Γ : Set Formula) (D : Formula) (ht : Formula.top ∈ Γ)
    (hc : ∀ A ∈ Γ, ∀ B ∈ Γ, Formula.conj A B ∈ Γ)
    (test : ∀ A ∈ Γ, ∃ (M : Model.{u}) (x : M.W), M.Sat x D ∧ M.Sat x A) :
    ∃ (M : Model.{u}) (x : M.W), M.Sat x D ∧ ∀ A ∈ Γ, M.Sat x A := by
  have sat : jointlySatisfiable (selectedFrames.{u} ∅) (insert D Γ) := by
    apply (modalCompactness _ _).mpr
    intro s hs
    have pack : ∃ B ∈ Γ, ∀ (M : Model.{u}) (x : M.W), M.Sat x D → M.Sat x B →
        ∀ A ∈ s, M.Sat x A := by
      induction s using Finset.induction_on with
      | empty => exact ⟨_, ht, by simp⟩
      | @insert A s _ ih =>
        obtain ⟨B, hb, h⟩ := ih (fun _ ha => hs (Finset.mem_insert_of_mem ha))
        rcases Set.mem_insert_iff.mp (hs (Finset.mem_insert_self A s)) with rfl | ha
        · refine ⟨_, hb, ?_⟩
          intro M x d b
          rw [Finset.forall_mem_insert]
          exact ⟨d, h M x d b⟩
        · refine ⟨_, hc A ha B hb, ?_⟩
          intro M x d ab
          rw [Model.Sat] at ab
          rw [Finset.forall_mem_insert]
          exact ⟨ab.1, h M x d ab.2⟩
    obtain ⟨B, hb, h⟩ := pack
    obtain ⟨M, x, d, b⟩ := test B hb
    exact ⟨M, fun _ e => False.elim e, x, h M x d b⟩
  obtain ⟨M, _, x, h⟩ := sat
  exact ⟨M, x, h D (Set.mem_insert _ _), fun A ha => h A (Set.mem_insert_of_mem _ ha)⟩

open Cardinal JointFoundations.FND03

private theorem extendPoint (M : Model.{u}) (x : M.W) :
    ∃ (X : Type u) (_ : (lang Set.univ).Structure X) (_ : Nonempty X) (a : X),
      IsSaturated (lang Set.univ) X (ℵ_ 1 : Cardinal.{0}) ∧
      ∀ A, (readModel Set.univ X).Sat a A ↔ M.Sat x A := by
  let inst := interpret Set.univ M
  obtain ⟨X, I, ne, ⟨f⟩, sat⟩ := D04_07.extension Set.univ M.W
  refine ⟨X, I, ne, f x, sat, ?_⟩
  intro A
  have ha : A.over Set.univ := fun _ _ => Set.mem_univ _
  exact (truthStructure Set.univ X Unit () (fun _ => f x) A ha).symm.trans
    ((f.map_formula (st Set.univ () A) (fun _ => x)).trans
      (truth Set.univ M Unit () (fun _ => x) A ha))

private theorem transfer {A B : Formula}
    (valid : ∀ F : Frame.{u}, F.Valid (.imp A B))
    (M N : Model.{u}) (x : M.W) (y : N.W)
    (eqv : Model.Agree ((↑A.atoms : Set Atom) ∩ ↑B.atoms) M N x y)
    (ha : M.Sat x A) : N.Sat y B := by
  obtain ⟨X, iX, nX, a, sx, ex⟩ := extendPoint M x
  obtain ⟨Y, iY, nY, b, sy, ey⟩ := extendPoint N y
  let S : Set Atom := ↑A.atoms
  let T : Set Atom := ↑B.atoms
  let L := readModel Set.univ X
  let R := readModel Set.univ Y
  let Z := Model.Agree (S ∩ T) L R
  have z : Z a b := fun C hc => (ex C).trans ((eqv C hc).trans (ey C).symm)
  have bis : Model.Bisimulation (S ∩ T) L R Z :=
    D04_07.matching _ Set.univ Set.univ (Set.subset_univ _) (Set.subset_univ _) X Y sx sy
  have ne : ∃ x y, Z x y := ⟨a,b,z⟩
  let P := pairModel S T L R Z ne
  let w : P.W := ⟨(a,b),z⟩
  have left := leftGraph S T L R Z ne bis
  have right := rightGraph S T L R Z ne bis
  have pa : P.Sat w A :=
    (Model.Bisimulation.agree left (x := w) (y := a) rfl A (fun _ h => h)).mpr
      ((ex A).mpr ha)
  have step : P.Sat w A → P.Sat w B := valid P.toFrame P.val w
  exact (ey B).mp ((Model.Bisimulation.agree right (x := w) (y := b) rfl B
    (fun _ h => h)).mp (step pa))

theorem interpolation : Expected.interpolation.{u} := by
  intro A B valid
  let S : Set Atom := (↑A.atoms : Set Atom) ∩ ↑B.atoms
  let C : Set Formula := {I | I.over S ∧ ∀ F : Frame.{u}, F.Valid (.imp A I)}
  have top : Formula.top.over S := by simp [Formula.over, Formula.atoms]
  by_contra no
  -- Realize all shared consequences of A together with the failure of B.
  have counter : ∀ I ∈ C, ∃ (N : Model.{u}) (y : N.W), N.Sat y B.neg ∧ N.Sat y I := by
    intro I hi
    by_contra bad
    apply no
    refine ⟨I, hi.1, hi.2, ?_⟩
    intro F V w
    rw [Model.Sat]
    intro i
    by_contra nb
    exact bad ⟨⟨F,V⟩, w, nb, i⟩
  have ct : Formula.top ∈ C := ⟨top, fun _ _ _ => by simp [Model.Sat]⟩
  have cc : ∀ I ∈ C, ∀ J ∈ C, Formula.conj I J ∈ C := by
    intro I hi J hj
    refine ⟨conjOver hi.1 hj.1, ?_⟩
    intro F V w
    simp only [Model.Sat]
    intro a
    exact ⟨hi.2 F V w a, hj.2 F V w a⟩
  obtain ⟨N, y, nb, hy⟩ := realizeWith C B.neg ct cc counter
  -- A finite obstruction would give a shared consequence false at y.
  let Γ : Set Formula := {I | I.over S ∧ N.Sat y I}
  have test : ∀ I ∈ Γ, ∃ (M : Model.{u}) (x : M.W), M.Sat x A ∧ M.Sat x I := by
    intro I hi
    by_contra bad
    have hn : I.neg ∈ C := by
      refine ⟨hi.1, ?_⟩
      intro F V w
      simp only [Model.Sat]
      exact fun a i => bad ⟨⟨F,V⟩, w, a, i⟩
    exact hy _ hn hi.2
  have gt : Formula.top ∈ Γ := ⟨top, by simp [Model.Sat]⟩
  have gc : ∀ I ∈ Γ, ∀ J ∈ Γ, Formula.conj I J ∈ Γ := by
    intro I hi J hj
    exact ⟨conjOver hi.1 hj.1, by rw [Model.Sat]; exact ⟨hi.2, hj.2⟩⟩
  obtain ⟨M, x, a, hx⟩ := realizeWith Γ A gt gc test
  have eqv : Model.Agree S M N x y := by
    intro I hi
    refine ⟨?_, fun i => hx I ⟨hi,i⟩⟩
    intro i
    by_contra ni
    exact hx I.neg ⟨hi,ni⟩ i
  exact nb (transfer valid M N x y eqv a)

end PC2D1.FND04.D04_09
