import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09a3
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChangeBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchLimit

open JointFoundations.FND02
open PC2D1.FND06.ExtenderTruth
universe u
namespace PC2D1.FND06.Iteration
noncomputable section
namespace Interface
abbrev FiniteTree := @Iteration.FiniteTree.{u}
abbrev OmegaTree := Iteration.OmegaTree.{u}
abbrev Nice := @Tree.Nice.{u}
abbrev Marked := @Tree.Marked.{u}
abbrev Branch := @Iteration.Branch.{u}
end Interface

open PC2D1.FND06.PreExtender PC2D1.FND06.ChangeBase in
/-- Build the uncollapsed successor directly, with no completeness
assumption on the transferred pre-extender. -/
def successor {S P : Stage.{u}} (B : Base S.X P.X)
    (s : B.r = S.r) (q : B.s = P.r) (h : Agree B)
    (E : Extender (supplier B)) (H : Fragment B) (rank : Rep B → Ordinal.{u}) :
    Σ T, Active S P T :=
  let F := (ChangeBase.transfer h E.toShort).choose
  let c := fun x => (ExtenderTruth.constant H x).choose
  let T : Stage.{u} := ⟨Ult F rank, ⟨name F rank (c B.cut,⟨B.κ,B.lt⟩)⟩, edge F rank⟩
  ⟨T, B, s, q, h, E, F, (ChangeBase.transfer h E.toShort).choose_spec.1,
    H, rank, Equiv.refl _, fun _ _ => Iff.rfl, c,
    fun x => (ExtenderTruth.constant H x).choose_spec⟩

theorem elementary : Expected.elementary.{u} := by
  intro n k S P T a
  cases a with
  | pad M => exact fun _ _ => Iff.rfl
  | use h A =>
    obtain ⟨c,j,hc,hj,he,_⟩ := (laws A.fragment A.F A.rank).embedding
    have eq : A.map = A.repr ∘ j := by
      funext x
      change A.repr _ = A.repr (j x)
      apply congrArg A.repr
      rw [hj x ⟨A.B.κ,A.B.lt⟩]
      apply (same A.fragment A.F A.rank _ _).mpr
      apply (eqIff A.fragment A.F _ _).mpr
      exact (bigTrue A.F).mono fun w _ =>
        (A.constant x _).trans (hc x _).symm
    change SetTheory.elementary _ _ A.map
    rw [eq, ← A.parent]
    intro l p s
    exact (he p s).trans (A.iso p (j ∘ s))

theorem Tree.Link.elem {D} {t : Tree.{u} D} {i j f} (l : t.Link i j f) :
    SetTheory.elementary (t.M i).r (t.M j).r f := by
  cases l with
  | step n h => exact elementary (t.step n h)

/-- Finite composites are indexed by actual paths, including the
empty path. This applies also to finite diagrams. -/
inductive Tree.Path {D} (t : Tree.{u} D) (i : ℕ) :
    ∀ j, ((t.M i).X → (t.M j).X) → Prop
  | refl : Path t i i id
  | next {j k f g} : Path t i j f → t.Link j k g → Path t i k (g ∘ f)

theorem Tree.Path.elem {D} {t : Tree.{u} D} {i j f} (a : t.Path i j f) :
    SetTheory.elementary (t.M i).r (t.M j).r f := by
  induction a with
  | refl => exact fun _ _ => Iff.rfl
  | @next j k g l _ e ih =>
    intro n q s
    exact (ih q s).trans (e.elem q (g ∘ s))

namespace Branch
variable {t : OmegaTree.{u}} (p : Branch t)

theorem move_self (i : ℕ) : p.move (le_refl i) = id := by
  simp [move]

theorem move_next {i j : ℕ} (h : i ≤ j) :
    p.move (Nat.le_succ_of_le h) = p.f j ∘ p.move h := by
  unfold move
  rw [Nat.leRec_succ _ _ h]

theorem move_comp {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (x : (p.stage i).X) :
    p.move g (p.move h x) = p.move (h.trans g) x := by
  induction g with
  | refl => rw [move_self]; rfl
  | @step k g ih =>
    rw [move_next p g, move_next p (h.trans g)]
    exact congrArg (p.f k) ih

theorem move_elem {i j : ℕ} (h : i ≤ j) :
    SetTheory.elementary (p.stage i).r (p.stage j).r (p.move h) := by
  induction h with
  | refl =>
    rw [move_self]
    exact fun _ _ => Iff.rfl
  | @step j h ih =>
    rw [move_next p h]
    intro n q s
    exact (ih q s).trans ((p.link j).elem q (p.move h ∘ s))

def chain : BranchLimit.Chain.{u} where
  M i := (p.stage i).X
  inhabitedStage i := (p.stage i).ne
  E i := (p.stage i).r
  j h := p.move h
  refl i x := congrFun (p.move_self i) x
  comp h g x := p.move_comp h g x
  elem h := p.move_elem h

end Branch

theorem follow : Expected.follow.{u} := by
  intro t p
  refine ⟨p.chain, fun _ => Equiv.refl _, fun _ _ _ => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · intro i j h x
    rfl
  · exact fun i => p.chain.elementary i
  · intro i j h x
    exact p.chain.move h x
  · exact BranchLimit.obstruction p.chain

end
end PC2D1.FND06.Iteration
