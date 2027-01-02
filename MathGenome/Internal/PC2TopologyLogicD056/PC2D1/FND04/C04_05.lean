import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SetTrees

universe u
namespace PC2D1.FND04.C04_05
open SetFamilies SetTrees
noncomputable section
variable {A : ZFSet.{u}} (B : Family A)

def codes : Tree B ≃ ↥(W B) := Equiv.ofBijective _ (encoding B)

def branches : Polynomial B ↥(W B) ≃ Polynomial B (Tree B) where
  toFun p := ⟨p.1, (codes B).symm ∘ p.2⟩
  invFun p := ⟨p.1, codes B ∘ p.2⟩
  left_inv := by rintro ⟨a,f⟩; simp [Function.comp_def]
  right_inv := by rintro ⟨a,f⟩; simp [Function.comp_def]

def sup : Constructor.{u} := fun B =>
  (branches B).trans ((graftEquiv B).trans (codes B))

theorem sup_grafts (p : Polynomial B (Tree B)) (t : Tree B) (h : Grafts B p t) :
    sup B ⟨p.1, encode B ∘ p.2⟩ = encode B t := by
  have eq : graft p = t := by
    have eb : p.2 = branch t h.1 := by
      funext b
      apply Subtype.ext
      funext w c
      exact propext (h.2 b w c).symm
    exact (congrArg (fun f => graft (B := B) ⟨p.1,f⟩) eb).trans (graft_branch t h.1)
  change codes B (graft (branches B ((branches B).symm p))) = codes B t
  rw [Equiv.apply_symm_apply, eq]

def Below := InvImage (Subtree B) (codes B).symm

theorem below_sup (p : Polynomial B ↥(W B)) (b : B p.1) :
    Below B (p.2 b) (sup B p) := by
  change Subtree B ((codes B).symm (p.2 b)) ((codes B).symm (codes B (graft (branches B p))))
  rw [Equiv.symm_apply_apply]
  exact ⟨p.1,rfl,b,fun w c => (join_tag (branches B p) b w c).symm⟩

theorem below_wf : WellFounded (Below B) :=
  InvImage.wf _ (subtree_wf B)

variable (d : TreeData sup.{u})

abbrev ruleType (x : W d.B) := (∀ y, Below d.B y x → ↥(d.D y)) → ↥(d.D x)

def rule : ∀ x, ruleType d x :=
  Equiv.piCongrLeft (ruleType d) (sup d.B)
    (fun p prev => d.step p (fun b => prev (p.2 b) (below_sup d.B p b)))

def treeRec : Term d.D := (below_wf d.B).fix (C := fun x => ↥(d.D x)) (rule d)

theorem tree_eq : Solves d (treeRec d) := by
  intro p
  unfold treeRec
  rw [WellFounded.fix_eq, rule, Equiv.piCongrLeft_apply_apply]

theorem tree_unique (v : Term d.D) (h : Solves d v) : v = treeRec d := by
  funext x
  induction x using (below_wf d.B).induction with
  | h x ih =>
    obtain ⟨p,rfl⟩ := (sup d.B).surjective x
    rw [h, tree_eq]
    apply congrArg (d.step p)
    funext b
    exact ih _ (below_sup d.B p b)

theorem initial : Initial sup B := by
  intro X k
  let c : TreeData sup := ⟨A,B,fun _ => X,fun p g => k ⟨p.1,g⟩⟩
  exact ⟨treeRec c, tree_eq c, tree_unique c⟩

def numeral (n : ℕ) : N.{u} :=
  ⟨ZFSet.mk (PSet.ofNat n), ⟨⟨n⟩, PSet.Equiv.rfl⟩⟩

theorem numeral_mem {m n : ℕ} (h : m < n) :
    (numeral.{u} m).val ∈ (numeral n).val := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    change (numeral m).val ∈ insert (numeral.{u} n).val (numeral n).val
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | h'
    · exact ZFSet.mem_insert _ _
    · exact ZFSet.mem_insert_of_mem _ (ih h')

theorem numeral_bijective : Function.Bijective numeral.{u} := by
  constructor
  · intro m n h
    rcases lt_trichotomy m n with l | e | l
    · have hm := numeral_mem.{u} l
      rw [h] at hm
      exact absurd hm (ZFSet.mem_irrefl _)
    · exact e
    · have hm := numeral_mem.{u} l
      rw [h] at hm
      exact absurd hm (ZFSet.mem_irrefl _)
  · rintro ⟨x,h⟩
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨⟨n⟩,hn⟩ := h
      exact ⟨n, Subtype.ext (ZFSet.sound hn).symm⟩

def finiteOrdinals : ℕ ≃ ↥N.{u} := Equiv.ofBijective _ numeral_bijective

variable (c : NatData.{u})

def natRec : Term c.D :=
  Equiv.piCongrLeft (fun x => ↥(c.D x)) finiteOrdinals
    (Nat.rec (motive := fun n => ↥(c.D (finiteOrdinals n))) c.base
      (fun n => c.step (finiteOrdinals n)))

theorem nat_eq : NatSolves c (natRec c) := by
  constructor
  · change natRec c (finiteOrdinals 0) = _
    rw [natRec, Equiv.piCongrLeft_apply_apply]
    rfl
  · intro x
    obtain ⟨n,rfl⟩ := finiteOrdinals.surjective x
    change natRec c (finiteOrdinals (n+1)) = _
    rw [natRec, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]

theorem nat_unique (v : Term c.D) (h : NatSolves c v) : v = natRec c := by
  funext x
  obtain ⟨n,rfl⟩ := finiteOrdinals.surjective x
  induction n with
  | zero => exact h.1.trans (nat_eq c).1.symm
  | succ n ih =>
    change v (succ (finiteOrdinals n)) = natRec c (succ (finiteOrdinals n))
    rw [h.2, (nat_eq c).2, ih]

theorem inductionLaws : Expected.inductionLaws.{u} := by
  refine ⟨sup, fun B => ⟨sup_grafts B, initial B⟩, treeRec, natRec,
    fun d => ⟨tree_eq d, tree_unique d⟩, fun c => ⟨nat_eq c, nat_unique c⟩, ?_⟩
  intro G H r
  exact ⟨fun _ => ⟨rfl,rfl,rfl⟩,fun _ => rfl⟩

end
end PC2D1.FND04.C04_05
