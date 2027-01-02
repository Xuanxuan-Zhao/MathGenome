import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TwoSort

namespace PC2D1.FND04.TwoSort.Interface

def Tm := @PC2D1.FND04.TwoSort.Tm
def Formula := @PC2D1.FND04.TwoSort.Formula
def Sentence := @PC2D1.FND04.TwoSort.Sentence
def Theory := @PC2D1.FND04.TwoSort.Theory
def one := @PC2D1.FND04.TwoSort.one
def Formula_conj := @PC2D1.FND04.TwoSort.Formula.conj
def Formula_disj := @PC2D1.FND04.TwoSort.Formula.disj
def Formula_iff := @PC2D1.FND04.TwoSort.Formula.iff
def Formula_ex := @PC2D1.FND04.TwoSort.Formula.ex
def Formula_exSet := @PC2D1.FND04.TwoSort.Formula.exSet
def Formula_fv := @PC2D1.FND04.TwoSort.Formula.fv
def Formula_fs := @PC2D1.FND04.TwoSort.Formula.fs
def Formula_binder := @PC2D1.FND04.TwoSort.Formula.binder
def Formula_subst := @PC2D1.FND04.TwoSort.Formula.subst
def Formula_inst := @PC2D1.FND04.TwoSort.Formula.inst
def Formula_instSet := @PC2D1.FND04.TwoSort.Formula.instSet
def Formula_IsArithmetic := @PC2D1.FND04.TwoSort.Formula.IsArithmetic
def Delta0 := @PC2D1.FND04.TwoSort.Delta0
def Sigma1 := @PC2D1.FND04.TwoSort.Sigma1
def Formula_alphaCode := @PC2D1.FND04.TwoSort.Formula.alphaCode
def Formula_Alpha := @PC2D1.FND04.TwoSort.Formula.Alpha
def close := @PC2D1.FND04.TwoSort.close
def ofArithmetic := @PC2D1.FND04.TwoSort.ofArithmetic
def Q := @PC2D1.FND04.TwoSort.Q
def ACA := @PC2D1.FND04.TwoSort.ACA
def le := @PC2D1.FND04.TwoSort.le
def lt := @PC2D1.FND04.TwoSort.lt
def comparison := @PC2D1.FND04.TwoSort.comparison
def boundedAll := @PC2D1.FND04.TwoSort.boundedAll
def boundedEx := @PC2D1.FND04.TwoSort.boundedEx
def extensionality := @PC2D1.FND04.TwoSort.extensionality
def setInduction := @PC2D1.FND04.TwoSort.setInduction
def comprehension := @PC2D1.FND04.TwoSort.comprehension
def fill := @PC2D1.FND04.TwoSort.fill
def HilbertTree := @PC2D1.FND04.TwoSort.HilbertTree
def Derives := @PC2D1.FND04.TwoSort.Derives
def Proves := @PC2D1.FND04.TwoSort.Proves
def Formula_Realize := @PC2D1.FND04.TwoSort.Formula.Realize
def Valid := @PC2D1.FND04.TwoSort.Valid
def Models := @PC2D1.FND04.TwoSort.Models

end PC2D1.FND04.TwoSort.Interface

namespace PC2D1.FND04.TwoSort

theorem Formula.binder_fresh (x : Nat) (used : Finset Nat) :
    binder x used ∉ used := by
  unfold binder
  split
  · intro h
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
  · assumption

theorem ofArithmetic_isArithmetic (a : Arithmetic.Fm []) :
    (ofArithmetic a).IsArithmetic := by
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp [ofArithmetic, Formula.IsArithmetic, *]

theorem boundedAll_ofArithmetic (strict : Bool) (x : Nat) (t : Tm) (a : Arithmetic.Fm []) :
    ofArithmetic (Arithmetic.boundedAll strict x t a) =
      boundedAll strict x t (ofArithmetic a) := rfl

theorem boundedEx_ofArithmetic (strict : Bool) (x : Nat) (t : Tm) (a : Arithmetic.Fm []) :
    ofArithmetic (Arithmetic.boundedEx strict x t a) =
      boundedEx strict x t (ofArithmetic a) := rfl

theorem comprehension_mem_ACA (x u : Nat) (a : Formula)
    (ha : a.IsArithmetic) (hu : u ∉ a.fs) : comprehension x u a ∈ ACA :=
  Or.inr ⟨x, u, a, ha, hu, rfl⟩

variable {M : Type*} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S]

theorem realize_ofArithmetic (a : Arithmetic.Fm []) (ρ : Nat → M) (η : Nat → S) :
    (ofArithmetic a).Realize S ρ η ↔ a.toFOL.Realize ρ := by
  induction a generalizing ρ with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp [ofArithmetic, Formula.Realize, HilbertSyntax.Formula.toFOL,
      FOL.Formula.neg, FOL.Formula.Realize, *]

theorem realize_setEq (u v : Nat) (ρ : Nat → M) (η : Nat → S) :
    (Formula.setEq u v).Realize S ρ η ↔ ∀ m : M, m ∈ (η u).val ↔ m ∈ (η v).val := by
  rw [Formula.Realize, Subtype.ext_iff, Set.ext_iff]

end PC2D1.FND04.TwoSort
