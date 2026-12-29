import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactComposition

noncomputable section
open TopologicalSpace
namespace JointExpansions.AN19.Composition
open ProperCalculus CompactComposition
variable {n p q r : ℕ} {U : Opens (E n)}

def SymbolProduct (V : Opens (E n)) (m l : ℝ) (a b c : Sym n) : Prop :=
  (∀ N : ℕ, 1 ≤ N → IsSymbol V (m+l-N) (c - expansion a b N)) ∧
  a * b ∈ LeadingSymbol V (m+l) c ∧
  (ClassicalSymbol V m a → ClassicalSymbol V l b → ClassicalSymbol V (m+l) c)

def Expected.composition : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m l : ℝ} {K L : Kernel U},
    IsProperPsi m K → IsProperPsi l L →
    ∃ M : Kernel U, ProductKernel K L M ∧ IsProperPsi (m+l) M ∧
      (IsClassicalPsi m K → IsClassicalPsi l L → IsClassicalPsi (m+l) M) ∧
      ∀ (V : Opens (E n)) (a b : Sym n),
        HasLocalLeftSymbol V m K a → HasLocalLeftSymbol V l L b →
        ∃ c, HasLocalLeftSymbol V (m+l) M c ∧ SymbolProduct V m l a b c

abbrev MatrixSym (n p q : ℕ) := E n × E n → Matrix (Fin p) (Fin q) ℂ

def LocalMatrixSymbol (V : Opens (E n)) (m : ℝ) (K : MatrixKernel U p q)
    (a : MatrixSym n p q) : Prop :=
  ∀ i j, HasLocalLeftSymbol V m (K i j) (fun z => a z i j)

def MatrixProduct (K : MatrixKernel U p q) (L : MatrixKernel U q r)
    (M : MatrixKernel U p r) : Prop :=
  ∀ i j, ∃ A : Fin q → Kernel U, (∀ k, ProductKernel (K i k) (L k j) (A k)) ∧
    M i j = ∑ k, A k

def Expected.matrixComposition : Prop :=
  ∀ {n p q r : ℕ} {U : Opens (E n)} {m l : ℝ}
    {K : MatrixKernel U p q} {L : MatrixKernel U q r},
    EntrywiseKernel (IsProperPsi m) K → EntrywiseKernel (IsProperPsi l) L →
    ∃ M : MatrixKernel U p r, MatrixProduct K L M ∧ EntrywiseKernel (IsProperPsi (m+l)) M ∧
      (EntrywiseKernel (IsClassicalPsi m) K → EntrywiseKernel (IsClassicalPsi l) L →
        EntrywiseKernel (IsClassicalPsi (m+l)) M) ∧
      ∀ (V : Opens (E n)) (a : MatrixSym n p q) (b : MatrixSym n q r), V ≤ U →
        LocalMatrixSymbol V m K a → LocalMatrixSymbol V l L b →
        ∃ c : MatrixSym n p r, LocalMatrixSymbol V (m+l) M c ∧
          (∀ i j, ∀ N : ℕ, 1 ≤ N → IsSymbol V (m+l-N)
            ((fun z => c z i j) - ∑ k, expansion (fun z => a z i k) (fun z => b z k j) N)) ∧
          (∀ i j, (fun z => (a z * b z) i j) ∈ LeadingSymbol V (m+l) (fun z => c z i j)) ∧
          (EntrywiseSym (ClassicalSymbol V m) a → EntrywiseSym (ClassicalSymbol V l) b →
            EntrywiseSym (ClassicalSymbol V (m+l)) c)

end JointExpansions.AN19.Composition
