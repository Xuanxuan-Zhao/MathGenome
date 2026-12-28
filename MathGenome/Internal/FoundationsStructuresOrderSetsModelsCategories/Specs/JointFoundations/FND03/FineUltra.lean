import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.ElementaryMaps

open FirstOrder FirstOrder.Language Filter
universe i u v w
namespace Specs.JointFoundations.FND03

def extendProperFilter_type : Prop :=
  ∀ {I : Type i} (F : Filter I) [F.NeBot],
    ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ ∀ A : Set I, A ∈ F → A ∈ U

def diagonalElementary_type : Prop :=
  ∀ {I : Type i} [Nonempty I] (U : Ultrafilter I) (L : Language.{u,v})
    (M : Type w) [L.Structure M] [Nonempty M],
    ∃ e : M ↪ₑ[L] (U : Filter I).Product (fun _ => M),
      ∀ x : M, e x = (fun _ : I => x : (U : Filter I).Product (fun _ => M))

def fineUltraproduct_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) (M : Finset T → Type w)
    [∀ s, L.Structure (M s)] [∀ s, Nonempty (M s)]
    (_h : ∀ s : Finset T, ∀ φ ∈ s, M s ⊨ (φ : L.Sentence))
    (U : Ultrafilter (Finset T)) (_hu : (U : Filter (Finset T)) ≤ atTop),
    Nonempty ((U : Filter (Finset T)).Product M) ∧
    (U : Filter (Finset T)).Product M ⊨ T

def compactnessUltraproduct_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory), T.IsFinitelySatisfiable →
    ∃ (M : ∀ s : Finset T, Theory.ModelType.{u,v,max u v}
          ((s.map (Function.Embedding.subtype fun x => x ∈ T) : Finset L.Sentence) : L.Theory))
      (U : Ultrafilter (Finset T)), (U : Filter (Finset T)) ≤ atTop ∧
      ((U : Filter (Finset T)).Product (fun s => (M s).Carrier) ⊨ T) ∧ T.IsSatisfiable

end Specs.JointFoundations.FND03
