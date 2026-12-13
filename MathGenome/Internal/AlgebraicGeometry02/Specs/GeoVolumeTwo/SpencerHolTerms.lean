import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopAnalytic

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace GeoVolumeTwo.SpencerHolTerms
open AnalyticD
set_option backward.isDefEq.respectTransparency false

variable {T : TopCat.{0}} (O : Functions T)


abbrev R (U : Opens T) := Sec O.F U
abbrev P (U : Opens T) := Operator O U
abbrev S (M : DModule O) (U : Opens T) := Sec M.F U
abbrev ev {U : Opens T} (A : P O U) (f : R O U) :=
  A ⟨U,show U ≤ U from le_rfl⟩ f
abbrev rst (M : DModule O) {U V : Opens T} (h : V ≤ U) (s : S O M U) :=
  restrict M.F h s

def Frame {U : Opens T} {n : ℕ} (b : Fin n → P O U) : Prop :=
  (∀ i, VectorField (b i)) ∧ (∀ i j, Commute (b i) (b j)) ∧
  ∀ V (h : V ≤ U) (A : P O V), VectorField A →
    ∃! f : Fin n → R O V, A = ∑ i, times O (f i) * cut h (b i)

def Covered (n : ℕ) : Prop :=
  ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∃ b : Fin n → P O U, Frame O b

structure Closed : Prop where
  add : ∀ {U} (A B : P O U), DifferentialOperator A → DifferentialOperator B →
    DifferentialOperator (A+B)
  comp : ∀ {U} (A B : P O U), DifferentialOperator A → DifferentialOperator B →
    DifferentialOperator (A*B)
  res : ∀ {U V} (h : V ≤ U) (A : P O U), DifferentialOperator A →
    DifferentialOperator (cut h A)
  fn : ∀ {U} (f : R O U), DifferentialOperator (times O f)
  field : ∀ {U} (A : P O U), VectorField A → DifferentialOperator A

def brackets (term : ℕ → DModule O)
    (w : ∀ {U : Opens T} {q : ℕ}, (Fin q → P O U) → S O (term q) U) {U : Opens T} : ∀ {q : ℕ}, (Fin (q+1) → P O U) → S O (term q) U
  | 0, _ => 0
  | q+1, v => ∑ i : Fin (q+2), ∑ j : Fin (q+1),
      if i < i.succAbove j then
        (-1 : ℤ)^(i.val + (i.succAbove j).val) •
          w (Fin.cons (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
            (v ∘ i.succAbove ∘ j.succAbove))
      else 0

open Classical in
def Statement : Prop :=
  ∀ {T : TopCat.{0}} (O : Functions T) (n : ℕ), Closed O → Covered O n →
  ∃ (term : ℕ → DModule O)
    (w : ∀ {U : Opens T} {q : ℕ}, (Fin q → P O U) → S O (term q) U)
    (d : ∀ (q : ℕ) (U : Opens T), S O (term (q+1)) U →+ S O (term q) U)
    (aug : ∀ U, S O (term 0) U →+ R O U),
  (∀ {U V : Opens T} (h : V ≤ U) {q : ℕ} (v : Fin q → P O U),
    (∀ i, VectorField (v i)) → rst O (term q) h (w v) = w (fun i => cut h (v i))) ∧
  (∀ {U : Opens T} {q : ℕ} (v : Fin q → P O U),
    (∀ i, VectorField (v i)) → ∀ i j, i ≠ j → v i = v j → w v = 0) ∧
  (∀ {U : Opens T} {q : ℕ} (v : Fin q → P O U),
    (∀ i, VectorField (v i)) → ∀ i A, VectorField A →
    w (Function.update v i (v i + A)) = w v + w (Function.update v i A)) ∧
  (∀ {U : Opens T} {q : ℕ} (v : Fin q → P O U),
    (∀ i, VectorField (v i)) → ∀ i (f : R O U),
    w (Function.update v i (times O f * v i)) = (term q).act (times O f) (w v)) ∧
  (∀ {U : Opens T} {q : ℕ} (v : Fin (q+1) → P O U),
    (∀ i, VectorField (v i)) → d q U (w v) =
      (∑ i, (-1 : ℤ)^i.val • (term q).act (v i) (w (v ∘ i.succAbove))) +
        brackets O term w v) ∧
  (∀ q U (A : P O U), DifferentialOperator A → ∀ s,
    d q U ((term (q+1)).act A s) = (term q).act A (d q U s)) ∧
  (∀ q U V (h : V ≤ U) s,
    rst O (term q) h (d q U s) = d q V (rst O (term (q+1)) h s)) ∧
  (∀ U (A : P O U), DifferentialOperator A →
    aug U ((term 0).act A (w Fin.elim0)) = ev O A (O.one U)) ∧
  (∀ U (A : P O U), DifferentialOperator A → ∀ s,
    aug U ((term 0).act A s) = ev O A (aug U s)) ∧
  (∀ U V (h : V ≤ U) s,
    restrict O.F h (aug U s) = aug V (rst O (term 0) h s)) ∧
  (∀ U, Function.Surjective (aug U)) ∧
  (∀ q U s, d q U (d (q+1) U s) = 0) ∧
  (∀ U s, aug U (d 0 U s) = 0) ∧
  ∀ {U : Opens T} (b : Fin n → P O U), Frame O b →
    ∀ V (h : V ≤ U) q (s : S O (term q) V), ∃! a : (Fin q ↪o Fin n) → P O V,
      (∀ i, DifferentialOperator (a i)) ∧
      s = ∑ i, (term q).act (a i) (w (fun j => cut h (b (i j))))

end GeoVolumeTwo.SpencerHolTerms
