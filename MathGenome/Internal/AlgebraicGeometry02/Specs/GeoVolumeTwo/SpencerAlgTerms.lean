import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopAnalytic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DOP01

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.SpencerAlgTerms
open Differential AnalyticD
set_option backward.isDefEq.respectTransparency false

variable {X : Space}

def Stable {U : X.left.Opens} {n : ℕ} (b : Fin n → Op X U) : Prop :=
  ∀ V (h : V ≤ U), DOP01.frame (fun i => res h (b i))

abbrev Pure (M : ℕ → LeftModule X) :=
  ∀ {U : X.left.Opens} {q : ℕ}, (Fin q → Op X U) → Sections (M q) U

def brackets (M : ℕ → LeftModule X) (w : Pure M) {U : X.left.Opens} :
    ∀ {q : ℕ}, (Fin (q+1) → Op X U) → Sections (M q) U
  | 0, _ => 0
  | q+1, v => ∑ i : Fin (q+2), ∑ j : Fin (q+1),
      if i < i.succAbove j then
        (-1 : ℤ)^(i.val + (i.succAbove j).val) •
          w (Fin.cons (v i * v (i.succAbove j) - v (i.succAbove j) * v i)
            (v ∘ i.succAbove ∘ j.succAbove))
      else 0

open Classical in
def construction : Prop :=
  ∀ (X : Space) (n : ℕ), SmoothVariety X → SmoothOfRelativeDimension n X.hom →
  (∀ x : X.left, ∃ U : X.left.Opens, x ∈ U ∧ ∃ b : Fin n → Op X U, Stable b) →
  ∃ (M : ℕ → LeftModule X) (w : Pure M)
    (d : ∀ q U, Sections (M (q+1)) U →+ Sections (M q) U)
    (a : ∀ U, Sections (M 0) U →+ Γ(X.left,U)),
  (∀ {U V : X.left.Opens} (h : V ≤ U) {q : ℕ} (v : Fin q → Op X U),
    (∀ i, AlgebraicField (v i)) → rest (M q) h (w v) = w (fun i => res h (v i))) ∧
  (∀ {U : X.left.Opens} {q : ℕ} (v : Fin q → Op X U),
    (∀ i, AlgebraicField (v i)) → ∀ i j, i ≠ j → v i = v j → w v = 0) ∧
  (∀ {U : X.left.Opens} {q : ℕ} (v : Fin q → Op X U),
    (∀ i, AlgebraicField (v i)) → ∀ i A, AlgebraicField A →
    w (Function.update v i (v i + A)) = w v + w (Function.update v i A)) ∧
  (∀ {U : X.left.Opens} {q : ℕ} (v : Fin q → Op X U),
    (∀ i, AlgebraicField (v i)) → ∀ i (f : Γ(X.left,U)),
    w (Function.update v i (mult f * v i)) = (M q).act (mult f) (w v)) ∧
  (∀ {U : X.left.Opens} {q : ℕ} (v : Fin (q+1) → Op X U),
    (∀ i, AlgebraicField (v i)) → d q U (w v) =
      (∑ i, (-1 : ℤ)^i.val • (M q).act (v i) (w (v ∘ i.succAbove))) +
        brackets M w v) ∧
  (∀ q U (A : Op X U), A ∈ operators X U → ∀ s,
    d q U ((M (q+1)).act A s) = (M q).act A (d q U s)) ∧
  (∀ q U V (h : V ≤ U) s, rest (M q) h (d q U s) = d q V (rest (M (q+1)) h s)) ∧
  (∀ U (A : Op X U), A ∈ operators X U →
    a U ((M 0).act A (w Fin.elim0)) = A ⟨U,show U ≤ U from le_rfl⟩ 1) ∧
  (∀ U (A : Op X U), A ∈ operators X U → ∀ s,
    a U ((M 0).act A s) = A ⟨U,show U ≤ U from le_rfl⟩ (a U s)) ∧
  (∀ U V (h : V ≤ U) s,
    X.left.presheaf.map (homOfLE h).op (a U s) = a V (rest (M 0) h s)) ∧
  (∀ U, Function.Surjective (a U)) ∧
  (∀ q U s, d q U (d (q+1) U s) = 0) ∧
  (∀ U s, a U (d 0 U s) = 0) ∧
  ∀ U (b : Fin n → Op X U), Stable b → ∀ V (h : V ≤ U) q (s : Sections (M q) V),
    ∃! c : (Fin q ↪o Fin n) → Op X V,
      (∀ I, c I ∈ operators X V) ∧
        s = ∑ I, (M q).act (c I) (w (fun j => res h (b (I j))))

end GeoVolumeTwo.SpencerAlgTerms
