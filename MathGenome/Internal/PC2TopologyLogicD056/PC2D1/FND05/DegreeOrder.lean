import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DegreeOrder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import Mathlib.Data.Quot

namespace PC2D1.FND05.Oracle
open FND04.PairData FND04.Pair

theorem turingLE.refl (A : Set ℕ) : turingLE A A := by
  obtain ⟨e, he⟩ := OracleBlocks.basic.2
  exact ⟨e, fun x => by rw [he]; exact Part.mem_some _⟩

theorem turingLE.trans {A B C : Set ℕ} (h : turingLE A B) (k : turingLE B C) :
    turingLE A C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := k
  obtain ⟨sub, _, hs⟩ := OraclePrograms.substitution
  exact ⟨sub d e, fun x => by rw [hs d e C B hd]; exact he x⟩

theorem SetDegree.preorder : DegreeSpec.preorder :=
  ⟨turingLE.refl, fun h k => turingLE.trans h k⟩

private theorem precompose (X : Set ℕ) (e : ℕ) {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ d, ∀ x, phi d X x = phi e X (f x) := by
  obtain ⟨i, hi⟩ := OracleBlocks.basic.1 f hf
  obtain ⟨c, _, hc⟩ := OraclePrograms.strictComposition
  exact ⟨c i e, fun x => by rw [hc, hi, Part.bind_some]⟩

private theorem queryAt {A B : Set ℕ} {f : ℕ → ℕ} (hf : Primrec f)
    (h : ∀ x, f x ∈ B ↔ x ∈ A) : turingLE A B := by
  obtain ⟨e, he⟩ := OracleBlocks.basic.2
  obtain ⟨d, hd⟩ := precompose B e hf
  refine ⟨d, fun x => ?_⟩
  rw [hd, he]
  by_cases hx : x ∈ A
  · simp [characteristic, bit, hx, (h x).mpr hx]
  · simp [characteristic, bit, hx, mt (h x).mp hx]

theorem leJoinLeft (A B : Set ℕ) : turingLE A (join A B) := by
  apply queryAt (Primrec.nat_mul.comp (.const 2) .id)
  intro x
  change 2 * x ∈ join A B ↔ _
  simp only [join, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · rwa [show x = y by omega]
    · omega
  · exact fun h => Or.inl ⟨x, h, rfl⟩

theorem leJoinRight (A B : Set ℕ) : turingLE B (join A B) := by
  apply queryAt (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))
  intro x
  change 2 * x + 1 ∈ join A B ↔ _
  simp only [join, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · omega
    · rwa [show x = y by omega]
  · exact fun h => Or.inr ⟨x, h, rfl⟩

theorem joinLE {A B C : Set ℕ} (h : turingLE A C) (k : turingLE B C) :
    turingLE (join A B) C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := k
  obtain ⟨u, hu⟩ := OraclePrograms.universal
  have hp : Primrec (fun x : ℕ => pairT (if x % 2 = 0 then e else d) (x / 2)) :=
    pairT_pr.comp (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2))
      (.const 0)) (.const e) (.const d)) (Primrec.nat_div.comp .id (.const 2))
  obtain ⟨i, hi⟩ := precompose C u hp
  refine ⟨i, fun x => ?_⟩
  rw [hi, hu]
  split
  · have hm : x ∈ join A B ↔ x / 2 ∈ A := by
      simp only [join, Set.mem_union, Set.mem_image]
      constructor
      · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
        · rwa [show x / 2 = y by omega]
        · omega
      · exact fun hx => Or.inl ⟨x / 2, hx, by omega⟩
    by_cases hx : x ∈ join A B
    · simpa [characteristic, bit, hx, hm.mp hx] using he (x / 2)
    · simpa [characteristic, bit, hx, mt hm.mpr hx] using he (x / 2)
  · have hm : x ∈ join A B ↔ x / 2 ∈ B := by
      simp only [join, Set.mem_union, Set.mem_image]
      constructor
      · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
        · omega
        · rwa [show x / 2 = y by omega]
      · exact fun hx => Or.inr ⟨x / 2, hx, by omega⟩
    by_cases hx : x ∈ join A B
    · simpa [characteristic, bit, hx, hm.mp hx] using hd (x / 2)
    · simpa [characteristic, bit, hx, mt hm.mpr hx] using hd (x / 2)

theorem SetDegree.joinProperty : DegreeSpec.joinProperty :=
  ⟨fun A B => ⟨leJoinLeft A B, leJoinRight A B⟩, fun A B _ =>
    ⟨fun h => ⟨(leJoinLeft A B).trans h, (leJoinRight A B).trans h⟩,
     fun h => joinLE h.1 h.2⟩⟩

namespace SetDegree

theorem congruence : DegreeSpec.congruence := by
  intro A A' B B' ha hb
  exact ⟨⟨fun h => ha.2.trans (h.trans hb.1), fun h => ha.1.trans (h.trans hb.2)⟩,
    joinLE (ha.1.trans (leJoinLeft A' B')) (hb.1.trans (leJoinRight A' B')),
    joinLE (ha.2.trans (leJoinLeft A B)) (hb.2.trans (leJoinRight A B))⟩

private theorem selfEquiv (A : Set ℕ) : turingEquiv A A :=
  ⟨turingLE.refl A, turingLE.refl A⟩

instance instSemilatticeSup : SemilatticeSup SetDegree where
  le := Quot.lift₂ (r := turingEquiv) (s := turingEquiv) turingLE
    (fun a _ _ h => propext (congruence (selfEquiv a) h).1)
    (fun _ _ b h => propext (congruence h (selfEquiv b)).1)
  le_refl a := Quot.inductionOn a turingLE.refl
  le_trans a b c := Quot.induction_on₃ a b c fun _ _ _ h k => turingLE.trans h k
  le_antisymm a b := Quot.induction_on₂ a b fun _ _ h k => Quot.sound (r := turingEquiv) ⟨h,k⟩
  sup := Quot.map₂ (r := turingEquiv) (s := turingEquiv) (t := turingEquiv) join
    (fun a _ _ h => (congruence (selfEquiv a) h).2)
    (fun _ _ b h => (congruence h (selfEquiv b)).2)
  le_sup_left a b := Quot.induction_on₂ a b leJoinLeft
  le_sup_right a b := Quot.induction_on₂ a b leJoinRight
  sup_le a b c := Quot.induction_on₃ a b c fun _ _ _ h k => joinLE h k

theorem degree_le (A B : Set ℕ) : degree A ≤ degree B ↔ turingLE A B := Iff.rfl

theorem degree_eq (A B : Set ℕ) : degree A = degree B ↔ turingEquiv A B :=
  ⟨fun h => ⟨(degree_le A B).mp h.le, (degree_le B A).mp h.ge⟩, fun h => Quot.sound h⟩

theorem degree_sup (A B : Set ℕ) : degree A ⊔ degree B = degree (join A B) := rfl

theorem semilattice : DegreeSpec.semilattice :=
  ⟨instSemilatticeSup, degree_le, degree_eq, degree_sup⟩

end SetDegree
end PC2D1.FND05.Oracle
