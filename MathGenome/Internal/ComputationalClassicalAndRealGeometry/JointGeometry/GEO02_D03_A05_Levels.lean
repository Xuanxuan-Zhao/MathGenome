import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_WordDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Levels

/-! Alphabet, rules and size formulas for the systems of GEO02-D03-A05. -/

namespace JointGeometry.Amplifier

universe u v

noncomputable section

abbrev exponent := Specs.JointGeometry.Amplifier.exponent

abbrev LevelLetter := Specs.JointGeometry.Amplifier.LevelLetter

abbrev s := Specs.JointGeometry.Amplifier.s
abbrev f := Specs.JointGeometry.Amplifier.f
abbrev c := Specs.JointGeometry.Amplifier.c
abbrev b := Specs.JointGeometry.Amplifier.b

abbrev TaggedAlphabet := Specs.JointGeometry.Amplifier.TaggedAlphabet
abbrev FinalAlphabet := Specs.JointGeometry.Amplifier.FinalAlphabet

abbrev taggedTop := Specs.JointGeometry.Amplifier.taggedTop
abbrev taggedLower := Specs.JointGeometry.Amplifier.taggedLower
abbrev finalLower := Specs.JointGeometry.Amplifier.finalLower
abbrev finalS := Specs.JointGeometry.Amplifier.finalS
abbrev finalF := Specs.JointGeometry.Amplifier.finalF

abbrev liftRules {α : Type u} {β : Type v} :=
  @Specs.JointGeometry.Amplifier.liftRules α β

abbrev withPassiveRules {α : Type u} :=
  @Specs.JointGeometry.Amplifier.withPassiveRules α

abbrev baseRules := Specs.JointGeometry.Amplifier.baseRules

abbrev linkRules {α : Type u} := @Specs.JointGeometry.Amplifier.linkRules α

abbrev taggedTopRules := Specs.JointGeometry.Amplifier.taggedTopRules
abbrev taggedRules := Specs.JointGeometry.Amplifier.taggedRules
abbrev finalTopRules := Specs.JointGeometry.Amplifier.finalTopRules
abbrev finalRules := Specs.JointGeometry.Amplifier.finalRules

theorem exponent_succ (r : ℕ) : exponent (r + 1) = exponent r ^ 2 := by
  simp only [exponent, Specs.JointGeometry.Amplifier.exponent]
  rw [Nat.pow_succ 2 r, ← Nat.pow_mul]

theorem taggedAlphabet_card (r : ℕ) : Fintype.card (TaggedAlphabet r) = (r + 1) * 10 := by
  change Fintype.card (Fin (r + 1) × (Fin 2 ⊕ (Fin 4 ⊕ Fin 4))) = (r + 1) * 10
  simp

theorem finalAlphabet_card (r : ℕ) : Fintype.card (FinalAlphabet r) = 10 * r + 2 := by
  change Fintype.card ((Fin r × (Fin 2 ⊕ (Fin 4 ⊕ Fin 4))) ⊕ Fin 2) = 10 * r + 2
  simp [Nat.mul_comm]

theorem taggedRules_length (r : ℕ) : (taggedRules r).length = 4 + 10 * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (liftRules (taggedLower r) (taggedRules r) ++ taggedTopRules r).length = _
    simp only [List.length_append, Specs.JointGeometry.Amplifier.liftRules, List.length_map,
      Specs.JointGeometry.Amplifier.taggedTopRules, Specs.JointGeometry.Amplifier.linkRules,
      List.length_cons, List.length_nil, List.length_ofFn, ih]
    omega

theorem finalRules_length (r : ℕ) : (finalRules r).length = 11 + 10 * r := by
  change (liftRules (finalLower r) (taggedRules r) ++ finalTopRules r).length = _
  simp only [List.length_append, Specs.JointGeometry.Amplifier.liftRules, List.length_map,
    Specs.JointGeometry.Amplifier.finalTopRules, Specs.JointGeometry.Amplifier.linkRules,
    List.length_cons, List.length_nil, taggedRules_length]
  omega

theorem passiveLetter_unused {α : Type u} {β : Type v}
    (rules : List (Word α × Word α)) (p : Word (α ⊕ β) × Word (α ⊕ β))
    (hp : p ∈ withPassiveRules β rules) (a : β) :
    p.1 (Sum.inr a) = 0 ∧ p.2 (Sum.inr a) = 0 := by
  change p ∈ rules.map (fun q =>
    (q.1.embDomain Function.Embedding.inl, q.2.embDomain Function.Embedding.inl)) at hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  have ha : Sum.inr a ∉ Set.range (Function.Embedding.inl : α ↪ α ⊕ β) := by
    rintro ⟨a', h⟩
    cases h
  exact ⟨Finsupp.embDomain_of_notMem_range _ _ _ ha,
    Finsupp.embDomain_of_notMem_range _ _ _ ha⟩

end

end JointGeometry.Amplifier
