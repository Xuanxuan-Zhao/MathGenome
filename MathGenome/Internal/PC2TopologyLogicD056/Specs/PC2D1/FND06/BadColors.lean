import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PermutationSpace

namespace PC2D1.FND06.BadColors
open PermutationSpace
universe u
variable {L : Type u} {a : L → ℕ} (M : Str a)

/-- The stabilizer under relabeling, with the subgroup topology. -/
abbrev Aut := MulAction.stabilizer SInf M

/-- A finite induced substructure is represented by its carrier in M. -/
abbrev Emb (A : Finset ℕ) :=
  {f : A → ℕ // Function.Injective f ∧
    ∀ r (t : Fin (a r) → A), M r (Subtype.val ∘ t) = M r (f ∘ t)}

abbrev Into (A B : Finset ℕ) := {f : Emb M A // ∀ x, f.val x ∈ B}

/-- An embedding is an isomorphism onto its finite induced image. -/
def Ultra : Prop :=
  ∀ (A : Finset ℕ) (e : Emb M A), ∃ g : Aut M, ∀ x : A, g.val x = e.val x

variable {M} {A B C : Finset ℕ}

def comp (b : Emb M B) (e : Into M A B) : Emb M A :=
  let f : A → B := fun x => ⟨e.val.val x, e.property x⟩
  ⟨b.val ∘ f, b.property.1.comp (fun _ _ h => e.val.property.1 (congrArg Subtype.val h)),
    fun r t => (e.val.property.2 r t).trans (b.property.2 r (f ∘ t))⟩

def compInto (b : Into M B C) (e : Into M A B) : Into M A C :=
  ⟨comp b.val e, fun x => b.property ⟨_, e.property x⟩⟩

variable (M A B) (r : ℕ)

def Ramsey : Prop :=
  ∃ C : Finset ℕ, ∀ c : Into M A C → Fin r, ∃ b : Into M B C,
    ∀ e f : Into M A B, c (compInto b e) = c (compInto b f)

abbrev Colors := Emb M A → Fin r

def constraint (b : Emb M B) : Set (Colors M A r) :=
  {c | ¬ ∀ e f : Into M A B, c (comp b e) = c (comp b f)}

def bad : Set (Colors M A r) := ⋂ b : Emb M B, constraint M A B r b

def Expected.badColors : Prop :=
  ∀ {L : Type u} {a : L → ℕ} (M : Str a), Ultra M →
    ∀ (A B : Finset ℕ) (r : ℕ), 0 < r → ¬ Ramsey M A B r →
    (∀ s : Finset (Emb M B), (⋂ b ∈ s, constraint M A B r b).Nonempty) ∧
    IsClosed (bad M A B r) ∧ (bad M A B r).Nonempty ∧
    CompactSpace (bad M A B r) ∧ T2Space (bad M A B r) ∧
    ∃ _act : MulAction (Aut M) (bad M A B r),
      ContinuousSMul (Aut M) (bad M A B r) ∧
      (∀ (g : Aut M) (c : bad M A B r) (e f : Emb M A),
        (∀ x, f.val x = g.val.symm (e.val x)) → (g • c).val e = c.val f) ∧
      ¬ ∃ c : bad M A B r, ∀ g : Aut M, g • c = c

end PC2D1.FND06.BadColors
