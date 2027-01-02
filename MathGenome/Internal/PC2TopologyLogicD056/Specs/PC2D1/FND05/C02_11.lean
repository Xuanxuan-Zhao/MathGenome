import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RegisterCertificate

namespace PC2D1.FND05.C02_11
open Register

/-- Load the specified input registers and initialize all others to zero. -/
noncomputable def load (I : Finset ℕ) (x : ↥I → ℕ) : Registers :=
  Finsupp.onFinset I (fun r => if h : r ∈ I then x ⟨r,h⟩ else 0)
    (by intro r hr; by_contra h; simp [h] at hr)

/-- The free coordinates give initial values on I and desired final values on O. -/
def prescribed : Prop :=
  ∀ (p : Program) (entry : ℕ) (I O : Finset ℕ),
    FiniteDioph {x : ↥I ⊕ ↥O → ℕ |
      let c := start entry (load I (x ∘ Sum.inl))
      ∃ s, haltsAt p c s ∧ ∀ r : ↥O, (run p c s).regs r.val = x (.inr r)}

def halting : Prop :=
  ∀ (p : Program) (entry : ℕ) (I : Finset ℕ),
    FiniteDioph {x : ↥I → ℕ | ∃ s, haltsAt p (start entry (load I x)) s}

end PC2D1.FND05.C02_11
