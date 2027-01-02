import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Beta

namespace PC2D1.FND04.Beta
open PC2D1.FND04.Binding

namespace Interface
def subst := PC2D1.FND04.Beta.subst
def Step := PC2D1.FND04.Beta.Step
def Star := PC2D1.FND04.Beta.Star
def Many := PC2D1.FND04.Beta.Many
def Zigzag := PC2D1.FND04.Beta.Zigzag
def Parallel := PC2D1.FND04.Beta.Parallel
def ParallelMany := PC2D1.FND04.Beta.ParallelMany
def develop := PC2D1.FND04.Beta.develop
end Interface

private def InFragment (p : Ptr Unit LamLabel) : Prop :=
  ∀ Γ supply, (decode (p.readback Γ supply)).raw = p.readback Γ supply

private theorem fragment_graft (m : Lam) (σ : Var Unit → Ptr Unit LamLabel)
    (h : ∀ x, InFragment (σ x)) (Δ : List (Var Unit)) :
    InFragment ((m.raw.erase Δ).graft σ) := by
  induction m generalizing Δ with
  | var x =>
    simp only [Lam.raw, Raw.erase]
    split
    · apply h
    · intro Γ supply
      rfl
  | abs x m ih =>
    intro Γ supply
    simp only [Lam.raw, Raw.erase, Ptr.graft, Ptr.readback, decode]
    simp only [show ∀ d g s,
      (decode (((m.raw.erase d).graft σ).readback g s)).raw =
        ((m.raw.erase d).graft σ).readback g s from fun d => ih d]
    congr 1 <;> funext i <;> obtain ⟨_|_, hi⟩ := i <;> first | rfl | omega
  | app m a im ia =>
    intro Γ supply
    simp only [Lam.raw, Raw.erase, Ptr.graft, Ptr.readback, decode]
    congr 1
    · funext i; exact Fin.elim0 i
    funext i
    match i with
    | ⟨0, _⟩ => exact im _ _ _
    | ⟨1, _⟩ => exact ia _ _ _

private theorem graft_free (p : Ptr Unit LamLabel) : p.graft Ptr.free = p := by
  induction p with
  | free | bound => rfl
  | node _ _ _ _ _ ih =>
    simp only [Ptr.graft, ih]

/-- The generic substitution stays in the lambda fragment, with exactly
the binder names selected by the shared readback algorithm. -/
theorem raw_subst (m : Lam) (x : Nat) (a : Lam) :
    (subst m x a).raw =
      m.raw.subst (Assignment.single ((), x) a.raw (Subsingleton.elim _ _)) := by
  let σ := Assignment.single ((), x) a.raw (Subsingleton.elim _ _)
  have h : ∀ y, InFragment (σ.value y).pointers := by
    intro y
    have ha := fragment_graft a Ptr.free (fun _ _ _ => rfl) []
    rw [graft_free] at ha
    simp only [σ, Assignment.single]
    split
    · exact ha
    · intro Γ supply
      rfl
  exact fragment_graft m _ h [] [] _

theorem Parallel.refl (m : Lam) : Parallel m m := by
  induction m with
  | var x => exact .var x
  | app _ _ ih ia => exact .app ih ia
  | abs _ _ ih => exact .abs ih

end PC2D1.FND04.Beta
