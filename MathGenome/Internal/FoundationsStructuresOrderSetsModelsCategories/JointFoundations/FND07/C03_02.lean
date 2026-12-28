import Mathlib.Order.GaloisConnection.Basic

namespace JointFoundations.FND07
universe p q

theorem preserveExistingBounds {P : Type p} {Q : Type q} [PartialOrder P] [PartialOrder Q]
    {l : P → Q} {u : Q → P} (h : GaloisConnection l u) :
    (∀ (S : Set P) (a : P), IsLUB S a → IsLUB (l '' S) (l a)) ∧
    (∀ (T : Set Q) (b : Q), IsGLB T b → IsGLB (u '' T) (u b)) :=
  ⟨fun _ _ hs => h.isLUB_l_image hs, fun _ _ ht => h.isGLB_u_image ht⟩

variable {P : Type p} {Q : Type q} [CompleteLattice P] [CompleteLattice Q]

private theorem connectionOfPreservingJoins (l : P → Q)
    (h : ∀ S : Set P, l (sSup S) = sSup (l '' S)) :
    GaloisConnection l (fun y => sSup {x | l x ≤ y}) := by
  have mono : Monotone l := by
    intro a b hab
    have e := h (Set.Iic b)
    rw [isLUB_Iic.sSup_eq] at e
    rw [e]
    exact le_sSup (Set.mem_image_of_mem l hab)
  intro x y
  constructor
  · exact fun hxy => le_sSup (show x ∈ {z | l z ≤ y} from hxy)
  · intro hx
    apply (mono hx).trans
    rw [h]
    apply sSup_le
    rintro _ ⟨z, hz, rfl⟩
    exact hz

theorem upperAdjointCriterion (l : P → Q) :
    ((∃ u : Q → P, GaloisConnection l u) ↔
      ∀ S : Set P, l (sSup S) = sSup (l '' S)) ∧
    ((∀ S : Set P, l (sSup S) = sSup (l '' S)) →
      GaloisConnection l (fun y => sSup {x | l x ≤ y})) :=
  ⟨⟨fun ⟨_, gc⟩ _ => gc.l_sSup_eq_sSup_image,
    fun h => ⟨_, connectionOfPreservingJoins l h⟩⟩, connectionOfPreservingJoins l⟩

theorem lowerAdjointCriterion (u : Q → P) :
    ((∃ l : P → Q, GaloisConnection l u) ↔
      ∀ T : Set Q, u (sInf T) = sInf (u '' T)) ∧
    ((∀ T : Set Q, u (sInf T) = sInf (u '' T)) →
      GaloisConnection (fun x => sInf {y | x ≤ u y}) u) := by
  have build : (∀ T : Set Q, u (sInf T) = sInf (u '' T)) →
      GaloisConnection (fun x => sInf {y | x ≤ u y}) u := by
    intro h x y
    exact (connectionOfPreservingJoins (P := Qᵒᵈ) (Q := Pᵒᵈ) u h y x).symm
  exact ⟨⟨fun ⟨_, gc⟩ _ => gc.u_sInf_eq_sInf_image,
    fun h => ⟨_, build h⟩⟩, build⟩

theorem adjointFormulas {l : P → Q} {u : Q → P} (h : GaloisConnection l u) :
    (∀ y, u y = sSup {x | l x ≤ y}) ∧ (∀ x, l x = sInf {y | x ≤ u y}) :=
  ⟨fun _ => h.isLUB_u.sSup_eq.symm, fun _ => h.isGLB_l.sInf_eq.symm⟩

end JointFoundations.FND07
