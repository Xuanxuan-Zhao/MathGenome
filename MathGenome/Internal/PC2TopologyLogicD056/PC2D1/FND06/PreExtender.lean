import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PreExtender

namespace PC2D1.FND06.PreExtender
namespace API
abbrev Coding := @PC2D1.FND06.PreExtender.Coding
abbrev tuple := @PC2D1.FND06.PreExtender.tuple
abbrev Base := @PC2D1.FND06.PreExtender.Base
abbrev instances := @PC2D1.FND06.PreExtender.Base.instances
abbrev Preserves := @PC2D1.FND06.PreExtender.Preserves
abbrev Short := @PC2D1.FND06.PreExtender.Short
abbrev Extender := @PC2D1.FND06.PreExtender.Extender
abbrev critical := @PC2D1.FND06.PreExtender.Short.critical
abbrev support := @PC2D1.FND06.PreExtender.Short.support
abbrev InternalComplete := @PC2D1.FND06.PreExtender.InternalComplete
abbrev ExternalComplete := @PC2D1.FND06.PreExtender.ExternalComplete
abbrev Graph := @PC2D1.FND06.PreExtender.Graph
end API

universe u v
variable {M : Type u} {Q : Type v} {r : M → M → Prop} {a : M}

/-- The coding used by Maps loses no tuples and leaves no unused codes. -/
theorem Coding.tuple_bijective (C : Coding r a) (n : ℕ) :
    Function.Bijective (tuple C.pair n) := by
  induction n with
  | zero =>
    constructor
    · intro x y h
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      rw [hi]
      exact h
    · exact fun z => ⟨fun _ => z, rfl⟩
  | succ n ih =>
    constructor
    · intro x y h
      simp only [tuple] at h
      obtain ⟨h₁, h₂⟩ := C.inj _ _ _ _ h
      have he := ih.1 h₁
      funext i
      refine Fin.lastCases h₂ (fun j => ?_) i
      exact congrFun he j
    · intro z
      obtain ⟨x,y,h⟩ := C.onto z
      obtain ⟨t,ht⟩ := ih.2 x
      refine ⟨Fin.snoc (α := fun _ => Below r a) t y, ?_⟩
      simp [tuple, ht, h]

variable {B : Base M Q}

/-- Every input has a relation presentation at each positive arity. -/
theorem Short.maps_input (E : Short B) (X : B.Input) (n : ℕ) :
    B.Maps E.image (n+1) (fun t => tuple B.small.pair n t ∈ X.val)
      (fun t => tuple B.large.pair n t ∈ E.image X) :=
  ⟨X, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem Base.Maps.unique {E : B.Action} {n : ℕ} {A D F}
    (h : B.Maps E n A D) (g : B.Maps E n A F) : D = F := by
  funext t
  apply propext
  cases n with
  | zero =>
    have ht : t = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [ht]
    exact Iff.trans (Iff.symm h) g
  | succ m =>
    obtain ⟨X,hx,hd⟩ := h
    obtain ⟨Y,hy,hf⟩ := g
    have e : X = Y := by
      apply Subtype.ext
      apply Set.ext
      intro z
      obtain ⟨u,rfl⟩ := (B.small.tuple_bijective m).2 z
      exact (hx u).symm.trans (hy u)
    subst Y
    exact (hd t).trans (hf t).symm

end PC2D1.FND06.PreExtender
