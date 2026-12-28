import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.WayBelow

universe u

namespace JointFoundations.FND07

open Order.Ideal

variable {P : Type u} [PartialOrder P]

theorem idealDirectedUnion (D : Set (OrderIdeal P)) (hD : Dir D) :
    ∃ I : OrderIdeal P, IsJoin D I ∧ ∀ x : P, x ∈ I ↔ ∃ J ∈ D, x ∈ J := by
  let U : OrderIdeal P := {
    carrier := {x | ∃ J ∈ D, x ∈ J}
    lower' := by
      rintro x y hxy ⟨J, hJ, hy⟩
      exact ⟨J, hJ, J.lower hxy hy⟩
    nonempty' := by
      obtain ⟨J, hJ⟩ := hD.1
      obtain ⟨x, hx⟩ := J.nonempty
      exact ⟨x, J, hJ, hx⟩
    directed' := by
      rintro x ⟨J, hJ, hx⟩ y ⟨K, hK, hy⟩
      obtain ⟨L, hL, hJL, hKL⟩ := hD.2 J hJ K hK
      obtain ⟨z, hz, hxz, hyz⟩ := L.directed x (hJL hx) y (hKL hy)
      exact ⟨z, ⟨L, hL, hz⟩, hxz, hyz⟩ }
  refine ⟨U, ⟨?_, ?_⟩, fun _ => Iff.rfl⟩
  · intro J hJ x hx
    exact ⟨J, hJ, hx⟩
  · rintro K hK x ⟨J, hJ, hx⟩
    exact hK hJ hx

private theorem principal_le_principal_iff {x y : P} :
    principal x ≤ principal y ↔ x ≤ y :=
  principal_le_iff.trans mem_principal

theorem principalIdealEmbedding (P : Type u) [PartialOrder P] :
    ∃ e : P ↪o OrderIdeal P, ∀ p, e p = principal p := by
  refine ⟨{ toFun := principal, inj' := ?_, map_rel_iff' := ?_ }, fun _ => rfl⟩
  · intro x y h
    exact le_antisymm (principal_le_principal_iff.mp h.le)
      (principal_le_principal_iff.mp h.ge)
  · exact principal_le_principal_iff

theorem idealPrincipalUnion (I : OrderIdeal P) :
    let D := principal '' (I : Set P)
    Dir D ∧ IsJoin D I ∧ ∀ x : P, x ∈ I ↔ ∃ J ∈ D, x ∈ J := by
  let D := principal '' (I : Set P)
  have hub : I ∈ upperBounds D := by
    rintro _ ⟨x, hx, rfl⟩
    exact principal_le_iff.mpr hx
  refine ⟨⟨I.nonempty.image principal, ?_⟩, ⟨hub, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := I.directed x hx y hy
    exact ⟨principal z, ⟨z, hz, rfl⟩, principal_le_principal_iff.mpr hxz,
      principal_le_principal_iff.mpr hyz⟩
  · intro J hJ x hx
    exact principal_le_iff.mp (hJ (show principal x ∈ D from ⟨x, hx, rfl⟩))
  · intro x
    constructor
    · exact fun hx => ⟨principal x, ⟨x, hx, rfl⟩, mem_principal_self⟩
    · rintro ⟨J, hJ, hx⟩
      exact hub hJ hx

theorem idealCompactIffPrincipal (I : OrderIdeal P) :
    OrderCompact I ↔ ∃ p : P, I = principal p := by
  constructor
  · intro h
    obtain ⟨hd, hj, _⟩ := idealPrincipalUnion I
    obtain ⟨_, ⟨p, hp, rfl⟩, hle⟩ := h _ hd I hj le_rfl
    exact ⟨p, le_antisymm hle (principal_le_iff.mpr hp)⟩
  · rintro ⟨p, rfl⟩ D hd S hs hle
    obtain ⟨U, hu, hmem⟩ := idealDirectedUnion D hd
    have hpu : principal p ≤ U := hle.trans (hs.2 hu.1)
    obtain ⟨J, hJ, hp⟩ := (hmem p).mp (principal_le_iff.mp hpu)
    exact ⟨J, hJ, principal_le_iff.mpr hp⟩

theorem idealAlgebraic (P : Type u) [PartialOrder P] :
    IsAlgebraicDcpo (OrderIdeal P) := by
  constructor
  · intro D hd
    obtain ⟨I, hi, _⟩ := idealDirectedUnion D hd
    exact ⟨I, hi⟩
  · intro I
    have heq : compactBelow I = principal '' (I : Set P) := by
      ext J
      change OrderCompact J ∧ J ≤ I ↔ _
      rw [idealCompactIffPrincipal]
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        exact ⟨p, principal_le_iff.mp hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, rfl⟩, principal_le_iff.mpr hp⟩
    change Dir (compactBelow I) ∧ IsJoin (compactBelow I) I
    rw [heq]
    exact ⟨(idealPrincipalUnion I).1, (idealPrincipalUnion I).2.1⟩

end JointFoundations.FND07
