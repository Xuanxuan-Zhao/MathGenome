import Mathlib.Order.GaloisConnection.Defs

namespace JointFoundations.FND07.C03_01

universe v w

theorem adjunction_iff {P : Type v} {Q : Type w} [Preorder P] [Preorder Q]
    (l : P → Q) (u : Q → P) :
    GaloisConnection l u ↔
      Monotone l ∧ Monotone u ∧ (∀ x, x ≤ u (l x)) ∧ (∀ y, l (u y) ≤ y) :=
  ⟨fun h => ⟨h.monotone_l, h.monotone_u, h.le_u_l, h.l_u_le⟩,
    fun ⟨hl, hu, unit, counit⟩ x y =>
      ⟨fun h => (unit x).trans (hu h), fun h => (hl h).trans (counit y)⟩⟩

theorem upperAdjoint_unique {P : Type v} {Q : Type w} [PartialOrder P] [Preorder Q]
    {l : P → Q} {u u' : Q → P}
    (h : GaloisConnection l u) (h' : GaloisConnection l u') :
    u = u' :=
  funext fun _ => h.u_unique h' (fun _ => rfl)

theorem lowerAdjoint_unique {P : Type v} {Q : Type w} [Preorder P] [PartialOrder Q]
    {l l' : P → Q} {u : Q → P}
    (h : GaloisConnection l u) (h' : GaloisConnection l' u) :
    l = l' :=
  funext fun _ => h.l_unique h' (fun _ => rfl)

theorem adjunction_composites {P : Type v} {Q : Type w} [PartialOrder P] [PartialOrder Q]
    {l : P → Q} {u : Q → P} (h : GaloisConnection l u) :
    (Monotone (u ∘ l) ∧ (∀ x, x ≤ u (l x)) ∧ (∀ x, u (l (u (l x))) = u (l x))) ∧
    (Monotone (l ∘ u) ∧ (∀ y, l (u y) ≤ y) ∧ (∀ y, l (u (l (u y))) = l (u y))) :=
  ⟨⟨h.monotone_u.comp h.monotone_l, h.le_u_l, fun x => h.u_l_u_eq_u (l x)⟩,
   ⟨h.monotone_l.comp h.monotone_u, h.l_u_le, fun y => h.l_u_l_eq_l (u y)⟩⟩

end JointFoundations.FND07.C03_01
