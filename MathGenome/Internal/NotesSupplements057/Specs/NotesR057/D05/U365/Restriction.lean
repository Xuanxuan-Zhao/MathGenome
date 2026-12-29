import MathGenome.Internal.Specs.D05.M15.ExteriorPairing.AlternatingForms

/-! R057-D05-365. Restriction of alternating forms and detection on finite spans. -/
namespace Specs.NotesR057.D05.U365
open Specs.D05.M15.ExteriorPairing.AlternatingForms

universe u v

def restrict_shuffle : Prop := ∀ {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (S : Submodule K V) {p q : ℕ}
    (B : Form K V p) (C : Form K V q),
    (shuffleProduct B C).compLinearMap S.subtype =
      shuffleProduct (B.compLinearMap S.subtype) (C.compLinearMap S.subtype)

def restrict_finCongr : Prop := ∀ {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (S : Submodule K V) {p q : ℕ}
    (h : p = q) (B : Form K V p),
    (B.domDomCongr (finCongr h)).compLinearMap S.subtype =
      (B.compLinearMap S.subtype).domDomCongr (finCongr h)

def restrict_smul : Prop := ∀ {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (S : Submodule K V) {p : ℕ}
    (a : K) (B : Form K V p),
    (a • B).compLinearMap S.subtype = a • B.compLinearMap S.subtype

def ext_of_finite_restrictions : Prop := ∀ {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ} (B C : Form K V n),
    (∀ (S : Submodule K V) [FiniteDimensional K S],
      B.compLinearMap S.subtype = C.compLinearMap S.subtype) → B = C

end Specs.NotesR057.D05.U365
