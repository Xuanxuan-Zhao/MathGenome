import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MaxModal

namespace PC2D1.FND04.Modal

abbrev CanonicalWorld (E : Set Formula) := {Γ : Set Formula // MaximalConsistent E Γ}

def boxContents (Γ : Set Formula) : Set Formula := {A | A.box ∈ Γ}

def canonicalRel {E : Set Formula} (w v : CanonicalWorld E) : Prop :=
  boxContents w.val ⊆ v.val

def canonicalModel (E : Set Formula) (hn : Nonempty (CanonicalWorld E)) : Model.{0} where
  W := CanonicalWorld E
  inhabitedWorlds := hn
  R := canonicalRel
  val p := {w | Formula.atom p ∈ w.val}

namespace Expected

def canonicalExtension : Prop :=
  ∀ {E Γ : Set Formula}, Consistent E Γ → ∃ w : CanonicalWorld E, Γ ⊆ w.val

def canonicalNonempty : Prop :=
  ∀ {E : Set Formula}, Consistent E ∅ → Nonempty (CanonicalWorld E)

def canonicalSuccessor : Prop :=
  ∀ {E : Set Formula} (w : CanonicalWorld E) (A : Formula), A.dia ∈ w.val →
    ∃ v : CanonicalWorld E, canonicalRel w v ∧ A ∈ v.val

def canonicalTruth : Prop :=
  ∀ {E : Set Formula} (hn : Nonempty (CanonicalWorld E)) (w : CanonicalWorld E)
    (A : Formula), (canonicalModel E hn).Sat w A ↔ A ∈ w.val

end Expected
end PC2D1.FND04.Modal
