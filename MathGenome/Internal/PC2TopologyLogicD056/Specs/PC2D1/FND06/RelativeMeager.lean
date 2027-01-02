import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ConstrainedBaire

namespace PC2D1.FND06.RelativeMeager
open EffectiveBases SmoothEnvelope ConstrainedBaire FND05 SequenceTrees Lightface
noncomputable section
variable {s : Set Baire}

def bad (z : Base) (E : Setoid (Point s)) : Set (Point s) :=
  {x | ∃ y, envelope z E x y ∧ ¬ E.r x y}

def rect (z : Base) (E : Setoid (Point s)) (A B : Set (Point s)) :=
  {p : Point s × Point s | envelope z E p.1 p.2 ∧ p.1 ∈ A ∧ p.2 ∈ B}

def widths : Bool → ℕ | false => 2 | true => 1
abbrev Triple (z : Base) (E : Setoid (Point s)) := ↥(constrained z E widths Set.univ)
def window {z : Base} {E : Setoid (Point s)} (A B : Set (Point s)) : Set (Triple z E) :=
  {t | (∀ i, coord (t.val false) i ∈ A) ∧ t.val true ∈ B}
def project {z : Base} {E : Setoid (Point s)} (i : Fin 2) (t : Triple z E) :
    Point s × Point s := (coord (t.val false) i, t.val true)

namespace Expected
def projections : Prop :=
  ∀ {s : Set Baire} (z : Base) (E : Setoid (Point s)), IsClosed s → domain z s →
    basic z (pairs E.r) → ∀ A B : Set (Point s), basic z A → basic z B →
    ∀ i : Fin 2,
    letI : TopologicalSpace (Point s) := tau z s 1
    letI : TopologicalSpace (Blocks s widths) := blockTopology z s widths
    ∃ f : ↥(window (z := z) (E := E) A B) → ↥(rect z E A B),
      (∀ t, (f t).val = project i t.val) ∧ Continuous f ∧ IsOpenMap f ∧ Function.Surjective f

def relative : Prop :=
  ∀ {s : Set Baire} (z : Base) (E : Setoid (Point s)), IsClosed s → domain z s →
    basic z (pairs E.r) → basic z (pairs E.r)ᶜ → envelope z E ≠ E.r →
    let Z := bad z E
    Z.Nonempty ∧ basic z Z ∧
    (∀ x y, envelope z E x y → (x ∈ Z ↔ y ∈ Z)) ∧
    letI : TopologicalSpace (Point s) := tau z s 1
    IsMeagre {p : ↥(rect z E Z Z) | E.r p.val.1 p.val.2}
end Expected
end
end PC2D1.FND06.RelativeMeager
