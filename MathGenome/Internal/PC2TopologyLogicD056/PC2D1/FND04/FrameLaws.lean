import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FrameLaws
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Modal

namespace PC2D1.FND04.Modal

/-- Every failure can be detected using a single atom. Other atoms may
be given the same truth set since the instance does not mention them. -/
theorem frameCountervaluation (s : Scheme) (F : Frame) (h : ¬ s.condition F)
    (p : Atom) : ∃ (V : Atom → Set F.W) (x : F.W),
      ¬ (Model.mk F V).Sat x (s.apply (.atom p)) := by
  cases s <;> simp only [Scheme.condition, not_forall, not_exists, Classical.not_imp] at h
  · obtain ⟨x, dead⟩ := h
    refine ⟨fun _ => ∅, x, ?_⟩
    simp only [Scheme.apply, Model.Sat, Model.sat_dia]
    intro hd
    obtain ⟨y, e, _⟩ := hd (fun y e => (dead y e).elim)
    exact dead y e
  · obtain ⟨x, missing⟩ := h
    refine ⟨fun _ => {y | F.R x y}, x, ?_⟩
    simp only [Scheme.apply, Model.Sat]
    exact fun ht => missing (ht (fun _ e => e))
  · obtain ⟨x, y, xy, missing⟩ := h
    refine ⟨fun _ => {x}, x, ?_⟩
    simp only [Scheme.apply, Model.Sat, Model.sat_dia]
    intro hb
    obtain ⟨z, yz, hz⟩ := hb rfl y xy
    change z = x at hz
    exact missing (hz ▸ yz)
  · obtain ⟨x, y, z, xy, yz, missing⟩ := h
    refine ⟨fun _ => {w | F.R x w}, x, ?_⟩
    simp only [Scheme.apply, Model.Sat]
    exact fun hf => missing (hf (fun _ e => e) y xy z yz)
  · obtain ⟨x, y, z, xy, xz, missing⟩ := h
    refine ⟨fun _ => {z}, x, ?_⟩
    simp only [Scheme.apply, Model.Sat, Model.sat_dia]
    intro hf
    obtain ⟨w, yw, hw⟩ := hf ⟨z, xz, rfl⟩ y xy
    change w = z at hw
    exact missing (hw ▸ yw)

theorem frameCorrespondence (s : Scheme) (F : Frame) :
    (∀ A, F.Valid (s.apply A)) ↔ s.condition F := by
  constructor
  · intro validAll
    by_contra failure
    obtain ⟨V, x, refutes⟩ := frameCountervaluation s F failure 0
    exact refutes (validAll (.atom 0) V x)
  · intro law A V x
    cases s <;> simp only [Scheme.condition] at law <;>
      simp only [Scheme.apply, Model.Sat, Model.sat_dia]
    · obtain ⟨y, xy⟩ := law x
      exact fun box => ⟨y, xy, box y xy⟩
    · exact fun box => box x (law x)
    · exact fun hx y xy => ⟨x, law x y xy, hx⟩
    · exact fun box y xy z yz => box z (law x y z xy yz)
    · rintro ⟨z, xz, hz⟩ y xy
      exact ⟨z, law x y z xy xz, hz⟩

end PC2D1.FND04.Modal
