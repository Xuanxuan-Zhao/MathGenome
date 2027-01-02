import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_14
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.GLFour
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MaxModal
import Mathlib.Data.Set.Finite.Powerset

namespace PC2D1.FND04.Modal
universe u
open Formula

namespace GLFiltration

private theorem omitFormula {Γ : Set Formula} {A : Formula}
    (h : ¬ LocalProof GL Γ A) :
    ∃ Δ, Γ ⊆ Δ ∧ MaximalConsistent GL Δ ∧ A ∉ Δ := by
  have c : Consistent GL (insert A.neg Γ) := by
    intro d
    have t : TheoremProof GL (imp (imp A.neg bot) A) :=
      .boolean (imp (imp (neg (atom 0)) bot) (atom 0))
        ⟨rfl, fun _ f => Classical.byContradiction f⟩ (fun _ => A)
    exact h (.mp (.thm t) (deduction.mp d))
  obtain ⟨Δ, s, m⟩ := extendMaximal c
  exact ⟨Δ, (Set.subset_insert _ _).trans s, m, (m.neg_mem A).mp (s (Set.mem_insert _ _))⟩

private theorem missingBox {Γ : Set Formula} (m : MaximalConsistent GL Γ)
    {A : Formula} (h : box A ∉ Γ) :
    ∃ Δ, MaximalConsistent GL Δ ∧ A ∉ Δ ∧ box A ∈ Δ ∧
      ∀ C : Formula, box C ∈ Γ → C ∈ Δ ∧ box C ∈ Δ := by
  let T : Set Formula := {B | box B ∈ Γ}
  have nd : ¬ LocalProof GL (insert (box A) T) A := by
    intro d
    have b := (boxPremises (deduction.mp d)).weaken
      (show box '' T ⊆ Γ by rintro _ ⟨B, hb, rfl⟩; exact hb)
    have l : TheoremProof GL (lob A) := .extra ⟨A, rfl⟩
    exact h (closed m (.mp (.thm l) b))
  obtain ⟨Δ, s, n, a⟩ := omitFormula nd
  have inc : T ⊆ Δ := (Set.subset_insert _ _).trans s
  exact ⟨Δ, n, a, s (Set.mem_insert _ _), fun C hc =>
    ⟨inc hc, inc (closed (A := box (box C)) m (.mp (.thm (glFour C)) (.hyp hc)))⟩⟩

variable {S : Finset Formula}

def restrictions (S : Finset Formula) : Set (Set Formula) :=
  {w | ∃ Γ, MaximalConsistent GL Γ ∧ w = Γ ∩ (S : Set Formula)}

abbrev World (S : Finset Formula) := ULift.{u} ↥(restrictions S)

private theorem finiteWorld (S : Finset Formula) : Finite (World.{u} S) := by
  have fs : (restrictions S).Finite := (S.finite_toSet.powerset).subset (by
    rintro w ⟨Γ, _, rfl⟩
    exact Set.inter_subset_right)
  have : Finite ↥(restrictions S) := fs
  infer_instance

noncomputable def rep (x : World S) : Set Formula := x.down.property.choose

private theorem maximal (x : World S) : MaximalConsistent GL (rep x) :=
  x.down.property.choose_spec.1

def point (S : Finset Formula) {Γ : Set Formula} (m : MaximalConsistent GL Γ) :
    World S := ⟨⟨Γ ∩ (S : Set Formula), Γ, m, rfl⟩⟩

private theorem atPoint {Γ : Set Formula} (m : MaximalConsistent GL Γ)
    {A : Formula} (ha : A ∈ S) : A ∈ rep (point.{u} S m) ↔ A ∈ Γ := by
  have e : Γ ∩ (S : Set Formula) = rep (point.{u} S m) ∩ (S : Set Formula) :=
    (point.{u} S m).down.property.choose_spec.2
  exact ⟨fun h => (show A ∈ Γ ∩ (S : Set Formula) from e.symm ▸
    (show A ∈ rep (point.{u} S m) ∩ (S : Set Formula) from ⟨h, ha⟩)).1,
    fun h => (show A ∈ rep (point.{u} S m) ∩ (S : Set Formula) from e ▸
      (show A ∈ Γ ∩ (S : Set Formula) from ⟨h, ha⟩)).1⟩

def edge (x y : World S) : Prop :=
  (∀ C, C ∈ S → box C ∈ S → box C ∈ rep x → C ∈ rep y ∧ box C ∈ rep y) ∧
  ∃ C, C ∈ S ∧ box C ∈ S ∧ box C ∉ rep x ∧ box C ∈ rep y

theorem edgeTrans (x y z : World S) (h : edge x y) (k : edge y z) : edge x z := by
  obtain ⟨C, r, s, a, b⟩ := h.2
  exact ⟨fun D q t d => k.1 D q t (h.1 D q t d).2, C, r, s, a, (k.1 C r s b).2⟩

theorem edgeIrrefl (x : World S) : ¬ edge x x := by
  rintro ⟨_, C, _, _, a, b⟩
  exact a b

private theorem successor (x : World.{u} S) {A : Formula} (b : box A ∈ S)
    (a : A ∈ S) (h : box A ∉ rep x) :
    ∃ y : World.{u} S, edge x y ∧ A ∉ rep y := by
  obtain ⟨Δ, m, n, p, k⟩ := missingBox (maximal x) h
  refine ⟨point S m, ⟨?_, A, a, b, h, (atPoint m b).mpr p⟩, fun h' =>
    n ((atPoint m a).mp h')⟩
  intro C c t d
  exact ⟨(atPoint m c).mpr (k C d).1, (atPoint m t).mpr (k C d).2⟩

noncomputable def model (w : World.{u} S) : Model.{u} where
  W := World.{u} S
  inhabitedWorlds := ⟨w⟩
  R := edge
  val p := {x | atom p ∈ rep x}

private theorem selfMem (A : Formula) : A ∈ A.subformulas := by
  cases A <;> simp [subformulas]

theorem truth (w : World.{u} S) (A : Formula) (s : A.subformulas ⊆ S)
    (x : World.{u} S) : (model w).Sat x A ↔ A ∈ rep x := by
  induction A generalizing x with
  | atom => rfl
  | bot => exact iff_of_false id (booleanMembership (maximal x)).1
  | top => exact iff_of_true trivial (booleanMembership (maximal x)).2.1
  | neg A i =>
    change (¬ (model w).Sat x A) ↔ neg A ∈ rep x
    rw [(maximal x).neg_mem, i (fun _ h => s (Finset.mem_insert_of_mem h)) x]
  | conj A B i j | disj A B i j | imp A B i j | iff A B i j =>
    have l : A.subformulas ⊆ S := fun _ h =>
      s (Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl h)))
    have r : B.subformulas ⊆ S := fun _ h =>
      s (Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr h)))
    simp only [Model.Sat, i l x, j r x, (maximal x).conj_mem, (maximal x).disj_mem,
      (maximal x).imp_mem, (maximal x).iff_mem]
  | box A i =>
    have l : A.subformulas ⊆ S := fun _ h => s (Finset.mem_insert_of_mem h)
    have a := l (selfMem A)
    have b := s (selfMem (box A))
    change (∀ y : World.{u} S, edge x y → (model w).Sat y A) ↔ box A ∈ rep x
    constructor
    · intro h
      by_contra n
      obtain ⟨y, e, f⟩ := successor x b a n
      exact f ((i l y).mp (h y e))
    · intro h y e
      exact (i l y).mpr ((show edge x y from e).1 A a b h).1

private theorem fromEmpty {A : Formula} (d : LocalProof GL ∅ A) : TheoremProof GL A := by
  induction d with
  | hyp h => exact False.elim h
  | thm t => exact t
  | mp _ _ i j => exact .mp i j

end GLFiltration

open GLFiltration in
theorem glFiniteCompleteness (A : Formula) : TheoremProof GL A ↔
    ∀ F : Frame.{u}, Finite F.W →
      (∀ x y z, F.R x y → F.R y z → F.R x z) →
      (∀ x, ¬ F.R x x) → F.Valid A := by
  refine ⟨fun d => glSound d, ?_⟩
  intro valid
  by_contra n
  obtain ⟨Γ, _, m, h⟩ := omitFormula (Γ := ∅) (A := A) (fun d => n (fromEmpty d))
  let w := point.{u} A.subformulas m
  have sat : (model w).Sat w A :=
    valid (model w).toFrame (finiteWorld A.subformulas) edgeTrans edgeIrrefl (model w).val w
  exact h ((atPoint.{u} m (selfMem A)).mp ((truth w A (Finset.Subset.refl _) w).mp sat))

end PC2D1.FND04.Modal
