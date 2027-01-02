import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_05
namespace PC2D1.FND04.Filtration
open Modal
universe u

def realize {S : Finset Formula} (r : Edges S) : Model.{u} where
  W := ULift.{u} (VectorWorld S)
  inhabitedWorlds := ⟨⟨fun _ => false⟩⟩
  R x y := r x.down y.down = true
  val p := {x | label x.down p = true}

theorem evaluate_realize {S : Finset Formula} (r : Edges S) (A : Formula)
    (x : VectorWorld S) :
    evaluate r x A = true ↔ (realize.{u} r).Sat (show (realize.{u} r).W from ULift.up x) A := by
  induction A generalizing x with
  | atom p => rw [evaluate, Model.Sat]; rfl
  | box A ih =>
    rw [evaluate, decide_eq_true_eq, Model.Sat]
    exact ⟨fun h ⟨y⟩ e => (ih y).mp (h y e), fun h y e => (ih y).mpr (h ⟨y⟩ e)⟩
  | iff A B i j => rw [evaluate, beq_iff_eq, Bool.eq_iff_iff, i, j, Model.Sat]
  | _ => simp_all [evaluate, Model.Sat, ← Bool.not_eq_true, imp_iff_not_or]

open Classical in
noncomputable def profile (M : Model.{u}) (S : Finset Formula) (w : M.W) : VectorWorld S :=
  fun a => decide (M.Sat w a.val)

open Classical in
noncomputable def projected (M : Model.{u}) (S : Finset Formula) : Edges S :=
  fun x y => decide (∃ w v, profile M S w = x ∧ profile M S v = y ∧ M.R w v)

theorem agree (M : Model.{u}) {S : Finset Formula} {w v : M.W}
    (h : profile M S w = profile M S v) (A : Formula) (ha : A ∈ S) :
    M.Sat w A ↔ M.Sat v A := by
  have e := congrFun h ⟨A, ha⟩
  rw [Bool.eq_iff_iff] at e
  simpa only [profile, decide_eq_true_eq] using e

theorem transfer (M : Model.{u}) (S : Finset Formula) (A : Formula)
    (h : A.subformulas ⊆ S) (w : M.W) :
    evaluate (projected M S) (profile M S w) A = true ↔ M.Sat w A := by
  classical
  induction A generalizing w with
  | atom p =>
    have hp : Formula.atom p ∈ S := h (by simp [Formula.subformulas])
    simp only [evaluate, label, dite_eq_left hp, profile, decide_eq_true_eq]
  | bot | top => simp [evaluate, Model.Sat]
  | neg A ih =>
    rw [Formula.subformulas, Finset.insert_subset_iff] at h
    rw [evaluate, Model.Sat]
    simp [← Bool.not_eq_true, ih h.2]
  | box A ih =>
    rw [Formula.subformulas, Finset.insert_subset_iff] at h
    rw [evaluate, decide_eq_true_eq]
    constructor
    · intro hall
      rw [Model.Sat]
      intro v e
      apply (ih h.2 v).mp
      apply hall
      rw [projected, decide_eq_true_eq]
      exact ⟨w, v, rfl, rfl, e⟩
    · intro hw y edge
      rw [projected, decide_eq_true_eq] at edge
      obtain ⟨a, b, ea, rfl, e⟩ := edge
      have ha := (agree M ea (.box A) h.1).mpr hw
      rw [Model.Sat] at ha
      exact (ih h.2 b).mpr (ha b e)
  | conj A B i j | disj A B i j | imp A B i j | iff A B i j =>
    rw [Formula.subformulas, Finset.insert_subset_iff, Finset.union_subset_iff] at h
    rw [evaluate, Model.Sat]
    first
    | rw [beq_iff_eq, Bool.eq_iff_iff, i h.2.1, j h.2.2]
    | simp [← Bool.not_eq_true, i h.2.1, j h.2.2, imp_iff_not_or]

theorem search_correct (A : Formula) : search A = true ↔ Satisfiable.{u} A := by
  rw [search, decide_eq_true_eq]
  constructor
  · rintro ⟨r, x, h⟩
    exact ⟨realize r, ⟨x⟩, (evaluate_realize r A x).mp h⟩
  · rintro ⟨M, w, h⟩
    exact ⟨projected M A.subformulas, profile M A.subformulas w,
      (transfer M _ A (Finset.Subset.refl _) w).mpr h⟩

theorem smallModel (A : Formula) (h : Satisfiable.{u} A) :
    ∃ (M : Model.{u}) (inst : Fintype M.W) (w : M.W),
      M.Sat w A ∧ @Fintype.card M.W inst ≤ 2 ^ A.subformulas.card := by
  have hs := (search_correct A).mpr h
  rw [search, decide_eq_true_eq] at hs
  obtain ⟨r, x, hx⟩ := hs
  refine ⟨realize r, inferInstanceAs (Fintype (ULift.{u} (VectorWorld A.subformulas))),
    ⟨x⟩, (evaluate_realize r A x).mp hx, ?_⟩
  change Fintype.card (ULift.{u} (VectorWorld A.subformulas)) ≤ _
  simp [VectorWorld]

theorem testValid_correct (A : Formula) : testValid A = true ↔ Valid.{u} A := by
  rw [testValid, Bool.not_eq_true', ← Bool.not_eq_true, search_correct.{u}]
  constructor
  · intro h F V w
    by_contra hn
    apply h
    exact ⟨⟨F, V⟩, w, by rw [Model.Sat]; exact hn⟩
  · rintro h ⟨M, w, hw⟩
    rw [Model.Sat] at hw
    exact hw (h M.toFrame M.val w)

end PC2D1.FND04.Filtration

