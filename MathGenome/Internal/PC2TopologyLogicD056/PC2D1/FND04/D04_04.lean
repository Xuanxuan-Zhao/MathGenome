import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_03

namespace PC2D1.FND04.Modal

universe u

private def lifted (M : Model.{0}) : Model.{u} where
  W := ULift.{u} M.W
  inhabitedWorlds := ⟨⟨Classical.choice M.inhabitedWorlds⟩⟩
  R x y := M.R x.down y.down
  val p := {x | x.down ∈ M.val p}

private theorem liftedSat (M : Model.{0}) (A : Formula) (x : M.W) :
    (lifted.{u} M).Sat (ULift.up x) A ↔ M.Sat x A := by
  induction A generalizing x with
  | atom | top | bot => rfl
  | neg _ ih => exact not_congr (ih x)
  | conj _ _ i j => exact and_congr (i x) (j x)
  | disj _ _ i j => exact or_congr (i x) (j x)
  | imp _ _ i j => exact imp_congr (i x) (j x)
  | iff _ _ i j => exact iff_congr (i x) (j x)
  | box A ih =>
    simp only [Model.Sat]
    exact ⟨fun h y r => (ih y).mp (h (ULift.up y) r),
      fun h y r => (ih y.down).mpr (h y.down r)⟩

private theorem liftedCondition (M : Model.{0}) (s : Scheme) (h : s.condition M.toFrame) :
    s.condition (lifted.{u} M).toFrame := by
  cases s with
  | D =>
    intro x
    obtain ⟨y, hy⟩ := h x.down
    exact ⟨ULift.up y, hy⟩
  | T => exact fun x => h x.down
  | B => exact fun x y => h x.down y.down
  | four => exact fun x y z => h x.down y.down z.down
  | five => exact fun x y z => h x.down y.down z.down

theorem strongCompleteness (S : Set Scheme) :
    stronglyCompleteOn (schemeInstances S) (selectedFrames.{u} S) := by
  intro Γ A
  constructor
  · intro d M hM
    apply localSound d M
    rintro _ ⟨s, hs, B, rfl⟩
    exact (schemeCorrespondence s _).mpr (hM s hs) B
  intro consequence
  by_contra fail
  have c : Consistent (schemeInstances S) (insert A.neg Γ) := by
    intro bad
    have t : TheoremProof (schemeInstances S) (.imp (.imp A.neg .bot) A) :=
      .boolean (.imp (.imp (.neg (.atom 0)) .bot) (.atom 0))
        ⟨rfl, fun _ h => Classical.byContradiction h⟩ (fun _ => A)
    exact fail (.mp (.thm t) (deduction.mp bad))
  obtain ⟨w, hw⟩ := canonicalExtension c
  have hc : Consistent (schemeInstances S) ∅ :=
    fun d => c (d.weaken (Set.empty_subset _))
  let M := canonicalModel (schemeInstances S) ⟨w⟩
  have laws : selectedFrames S (lifted.{u} M).toFrame := by
    intro s hs
    obtain ⟨_, law⟩ := canonicalCondition hc s (fun B => .extra ⟨s, hs, B, rfl⟩)
    exact liftedCondition M s law
  have truth (B : Formula) : (lifted.{u} M).Sat (ULift.up w) B ↔ B ∈ w.val :=
    (liftedSat M B w).trans (canonicalTruth ⟨w⟩ w B)
  have a := consequence _ laws (ULift.up w)
    (fun B hb => (truth B).mpr (hw (Set.mem_insert_of_mem _ hb)))
  exact (w.property.neg_mem A).mp (hw (Set.mem_insert _ _)) ((truth A).mp a)

theorem modalCompactness (S : Set Scheme) : compactOn (selectedFrames.{u} S) := by
  intro Γ
  constructor
  · rintro ⟨M, hM, w, hw⟩ s sub
    exact ⟨M, hM, w, fun A h => hw A (sub h)⟩
  intro finite
  by_contra unsat
  have d : LocalProof (schemeInstances S) Γ .bot :=
    (strongCompleteness.{u} S Γ .bot).mpr (fun M hm w hw => unsat ⟨M, hm, w, hw⟩)
  obtain ⟨s, sub, ds⟩ := finiteSupport d
  obtain ⟨M, hm, w, hw⟩ := finite s sub
  exact (strongCompleteness S ↑s .bot).mp ds M hm w hw

theorem s4Frames : selectedFrames.{u} {.T, .four} = preorderFrame := by
  funext F
  apply propext
  constructor
  · exact fun h => ⟨h .T (by simp), h .four (by simp)⟩
  · intro h s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact h.1
    · exact h.2

theorem s5Frames : selectedFrames.{u} {.T, .four, .five} = equivalenceFrame := by
  funext F
  apply propext
  constructor
  · intro h
    have loops : ∀ x, F.R x x := h .T (by simp)
    have eucl := h .five (by simp)
    exact ⟨⟨loops, h .four (by simp)⟩, fun x y xy => eucl x y x xy (loops x)⟩
  · intro h s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2
    · exact fun x y z xy xz => h.1.2 y x z (h.2 x y xy) xz

theorem s4CompletenessCompactness :
    stronglyCompleteOn S4 preorderFrame.{u} ∧ compactOn preorderFrame.{u} := by
  rw [← s4Frames]
  exact ⟨strongCompleteness _, modalCompactness _⟩

theorem s5CompletenessCompactness :
    stronglyCompleteOn S5 equivalenceFrame.{u} ∧ compactOn equivalenceFrame.{u} := by
  rw [← s5Frames]
  exact ⟨strongCompleteness _, modalCompactness _⟩

end PC2D1.FND04.Modal
