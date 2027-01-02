import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_01

namespace PC2D1.FND04.Modal

universe u
open Formula
variable {E Γ Δ : Set Formula} {A B : Formula}

theorem Formula.sat_boolean_subst (M : Model) (w : M.W) (σ : Atom → Formula)
    (C : Formula) (h : C.depth = 0) :
    M.Sat w (C.subst σ) ↔ C.boolEval (fun p => M.Sat w (σ p)) := by
  induction C with
  | atom | bot | top => simp [subst, Model.Sat, boolEval]
  | neg _ ih => simp only [subst, Model.Sat, boolEval, ih h]
  | box => simp [depth] at h
  | conj _ _ i j | disj _ _ i j | imp _ _ i j | iff _ _ i j =>
    simp only [depth, Nat.max_eq_zero_iff] at h
    simp only [subst, Model.Sat, boolEval, i h.1, j h.2]

theorem TheoremProof.valid (d : TheoremProof E A) (F : Frame)
    (h : ∀ C ∈ E, F.Valid C) : F.Valid A := by
  induction d with
  | boolean C ht σ =>
    intro V w
    exact (C.sat_boolean_subst (Model.mk F V) w σ ht.1).mpr (ht.2 _)
  | distribution =>
    intro V w
    simp only [Model.Sat]
    exact fun f a v e => f v e (a v e)
  | extra he => exact h _ he
  | mp _ _ i j =>
    intro V w
    have f := i V w
    rw [Model.Sat] at f
    exact f (j V w)
  | nec _ i =>
    intro V w
    rw [Model.Sat]
    exact fun v _ => i V v

theorem localSound (d : LocalProof E Γ A) :
    LocalConsequence.{u} (fun F => ∀ C ∈ E, F.Valid C) Γ A := by
  intro M h w hw
  induction d with
  | hyp ha => exact hw _ ha
  | thm t => exact t.valid M.toFrame h M.val w
  | mp _ _ i j =>
    rw [Model.Sat] at i
    exact i j

theorem kSound (d : LocalProof K Γ A) :
    LocalConsequence.{u} (fun _ => True) Γ A :=
  fun M _ => localSound d M (fun _ he => False.elim he)

theorem localNecFails (p : Atom) :
    ¬ LocalProof K {Formula.atom p} (.box (.atom p)) := by
  let M : Model := {
    W := Bool
    inhabitedWorlds := ⟨false⟩
    R := fun x y => x = false ∧ y = true
    val := fun _ => {false} }
  intro d
  have h := kSound d M trivial false (by
    intro C hc
    obtain rfl : C = atom p := hc
    rw [Model.Sat]
    exact rfl)
  rw [Model.Sat] at h
  have bad := h true ⟨rfl, rfl⟩
  rw [Model.Sat] at bad
  exact Bool.noConfusion (show true = false from bad)

theorem boxPremises (d : LocalProof E Γ B) :
    LocalProof E (Formula.box '' Γ) (.box B) := by
  induction d with
  | hyp h => exact .hyp ⟨_, h, rfl⟩
  | thm t => exact .thm (.nec t)
  | mp _ _ i j => exact .mp (.mp (.thm (.distribution _ _)) i) j

theorem LocalProof.weaken (d : LocalProof E Γ A) (inc : Γ ⊆ Δ) :
    LocalProof E Δ A := by
  induction d with
  | hyp h => exact .hyp (inc h)
  | thm t => exact .thm t
  | mp _ _ i j => exact .mp i j

theorem TheoremProof.identityImp (A : Formula) : TheoremProof E (.imp A A) := by
  exact .boolean (.imp (.atom 0) (.atom 0))
    ⟨rfl, fun _ h => h⟩ (fun _ => A)

theorem LocalProof.prefixImp (A : Formula) (d : LocalProof E Γ B) :
    LocalProof E Γ (.imp A B) := by
  have t : TheoremProof E (.imp B (.imp A B)) :=
    .boolean (.imp (.atom 0) (.imp (.atom 1) (.atom 0)))
      ⟨rfl, fun _ b _ => b⟩ (fun | 0 => B | _ => A)
  exact .mp (.thm t) d

theorem TheoremProof.distributeImp (A B C : Formula) :
    TheoremProof E (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))) := by
  exact .boolean
    (.imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (.atom 1)) (.imp (.atom 0) (.atom 2))))
    ⟨rfl, fun _ f g a => f a (g a)⟩ (fun | 0 => A | 1 => B | _ => C)

theorem deduction :
    LocalProof E (insert A Γ) B ↔ LocalProof E Γ (.imp A B) := by
  constructor
  · intro d
    induction d with
    | hyp h =>
      rcases Set.mem_insert_iff.mp h with rfl | h
      · exact .thm (.identityImp _)
      · exact LocalProof.prefixImp _ (.hyp h)
    | thm t => exact LocalProof.prefixImp _ (.thm t)
    | mp _ _ i j => exact .mp (.mp (.thm (.distributeImp _ _ _)) i) j
  · intro d
    exact .mp (d.weaken (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _))

end PC2D1.FND04.Modal
