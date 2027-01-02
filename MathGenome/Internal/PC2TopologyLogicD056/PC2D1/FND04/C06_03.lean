import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D04_04
import Mathlib.Data.Set.Countable

namespace PC2D1.FND04.Intuitionistic.C06_03
universe u v
variable {P : Type u} {Γ : Set (Formula P)} {C : Formula P}

def boxTranslation := @translate.{u}

theorem numbering (C : Formula P) (hg : Γ.Finite) :
    ∃ f : P → Modal.Atom, Set.InjOn f (vocabulary Γ C) := by
  have hf : ∀ A : Formula P, (letters A).Finite := by
    intro A
    induction A with
    | atom | bot => simp [letters]
    | conj A B ha hb | disj A B ha hb | imp A B ha hb =>
      rw [letters]
      exact ha.union hb
  exact Set.countable_iff_exists_injOn.mp
    ((hg.insert C).biUnion fun A _ => hf A).countable

section
variable {W : Type v} [Preorder W] [Nonempty W]

private def asModal (U : Modal.Atom → Set W) : Modal.Model where
  W := W
  inhabitedWorlds := inferInstance
  R := (· ≤ ·)
  val := U

private theorem truth (V : Valuation P W) (U : Modal.Atom → Set W)
    (f : P → Modal.Atom) (A : Formula P)
    (agree : ∀ p ∈ letters A, ∀ w : W, w ∈ V.atoms p ↔ ∀ v, w ≤ v → v ∈ U (f p))
    (w : W) :
    w ∈ forcing V A ↔ (asModal U).Sat w (translate f A) := by
  induction A generalizing w with
  | atom p =>
    simp only [forcing, translate, Modal.Model.Sat]
    exact agree p (by simp [letters]) w
  | bot => simp [forcing, translate, Modal.Model.Sat]
  | conj A B ha hb | disj A B ha hb | imp A B ha hb =>
    rw [letters] at agree
    specialize ha (fun p hp => agree p (.inl hp))
    specialize hb (fun p hp => agree p (.inr hp))
    simp only [forcing, Set.mem_inter_iff, Set.mem_union, implication, Set.mem_setOf_eq,
      translate, Modal.Model.Sat, ha, hb]
    <;> rfl
end

theorem embedding (hg : Γ.Finite) (f : P → Modal.Atom)
    (hi : Set.InjOn f (vocabulary Γ C)) :
    Derives Γ C ↔ Modal.LocalProof Modal.S4 (translate f '' Γ) (translate f C) := by
  rw [Modal.s4CompletenessCompactness.{u}.1 _ _]
  constructor
  · intro d M hM w hw
    letI : Preorder M.W := {
      le := M.R
      le_refl := hM.1
      le_trans := hM.2 }
    let V : Valuation P M.W := {
      atoms := fun p => {x | ∀ y, M.R x y → y ∈ M.val (f p)}
      upward := fun _ _ _ h a z hz => a z (hM.2 _ _ _ h hz) }
    have eqv (A : Formula P) : w ∈ forcing V A ↔ M.Sat w (translate f A) :=
      truth V M.val f A (fun _ _ _ => Iff.rfl) w
    exact (eqv C).mp (C06_01.sound V d w fun A ha =>
      (eqv A).mpr (hw _ ⟨A, ha, rfl⟩))
  · intro d
    by_contra hn
    obtain ⟨W, ord, ne, V, r, _, _, _, hr, hc⟩ := C06_02.small hg hn
    let U : Modal.Atom → Set W :=
      fun n => {w | ∃ p ∈ vocabulary Γ C, f p = n ∧ w ∈ V.atoms p}
    have agree (p : P) (hp : p ∈ vocabulary Γ C) (w : W) :
        w ∈ V.atoms p ↔ ∀ v, w ≤ v → v ∈ U (f p) := by
      constructor
      · intro h v hv
        exact ⟨p, hp, rfl, V.upward p hv h⟩
      · intro h
        obtain ⟨q, hq, he, hmem⟩ := h w le_rfl
        exact (hi hq hp he) ▸ hmem
    have eqv (A : Formula P) (ha : A ∈ insert C Γ) :
        r ∈ forcing V A ↔ (asModal U).Sat r (translate f A) :=
      truth V U f A (fun p hp => agree p (Set.mem_iUnion₂.mpr ⟨A, ha, hp⟩)) r
    apply hc
    apply (eqv C (Set.mem_insert _ _)).mpr
    apply d (asModal U) ⟨fun _ => le_rfl, fun _ _ _ => le_trans⟩ r
    rintro _ ⟨A, ha, rfl⟩
    exact (eqv A (Set.mem_insert_of_mem _ ha)).mp (hr A ha)

theorem numberedEmbedding {Γ : Set (Formula Modal.Atom)} {C : Formula Modal.Atom}
    (hg : Γ.Finite) :
    Derives Γ C ↔ Modal.LocalProof Modal.S4 (translate id '' Γ) (translate id C) :=
  embedding hg id (fun _ _ _ _ h => h)

end PC2D1.FND04.Intuitionistic.C06_03
