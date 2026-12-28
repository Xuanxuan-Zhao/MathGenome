import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.ElementaryMaps

open FirstOrder FirstOrder.Language
universe u v w t u' v' w' t' z
namespace JointFoundations.FND03

section
variable {L : Language.{u,v}} {ι : Type t} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h => (f i j h).toEmbedding]

local notation "inc" => Language.DirectLimit.of L ι G (fun i j h => ElementaryEmbedding.toEmbedding (f i j h))

/-- Simultaneous induction over all stages. The primitive quantifier is universal. -/
theorem directLimitRealize {α : Type z} {n : ℕ} (p : L.BoundedFormula α n)
    (i : ι) (s : α → G i) (a : Fin n → G i) :
    p.Realize (inc i ∘ s) (inc i ∘ a) ↔ p.Realize s a := by
  induction p generalizing i with
  | falsum => rfl
  | equal =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq (inc i)]
  | rel =>
    simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel (inc i) _ _
  | imp _ _ ih₁ ih₂ =>
    rw [BoundedFormula.Realize, ih₁, ih₂, BoundedFormula.Realize]
  | all p ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro h x
      rw [← ih i, Fin.comp_snoc]
      exact h (inc i x)
    · intro h y
      obtain ⟨j, b, rfl⟩ := Language.DirectLimit.exists_of y
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      have hi : inc k ∘ f i k hik = (inc i : G i → _) :=
        funext fun _ => Language.DirectLimit.of_f (f := fun i j h => (f i j h).toEmbedding)
      have hj : inc k (f j k hjk b) = inc j b :=
        Language.DirectLimit.of_f (f := fun i j h => (f i j h).toEmbedding)
      have hk := ((f i k hik).map_boundedFormula p.all s a).mpr
        (BoundedFormula.realize_all.mpr h)
      have ht := (ih k _ _).mpr (BoundedFormula.realize_all.mp hk (f j k hjk b))
      rw [Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc, hi, hj] at ht
      exact ht

end

theorem directLimitElementary :
  ∀ {L : Language.{u,v}} {ι : Type t} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (G : ι → Type w) [∀ i, L.Structure (G i)] [∀ i, Nonempty (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h => (f i j h).toEmbedding],
    let g := fun i j h => (f i j h).toEmbedding
    Nonempty (Language.DirectLimit G g) ∧
      ∀ i, ∃ e : G i ↪ₑ[L] Language.DirectLimit G g, ∀ x, e x = Language.DirectLimit.of L ι G g i x := by
  intro L ι _ _ _ G _ hG f _
  dsimp only
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨(hG i).map (Language.DirectLimit.of L ι G _ i), ?_⟩
  intro j
  refine ⟨⟨Language.DirectLimit.of L ι G _ j, ?_⟩, fun _ => rfl⟩
  intro n p a
  have h := directLimitRealize G f p j a default
  rw [Unique.eq_default (_ ∘ (default : Fin 0 → G j))] at h
  exact h

theorem cofinalReductLimit :
  ∀ {L : Language.{u,v}} {K : Language.{u',v'}} (φ : L →ᴸ K)
    {ι : Type t} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {κ : Type t'} [Preorder κ] [Nonempty κ] [IsDirectedOrder κ]
    (G : ι → Type w) [∀ i, K.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[K] G j) [DirectedSystem G fun i j h => f i j h]
    (H : κ → Type w') [∀ i, L.Structure (H i)]
    (g : ∀ i j, i ≤ j → H i ↪[L] H j) [DirectedSystem H fun i j h => g i j h]
    (r : κ →o ι) (_ : ∀ i, ∃ j, i ≤ r j),
    letI : ∀ i, L.Structure (G i) := fun i => φ.reduct (G i)
    letI : L.Structure (Language.DirectLimit G f) := φ.reduct (Language.DirectLimit G f)
    ∀ (e : ∀ j, H j ≃[L] G (r j)),
    (∀ i j h x, e j (g i j h x) = f (r i) (r j) (r.monotone h) (e i x)) →
    ∃ E : Language.DirectLimit H g ≃[L] Language.DirectLimit G f,
      ∀ j x, E (Language.DirectLimit.of L κ H g j x) = Language.DirectLimit.of K ι G f (r j) (e j x) := by
  intro L K φ ι _ _ _ κ _ _ _ G _ f _ H _ g _ r hr
  let stages : ∀ i, L.Structure (G i) := fun i => φ.reduct (G i)
  let limitStr : L.Structure (Language.DirectLimit G f) := φ.reduct (Language.DirectLimit G f)
  intro e he
  let d (i : ι) : G i ↪[L] Language.DirectLimit G f :=
    { toFun := Language.DirectLimit.of K ι G f i
      inj' := (Language.DirectLimit.of K ι G f i).injective
      map_fun' := fun F x => (Language.DirectLimit.of K ι G f i).map_fun (φ.onFunction F) x
      map_rel' := fun R x => (Language.DirectLimit.of K ι G f i).map_rel (φ.onRelation R) x }
  let a (j : κ) := (d (r j)).comp (e j).toEmbedding
  have ha : ∀ i j h x, a j (g i j h x) = a i x := by
    intro i j h x
    change Language.DirectLimit.of K ι G f (r j) (e j (g i j h x)) =
      Language.DirectLimit.of K ι G f (r i) (e i x)
    rw [he, Language.DirectLimit.of_f]
  let b := Language.DirectLimit.lift L κ H g a ha
  have hb : Function.Surjective b := by
    intro y
    obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of y
    obtain ⟨j, hij⟩ := hr i
    refine ⟨Language.DirectLimit.of L κ H g j ((e j).symm (f i (r j) hij x)), ?_⟩
    change Language.DirectLimit.of K ι G f (r j) (e j ((e j).symm (f i (r j) hij x))) = _
    rw [FirstOrder.Language.Equiv.apply_symm_apply, Language.DirectLimit.of_f]
  exact ⟨⟨_root_.Equiv.ofBijective b ⟨b.injective, hb⟩, b.map_fun', b.map_rel'⟩,
    fun _ _ => rfl⟩

end JointFoundations.FND03
