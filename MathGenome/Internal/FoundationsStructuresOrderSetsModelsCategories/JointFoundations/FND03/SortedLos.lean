import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Sorted

namespace JointFoundations.FND03.Sorted
open Filter
universe u v w z i

variable {L : Signature.{u,v}} {I : Type i} {V : Type z} {τ : V → L.S}

theorem eval_product (F : Filter I) (M : I → Model.{u,v,w} L)
    (ρ : ∀ i, Assignment (M i) τ) (σ : Assignment (reducedProduct F M) τ)
    (h : ∀ x, σ x = classOf F (D := fun i => (M i).D (τ x)) (fun i => ρ i x))
    {s : L.S} (t : Term L τ s) :
    eval (reducedProduct F M) σ t =
      classOf F (D := fun i => (M i).D s) (fun i => eval (M i) (ρ i) t) := by
  induction t with
  | var x => exact h x
  | app f t ih =>
    simp only [eval, ih]
    exact func_class L I F M _ _ _ f (fun j i => eval (M i) (ρ i) (t j))

theorem satisfies_ultraproduct (U : Ultrafilter I) (M : I → Model.{u,v,w} L)
    (ρ : ∀ i, Assignment (M i) τ) (σ : Assignment (reducedProduct U.toFilter M) τ)
    (h : ∀ x, σ x = classOf U.toFilter (D := fun i => (M i).D (τ x)) (fun i => ρ i x))
    {Γ : List L.S} (φ : BFormula L τ Γ)
    (η : ∀ i, Bound (M i) Γ) (ξ : Bound (reducedProduct U.toFilter M) Γ)
    (e : ∀ j, ξ j = classOf U.toFilter (D := fun i => (M i).D (Γ.get j)) (fun i => η i j)) :
    Satisfies (reducedProduct U.toFilter M) σ φ ξ ↔
      ∀ᶠ i in U.toFilter, Satisfies (M i) (ρ i) φ (η i) := by
  have term : ∀ {Δ : List L.S} (b : ∀ i, Bound (M i) Δ)
      (c : Bound (reducedProduct U.toFilter M) Δ)
      (_ : ∀ j, c j = classOf U.toFilter (D := fun i => (M i).D (Δ.get j)) (fun i => b i j))
      {s} (t : Term L (context (L := L) τ Δ) s),
      eval (reducedProduct U.toFilter M) (env _ σ c) t =
        classOf U.toFilter (D := fun i => (M i).D s)
          (fun i => eval (M i) (env (M i) (ρ i) (b i)) t) := by
    intro Δ b c hc s t
    refine eval_product U.toFilter M (fun i => env (M i) (ρ i) (b i)) _ ?_ t
    rintro (x|j)
    · exact h x
    · exact hc j
  induction φ with
  | bot => simp only [Satisfies, eventually_const]
  | eq t r =>
    simp only [Satisfies, term η ξ e]
    exact class_eq I U.toFilter _ _ _
  | rel R t =>
    simp only [Satisfies, term η ξ e]
    exact rel_class L I U.toFilter M _ _ R
      (fun j i => eval (M i) (env (M i) (ρ i) (η i)) (t j))
  | imp p q hp hq =>
    simp only [Satisfies, hp η ξ e, hq η ξ e, Ultrafilter.eventually_imp]
  | @ex Δ s p ih =>
    simp only [Satisfies]
    have step (b : ∀ i, (M i).D s) :=
      ih (fun i => cons (M i) (b i) (η i))
        (cons _ (s := s) (classOf U.toFilter b) ξ)
        (by
          intro j
          refine Fin.cases ?_ (fun k => ?_) j
          · rfl
          · exact e k)
    constructor
    · rintro ⟨x, hx⟩
      let b := rep U.toFilter (D := fun i => (M i).D s) x
      have hb : classOf U.toFilter b = x :=
        @Quotient.out_eq _ (productSetoid U.toFilter (fun i => (M i).D s)) x
      have hs := step b
      rw [hb] at hs
      exact (hs.mp hx).mono fun i hi => ⟨b i, hi⟩
    · intro hex
      let inst : ∀ i, Nonempty ((M i).D s) := fun i => (M i).inhabitedSort s
      let b := fun i => Classical.epsilon fun x : (M i).D s =>
        Satisfies (M i) (ρ i) p (cons (M i) x (η i))
      exact ⟨classOf U.toFilter b, (step b).mpr
        (hex.mono fun _ hi => Classical.epsilon_spec hi)⟩

theorem holds_ultraproduct {L : Signature.{u,v}} {I : Type i} (U : Ultrafilter I)
    (M : I → Model.{u,v,w} L) {V : Type z} {τ : V → L.S}
    (φ : Formula L τ) (ρ : ∀ i, Assignment (M i) τ) :
    Holds (reducedProduct U.toFilter M) φ
      (fun x => classOf U.toFilter (D := fun i => (M i).D (τ x)) (fun i => ρ i x)) ↔
    ∀ᶠ i in U.toFilter, Holds (M i) φ (ρ i) :=
  satisfies_ultraproduct U M ρ _ (fun _ => rfl) φ
    (fun _ j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)

theorem holds_diagonal {L : Signature.{u,v}} {I : Type i} (U : Ultrafilter I)
    (M : Model.{u,v,w} L) {V : Type z} {τ : V → L.S}
    (φ : Formula L τ) (ρ : Assignment M τ) :
    Holds (ultrapower U M) φ (fun x => diagonal U (ρ x)) ↔ Holds M φ ρ :=
  (holds_ultraproduct U (fun _ => M) φ (fun _ => ρ)).trans eventually_const

theorem diagonal_injective {I : Type i} (U : Ultrafilter I) {S : Type w} :
    Function.Injective (diagonal U (S := S)) := by
  intro x y h
  exact eventually_const.mp ((class_eq I U.toFilter (fun _ => S)
    (fun _ => x) (fun _ => y)).mp h)

end JointFoundations.FND03.Sorted
