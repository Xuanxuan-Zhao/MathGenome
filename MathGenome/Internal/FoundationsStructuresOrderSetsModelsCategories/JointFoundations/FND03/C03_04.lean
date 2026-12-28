import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SatExt
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SizedSat
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BackForth
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C03_04

open FirstOrder FirstOrder.Language Cardinal
universe u v w z t
namespace JointFoundations.FND03

theorem saturationExistence : Specs.JointFoundations.FND03.saturationExistence_type.{u,v,w,z} :=
  ⟨saturatedExtension, @sizedSat⟩

theorem saturationExtension : Specs.JointFoundations.FND03.saturationExtension_type.{u,v,w,z,t} :=
  ⟨@IsPartialElementary.forth, @IsPartialElementary.back, @IsPartialElementary.extendEquiv⟩

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}}

theorem saturatedUnique (hM : IsSaturated L M κ) (hN : IsSaturated L N κ)
    (m : lift.{t} #M = lift.{w} κ) (n : lift.{t} #N = lift.{z} κ)
    (h : M ≅[L] N) : Nonempty (M ≃[L] N) := by
  let f : ↥(∅ : Set M) → N := fun a => False.elim a.property
  have hf : IsPartialElementary L ∅ f := by
    intro k a φ
    -- Every assignment into the empty domain permits relabeling into Empty.
    let g : Fin k → Empty := fun i => False.elim (a i).property
    have hs := h.realize_sentence (φ.relabel g)
    change (φ.relabel g).Realize (default : Empty → M) ↔
      (φ.relabel g).Realize (default : Empty → N) at hs
    rw [Formula.realize_relabel, Formula.realize_relabel] at hs
    have : IsEmpty (Fin k) := ⟨fun i => (a i).property⟩
    rwa [Subsingleton.elim (fun i => (a i).val) ((default : Empty → M) ∘ g),
      Subsingleton.elim (f ∘ a) ((default : Empty → N) ∘ g)]
  have small : lift.{t} #(∅ : Set M) < lift.{w} κ := by
    rw [← m, lift_lt, mk_eq_zero]
    exact pos_of_ne_zero (mk_ne_zero M)
  obtain ⟨e, _⟩ := IsPartialElementary.extendEquiv hM hN m n hf small
  exact ⟨e⟩

theorem stronglyHomogeneous (hM : IsSaturated L M κ) (m : lift.{t} #M = lift.{w} κ)
    {A : Set M} {f : A → M} (hf : IsPartialElementary L A f)
    (small : lift.{t} #A < lift.{w} κ) :
    ∃ e : M ≃[L] M, ∀ a : A, e a = f a :=
  IsPartialElementary.extendEquiv hM hM m m hf small

end JointFoundations.FND03
