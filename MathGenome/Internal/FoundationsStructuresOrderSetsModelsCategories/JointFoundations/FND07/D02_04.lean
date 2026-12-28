import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.FrameQuotient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OpenClosedLocales

open CategoryTheory
universe u v

namespace JointFoundations.FND07

theorem quotientLocaleMono {L M : Type u} [Order.Frame L] [Order.Frame M]
    (q : FrameHom L M) (hq : Function.Surjective q) :
    Mono ((Frm.ofHom q).op : Locale.of M ⟶ Locale.of L) := by
  constructor
  intro Z f g h
  apply Quiver.Hom.unop_inj
  apply Frm.ext
  intro y
  obtain ⟨x, rfl⟩ := hq y
  exact congrArg (fun t : Z ⟶ Locale.of L => t.unop.hom x) h

theorem sublocaleFactorization {L : Type u} [Order.Frame L] (j k : Nucleus L) :
    j ≤ k ↔ ∃! p : FrameHom (Set.range j) (Set.range k),
      Function.Surjective p ∧ p.comp j.restrict = k.restrict := by
  constructor
  · intro h
    obtain ⟨p, _, hp, hs⟩ := nucleusFactor j k h
    refine ⟨p, ⟨hs, hp⟩, ?_⟩
    intro f hf
    apply FrameHom.ext
    intro y
    obtain ⟨x, rfl⟩ := (nucleusProjection j).1 y
    exact DFunLike.congr_fun (hf.2.trans hp.symm) x
  · rintro ⟨p, ⟨_, hp⟩, _⟩
    apply (nucleusOrder j k).2.mpr
    funext x
    have hj : j.restrict (j x) = j.restrict x := Subtype.ext (j.idempotent x)
    have hk : k.restrict (j x) = k.restrict x := by
      rw [← hp]
      exact congrArg p hj
    exact congrArg Subtype.val hk

theorem nucleiAndSublocales : Specs.nucleiAndSublocales.{u,v} :=
  ⟨@nucleusCharacterization, @nucleusFixed, @fixedFrameInf, @fixedFrameSup,
    @nucleusProjection, @frameQuotient, @quotientLocaleMono, @nucleusOrder,
    @nucleusFactor, @sublocaleFactorization, @Frames.openSublocale,
    @Frames.closedSublocale, @Frames.openSubspace, @Frames.closedSubspace⟩

end JointFoundations.FND07
