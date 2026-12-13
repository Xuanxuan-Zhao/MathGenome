import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesOpen
import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v
namespace GeoVolumeTwo.DesOpen

private theorem sheafFor {ι : Type v} {T : Scheme.{u}} {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ T) (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T)
    {P : Scheme.{u}ᵒᵖ ⥤ Type*} (hP : Presieve.IsSheaf Scheme.fpqcTopology P) :
    (Presieve.ofArrows X f).IsSheafFor P :=
  (Presieve.isSheafFor_iff_generate _).2
    (hP _ (Precoverage.generate_mem_toGrothendieck hf))

theorem fpqcMaps : Specs.GeoVolumeTwo.DesOpen.fpqcMaps.{u,v} := by
  intro ι T X f hf Y g hg
  have hs : Presieve.IsSheaf Scheme.fpqcTopology (yoneda.obj Y) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  exact (Presieve.isSheafFor_arrows_iff_pullbacks _ _).mp (sheafFor f hf hs) g hg

theorem fpqcMapsOver : Specs.GeoVolumeTwo.DesOpen.fpqcMapsOver.{u,v} := by
  intro ι T X f hf S Y a b g hb hg
  obtain ⟨h, hh, hu⟩ := fpqcMaps f hf g hg
  refine ⟨h, ⟨?_, hh⟩, fun k hk => hu k hk.2⟩
  have hc : ∀ i j, pullback.fst (f i) (f j) ≫ f i ≫ a =
      pullback.snd (f i) (f j) ≫ f j ≫ a := fun i j => pullback.condition_assoc a
  apply (fpqcMaps f hf (fun i => f i ≫ a) hc).unique
  · intro i
    rw [← Category.assoc, hh, hb]
  · intro i
    rfl

/-- With the Sierpiński topology on Prop, opens are continuous predicates. -/
private def predicate {X : Scheme.{u}} (U : X.Opens) : C(X, Prop) :=
  ⟨fun x => x ∈ U, continuous_Prop.mpr U.isOpen⟩

private lemma predicate_eq {X : Scheme.{u}} {U V : X.Opens} :
    predicate U = predicate V ↔ U = V := by
  refine ⟨fun h => ?_, congrArg predicate⟩
  ext x
  exact Iff.of_eq (congrArg (fun p : C(X, Prop) => p x) h)

theorem fpqcOpens : Specs.GeoVolumeTwo.DesOpen.fpqcOpens.{u,v} := by
  intro ι T X f hf U hU
  have hs : Presieve.IsSheaf Scheme.fpqcTopology (continuousMapPresheaf Prop) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_fpqcTopology_continuousMapPresheaf Prop)
  obtain ⟨p, hp, hu⟩ := (Presieve.isSheafFor_arrows_iff_pullbacks _ _).mp
    (sheafFor f hf hs) (fun i => predicate (U i))
    (fun i j => predicate_eq.mpr (hU i j))
  let q : C(T, Prop) := p
  let V : T.Opens := ⟨{x | q x}, continuous_Prop.mp q.continuous⟩
  refine ⟨V, fun i => predicate_eq.mp (hp i), ?_⟩
  intro W hW
  apply predicate_eq.mp
  exact hu (predicate W) (fun i => predicate_eq.mpr (hW i))

theorem fppfMaps : Specs.GeoVolumeTwo.DesOpen.fppfMaps.{u,v} := by
  intro ι T X f hf
  exact fpqcMaps f (Scheme.fppfPrecoverage_le_fpqcPrecoverage _ hf)

theorem fppfMapsOver : Specs.GeoVolumeTwo.DesOpen.fppfMapsOver.{u,v} := by
  intro ι T X f hf
  exact fpqcMapsOver f (Scheme.fppfPrecoverage_le_fpqcPrecoverage _ hf)

theorem fppfOpens : Specs.GeoVolumeTwo.DesOpen.fppfOpens.{u,v} := by
  intro ι T X f hf
  exact fpqcOpens f (Scheme.fppfPrecoverage_le_fpqcPrecoverage _ hf)

end GeoVolumeTwo.DesOpen
