import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLiftedUnit
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Presentation
open GeoVolumeTwo.EtaTorsor GeoVolumeTwo.EtaFlatLift
universe u
namespace GeoVolumeTwo.EtaLiftedUnit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A map into an object in the essential image of the right adjoint
factors through the unit at its source. -/
lemma factorUnit {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {G : D ⥤ C} (a : L ⊣ G) {F N : C} {B : D}
    (m : F ⟶ N) (e : N ≅ G.obj B) :
    ∃ h : G.obj (L.obj F) ⟶ N, m = a.unit.app F ≫ h := by
  obtain ⟨k,hk⟩ := (a.homEquiv F B).surjective (m ≫ e.hom)
  rw [Adjunction.homEquiv_unit] at hk
  exact ⟨G.map k ≫ e.inv, by rw [← Category.assoc, hk, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

/-- The pulled back unit splits. Geometric points upstairs project to
a detecting family downstairs because the map is surjective. -/
lemma unitMono {X Y : Scheme.{u}} {R : Type u} [CommRing R]
    (f : X ⟶ Y) (hf : Surjective f) {c : continuousChange.{u}}
    (d : pull R f ⊣ direct (ModuleCat.{u} R) c f) (F : ModSheaf Y R) :
    Mono (d.unit.app F) := by
  let K := fun x : X => AlgebraicClosure (X.residueField x)
  let t : ∀ x : X, Point Y (K x) := fun x => ETA03.geom X x ≫ f
  have cov : (⋃ x, Set.range (t x)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := hf.surj y
    refine Set.mem_iUnion.mpr ⟨x, default, ?_⟩
    change f (X.fromSpecResidueField x _) = f x
    rw [Scheme.fromSpecResidueField_apply]
  have det : JointlyReflectIsomorphisms (fun x => stalkMod (t x) R) := by
    constructor
    intro A B g h
    exact (EtaStalk.isoModFamily Y R K t cov g).mpr h
  have lex : ∀ x, PreservesFiniteLimits (stalkMod (t x) R) :=
    fun x => (EtaStalk.fiberMod.{u,u} Y R _ (t x)).2.1
  have mon : ∀ x, Mono ((stalkMod (t x) R).map (d.unit.app F)) := by
    intro x
    let T := stalkMod (ETA03.geom X x) R
    let e := EtaImages.inverseFiber (ModuleCat.{u} R) f (ETA03.geom X x)
    have h : Mono ((pull R f ⋙ T).map (d.unit.app F)) :=
      mono_of_mono_fac (show T.map ((pull R f).map (d.unit.app F)) ≫
          T.map (d.counit.app ((pull R f).obj F)) = 𝟙 _ by
        exact (T.map_comp _ _).symm.trans
          ((congrArg T.map (d.left_triangle_components F)).trans (T.map_id _)))
    exact mono_of_mono_fac (e.inv.naturality (d.unit.app F))
  exact det.mono _

lemma liftPullback {X Y : Scheme.{u}} (p : X ⟶ Y) {U : Y.Etale} {T : X.Etale}
    (e : (change p).obj U ≅ T) :
    IsPullback (e.inv.left ≫ pullback.fst U.hom p) T.hom U.hom p := by
  have w : e.inv.left ≫ pullback.snd U.hom p = T.hom := MorphismProperty.Over.w e.inv
  refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso e.inv.left) rfl w
  rw [Category.assoc, pullback.condition, ← Category.assoc, w]

theorem liftedUnit : Specs.GeoVolumeTwo.EtaLiftedUnit.LiftedUnit.{u} := by
  intro R _ c a X Y p F M _ _ T b _ lift
  obtain ⟨U,s,hs,e,_⟩ := lift
  have : IsFinite U.hom := hs.1
  have sq := liftPullback p e
  have := (ETA03.modules R c U.hom).2.2.2 a sq
  let i := asIso (Etale.baseChange (c := c) a sq.w)
  refine ⟨_, (a U.hom).unit.app F, unitMono U.hom hs.2.1 (a U.hom) F, ?_⟩
  exact factorUnit (a T.hom) ((pull R p).map ((a U.hom).unit.app F))
    (i.app ((pull R U.hom).obj F))

end GeoVolumeTwo.EtaLiftedUnit
