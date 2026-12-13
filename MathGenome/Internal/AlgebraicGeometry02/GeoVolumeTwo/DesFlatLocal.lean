import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesFlatLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DES02
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.GeoVolumeTwo.RelSpec Specs.GeoVolumeTwo.DesFlatLocal
universe u v
namespace GeoVolumeTwo.DesFlatLocal
open DES02
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι : Type v} {S : Scheme.{u}} {T : ι → Scheme.{u}} (p : ∀ i, T i ⟶ S)
  (hp : Presieve.ofArrows T p ∈ Descent.fpqcPrecoverage S)

include hp in
/-- Descend the local affine schemes and compare the resulting scheme to the
original source using the sheaf condition for maps in both directions. -/
lemma affine_of_cover {X : Scheme.{u}} (f : X ⟶ S)
    (h : ∀ i, IsAffineHom (pullback.snd f (p i))) : IsAffineHom f := by
  let L : ∀ i, Aff (T i) := fun i => ⟨Over.mk (pullback.snd f (p i)), h i⟩
  let a : ∀ i, (L i).obj.left ⟶ X := fun i => pullback.fst f (p i)
  have sq (i) : IsPullback (a i) (L i).obj.hom f (p i) := .of_hasPullback _ _
  let D : Datum p L := {
    rel := fun {_ i j} x y => x ≫ a i = y ≫ a j
    base := by
      intro Z i j x y e
      rw [← (sq i).w, ← (sq j).w, ← Category.assoc, ← Category.assoc, e]
    natural := by
      intro Z W i j x y e k
      rw [Category.assoc, Category.assoc, e]
    symm := by intro Z i j x y e; exact e.symm
    trans := by intro Z i j k x y z e d; exact e.trans d
    lift := by
      intro Z i j x b e
      have w : (x ≫ a i) ≫ f = b ≫ p j := by rw [Category.assoc, (sq i).w, e]
      refine ⟨(sq j).lift _ _ w, ⟨(sq j).lift_snd _ _ _, ((sq j).lift_fst _ _ _).symm⟩, ?_⟩
      rintro y ⟨hy, ey⟩
      exact (sq j).hom_ext (ey.symm.trans ((sq j).lift_fst _ _ _).symm)
        (hy.trans ((sq j).lift_snd _ _ _).symm) }
  obtain ⟨A, ⟨Q⟩⟩ := (DES02.effective.2.2.2.2.2 p hp).2.1 L D
  have ha := Precoverage.mem_coverings_of_isPullback p hp f a (fun i => (L i).obj.hom) sq
  have hb := Precoverage.mem_coverings_of_isPullback p hp A.obj.hom Q.p
    (fun i => (L i).obj.hom) Q.square
  obtain ⟨b,eb,_⟩ := amalgamate a ha Q.p (fun _ _ _ x y => (Q.exactRel x y).mp)
  obtain ⟨c,ec,_⟩ := amalgamate Q.p hb a (fun _ _ _ x y => (Q.exactRel x y).mpr)
  have : IsIso b := ⟨c, by
    apply ext_fpqc a ha
    intro i
    rw [← Category.assoc, eb, ec, Category.comp_id], by
    apply ext_fpqc Q.p hb
    intro i
    rw [← Category.assoc, ec, eb, Category.comp_id]⟩
  have w : b ≫ A.obj.hom = f := by
    apply ext_fpqc a ha
    intro i
    rw [← Category.assoc, eb, (Q.square i).w, (sq i).w]
  rw [← w]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsAffineHom) b _).mpr A.property

variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]

lemma iterated {X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (k : Z ⟶ Y) :
    P (pullback.snd (pullback.snd f g) k) ↔ P (pullback.snd f (k ≫ g)) := by
  have sq := (IsPullback.of_hasPullback (pullback.snd f g) k).paste_horiz
    (IsPullback.of_hasPullback f g)
  rw [← sq.isoPullback_hom_snd, MorphismProperty.cancel_left_of_respectsIso (P := P)]

include hp in
lemma of_single_descent [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    {X : Scheme.{u}} (f : X ⟶ S) (h : ∀ i, P (pullback.snd f (p i))) : P f := by
  let C : Scheme.Cover.{v} (Scheme.propQCPrecoverage @Flat) S :=
    { I₀ := ι, X := T, f := p, mem₀ := hp }
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) S.affineCover]
  intro m
  let j := S.affineCover.f m
  let b := pullback.snd f j
  obtain ⟨V, fin, fac⟩ := DesModules.affine_refinement (C.pullback₂ j)
  let g := Sigma.desc V.cover.f
  have : Finite V.cover.I₀ := fin
  have (i : V.cover.I₀) : IsAffine (V.cover.X i) := inferInstanceAs (IsAffine (Spec (V.X i)))
  have : IsAffine (∐ V.cover.X) := by infer_instance
  have : Flat g := V.cover.sigma.map_prop default
  have : Surjective g := inferInstanceAs (Surjective (Sigma.desc V.cover.f))
  refine MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := g)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) (sigmaOpenCover V.cover.X)]
  intro i
  change P (pullback.snd (pullback.snd b g) (Sigma.ι V.cover.X i))
  rw [iterated P, show Sigma.ι V.cover.X i ≫ g = V.cover.f i from Sigma.ι_comp_desc _ _]
  unfold b
  rw [iterated P]
  obtain ⟨k,q,_,eq⟩ := fac i
  have w : V.cover.f i ≫ j = (q ≫ pullback.fst (p k) j) ≫ p k := by
    rw [← eq, Category.assoc, Category.assoc q, pullback.condition]
    rfl
  rw [w, ← iterated P]
  exact MorphismProperty.pullback_snd _ _ (h k)

lemma detected_of_cover
    (d : ∀ {ι : Type v} {S : Scheme.{u}} {T : ι → Scheme.{u}} (p : ∀ i, T i ⟶ S),
      Presieve.ofArrows T p ∈ Descent.fpqcPrecoverage S →
      ∀ {X : Scheme.{u}} (f : X ⟶ S), (∀ i, P (pullback.snd f (p i))) → P f) :
    detected.{u,v} P := by
  intro ι S T p hp X Y f g
  refine ⟨fun h i => MorphismProperty.pullback_snd _ _ h, ?_⟩
  exact d _ (Precoverage.mem_coverings_of_isPullback p hp g
    (fun i => pullback.fst g (p i)) (fun i => pullback.snd g (p i))
    (fun i => .of_hasPullback _ _)) f

lemma detected_of_single [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] : detected.{u,v} P := by
  apply detected_of_cover
  intro ι S T p hp X f h
  exact of_single_descent p hp P f h

theorem properties : Specs.GeoVolumeTwo.DesFlatLocal.properties.{u,v} := by
  refine ⟨detected_of_cover _ ?_, detected_of_cover _ ?_, detected_of_single _,
    detected_of_single _, detected_of_single _⟩
  · intro ι S T p hp X f h
    exact affine_of_cover p hp f h
  · intro ι S T p hp X f h
    have : IsAffineHom f := affine_of_cover p hp f (fun i => by
      have := h i
      infer_instance)
    exact closed_fpqc p hp f h

end GeoVolumeTwo.DesFlatLocal
