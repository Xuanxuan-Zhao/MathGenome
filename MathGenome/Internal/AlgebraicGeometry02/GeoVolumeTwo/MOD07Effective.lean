import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD07Effective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD07Diagram
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace GeoVolumeTwo.MOD07Descent
open Deformations Scheme.IsLocallyDirected
set_option backward.isDefEq.respectTransparency false
open private openColimit from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD07Diagram

variable {I : Type u} [Preorder I] {k : Type u} [Field k] {A B : ArtinBase k}
  {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
  {e : SmallExtension A B} {C : CoverDiagram D I}

/-- Equality in the glued space reflects to a common refinement on the old charts. -/
private lemma reflectRefinement (P : LocalDiagram e C)
    [∀ {i j} (f : i ⟶ j), IsOpenImmersion (P.Y.map f)]
    [(P.Y ⋙ Scheme.forget).IsLocallyDirected]
    {i j : I} (x : C.Z.obj i) (y : C.Z.obj j)
    (h : colimit.ι P.Y i (P.r.app i x) = colimit.ι P.Y j (P.r.app j y)) :
    ∃ (l : I) (f : l ⟶ i) (g : l ⟶ j) (z : C.Z.obj l),
      C.Z.map f z = x ∧ C.Z.map g z = y := by
  obtain ⟨l,f,g,w,hf,hg⟩ := (ι_eq_ι_iff P.Y).mp h
  obtain ⟨z,hz⟩ := (P.homeomorph l).surjective w
  change P.r.app l z = w at hz
  subst w
  refine ⟨l,f,g,z,(P.homeomorph i).injective ?_, (P.homeomorph j).injective ?_⟩
  · rw [← Scheme.Hom.comp_apply, P.r.naturality]
    exact hf
  · rw [← Scheme.Hom.comp_apply, P.r.naturality]
    exact hg

/-- The base change of the glued scheme is itself a colimit of the original charts. -/
private lemma fiberColimit (P : LocalDiagram e C)
    [∀ {i j} (f : i ⟶ j), IsOpenImmersion (P.Y.map f)]
    [(P.Y ⋙ Scheme.forget).IsLocallyDirected]
    (a : colimit P.Y ⟶ Spec (.of A.ring)) (ha : ∀ i, colimit.ι P.Y i ≫ a = P.a.app i)
    (s : Cocone C.Z) (p : s.pt ⟶ colimit P.Y) (b : s.pt ⟶ Spec (.of B.ring))
    (pb : IsPullback p b a (inclusion e))
    (hp : ∀ i, s.ι.app i ≫ p = P.r.app i ≫ colimit.ι P.Y i)
    (hb : ∀ i, s.ι.app i ≫ b = C.j.app i ≫ D.space.hom) :
    Nonempty (IsColimit s) := by
  have he (i) (x : C.Z.obj i) : p (s.ι.app i x) = colimit.ι P.Y i (P.r.app i x) := by
    exact congrArg (fun f : C.Z.obj i ⟶ colimit P.Y => f x) (hp i)
  apply openColimit
  · intro i
    have sq : IsPullback (P.r.app i) (s.ι.app i) (colimit.ι P.Y i) p := by
      refine IsPullback.of_bot ?_ (hp i).symm pb
      rw [hb, ha]
      exact P.cartesian i
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq (by infer_instance)
  · intro x
    obtain ⟨i,y,hy⟩ := ι_jointly_surjective P.Y (p x)
    obtain ⟨z,hz⟩ := (P.homeomorph i).surjective y
    refine ⟨i,z,(reductionHomeomorph e p b a pb).injective ?_⟩
    rw [he, show P.r.app i z = y from hz, hy]
  · intro i j x y h
    apply reflectRefinement P x y
    rw [← he, ← he, h]

theorem effective : Specs.GeoVolumeTwo.MOD07Effective.effective.{u} := by
  intro I _ k _ A B X _ _ D e C P
  have := P.directed
  have maps : ∀ {i j} (f : i ⟶ j), IsOpenImmersion (P.Y.map f) := P.immersions
  let a := colimit.desc P.Y (Cocone.mk _ P.a)
  have ha (i) : colimit.ι P.Y i ≫ a = P.a.app i := colimit.ι_desc _ i
  let U : (colimit P.Y).OpenCover :=
    { I₀ := I
      X := P.Y.obj
      f := colimit.ι P.Y
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨ι_jointly_surjective P.Y, inferInstance⟩ }
  have smooth : Smooth a := by
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) U).mpr
    intro i
    change Smooth (colimit.ι P.Y i ≫ a)
    rw [ha]
    exact P.smooth i
  obtain ⟨c⟩ := coverColimit C
  let t : Cocone C.Z := Cocone.mk _ (P.r ≫ (colimit.cocone P.Y).ι)
  let d : D.space.left ⟶ colimit P.Y := c.desc t
  have hd (i) : C.j.app i ≫ d = P.r.app i ≫ colimit.ι P.Y i := c.fac t i
  have w : d ≫ a = D.space.hom ≫ inclusion e := by
    apply c.hom_ext
    intro i
    change C.j.app i ≫ d ≫ a = C.j.app i ≫ D.space.hom ≫ inclusion e
    rw [← Category.assoc, hd, Category.assoc, ha, ← Category.assoc]
    exact (P.cartesian i).w
  let q := pullback.lift d D.space.hom w
  let s := (Cocone.mk D.space.left C.j).extend q
  obtain ⟨cs⟩ := fiberColimit P a ha s _ _ (IsPullback.of_hasPullback a (inclusion e))
    (fun i => by
      change (C.j.app i ≫ q) ≫ _ = _
      rw [Category.assoc, show q ≫ pullback.fst a (inclusion e) = d from pullback.lift_fst .., hd])
    (fun i => by
      change (C.j.app i ≫ q) ≫ _ = _
      rw [Category.assoc, show q ≫ pullback.snd a (inclusion e) = D.space.hom from pullback.lift_snd ..])
  let E : D.space.left ≅ pullback a (inclusion e) := c.coconePointUniqueUpToIso cs
  have hE : E.hom = q := by
    apply c.hom_ext
    intro i
    exact c.comp_coconePointUniqueUpToIso_hom cs i
  let M : SchemeOverRing A.ring := Over.mk a
  let R : D.space ≅ (baseChange (inclusion e)).obj M :=
    Over.isoMk E (by
      change E.hom ≫ pullback.snd a (inclusion e) = D.space.hom
      rw [hE]
      exact pullback.lift_snd ..)
  let L : Lift e D :=
    { family := ⟨M, smooth, (specialComparison e).app M ≪≫
        (baseChange (closedPoint B)).mapIso R.symm ≪≫ D.marking⟩
      reduction := R.symm
      agrees := rfl }
  refine ⟨L, ⟨⟨(colimit.cocone P.Y).ι, fun i => inferInstanceAs
    (IsOpenImmersion (colimit.ι P.Y i)), ι_jointly_surjective P.Y, ha, ?_⟩⟩⟩
  intro i
  change P.r.app i ≫ colimit.ι P.Y i = C.j.app i ≫ E.hom ≫ pullback.fst a (inclusion e)
  rw [hE, show q ≫ pullback.fst a (inclusion e) = d from pullback.lift_fst .., hd]

end GeoVolumeTwo.MOD07Descent
