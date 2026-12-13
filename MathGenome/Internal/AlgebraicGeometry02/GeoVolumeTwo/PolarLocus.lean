import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PolarLocus
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicTrivial
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Rigid
open SchemeFoundations.LineBundles
open GeoVolumeTwo.PicFunctor (forgetFrame forget_pull forget_product forget_injective)
universe u
namespace GeoVolumeTwo.PolarLocus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {A : SchemeOverRing k} [GrpObj A]

private lemma closedTrivial (hA : IsAbelianVariety A) {V : SchemeOverRing k}
    (a : PicRigid (groupUnit A) V) : PicTrivial.Closed a := by
  refine Quotient.inductionOn (s := relation (groupUnit A) V) a fun N => ?_
  obtain ⟨Z,i,hi,H⟩ := PicTrivial.representable A hA V N
  refine ⟨Z,i,hi,fun U f => ?_⟩
  change _ ↔ forgetFrame (pull f (classOfPair N)) = 1
  rw [(PicFunctor.onPairs f N N).1, PicTrivial.trivial_iff, H]

/-- Equality of rigidified classes is cut out by the triviality of their ratio. -/
lemma equalityLocus (hA : IsAbelianVariety A) {V : SchemeOverRing k}
    (a b : PicRigid (groupUnit A) V) :
    ∃ (Z : SchemeOverRing k) (i : Z ⟶ V), IsClosedImmersion i.left ∧
      ∀ (U : SchemeOverRing k) (f : U ⟶ V),
        (∃ l : U ⟶ Z, l ≫ i = f) ↔ pull f a = pull f b := by
  let c := RigidPic.twist (groupUnit A) V (forgetFrame b)⁻¹
  have hc : forgetFrame c = (forgetFrame b)⁻¹ := by
    unfold c
    rw [RigidPic.forget_twist, map_inv, RigidPic.marked, inv_one, map_one, inv_one, mul_one]
  obtain ⟨Z,i,hi,H⟩ := closedTrivial hA (product a c)
  refine ⟨Over.mk (i ≫ V.hom), Over.homMk i rfl, hi, fun U f => ?_⟩
  rw [← forget_injective.eq_iff, forget_pull, forget_pull]
  have h := H U f
  rw [forget_pull, forget_product, hc] at h
  change _ ↔ pullbackPic (testMap A f) (forgetFrame a * (forgetFrame b)⁻¹) = 1 at h
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨l.left,rfl⟩
  · rintro ⟨l,hl⟩
    have hw : l ≫ i ≫ V.hom = U.hom := by rw [← Category.assoc, hl, Over.w]
    exact ⟨Over.homMk l hw, Over.OverMorphism.ext hl⟩

theorem result : Specs.GeoVolumeTwo.PolarLocus.result.{u} := by
  intro k _ A _ hA D hD j hj nat T N
  let V : SchemeOverRing k := Over.mk (pullback.fst T.hom D.hom ≫ T.hom)
  let p : V ⟶ T := Over.homMk (pullback.fst T.hom D.hom) rfl
  let q : V ⟶ D := Over.homMk (pullback.snd T.hom D.hom) pullback.condition.symm
  have extV {U : SchemeOverRing k} (x y : U ⟶ V)
      (hp : x ≫ p = y ≫ p) (hq : x ≫ q = y ≫ q) : x = y := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun z : U ⟶ T => z.left) hp
    · exact congrArg (fun z : U ⟶ D => z.left) hq
  obtain ⟨Z,r,hr,H⟩ := equalityLocus hA (pull p N) (j V q)
  have eq (U : SchemeOverRing k) (x : U ⟶ V) :
      (∃ l : U ⟶ Z, l ≫ r = x) ↔ pull (x ≫ p) N = j U (x ≫ q) := by
    rw [H, (PicFunctor.functorial p x N).2, nat]
  have onZ (U : SchemeOverRing k) (l : U ⟶ Z) :
      pull (l ≫ r ≫ p) N = j U (l ≫ r ≫ q) := by
    simpa only [Category.assoc] using (eq U (l ≫ r)).mp ⟨l,rfl⟩
  have : Mono r := Over.mono_of_mono_left r
  have : Mono (r ≫ p) := by
    constructor
    intro U l m hl
    apply (cancel_mono r).mp
    apply extV
    · simpa only [Category.assoc] using hl
    · rw [Category.assoc, Category.assoc]
      apply hj U
      rw [← onZ, ← onZ, hl]
  have : IsProper p.left := inferInstanceAs (IsProper (pullback.fst T.hom D.hom))
  have : IsProper (r ≫ p).left := inferInstanceAs (IsProper (r.left ≫ p.left))
  refine ⟨Z,r ≫ p,r ≫ q, (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨ZMT.properQuasiFiniteIsFinite _, inferInstance⟩, fun U f b => ?_⟩
  constructor
  · rintro ⟨l,rfl,rfl⟩
    exact onZ U l
  · intro h
    let x : U ⟶ V := Over.homMk
      (pullback.lift f.left b.left ((Over.w f).trans (Over.w b).symm))
      (by change _ ≫ pullback.fst _ _ ≫ T.hom = _
          rw [pullback.lift_fst_assoc, Over.w])
    have hp : x ≫ p = f := Over.OverMorphism.ext (pullback.lift_fst ..)
    have hq : x ≫ q = b := Over.OverMorphism.ext (pullback.lift_snd ..)
    obtain ⟨l,hl⟩ := (eq U x).mpr (by rw [hp,hq,h])
    exact ⟨l,by rw [← Category.assoc,hl,hp],by rw [← Category.assoc,hl,hq]⟩

end GeoVolumeTwo.PolarLocus
