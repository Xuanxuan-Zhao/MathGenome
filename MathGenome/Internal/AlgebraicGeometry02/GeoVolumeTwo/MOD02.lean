import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Cube
import Mathlib.Tactic.Ring
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj GrpObj
open SchemeFoundations.LineBundles
open GeoVolumeTwo.StructureKunneth
universe u
noncomputable section
namespace GeoVolumeTwo.MOD02
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem cube : Specs.GeoVolumeTwo.MOD02.cube.{u} := Cube.theoremOfCube

variable {k : Type u} [Field k] {A B D : SchemeOverRing k}

lemma classIso {X : Scheme.{u}} (L M : LineBundle X) :
    picClass L = picClass M ↔ Nonempty (L.val ≅ M.val) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

lemma pointClass (L : LineBundle (Spec (CommRingCat.of k))) : picClass L = 1 := by
  let S := Spec (CommRingCat.of k)
  obtain ⟨U,hU,⟨e⟩⟩ := L.property (Classical.arbitrary S)
  have ht : U = ⊤ := top_unique fun x _ => (Subsingleton.elim (Classical.arbitrary S) x) ▸ hU
  subst U
  let i := (⊤ : S.Opens).ι
  have h : pullbackPic i (picClass L) = 1 :=
    (classIso (pullbackLineBundle i L) (trivialLineBundle _)).mpr
      ⟨((Scheme.Modules.restrictFunctorIsoPullback i).app L.val).symm ≪≫ e⟩
  calc
    _ = pullbackPic (S.topIso.inv ≫ i) (picClass L) := by
      rw [show S.topIso.inv ≫ i = 𝟙 _ from S.topIso.inv_hom_id]
      exact (pullbackPicClass_id _ _).symm
    _ = pullbackPic S.topIso.inv (pullbackPic i (picClass L)) :=
      pullbackPicClass_comp S.topIso.inv i (picClass L)
    _ = 1 := by rw [h, map_one]

abbrev pb (L : LineBundle A.left) (f : B ⟶ A) := pullbackPic f.left (picClass L)

lemma constant (L : LineBundle A.left) (a : point k ⟶ A) :
    pb L (toUnit B ≫ a) = 1 := by
  change pullbackPic (B.hom ≫ a.left) (picClass L) = 1
  have h : pullbackPic a.left (picClass L) = 1 := pointClass (pullbackLineBundle a.left L)
  exact (pullbackPicClass_comp B.hom a.left (picClass L)).trans
    (show pullbackPic B.hom (pullbackPic a.left (picClass L)) = 1 by rw [h, map_one])

variable [GrpObj A]

lemma identityPoint (L : LineBundle A.left) : pb L (1 : B ⟶ A) = 1 :=
  constant L (groupUnit A)

/-- The class of the alternating tensor of the seven partial sums. -/
def alt (L : LineBundle A.left) (x y z : B ⟶ A) : Pic B.left :=
  pb L (x*y*z) * pb L x * pb L y * pb L z /
    (pb L (x*y) * pb L (x*z) * pb L (y*z))

lemma alt_comp (L : LineBundle A.left) (x y z : B ⟶ A) (f : D ⟶ B) :
    pullbackPic f.left (alt L x y z) = alt L (f ≫ x) (f ≫ y) (f ≫ z) := by
  have aux (w : B ⟶ A) : pullbackPic f.left (pb L w) = pb L (f ≫ w) :=
    (pullbackPicClass_comp f.left w.left (picClass L)).symm
  simp only [alt, map_div, map_mul, aux, MonObj.comp_mul]

lemma alt_vanish (L : LineBundle A.left) (x y z : B ⟶ A) (h : x = 1 ∨ y = 1 ∨ z = 1) :
    alt L x y z = 1 := by
  rcases h with rfl | rfl | rfl <;>
    simp only [alt, one_mul, mul_one, identityPoint, div_eq_one] <;> ac_rfl

lemma face₁ (A : SchemeOverRing k) [GrpObj A] :
    ((baseChange A.hom).map (faceR A A (groupUnit A))).left =
    (lift (lift (1 : A ⊗ A ⟶ A) (fst A A)) (snd A A)).left := by
  apply Limits.pullback.hom_ext
  · apply Limits.pullback.hom_ext <;>
      simp [baseChange, faceR, pair, groupUnit]
    rfl
  · simp [baseChange, faceR, pair]

lemma face₂ (A : SchemeOverRing k) [GrpObj A] :
    ((baseChange A.hom).map (faceL A A (groupUnit A))).left =
    (lift (lift (fst A A) (1 : A ⊗ A ⟶ A)) (snd A A)).left := by
  apply Limits.pullback.hom_ext
  · apply Limits.pullback.hom_ext <;>
      simp [baseChange, faceL, pair, groupUnit]
    rfl
  · simp [baseChange, faceL, pair]

lemma face₃ (A : SchemeOverRing k) [GrpObj A] :
    (faceL (pair A A) A (groupUnit A)).left =
    (lift (𝟙 (A ⊗ A)) (1 : A ⊗ A ⟶ A)).left := by
  rfl

/-- Apply the cube to the projections, then pull back along an arbitrary triple. -/
lemma alternating (hA : IsAbelianVariety A) (L : LineBundle A.left) (x y z : B ⟶ A) :
    alt L x y z = 1 := by
  have : IsProper A.hom := hA.1
  have : GeometricallyIntegral A.hom := hA.2
  have : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  let X := fst (A ⊗ A) A ≫ fst A A
  let Y := fst (A ⊗ A) A ≫ snd A A
  let Z := snd (A ⊗ A) A
  obtain ⟨M, hM⟩ := Quotient.exists_rep (alt L X Y Z)
  change picClass M = alt L X Y Z at hM
  have face (f : A ⊗ A ⟶ (A ⊗ A) ⊗ A)
      (hf : f ≫ X = 1 ∨ f ≫ Y = 1 ∨ f ≫ Z = 1) : Cube.TrivialAlong f.left M.val := by
    apply (classIso (pullbackLineBundle f.left M) (trivialLineBundle _)).mp
    change pullbackPic f.left (picClass M) = 1
    rw [hM, alt_comp, alt_vanish L _ _ _ hf]
  have hm : picClass M = 1 := by
    apply (classIso M (trivialLineBundle _)).mpr
    refine Cube.theoremOfCube A A A (groupUnit A) (groupUnit A) (groupUnit A) M ?_ ?_ ?_
    · rw [face₁]
      apply face
      left
      simp [X, ← Category.assoc]
    · rw [face₂]
      apply face
      right; left
      simp [Y, ← Category.assoc]
    · rw [face₃]
      apply face
      right; right
      simp [Z]
  have e := alt_comp L X Y Z (lift (lift x y) z)
  rw [← hM, hm, map_one] at e
  simpa [X, Y, Z, ← Category.assoc] using e.symm

omit [GrpObj A] in
lemma pb_id (L : LineBundle A.left) : pb L (𝟙 A) = picClass L :=
  pullbackPicClass_id A.left (picClass L)

theorem square : Specs.GeoVolumeTwo.MOD02.square.{u} := by
  intro k _ A _ hA L a b
  -- Place the two constants first to obtain left translations directly.
  let x := toUnit A ≫ a
  let y := toUnit A ≫ b
  have h := alternating hA L x y (𝟙 A)
  unfold alt at h
  have hx : pb L x = 1 := constant L a
  have hy : pb L y = 1 := constant L b
  have hxy : x*y = toUnit A ≫ (a*b) := (MonObj.comp_mul _ _ _).symm
  rw [div_eq_one, hx, hy, pb_id, hxy, constant, mul_one, mul_one, one_mul] at h
  apply (classIso (tensorLineBundle (pullbackLineBundle (translation A (a*b)).left L) L)
    (tensorLineBundle (pullbackLineBundle (translation A a).left L)
      (pullbackLineBundle (translation A b).left L))).mp
  exact h

/-- Pull back along the multiples n, 1 and -1 before imposing symmetry. -/
lemma recurrence (hA : IsAbelianVariety A) (L : LineBundle A.left) (n : ℤ) :
    pb L (intMultiplication A (n+1)) * pb L (intMultiplication A (n-1)) =
    pb L (intMultiplication A n) * pb L (intMultiplication A n) *
      picClass L * pb L (intMultiplication A (-1)) := by
  let x := 𝟙 A
  have h := alternating hA L (x ^ n) x x⁻¹
  unfold alt at h
  rw [div_eq_one, mul_inv_cancel_right, mul_inv_cancel, identityPoint, mul_one] at h
  unfold intMultiplication
  rw [zpow_add, zpow_sub, zpow_neg, zpow_one]
  rw [show pb L x = picClass L from pb_id L] at h
  exact h.symm

lemma quadratic (hA : IsAbelianVariety A) (L : LineBundle A.left)
    (hs : pb L (intMultiplication A (-1)) = picClass L) (n : ℕ) :
    pb L (intMultiplication A n) = picClass L ^ ((n : ℤ)^2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [intMultiplication, identityPoint]
  | one => simp [intMultiplication, pb_id]
  | more n ih ih' =>
    have h := recurrence hA L ((n : ℤ)+1)
    rw [add_sub_cancel_right, hs, ih, ← Nat.cast_succ, ih', ← Nat.cast_succ] at h
    apply mul_right_cancel (b := picClass L ^ ((n : ℤ)^2))
    rw [h, ← zpow_add, ← zpow_add]
    rw [← zpow_add_one, ← zpow_add_one]
    congr 1
    push_cast
    ring

theorem symmetricPower : Specs.GeoVolumeTwo.MOD02.symmetricPower.{u} := by
  intro k _ A _ hA L hs n _
  have he : pb L (intMultiplication A (-1)) = picClass L :=
    (classIso (pullbackLineBundle (intMultiplication A (-1)).left L) L).mpr hs
  exact (classIso (pullbackLineBundle (intMultiplication A n).left L)
    (powerLineBundle L ((n : ℤ)^2))).mp
    ((quadratic hA L he n).trans (LineMaps.powerClass L ((n : ℤ)^2)).symm)

end GeoVolumeTwo.MOD02
