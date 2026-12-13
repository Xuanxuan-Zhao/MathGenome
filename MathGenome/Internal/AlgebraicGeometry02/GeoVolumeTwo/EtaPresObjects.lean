import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresObjects
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteSite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Limits

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open GeoVolumeTwo.Etale GeoVolumeTwo.Limits GeoVolumeTwo.EtaFiniteSite
universe u w
namespace GeoVolumeTwo.EtaPresObjects
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem affineChange : Specs.GeoVolumeTwo.EtaPresObjects.affineChange.{u} := by
  intro X Y p _ U h
  let f : U.left ⟶ Y := U.hom
  change IsAffine (pullback f p)
  exact isAffine_of_isAffineHom (pullback.fst f p)

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D)

/-- Descend the one-element affine cover of the limit. -/
lemma exists_affine_stage (hc : IsLimit c) (h : IsAffine c.pt) :
    ∃ i, IsAffine (D.obj i) := by
  obtain ⟨i,V,hV,hA⟩ := (charts D c hc).2.2 Unit (fun _ ↦ ⊤)
    (by simp [IsOpenCover]) (fun _ ↦ isAffineOpen_top _)
  have ht : V () = ⊤ := by simpa [IsOpenCover] using hV
  have ha := (hA ()).1
  rw [ht] at ha
  exact ⟨i, (IsAffine.iff_of_isIso (D.obj i).topIso.hom).mp ha⟩

private noncomputable def refineIso {i j : I} (a : j ⟶ i) (V : (D.obj i).Etale) :
    (change (c.π.app j)).obj ((change (D.map a)).obj V) ≅
      (change (c.π.app i)).obj V :=
  ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale)
    (Q := ⊤) _ _ _ (c.w a).symm).app V).symm

lemma descendAffineObject (hc : IsLimit c) (U : c.pt.Etale)
    (ha : IsAffine U.left) (hu : qcqs _ U) :
    ∃ (i : I) (V : (D.obj i).Etale), IsAffine V.left ∧ qcqs _ V ∧
      Nonempty ((change (c.π.app i)).obj V ≅ U) := by
  obtain ⟨i,V,hV,⟨e⟩⟩ := descendObject D c hc U hu
  let X := (Scheme.Etale.forget _).obj V
  have : QuasiCompact X.hom := ((good_iff V).mpr hV).1.1
  have : QuasiSeparated X.hom := ((good_iff V).mpr hV).1.2.1
  let E := (Over.forget c.pt).mapIso ((Scheme.Etale.forget _).mapIso e)
  have hlim : IsAffine (stageCone D c X).pt := IsAffine.of_isIso (Y := U.left) E.hom
  obtain ⟨j,hj⟩ := exists_affine_stage (stages D X) (stageCone D c X)
    (stageLimit D c X hc) hlim
  exact ⟨j.left, (change (D.map j.hom)).obj V, hj, qcqs_change _ hV,
    ⟨refineIso D c j.hom V ≪≫ e⟩⟩

theorem descendFamily : Specs.GeoVolumeTwo.EtaPresObjects.descendFamily.{u,w} := by
  intro I _ _ D _ _ _ c hc J _ U ha hu
  classical
  choose i V hV hq he using fun x ↦ descendAffineObject D c hc (U x) (ha x) (hu x)
  cases nonempty_fintype J
  obtain ⟨j,f⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  replace f : ∀ x, j ⟶ i x := fun x ↦ (f (by simp)).some
  exact ⟨j, fun x ↦ (change (D.map (f x))).obj (V x), fun x ↦
    ⟨affineChange _ _ (hV x), qcqs_change _ (hq x),
      ⟨refineIso D c (f x) (V x) ≪≫ (he x).some⟩⟩⟩

end GeoVolumeTwo.EtaPresObjects
