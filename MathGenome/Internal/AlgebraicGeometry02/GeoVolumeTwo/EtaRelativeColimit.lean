import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaRelativeColimit
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaRelativePointwise
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaRelativePull
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaAffineGlue

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaRelativePointwise
open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Continuity
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Etale.RelativePull

universe u

namespace GeoVolumeTwo.EtaRelativeColimit

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Transport the sheafified colimit across the comparisons all at once.
The parameters in Φ and Ψ specify the maps and legs. Their properties A and B
are retained for the same witnesses throughout. -/
private theorem glueCompared {U : Scheme.{u}} {I : Type u} [Category.{u} I]
    (V : I → U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) (L : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    {Φ Ψ : Type*} {A : Φ → Prop} {B : Ψ → Prop}
    (f : Φ → ∀ {i j : I}, (j ⟶ i) → (V i ⟶ V j)) (l : Ψ → ∀ i, V i ⟶ L)
    (h : ∃ p q, A p ∧ B q ∧ ∀ (W : U.Etale) [CompactSpace W.left] [QuasiSeparatedSpace W.left],
      Universal (J := I) (fun i => (V i).obj (op W))
        (fun {_ _} r => (f p r).app (op W)) (fun i => (l q i).app (op W)))
    (R : I → AbSheaf U) (M : AbSheaf U)
    (e : ∀ i, (presheafToSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj (V i) ≅ R i)
    (z : (presheafToSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj L ≅ M)
    (g : Φ → ∀ {i j : I}, (j ⟶ i) → (R i ⟶ R j)) (m : Ψ → ∀ i, R i ⟶ M)
    (hg : ∀ p {i j : I} (r : j ⟶ i),
      (presheafToSheaf _ _).map (f p r) ≫ (e j).hom = (e i).hom ≫ g p r)
    (hm : ∀ q i, (presheafToSheaf _ _).map (l q i) ≫ z.hom = (e i).hom ≫ m q i) :
    ∃ (p : Φ) (q : Ψ) (Q : Iᵒᵖ ⥤ AbSheaf U) (t : Cocone Q)
      (b : ∀ i, Q.obj (op i) ≅ R i) (x : t.pt ≅ M),
      A p ∧ B q ∧ Nonempty (IsColimit t) ∧
      (∀ {i j} (r : j ⟶ i), (b i).hom ≫ g p r = Q.map r.op ≫ (b j).hom) ∧
      ∀ i, (b i).hom ≫ m q i = t.ι.app (op i) ≫ x.hom := by
  obtain ⟨p, q, ha, hb, H⟩ := h
  obtain ⟨Q, t, b, x, ht, hf, hl⟩ := EtaAffineGlue.result V L (@f p) (l q)
    (fun X => by
      let W := (Scheme.AffineEtale.Spec U).obj X
      have : IsAffine W.left := by
        dsimp only [W, Scheme.AffineEtale.Spec_obj_left]
        infer_instance
      exact H W)
  exact ⟨p, q, Q, t, fun i => b i ≪≫ e i, x ≪≫ z, ha, hb, ht,
    fun r => EtaAffineGlue.paste (hf r) (hg p r),
    fun i => EtaAffineGlue.paste (hl i) (hm q i)⟩

/-- Sheafify the pointwise colimit on the affine étale basis and carry its maps
to higher direct images using the same comparison at the stages and the limit. -/
theorem result_conditional (pointwise : Specs.GeoVolumeTwo.EtaRelativePointwise.result.{u}) :
    Specs.GeoVolumeTwo.EtaRelativeColimit.result.{u} := by
  intro c s
  refine (EtaRelativePull.result c s).1.elim fun P aux => ?_
  refine aux.elim fun e he => ?_
  intro n T U g _ _ F I _ _ _ D _ d hd a _ _ m w leg
  have hw {i j : I} (r : j ⟶ i) : a j ≫ g = D.map r ≫ a i ≫ g := by
    rw [← Category.assoc, w]
  have hl (i : I) : m ≫ g = d.π.app i ≫ a i ≫ g := by
    rw [← Category.assoc, leg]
  -- The two predicates inferred from the pointwise assertion are the unit equations.
  exact glueCompared (U := U) (I := I)
    (Φ := ∀ {i j : I} (r : j ⟶ i), (inverseImage AddCommGrpCat.{u} (a i)).obj F ⟶
      (direct AddCommGrpCat.{u} c (D.map r)).obj ((inverseImage AddCommGrpCat.{u} (a j)).obj F))
    (Ψ := ∀ i, (inverseImage AddCommGrpCat.{u} (a i)).obj F ⟶
      (direct AddCommGrpCat.{u} c (d.π.app i)).obj ((inverseImage AddCommGrpCat.{u} m).obj F))
    (fun i => (relative AddCommGrpCat.{u} (a i ≫ g) n).obj
      ((inverseImage AddCommGrpCat.{u} (a i)).obj F))
    ((relative AddCommGrpCat.{u} (m ≫ g) n).obj ((inverseImage AddCommGrpCat.{u} m).obj F))
    (fun φ {i j} r => classTransition P (a i ≫ g) (D.map r) (a j ≫ g) (hw r) (φ r) n)
    (fun ψ i => classTransition P (a i ≫ g) (d.π.app i) (m ≫ g) (hl i) (ψ i) n)
    (pointwise c s n g F D d hd a m w leg P he.1)
    (fun i => (Derived.Rq (A := AddCommGrpCat.{u}) c (a i ≫ g) n).obj
      ((inverseImage AddCommGrpCat.{u} (a i)).obj F))
    ((Derived.Rq (A := AddCommGrpCat.{u}) c (m ≫ g) n).obj
      ((inverseImage AddCommGrpCat.{u} m).obj F))
    (fun i => (e (a i ≫ g) n).app ((inverseImage AddCommGrpCat.{u} (a i)).obj F))
    ((e (m ≫ g) n).app ((inverseImage AddCommGrpCat.{u} m).obj F))
    (fun φ {i j} r => derivedTransition s (a i ≫ g) (D.map r) (a j ≫ g) (hw r) (φ r) n)
    (fun ψ i => derivedTransition s (a i ≫ g) (d.π.app i) (m ≫ g) (hl i) (ψ i) n)
    (fun φ {i j} r => he.2 (a i ≫ g) (D.map r) (a j ≫ g) (hw r) (φ r) n)
    (fun ψ i => he.2 (a i ≫ g) (d.π.app i) (m ≫ g) (hl i) (ψ i) n)

end GeoVolumeTwo.EtaRelativeColimit

universe v8_closure_92b411020f516e0d_u0
theorem _root_.«GeoVolumeTwo».«EtaRelativeColimit».«result» : _root_.«Specs».«GeoVolumeTwo».«EtaRelativeColimit».«result».{v8_closure_92b411020f516e0d_u0} :=
  @_root_.«GeoVolumeTwo».«EtaRelativeColimit».«result_conditional».{v8_closure_92b411020f516e0d_u0} (@_root_.«GeoVolumeTwo».«EtaRelativePointwise».«result».{v8_closure_92b411020f516e0d_u0})
