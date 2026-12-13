import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaIntegralLimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RelSpec
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaIntegralAlgebras
import Mathlib.CategoryTheory.Limits.Opposites

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.QuasiCoherentAffineTest Specs.SchemeFoundations.RelativeSpectrum
open SchemeFoundations.AffineMorphismCriterion
universe u
noncomputable section
namespace GeoVolumeTwo.EtaIntegralLimits

/-- Lift a colimit through a functor bijective on maps from each stage
and from the proposed vertex. The targets of these maps are unrestricted. -/
private theorem liftColimit {C B I : Type*} [Category C] [Category B] [Category I]
    (F : C ⥤ B) (A : I ⥤ B) (v : Cocone A) (hv : IsColimit v)
    (X : C) (p : v.pt ≅ F.obj X)
    (Y : I → C) (e : ∀ i, F.obj (Y i) ≅ A.obj i)
    (h : ∀ i Z, Function.Bijective (F.map (X := Y i) (Y := Z)))
    (hx : ∀ Z, Function.Bijective (F.map (X := X) (Y := Z))) :
    ∃ (D : I ⥤ C) (t : Cocone D), Nonempty (IsColimit t) ∧
      t.pt = X ∧ ∀ i, D.obj i = Y i := by
  classical
  let m {i j : I} (a : i ⟶ j) :=
    ((h i (Y j)).2 ((e i).hom ≫ A.map a ≫ (e j).inv)).choose
  have hm {i j : I} (a : i ⟶ j) :
      F.map (m a) = (e i).hom ≫ A.map a ≫ (e j).inv :=
    ((h i (Y j)).2 _).choose_spec
  let D : I ⥤ C :=
    { obj := Y
      map := m
      map_id := fun i => (h i _).1 (by simp [hm])
      map_comp := fun {i j k} a b => (h i _).1 (by simp [hm]) }
  have hd {i j : I} (a : i ⟶ j) :
      F.map (D.map a) = (e i).hom ≫ A.map a ≫ (e j).inv := hm a
  choose l hl using fun i => (h i X).2 ((e i).hom ≫ v.ι.app i ≫ p.hom)
  let t : Cocone D :=
    { pt := X
      ι := { app := l
             naturality := by
               intro i j a
               apply (h i X).1
               change F.map (D.map a ≫ l j) = F.map (l i ≫ 𝟙 X)
               simp [hd, hl] } }
  have ht (i : I) : F.map (t.ι.app i) = (e i).hom ≫ v.ι.app i ≫ p.hom := hl i
  let b (s : Cocone D) : Cocone A :=
    { pt := F.obj s.pt
      ι := { app := fun i => (e i).inv ≫ F.map (s.ι.app i)
             naturality := by
               intro i j a
               have w := congrArg F.map (s.w a)
               rw [F.map_comp, hd] at w
               simp [← w] } }
  choose d hd' using fun s => (hx s.pt).2 (p.inv ≫ hv.desc (b s))
  refine ⟨D,t,⟨{ desc := d, fac := ?_, uniq := ?_ }⟩,rfl,fun i => rfl⟩
  · intro s i
    apply (h i s.pt).1
    rw [F.map_comp, ht, hd']
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hv.fac]
    exact (e i).hom_inv_id_assoc _
  · intro s g w
    apply (hx s.pt).1
    rw [hd', Iso.eq_inv_comp]
    apply hv.hom_ext
    intro i
    rw [hv.fac]
    change _ = (e i).inv ≫ F.map (s.ι.app i)
    rw [← w i, F.map_comp, ht]
    simp

private theorem functions {S : Scheme.{u}} (X : Over S) (h : IsAffineHom X.hom)
    (Z : (Over S)ᵒᵖ) :
    Function.Bijective ((testAlgebraFunctor S).map (X := op X) (Y := Z)) :=
  (RelSpec.functions_bijective X Z.unop h).comp (CategoryTheory.opEquiv (op X) Z).bijective

theorem integralModel : Specs.GeoVolumeTwo.EtaIntegralLimits.integralModel.{u} := by
  intro X S _ f _
  let C : QCAlgebra S :=
    ⟨testAlgebra (Over.mk f), affine_pushforward_quasiCoherent f inferInstance⟩
  obtain ⟨I, _, _, A, v, ⟨hv⟩, hp, h⟩ :=
    EtaIntegralAlgebras.finiteColimit S C (fun U hU => f.isIntegral_app U hU)
  choose B he hf using h
  let Y := fun i => relativeSpectrum S (B i)
  have ha (i : I) : IsAffineHom (Y i).hom := (RelSpec.charts.2.1 S (B i)).1
  have hi (i : I) : Nonempty (testAlgebra (Y i) ≅ A.obj i) := by
    obtain ⟨G⟩ := RelSpec.charts.1 S (B i)
    obtain ⟨e, _⟩ := (RelSpec.charts.2.1 S (B i)).2 G
    exact ⟨e ≪≫ eqToIso (he i)⟩
  obtain ⟨D, t, ⟨ht⟩, hpt, hD⟩ :=
    liftColimit (testAlgebraFunctor S) A v hv (op (Over.mk f)) (eqToIso hp)
      (fun i => op (Y i)) (fun i => (hi i).some)
      (fun i => functions (Y i) (ha i)) (functions (Over.mk f) (inferInstanceAs (IsAffineHom f)))
  refine ⟨Iᵒᵖ, inferInstance, inferInstance, D.leftOp, coneLeftOpOfCocone t,
    ⟨isLimitConeLeftOpOfCocone D ht⟩, congrArg Opposite.unop hpt, ?_⟩
  intro i
  change IsFinite (D.obj i.unop).unop.hom
  rw [hD]
  exact (RelSpec.finite S (B i.unop)).2 (hf i.unop)

end GeoVolumeTwo.EtaIntegralLimits
