import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProj
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociatedAffineSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomogeneousLocalization
open TensorProduct
open scoped TensorProduct

universe u

namespace SchemeFoundations.RelativeProj

open Specs.SchemeFoundations.RelativeProj
open Specs.SchemeFoundations.QuasiCoherentAffineTest
open Specs.SchemeFoundations.ProjAffineBaseChange

noncomputable section

set_option linter.style.haveILetI false

def relativeProj : RelativeProjType.{u} :=
  Specs.SchemeFoundations.RelativeProj.relativeProj

section AffineAlgebra

variable {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra A C]
  {G : ℕ → Submodule R B} {H : ℕ → Submodule A C} [GradedAlgebra G] [GradedAlgebra H]

/-- A graded map whose maps on all homogeneous pieces are surjective generates the
target irrelevant ideal. -/
private theorem irrelevant_le_of_surjective (v : G →+*ᵍ H)
    (hv : ∀ n, Function.Surjective (v.gradedAddHom n)) :
    HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map v := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  refine (HomogeneousIdeal.toIdeal_irrelevant_le H).mpr fun n hn c hc => ?_
  obtain ⟨b, hb⟩ := hv n ⟨c, hc⟩
  have hb' : (b : B) ∈ (HomogeneousIdeal.irrelevant G).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem G hn b.2
  have eq : v (b : B) = c := congrArg Subtype.val hb
  have hm : v (b : B) ∈ Ideal.map v.toRingHom (HomogeneousIdeal.irrelevant G).toIdeal :=
    Ideal.mem_map_of_mem v.toRingHom hb'
  exact eq ▸ hm

private theorem bijective_of_graded_bijective (v : G →+*ᵍ H)
    (hv : ∀ n, Function.Bijective (v.gradedAddHom n)) : Function.Bijective v := by
  have hm : Function.Bijective (DirectSum.map (v.gradedAddHom)) :=
    ⟨(DirectSum.map_injective _).mpr fun n => (hv n).1,
      (DirectSum.map_surjective _).mpr fun n => (hv n).2⟩
  have he : (DirectSum.decomposeAddEquiv H) ∘ v =
      (DirectSum.map v.gradedAddHom) ∘ (DirectSum.decomposeAddEquiv G) :=
    funext fun _ => DirectSum.decompose_map G H v
  have hb := hm.comp (DirectSum.decomposeAddEquiv G).bijective
  rw [← he] at hb
  exact ⟨fun _ _ h => hb.1 (congrArg (DirectSum.decomposeAddEquiv H) h), fun c => by
    obtain ⟨b, hb⟩ := hb.2 (DirectSum.decomposeAddEquiv H c)
    exact ⟨b, (DirectSum.decomposeAddEquiv H).injective hb⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem map_toSpecZero
    {v : G →+*ᵍ H} (hv : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map v) :
    Proj.map v hv ≫ Proj.toSpecZero G =
      Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom v.gradedZeroRingHom) := by
  refine (Proj.mapAffineOpenCover v hv).openCover.hom_ext _ _ fun i => ?_
  change (Proj.awayι H (v i.2) (v.map_mem i.2.2) i.1.2) ≫
      Proj.map v hv ≫ Proj.toSpecZero G =
    (Proj.awayι H (v i.2) (v.map_mem i.2.2) i.1.2) ≫ Proj.toSpecZero H ≫ _
  have eq := Proj.awayι_comp_map v hv i.1.2 i.2 i.2.2
  rw [← Category.assoc, eq, Category.assoc, Proj.awayι_toSpecZero,
    ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply val_injective
  change (Away.map v i.2 (mk ⟨0, x, 1, one_mem _⟩)).val =
    (mk ⟨0, v.gradedZeroRingHom x, 1, one_mem _⟩).val
  rw [Away.map, map_mk, val_mk, val_mk]
  simp [GradedRingHom.gradedZeroRingHom]

variable [Algebra R A] in
private theorem map_structureMap {v : G →+*ᵍ H}
    (hv : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map v)
    (h : ∀ r : R, v (algebraMap R B r) = algebraMap A C (algebraMap R A r)) :
    Proj.map v hv ≫ structureMap G = structureMap H ≫ ringBaseMap (R := R) (S := A) := by
  unfold structureMap ringBaseMap
  rw [← Category.assoc, map_toSpecZero hv, Category.assoc, ← Spec.map_comp,
    Category.assoc, ← Spec.map_comp]
  apply congrArg (fun k => Proj.toSpecZero H ≫ Spec.map k)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact Subtype.ext (h r)

private theorem projMap_congr {v w : G →+*ᵍ H}
    {hv : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map v}
    {hw : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map w}
    (e : v = w) : Proj.map v hv = Proj.map w hw := by
  subst w
  rfl

private theorem projMap_isIso (v : G →+*ᵍ H)
    (hb : ∀ n, Function.Bijective (v.gradedAddHom n))
    (hv : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map v) :
    IsIso (Proj.map v hv) := by
  let e := RingEquiv.ofBijective v.toRingHom (bijective_of_graded_bijective v hb)
  let w : H →+*ᵍ G :=
    { __ := e.symm.toRingHom
      map_mem := fun {n x} hx => by
        obtain ⟨y, hy⟩ := (hb n).2 ⟨x, hx⟩
        have eq : e (y : B) = x := congrArg Subtype.val hy
        change e.symm x ∈ G n
        rw [← eq, RingEquiv.symm_apply_apply]
        exact y.2 }
  have hw : HomogeneousIdeal.irrelevant G ≤ (HomogeneousIdeal.irrelevant H).map w :=
    irrelevant_le_of_surjective (R := A) (A := R) w fun n y => ⟨v.gradedAddHom n y,
      Subtype.ext (e.symm_apply_apply y)⟩
  have h₁ : v.comp w = GradedRingHom.id H := GradedRingHom.ext fun x => e.apply_symm_apply x
  have h₂ : w.comp v = GradedRingHom.id G := GradedRingHom.ext fun x => e.symm_apply_apply x
  refine ⟨Proj.map w hw, ?_, ?_⟩
  · simpa only [h₁, Proj.map_id] using (Proj.map_comp w v hw hv).symm
  · simpa only [h₂, Proj.map_id] using (Proj.map_comp v w hv hw).symm

variable [Algebra R A] in
set_option backward.isDefEq.respectTransparency false in
/-- The affine comparison for a graded homomorphism inducing scalar extension on
every homogeneous piece. -/
private theorem affineComparison (pieces : GradingStatement.{u}) (pb : PullbackStatement.{u})
    (v : G →+*ᵍ H)
    (hv : ∀ r : R, v (algebraMap R B r) = algebraMap A C (algebraMap R A r))
    (h : ∀ n : ℕ, ∃ e : A ⊗[R] G n ≃ₗ[A] H n,
      ∀ (s : A) (b : G n), (e (s ⊗ₜ b) : C) = algebraMap A C s * v b) :
    ∃ k : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map v,
      IsPullback (Proj.map v k) (structureMap H) (structureMap G)
        (ringBaseMap (R := R) (S := A)) := by
  letI : Algebra R C := Algebra.compHom C (algebraMap R A)
  letI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' rfl
  let w : G →ₐᵍ[R] (fun i => (H i).restrictScalars R) :=
    { toFun := v
      map_one' := map_one v
      map_mul' := map_mul v
      map_zero' := map_zero v
      map_add' := map_add v
      commutes' := hv
      map_mem := fun hx => v.map_mem hx }
  let m := GradedAlgHom.liftEquiv G H w
  let m' : grading A G →+*ᵍ H := m.toGradedRingHom
  have hm (n : ℕ) : Function.Bijective (m'.gradedAddHom n) := by
    obtain ⟨e, he⟩ := h n
    obtain ⟨d, hd⟩ := pieces (S := A) G n
    have eq : (m'.gradedAddHom n).comp d.toLinearMap.toAddMonoidHom = e.toLinearMap.toAddMonoidHom := by
      apply AddMonoidHom.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul s b =>
        apply Subtype.ext
        change m (d (s ⊗ₜ b) : A ⊗[R] B) = (e (s ⊗ₜ b) : C)
        rw [hd, he, GradedAlgHom.liftEquiv_tmul, Algebra.smul_def]
        rfl
    have eq' : (m'.gradedAddHom n : grading A G n → H n) = e ∘ d.symm := by
      funext x
      have hx := DFunLike.congr_fun eq (d.symm x)
      simpa using hx
    rw [eq']
    exact e.bijective.comp d.symm.bijective
  have hm₁ := irrelevant_le_of_surjective m' (fun n => (hm n).2)
  haveI : IsIso (Proj.map m' hm₁) := projMap_isIso m' hm hm₁
  obtain ⟨hc, hp⟩ := pb (S := A) G
  have hmv : m'.comp (scalarInclusion (S := A) G) = v := by
    ext b
    change m ((1 : A) ⊗ₜ b) = v b
    rw [GradedAlgHom.liftEquiv_tmul, one_smul]
    rfl
  have hcmp : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map v :=
    hmv ▸ HomogeneousIdeal.irrelevant_le_map_comp hc hm₁
  refine ⟨hcmp, hp.of_iso (asIso (Proj.map m' hm₁)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)⟩
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [← cancel_epi (Proj.map m' hm₁)]
    simp only [asIso_inv, IsIso.hom_inv_id_assoc]
    rw [← Proj.map_comp _ _ hc hm₁]
    exact projMap_congr hmv
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [← cancel_epi (Proj.map m' hm₁)]
    simp only [asIso_inv, IsIso.hom_inv_id_assoc]
    have hs := map_structureMap (R := A) (A := A) (v := m') hm₁
      (fun a => m.commutes a)
    have ha : ringBaseMap (R := A) (S := A) = 𝟙 (Spec (CommRingCat.of A)) := by
      change Spec.map (𝟙 (CommRingCat.of A)) = _
      simp
    simpa only [ha, Category.comp_id] using hs

end AffineAlgebra


section Gluing

variable {S T : Scheme.{u}}

private theorem affineTopMap (f : T ⟶ S) (U : S.affineOpens) (V : T.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    Spec.map (f.appLE U.1 V.1 h) ≫ U.2.isoSpec.inv =
      V.2.isoSpec.inv ≫ f.resLE U.1 V.1 h := by
  rw [← cancel_epi V.2.isoSpec.hom, ← cancel_mono U.2.isoSpec.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  exact Scheme.Opens.toSpecΓ_SpecMap_appLE f U.1 V.1 h

private theorem affineRestrictionBase (U V : S.affineOpens) (i : U ⟶ V) :
    Spec.map (ringRes (show U.1 ≤ V.1 from i.le)) ≫ V.2.isoSpec.inv =
      U.2.isoSpec.inv ≫ S.homOfLE i.le := by
  rw [← cancel_epi U.2.isoSpec.hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [U.2.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← V.2.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictChart (pieces : GradingStatement.{u}) (pb : PullbackStatement.{u})
    (B : QCGradedAlgebra S) {U V : S.affineOpens} (i : U ⟶ V) :
    ∃ k : HomogeneousIdeal.irrelevant (B.grading U.1) ≤
        (HomogeneousIdeal.irrelevant (B.grading V.1)).map (B.res i.le),
      IsPullback (Proj.map (B.res i.le) k) (B.chartBase U) (B.chartBase V) (S.homOfLE i.le) := by
  let I : U.1 ≤ V.1 := i.le
  letI : Algebra Γ(S, V.1) Γ(S, U.1) := (ringRes I).hom.toAlgebra
  have ha (r : Γ(S, V.1)) :
      B.res I (algebraMap Γ(S, V.1) (B.ring V.1) r) =
        algebraMap Γ(S, U.1) (B.ring U.1) (algebraMap Γ(S, V.1) Γ(S, U.1) r) :=
    congrArg (fun k : Γ(S, V.1) ⟶ B.ring U.1 => k r)
      (B.scalar.naturality (homOfLE I).op).symm
  have ht (n : ℕ) : ∃ e : Γ(S, U.1) ⊗[Γ(S, V.1)] B.grading V.1 n ≃ₗ[Γ(S, U.1)] B.grading U.1 n,
      ∀ s b, (e (s ⊗ₜ b) : B.ring U.1) = algebraMap Γ(S, U.1) (B.ring U.1) s * B.res I b := by
    obtain ⟨e, he⟩ := SchemeFoundations.QuasiCoherentAffineTest.module_tensor_restriction
      S (B.degree n) (B.qc n) V.1 U.1 V.2 U.2 I
    refine ⟨(AlgebraTensorModule.congr (LinearEquiv.refl _ _) (B.degreeSections V.1 n).symm).trans
      (e.trans (B.degreeSections U.1 n)), ?_⟩
    intro s b
    simp only [LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
      he, map_smul, SetLike.val_smul, Algebra.smul_def]
    rw [B.degreeSections_res, LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨k, hp⟩ := affineComparison pieces pb (B.res I) ha ht
  refine ⟨k, hp.of_iso (Iso.refl _) (Iso.refl _) U.2.isoSpec.symm V.2.isoSpec.symm
    (by simp) (by simp [QCGradedAlgebra.chartBase]) (by simp [QCGradedAlgebra.chartBase]) ?_⟩
  exact affineRestrictionBase U V i

theorem affineRestrictions_conditional (pieces : GradingStatement.{u}) (pb : PullbackStatement.{u}) :
    RestrictionStatement.{u} := by
  intro S B
  let H : B.HasProjRestrictions := fun {_ _} h =>
    (restrictChart pieces pb B (homOfLE h)).choose
  exact ⟨H, fun i => (restrictChart pieces pb B i).choose_spec⟩

set_option backward.isDefEq.respectTransparency false in
theorem gluing_conditional (pieces : GradingStatement.{u}) (pb : PullbackStatement.{u}) :
    GluingStatement.{u} := by
  intro S B
  obtain ⟨H, h⟩ := affineRestrictions_conditional pieces pb S B
  let n : B.charts H ⟶ S.directedAffineCover.functorOfLocallyDirected :=
    { app := B.chartBase
      naturality := fun _ _ i => (h i).w }
  let d : S.directedAffineCover.RelativeGluingData := ⟨B.charts H, n, fun {_ _} i => h i⟩
  letI : ∀ {i j : S.directedAffineCover.I₀} (f : i ⟶ j),
      IsOpenImmersion (d.functor.map f) := fun {_ _} f =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (d.equifibered f).flip inferInstance
  letI : (d.functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.isLocallyDirected_of_equifibered_of_injective d.natTrans d.equifibered
      (fun i => (d.functor.map i).injective)
  apply Classical.epsilon_spec_aux ⟨Over.mk (𝟙 S)⟩
    (fun P => Nonempty (Gluing B P))
  refine ⟨Over.mk d.toBase, ⟨⟨H, ?_, ?_⟩⟩⟩
  · exact (colimit.cocone d.functor).ι
  · exact d.isPullback_natTrans_ι_toBase

variable {B : QCGradedAlgebra S} {P : Over S}

private instance chart_isOpenImmersion (G : Gluing B P) (U : S.affineOpens) :
    IsOpenImmersion (G.ι.app U) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (G.isPullback U) inferInstance

private theorem chart_cocone (G : Gluing B P) {U V : S.affineOpens} (i : U ⟶ V) :
    (B.charts G.hasRestrictions).map i ≫ G.ι.app V = G.ι.app U :=
  ((G.ι.naturality i).trans (Category.comp_id _))

set_option backward.isDefEq.respectTransparency false in
private def gluingCover (G : Gluing B P) : P.left.OpenCover where
  I₀ := S.affineOpens
  X := B.chart
  f := G.ι.app
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun U => chart_isOpenImmersion G U⟩
    obtain ⟨U, u, hu⟩ := S.directedAffineCover.exists_eq (P.hom x)
    obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (G.isPullback U) u x hu
    exact ⟨U, y, hy⟩

private instance gluingCoverCategory (G : Gluing B P) : Category (gluingCover G).I₀ :=
  inferInstanceAs (Category S.affineOpens)

set_option backward.isDefEq.respectTransparency false in
private instance gluingCoverDirected (G : Gluing B P) : (gluingCover G).LocallyDirected where
  trans := (B.charts G.hasRestrictions).map
  trans_id := (B.charts G.hasRestrictions).map_id
  trans_comp := (B.charts G.hasRestrictions).map_comp
  w := chart_cocone G
  property_trans {U V} i := by
    have : IsOpenImmersion (G.ι.app V) := inferInstance
    have : IsOpenImmersion ((B.charts G.hasRestrictions).map i ≫ G.ι.app V) :=
      chart_cocone G i ▸ inferInstanceAs (IsOpenImmersion (G.ι.app U))
    exact IsOpenImmersion.of_comp _ (G.ι.app V)
  directed {U V} x := by
    let xu := pullback.fst ((gluingCover G).f U) ((gluingCover G).f V) x
    let xv := pullback.snd ((gluingCover G).f U) ((gluingCover G).f V) x
    have hx : G.ι.app U xu = G.ι.app V xv :=
      congrArg (fun k : _ ⟶ P.left => k x)
        (pullback.condition (f := (gluingCover G).f U) (g := (gluingCover G).f V))
    obtain ⟨K, ku, kv, z, hz, -⟩ := S.directedAffineCover.exists_of_f_eq_f
      (B.chartBase U xu) (B.chartBase V xv) (by
        change U.1.ι (B.chartBase U xu) = V.1.ι (B.chartBase V xv)
        change (B.chartBase U ≫ U.1.ι) xu = (B.chartBase V ≫ V.1.ι) xv
        rw [(G.isPullback U).w, (G.isPullback V).w]
        exact congrArg P.hom hx)
    have eq : S.directedAffineCover.f K z = P.hom (G.ι.app U xu) := by
      calc
        S.directedAffineCover.f K z =
            S.directedAffineCover.f U (S.directedAffineCover.trans ku z) :=
          congrArg (fun k : _ ⟶ S => k z) (S.directedAffineCover.trans_map ku).symm
        _ = S.directedAffineCover.f U (B.chartBase U xu) := congrArg _ hz
        _ = P.hom (G.ι.app U xu) :=
          congrArg (fun k : B.chart U ⟶ S => k xu) (G.isPullback U).w
    obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (G.isPullback K) z
      (G.ι.app U xu) eq
    refine ⟨K, ku, kv, y, ?_⟩
    apply (pullback.fst ((gluingCover G).f U) ((gluingCover G).f V) ≫ G.ι.app U).injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc]
    change ((B.charts G.hasRestrictions).map ku ≫ G.ι.app U) y = G.ι.app U xu
    rw [chart_cocone]
    exact hy

private def gluingIsColimit (G : Gluing B P) : IsColimit (Cocone.mk P.left G.ι) :=
  (gluingCover G).isColimitCoconeOfLocallyDirected

set_option backward.isDefEq.respectTransparency false in
theorem uniqueGluing_conditional : UniquenessStatement.{u} := by
  intro S B P G H
  let e := (gluingIsColimit G).coconePointUniqueUpToIso (gluingIsColimit H)
  have eh (U : S.affineOpens) : G.ι.app U ≫ e.hom = H.ι.app U :=
    (gluingIsColimit G).fac (Cocone.mk P.left H.ι) U
  have ew : e.hom ≫ P.hom = (Specs.SchemeFoundations.RelativeProj.relativeProj S B).hom := by
    apply (gluingIsColimit G).hom_ext
    intro U
    change G.ι.app U ≫ (e.hom ≫ P.hom) = G.ι.app U ≫ _
    rw [← Category.assoc, eh, ← (H.isPullback U).w, (G.isPullback U).w]
  let E := Over.isoMk e ew
  refine ⟨E, eh, fun d hd => ?_⟩
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply (gluingIsColimit G).hom_ext
  intro U
  exact (hd U).trans (eh U).symm

end Gluing


section BaseChange

variable {S T W : Scheme.{u}} {f : T ⟶ S}
variable {B : QCGradedAlgebra S} {C : QCGradedAlgebra T}

/-- Every neighborhood contains an affine neighborhood of the indicated point. -/
private theorem affineNeighborhood {X : Scheme.{u}} (x : X) (U : X.Opens) (hx : x ∈ U) :
    ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ U := by
  obtain ⟨V, hV, hxV, h⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact ⟨⟨V, hV⟩, hxV, h⟩

private abbrev AffinePair (f : T ⟶ S) :=
  {p : S.affineOpens × T.affineOpens // p.2.1 ≤ f ⁻¹ᵁ p.1.1}

namespace AffinePair

private abbrev target (p : AffinePair f) := p.1.1
private abbrev source (p : AffinePair f) := p.1.2
private abbrev le_preimage (p : AffinePair f) := p.2

private theorem exists_mem (f : T ⟶ S) (x : T) : ∃ p : AffinePair f, x ∈ p.source.1 := by
  obtain ⟨U, hu, -⟩ := affineNeighborhood (f x) ⊤ (by trivial)
  obtain ⟨V, hv, h⟩ := affineNeighborhood x (f ⁻¹ᵁ U.1) hu
  exact ⟨⟨(U, V), h⟩, hv⟩

private theorem exists_common (p q : AffinePair f) {x : T}
    (hp : x ∈ p.source.1) (hq : x ∈ q.source.1) :
    ∃ r : AffinePair f, r ≤ p ∧ r ≤ q ∧ x ∈ r.source.1 := by
  obtain ⟨U, hu, hU⟩ := affineNeighborhood (f x) (p.target.1 ⊓ q.target.1)
    ⟨p.le_preimage hp, q.le_preimage hq⟩
  obtain ⟨V, hv, hV⟩ := affineNeighborhood x
    (p.source.1 ⊓ q.source.1 ⊓ f ⁻¹ᵁ U.1) ⟨⟨hp, hq⟩, hu⟩
  exact ⟨⟨(U, V), hV.trans inf_le_right⟩,
    ⟨hU.trans inf_le_left, hV.trans (inf_le_left.trans inf_le_left)⟩,
    ⟨hU.trans inf_le_right, hV.trans (inf_le_left.trans inf_le_right)⟩, hv⟩

end AffinePair

private theorem AffinePair.exists_mem_le (f : T ⟶ S)
    {O : T.Opens} {x : T} (hx : x ∈ O) :
    ∃ p : AffinePair f, p.source.1 ≤ O ∧ x ∈ p.source.1 := by
  obtain ⟨U, hU, -⟩ := affineNeighborhood (f x) ⊤ (by trivial)
  obtain ⟨V, hV, h⟩ := affineNeighborhood x (O ⊓ f ⁻¹ᵁ U.1) ⟨hx, hU⟩
  exact ⟨⟨(U, V), h.trans inf_le_right⟩, h.trans inf_le_left, hV⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compatible sections on the affine pairs contained in an open glue uniquely
to a section on that open. -/
private theorem gluingSectionsOnAffinePairs (f : T ⟶ S) (N : T.Modules) (O : T.Opens)
    (s : ∀ p : {p : AffinePair f // p.source.1 ≤ O}, Γ(N, p.1.source.1))
    (hs : ∀ {p q : {p : AffinePair f // p.source.1 ≤ O}} (h : p ≤ q), N.presheaf.map (homOfLE
      (show p.1.source.1 ≤ q.1.source.1 from h.2)).op (s q) = s p) :
    ∃! x : Γ(N, O), ∀ p : {p : AffinePair f // p.source.1 ≤ O},
      N.presheaf.map (homOfLE p.2).op x = s p := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} T := ⟨N.presheaf, N.isSheaf⟩
  let I := {p : AffinePair f // p.source.1 ≤ O}
  let U (p : I) := p.1.source.1
  refine F.existsUnique_gluing' U O (fun p => homOfLE p.2) ?_ s ?_
  · intro x hx
    apply TopologicalSpace.Opens.mem_iSup.mpr
    obtain ⟨p, hp, hxp⟩ := AffinePair.exists_mem_le f hx
    exact ⟨⟨p, hp⟩, hxp⟩
  · intro p q
    let J := {r : I // r ≤ p ∧ r ≤ q}
    let V (r : J) := U r.1
    have hj (r : J) : V r ≤ U p ⊓ U q :=
      le_inf (show r.1.1.source.1 ≤ p.1.source.1 from r.2.1.2)
        (show r.1.1.source.1 ≤ q.1.source.1 from r.2.2.2)
    apply F.eq_of_locally_eq' V _ (fun r => homOfLE (hj r))
    · intro x hx
      apply TopologicalSpace.Opens.mem_iSup.mpr
      obtain ⟨r, hrp, hrq, hxr⟩ := AffinePair.exists_common p.1 q.1 hx.1 hx.2
      exact ⟨⟨⟨r, (show r.source.1 ≤ p.1.source.1 from hrp.2).trans p.2⟩, hrp, hrq⟩, hxr⟩
    · intro r
      change N.presheaf.map _ (N.presheaf.map _ (s p)) =
        N.presheaf.map _ (N.presheaf.map _ (s q))
      rw [← N.presheaf.map_comp_apply, ← N.presheaf.map_comp_apply]
      exact (hs r.2.1).trans (hs r.2.2).symm

private def pairCover (f : T ⟶ S) : T.OpenCover where
  I₀ := AffinePair f
  X p := p.source.1
  f p := p.source.1.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun p => inferInstanceAs (IsOpenImmersion p.source.1.ι)⟩
    obtain ⟨p, hp⟩ := AffinePair.exists_mem f x
    exact ⟨p, ⟨x, hp⟩, rfl⟩

private theorem pair_scalar (a : SectionMap f B C) (p : AffinePair f)
    (r : Γ(S, p.target.1)) :
    a.onPair p.le_preimage (B.scalar.app (op p.target.1) r) =
      C.scalar.app (op p.source.1) (f.appLE p.target.1 p.source.1 p.le_preimage r) := by
  change C.sections.map (homOfLE p.le_preimage).op
    (a.app p.target.1 (B.scalar.app (op p.target.1) r)) = _
  rw [a.scalar]
  exact congrArg (fun k : Γ(T, f ⁻¹ᵁ p.target.1) ⟶ C.ring p.source.1 => k (f.app p.target.1 r))
    (C.scalar.naturality (homOfLE p.le_preimage).op).symm

private theorem pairChart (pieces : GradingStatement.{u}) (pb : PullbackStatement.{u})
    (a : SectionMap f B C) (ha : a.IsAffineTensor) (p : AffinePair f) :
    ∃ k : HomogeneousIdeal.irrelevant (C.grading p.source.1) ≤
        (HomogeneousIdeal.irrelevant (B.grading p.target.1)).map (a.onPair p.le_preimage),
      IsPullback (Proj.map (a.onPair p.le_preimage) k) (C.chartBase p.source)
        (B.chartBase p.target) (f.resLE p.target.1 p.source.1 p.le_preimage) := by
  letI : Algebra Γ(S, p.target.1) Γ(T, p.source.1) :=
    (f.appLE p.target.1 p.source.1 p.le_preimage).hom.toAlgebra
  obtain ⟨k, h⟩ := affineComparison pieces pb (a.onPair p.le_preimage) (pair_scalar a p)
    (ha p.target p.source p.le_preimage)
  refine ⟨k, h.of_iso (Iso.refl _) (Iso.refl _) p.source.2.isoSpec.symm p.target.2.isoSpec.symm
    (by simp) (by simp [QCGradedAlgebra.chartBase]) (by simp [QCGradedAlgebra.chartBase]) ?_⟩
  exact affineTopMap f p.target p.source p.le_preimage

private theorem sectionRes_comp (B : QCGradedAlgebra S) {U V W : S.Opens}
    (i : U ≤ V) (j : V ≤ W) : (B.res i).comp (B.res j) = B.res (i.trans j) := by
  ext x
  change B.sections.map (homOfLE i).op (B.sections.map (homOfLE j).op x) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem onPair_naturality (a : SectionMap f B C) {p q : AffinePair f} (h : p ≤ q) :
    (C.res h.2).comp (a.onPair q.le_preimage) =
      (a.onPair p.le_preimage).comp (B.res h.1) := by
  change (C.res (show p.source.1 ≤ q.source.1 from h.2)).comp
    ((C.res q.le_preimage).comp (a.app q.target.1)) =
    ((C.res p.le_preimage).comp (a.app p.target.1)).comp
      (B.res (show p.target.1 ≤ q.target.1 from h.1))
  have e := a.naturality (show p.target.1 ≤ q.target.1 from h.1)
  rw [GradedRingHom.comp_assoc, ← e, ← GradedRingHom.comp_assoc,
    ← GradedRingHom.comp_assoc, sectionRes_comp, sectionRes_comp]

variable {P : Over S} {Q : Over T}

set_option backward.isDefEq.respectTransparency false in
private def comparisonCover (H : Gluing C Q) (f : T ⟶ S) : Q.left.OpenCover where
  I₀ := AffinePair f
  X p := C.chart p.source
  f p := H.ι.app p.source
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun p => chart_isOpenImmersion H p.source⟩
    obtain ⟨p, hp⟩ := AffinePair.exists_mem f (Q.hom x)
    obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback
      (H.isPullback p.source) ⟨Q.hom x, hp⟩ x rfl
    exact ⟨p, y, hy⟩

private instance comparisonCoverPreorder (H : Gluing C Q) :
    Preorder (comparisonCover H f).I₀ := inferInstanceAs (Preorder (AffinePair f))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private instance comparisonCoverDirected (H : Gluing C Q) :
    (comparisonCover H f).LocallyDirected where
  trans {p q} i := (C.charts H.hasRestrictions).map (homOfLE i.le.2)
  trans_id p := (C.charts H.hasRestrictions).map_id p.source
  trans_comp {p q r} i j := (C.charts H.hasRestrictions).map_comp
    (homOfLE i.le.2) (homOfLE j.le.2)
  w i := chart_cocone H (homOfLE i.le.2)
  property_trans {p q} i := by
    have this' : IsOpenImmersion
        ((C.charts H.hasRestrictions).map (homOfLE i.le.2) ≫ H.ι.app q.source) :=
      chart_cocone H (homOfLE i.le.2) ▸ chart_isOpenImmersion H p.source
    exact IsOpenImmersion.of_comp _ (H.ι.app q.source)
  directed {p q} x := by
    let k := pullback.fst ((comparisonCover H f).f p) ((comparisonCover H f).f q)
    let l := pullback.snd ((comparisonCover H f).f p) ((comparisonCover H f).f q)
    let y := H.ι.app p.source (k x)
    have hy : H.ι.app q.source (l x) = y :=
      congrArg (fun v : _ ⟶ Q.left => v x)
        (pullback.condition (f := (comparisonCover H f).f p) (g := (comparisonCover H f).f q)).symm
    have hp : Q.hom y ∈ p.source.1 := by
      have e := congrArg (fun v : C.chart p.source ⟶ T => v (k x)) (H.isPullback p.source).w
      exact e ▸ (C.chartBase p.source (k x)).2
    have hq : Q.hom y ∈ q.source.1 := by
      have e := congrArg (fun v : C.chart q.source ⟶ T => v (l x)) (H.isPullback q.source).w
      rw [← hy]
      exact e ▸ (C.chartBase q.source (l x)).2
    obtain ⟨r, hrp, hrq, hr⟩ := AffinePair.exists_common p q hp hq
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback
      (H.isPullback r.source) ⟨Q.hom y, hr⟩ y rfl
    refine ⟨r, homOfLE hrp, homOfLE hrq, z, ?_⟩
    apply (k ≫ H.ι.app p.source).injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc]
    change ((C.charts H.hasRestrictions).map (homOfLE hrp.2) ≫ H.ι.app p.source) z = y
    rw [chart_cocone]
    exact hz

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_naturality
    (a : SectionMap f B C) (G : Gluing B P) (H : Gluing C Q)
    (k : ∀ p : AffinePair f, HomogeneousIdeal.irrelevant (C.grading p.source.1) ≤
        (HomogeneousIdeal.irrelevant (B.grading p.target.1)).map (a.onPair p.le_preimage))
    {p q : AffinePair f} (h : p ≤ q) :
    (C.charts H.hasRestrictions).map (homOfLE h.2) ≫
        Proj.map (a.onPair q.le_preimage) (k q) ≫ G.ι.app q.target =
      Proj.map (a.onPair p.le_preimage) (k p) ≫ G.ι.app p.target := by
  rw [← chart_cocone G (homOfLE h.1 : p.target ⟶ q.target)]
  change Proj.map (C.res (show p.source.1 ≤ q.source.1 from h.2)) _ ≫
      Proj.map (a.onPair q.le_preimage) (k q) ≫ G.ι.app q.target =
    Proj.map (a.onPair p.le_preimage) (k p) ≫
      Proj.map (B.res (show p.target.1 ≤ q.target.1 from h.1)) _ ≫ G.ι.app q.target
  rw [← Category.assoc, ← Proj.map_comp, ← Category.assoc, ← Proj.map_comp]
  exact congrArg (fun v => v ≫ G.ι.app q.target) (projMap_congr (onPair_naturality a h))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem baseChange_conditional (pieces : GradingStatement.{u}) (pb : PullbackStatement.{u}) :
    BaseChangeStatement.{u} := by
  intro S T f B C a ha G H
  let P := Specs.SchemeFoundations.RelativeProj.relativeProj S B
  let Q := Specs.SchemeFoundations.RelativeProj.relativeProj T C
  let k (p : AffinePair f) := (pairChart pieces pb a ha p).choose
  let maps (p : AffinePair f) := Proj.map (a.onPair p.le_preimage) (k p) ≫ G.ι.app p.target
  have compat : ∀ {p q : (comparisonCover H f).I₀} (i : p ⟶ q),
      (comparisonCover H f).trans i ≫ maps q = maps p :=
    fun {_ _} i => comparison_naturality a G H k i.le
  let g := (comparisonCover H f).glueMorphismsOfLocallyDirected maps compat
  have hg (p : AffinePair f) : H.ι.app p.source ≫ g = maps p :=
    (comparisonCover H f).map_glueMorphismsOfLocallyDirected maps compat p
  refine ⟨g, ⟨fun U V h => ⟨k ⟨(U, V), h⟩, hg ⟨(U, V), h⟩⟩, ?_⟩, ?_⟩
  · apply IsPullback.flip
    apply Scheme.isPullback_of_openCover Q.hom g f P.hom (pairCover f)
    intro p
    have localPB := (pairChart pieces pb a ha p).choose_spec.paste_horiz (G.isPullback p.target).flip
    have localPB' : IsPullback (C.chartBase p.source) (H.ι.app p.source ≫ g)
        (p.source.1.ι ≫ f) P.hom := by
      rw [hg p, ← Scheme.Hom.resLE_comp_ι f p.le_preimage]
      exact localPB.flip
    let i := ((H.isPullback p.source).flip.isoPullback)
    refine localPB'.of_iso i (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
    · change C.chartBase p.source = i.hom ≫ pullback.snd Q.hom p.source.1.ι
      exact (H.isPullback p.source).flip.isoPullback_hom_snd.symm
    · change H.ι.app p.source ≫ g = i.hom ≫ pullback.fst Q.hom p.source.1.ι ≫ g
      rw [← Category.assoc, (H.isPullback p.source).flip.isoPullback_hom_fst]
    · rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]
      rfl
  · intro g' h'
    apply (comparisonCover H f).hom_ext
    intro p
    obtain ⟨kp, hp⟩ := h'.1 p.target p.source p.le_preimage
    exact hp.trans (hg p).symm


/-- Compose the maps into the respective pushforwards. -/
def composeSectionMaps {g : W ⟶ T} {D : QCGradedAlgebra W}
    (a : SectionMap f B C) (b : SectionMap g C D) : SectionMap (g ≫ f) B D where
  app U := (b.app (f ⁻¹ᵁ U)).comp (a.app U)
  scalar U r := by
    change b.app (f ⁻¹ᵁ U) (a.app U (B.scalar.app (op U) r)) = _
    rw [a.scalar, b.scalar]
    rfl
  naturality {U V} h := by
    change (D.res (g.preimage_mono (f.preimage_mono h))).comp
      ((b.app (f ⁻¹ᵁ U)).comp (a.app U)) =
      ((b.app (f ⁻¹ᵁ V)).comp (a.app V)).comp (B.res h)
    rw [← GradedRingHom.comp_assoc, b.naturality (f.preimage_mono h), GradedRingHom.comp_assoc,
      a.naturality h, GradedRingHom.comp_assoc]

private theorem onPair_comp {g : W ⟶ T} {D : QCGradedAlgebra W}
    (a : SectionMap f B C) (b : SectionMap g C D) (c : SectionMap (g ≫ f) B D)
    (hc : ∀ U (x : B.ring U), c.app U x = b.app (f ⁻¹ᵁ U) (a.app U x))
    {U : S.Opens} {V : T.Opens} {Z : W.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (k : Z ≤ g ⁻¹ᵁ V) :
    (b.onPair k).comp (a.onPair h) = c.onPair (k.trans (g.preimage_mono h)) := by
  have e : c.app U = (b.app (f ⁻¹ᵁ U)).comp (a.app U) := GradedRingHom.ext (hc U)
  unfold SectionMap.onPair
  rw [GradedRingHom.comp_assoc, ← GradedRingHom.comp_assoc (b.app V),
    ← b.naturality h, GradedRingHom.comp_assoc (D.res _),
    ← GradedRingHom.comp_assoc (D.res _), sectionRes_comp, e]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem baseChange_comp_conditional : IterationStatement.{u} := by
  intro S T W f g B C D a b c hc G H I p q r hp hq hr
  let P := Specs.SchemeFoundations.RelativeProj.relativeProj W D
  let U (V : AffinePair f) := V.target
  let V (K : AffinePair f) := K.source
  let cover : P.left.OpenCover :=
    { I₀ := {t : AffinePair f × W.affineOpens // t.2.1 ≤ g ⁻¹ᵁ (V t.1).1}
      X := fun t => D.chart t.1.2
      f := fun t => I.ι.app t.1.2
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun t => chart_isOpenImmersion I t.1.2⟩
        obtain ⟨K, hx⟩ := AffinePair.exists_mem f (g (P.hom x))
        obtain ⟨Z, hZ, h⟩ := affineNeighborhood (P.hom x) (g ⁻¹ᵁ (V K).1) hx
        obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback (I.isPullback Z)
          ⟨P.hom x, hZ⟩ x rfl
        exact ⟨⟨(K, Z), h⟩, z, hz⟩ }
  apply cover.hom_ext
  rintro ⟨⟨K, Z⟩, h⟩
  obtain ⟨ha, ha'⟩ := hp (U K) (V K) K.le_preimage
  obtain ⟨hb, hb'⟩ := hq (V K) Z h
  obtain ⟨hd, hd'⟩ := hr (U K) Z (h.trans (g.preimage_mono K.le_preimage))
  change I.ι.app Z ≫ q ≫ p = I.ι.app Z ≫ r
  rw [← Category.assoc, hb', Category.assoc, ha', ← Category.assoc, ← Proj.map_comp, hd']
  exact congrArg (fun v => v ≫ G.ι.app (U K)) (projMap_congr (onPair_comp a b c hc K.le_preimage h))

end BaseChange


section PullbackModules

open Specs.SchemeFoundations.AssociatedAffineSheaves

set_option backward.isDefEq.respectTransparency false in
/-- The affine comparison, normalized by the unit of inverse image on modules. -/
private theorem spectrumPullbackTensor {R A : CommRingCat.{u}} (f : R ⟶ A)
    (M : (Spec R).Modules) (hM : M.IsQuasicoherent) :
    letI := f.hom.toAlgebra
    ∃ e : A ⊗[R] moduleSpecΓFunctor.obj M ≃ₗ[A]
      moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map f)).obj M),
      ∀ (s : A) (m : moduleSpecΓFunctor.obj M), e (s ⊗ₜ m) = s •
        (show moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map f)).obj M) from
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).unit.app M).app ⊤ m) := by
  letI := f.hom.toAlgebra
  obtain ⟨bc, hbc⟩ := SchemeFoundations.AssociatedAffineSheaves.module_pullback.{u}
  let F := Scheme.Modules.pullback (Spec.map f)
  let F' := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
  let ΓA := moduleSpecΓFunctor (R := A)
  let N := moduleSpecΓFunctor.obj M
  let N' := (ModuleCat.extendScalars f.hom).obj N
  let c := M.fromTildeΓ
  haveI : IsIso c := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp hM
  let d := F.mapIso (asIso c).symm ≪≫ (bc R A f).app N
  let e := tilde.isoTop N' ≪≫ ΓA.mapIso d.symm
  refine ⟨e.toLinearEquiv, fun s m => ?_⟩
  have he : e.hom ((1 : A) ⊗ₜ[R] m) = (F'.unit.app M).app ⊤ m := by
    have hh : c ≫ F'.homEquiv _ _ d.hom = F'.homEquiv _ _ ((bc R A f).hom.app N) := by
      have eq : F.map c ≫ d.hom = (bc R A f).hom.app N := by simp [d, c]
      rw [← F'.homEquiv_naturality_left, eq]
      rfl
    have hglobal : c.app ⊤ (tilde.toOpen N ⊤ m) = m := by
      have h := congrArg (fun z => z m) (Scheme.Modules.toOpen_fromTildeΓ_app M ⊤)
      change c.app ⊤ (tilde.toOpen N ⊤ m) =
        (modulesSpecToSheaf.obj M).obj.map (𝟙 (op ⊤)) m at h
      exact h.trans (congrArg (fun z : N ⟶ N => z m)
        ((modulesSpecToSheaf.obj M).obj.map_id (op ⊤)))
    have hh' := congrArg (fun z => z.app ⊤ (tilde.toOpen N ⊤ m)) hh
    rw [F'.homEquiv_unit] at hh'
    have hh'' :
        d.hom.app ⊤ ((F'.unit.app M).app ⊤ (c.app ⊤ (tilde.toOpen N ⊤ m))) =
          tilde.toOpen N' ⊤ ((1 : A) ⊗ₜ[R] m) :=
      hh'.trans (hbc R A f N m)
    rw [hglobal] at hh''
    apply (ConcreteCategory.bijective_of_isIso (ΓA.map d.hom)).1
    change (ΓA.map d.hom) ((ΓA.map d.inv) (tilde.toOpen N' ⊤ ((1 : A) ⊗ₜ[R] m))) = _
    rw [← ConcreteCategory.comp_apply, ← ΓA.map_comp, d.inv_hom_id, ΓA.map_id]
    exact hh''.symm
  have hs : s • ((1 : A) ⊗ₜ[R] m : N') = s ⊗ₜ[R] m :=
    (ModuleCat.ExtendScalars.smul_tmul f.hom s 1 m).trans (by rw [mul_one])
  calc
    e.toLinearEquiv (s ⊗ₜ[R] m) = e.toLinearEquiv (s • ((1 : A) ⊗ₜ[R] m : N')) :=
      congrArg e.toLinearEquiv hs.symm
    _ = s • e.hom ((1 : A) ⊗ₜ[R] m) := map_smul e.toLinearEquiv _ _
    _ = _ := congrArg (s • ·) he


variable {S T : Scheme.{u}}

open private affineChart_image_top affineSectionEquiv affineSectionEquiv_apply
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest

private theorem affinePairComp (f : T ⟶ S) (U : S.affineOpens) (V : T.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    Spec.map (f.appLE U.1 V.1 h) ≫ U.2.fromSpec = V.2.fromSpec ≫ f := by
  rw [← U.2.isoSpec_inv_ι, ← V.2.isoSpec_inv_ι, ← Category.assoc, affineTopMap f U V h,
    Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

private def affinePairPushforward (f : T ⟶ S) (U : S.affineOpens) (V : T.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    Scheme.Modules.pushforward V.2.fromSpec ⋙ Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward (Spec.map (f.appLE U.1 V.1 h)) ⋙
        Scheme.Modules.pushforward U.2.fromSpec :=
  Scheme.Modules.pushforwardComp _ _ ≪≫
    Scheme.Modules.pushforwardCongr (affinePairComp f U V h).symm ≪≫
      (Scheme.Modules.pushforwardComp _ _).symm

private def affinePairPullback (f : T ⟶ S) (U : S.affineOpens) (V : T.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) :
    letI := U.2.isOpenImmersion_fromSpec
    letI := V.2.isOpenImmersion_fromSpec
    Scheme.Modules.restrictFunctor U.2.fromSpec ⋙
      Scheme.Modules.pullback (Spec.map (f.appLE U.1 V.1 h)) ≅
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor V.2.fromSpec := by
  letI := U.2.isOpenImmersion_fromSpec
  letI := V.2.isOpenImmersion_fromSpec
  exact (conjugateIsoEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.restrictAdjunction V.2.fromSpec))
    ((Scheme.Modules.restrictAdjunction U.2.fromSpec).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (f.appLE U.1 V.1 h))))).symm
        (affinePairPushforward f U V h)

set_option backward.isDefEq.respectTransparency false in
/-- Inverse image preserves quasi-coherence. The given affine pullback result applies
after restricting to an affine pair. -/
theorem isQuasicoherent_pullback (f : T ⟶ S) (M : S.Modules) (hM : M.IsQuasicoherent) :
    ((Scheme.Modules.pullback f).obj M).IsQuasicoherent := by
  let N := (Scheme.Modules.pullback f).obj M
  apply (SchemeFoundations.QuasiCoherentAffineTest.module_affine_test T N).1.mpr
  refine ⟨AffinePair f, fun p => p.source.1, ?_, fun p => p.source.2, ?_⟩
  · apply TopologicalSpace.IsOpenCover.mk
    apply top_le_iff.mp
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr (AffinePair.exists_mem f x)
  · intro p
    let φ := f.appLE p.target.1 p.source.1 p.le_preimage
    let L := moduleOnAffine M p.target.2
    let L' := moduleSpecΓFunctor.obj L
    haveI : M.IsQuasicoherent := hM
    haveI : L.IsQuasicoherent := inferInstanceAs
      ((Scheme.Modules.restrictFunctor p.target.2.fromSpec).obj M).IsQuasicoherent
    obtain ⟨bc, -⟩ := SchemeFoundations.AssociatedAffineSheaves.module_pullback.{u}
    let E := (((bc _ _ φ).app L').symm ≪≫
      (Scheme.Modules.pullback (Spec.map φ)).mapIso (asIso L.fromTildeΓ)) ≪≫
        (affinePairPullback f p.target p.source p.le_preimage).app M
    exact ⟨(ModuleCat.extendScalars φ.hom).obj L', ⟨E⟩⟩



private theorem moduleMap_res {X : Scheme.{u}} {M N : X.Modules} (a : M ⟶ N)
    {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    N.presheaf.map (homOfLE h).op (a.app U x) =
      a.app V (M.presheaf.map (homOfLE h).op x) :=
  congrArg (fun k : Γ(M, U) ⟶ Γ(N, V) => k x)
    (a.mapPresheaf.naturality (homOfLE h).op).symm

set_option backward.isDefEq.respectTransparency false in
private theorem affineRestrictionUnitTop {X : Scheme.{u}}
    (M : X.Modules) (U : X.affineOpens) (m : Γ(M, U.1)) :
    let i := U.2.fromSpec
    letI := U.2.isOpenImmersion_fromSpec
    (moduleOnAffine M U.2).presheaf.map (homOfLE U.2.fromSpec_preimage_self.ge).op
        (((Scheme.Modules.restrictAdjunction i).unit.app M).app U.1 m) =
      (affineSectionEquiv M U.2).symm m := by
  let i := U.2.fromSpec
  let a : op U.1 ⟶ op (i ''ᵁ (i ⁻¹ᵁ U.1)) := (homOfLE (i.image_preimage_le U.1)).op
  let b : op (i ''ᵁ (i ⁻¹ᵁ U.1)) ⟶ op (i ''ᵁ ⊤) :=
    (i.opensFunctor.map (homOfLE U.2.fromSpec_preimage_self.ge)).op
  let c : op (i ''ᵁ ⊤) ⟶ op U.1 := (eqToHom (affineChart_image_top U.2).symm).op
  have ep : a ≫ b ≫ c = 𝟙 (op U.1) := Subsingleton.elim _ _
  apply (affineSectionEquiv M U.2).injective
  refine Eq.trans ?_ ((affineSectionEquiv M U.2).apply_symm_apply m).symm
  change M.presheaf.map c (M.presheaf.map b (M.presheaf.map a m)) = m
  rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply, ep]
  exact congrArg (fun k : Γ(M, U.1) ⟶ Γ(M, U.1) => k m) (M.presheaf.map_id _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem affinePairPullback_unit (f : T ⟶ S) (U : S.affineOpens) (V : T.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) (M : S.Modules) (m : Γ(M, U.1)) :
    let N := (Scheme.Modules.pullback f).obj M
    let k := Spec.map (f.appLE U.1 V.1 h)
    let M' := moduleOnAffine M U.2
    affineSectionEquiv N V.2 (((affinePairPullback f U V h).hom.app M).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app M').app ⊤
        ((affineSectionEquiv M U.2).symm m))) =
    N.presheaf.map (homOfLE h).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U.1 m) := by
  dsimp only
  let i := U.2.fromSpec
  let j := V.2.fromSpec
  let k := Spec.map (f.appLE U.1 V.1 h)
  letI : IsOpenImmersion i := U.2.isOpenImmersion_fromSpec
  letI : IsOpenImmersion j := V.2.isOpenImmersion_fromSpec
  let N := (Scheme.Modules.pullback f).obj M
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let b := Scheme.Modules.restrictAdjunction j
  let c := Scheme.Modules.restrictAdjunction i
  let d := Scheme.Modules.pullbackPushforwardAdjunction k
  let β := affinePairPushforward f U V h
  let α := (conjugateIsoEquiv (a.comp b) (c.comp d)).symm β
  have e :
      (a.comp b).unit.app M ≫ β.hom.app ((Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor j).obj M) =
      (c.comp d).unit.app M ≫ (Scheme.Modules.pushforward k ⋙ Scheme.Modules.pushforward i).map
        (α.hom.app M) := by
    exact unit_conjugateEquiv_symm (a.comp b) (c.comp d) β.hom M
  let J := moduleOnAffine N V.2
  have ht : (⊤ : (Spec Γ(T, V.1)).Opens) ≤ k ⁻¹ᵁ (i ⁻¹ᵁ U.1) := by
    rw [show i ⁻¹ᵁ U.1 = ⊤ from U.2.fromSpec_preimage_self]
    simp
  let rho := J.presheaf.map (homOfLE ht).op
  have e' := congrArg (fun z => (affineSectionEquiv N V.2) (rho (z.app U.1 m))) e
  simp only [Adjunction.comp_unit_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Functor.comp_map, Scheme.Modules.pushforward_map_app,
    β, affinePairPushforward, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforwardCongr_hom_app_app] at e'
  have hi : (⊤ : (Spec Γ(S, U.1)).Opens) ≤ i ⁻¹ᵁ U.1 :=
    U.2.fromSpec_preimage_self.ge
  have hx : (moduleOnAffine M U.2).presheaf.map (homOfLE hi).op ((c.unit.app M).app U.1 m) =
      (affineSectionEquiv M U.2).symm m := affineRestrictionUnitTop M U m
  have hdk := moduleMap_res (d.unit.app (moduleOnAffine M U.2)) hi ((c.unit.app M).app U.1 m)
  have hdk' := hdk.trans (congrArg ((d.unit.app (moduleOnAffine M U.2)).app ⊤) hx)
  have hα := moduleMap_res (α.hom.app M) ht
    ((d.unit.app (moduleOnAffine M U.2)).app (i ⁻¹ᵁ U.1) ((c.unit.app M).app U.1 m))
  have heR := congrArg (fun x => affineSectionEquiv N V.2 x)
    (hα.trans (congrArg ((α.hom.app M).app ⊤) hdk'))
  have ej : j ⁻¹ᵁ (f ⁻¹ᵁ U.1) = k ⁻¹ᵁ (i ⁻¹ᵁ U.1) := by
    rw [← Scheme.Hom.comp_preimage, ← affinePairComp f U V h, Scheme.Hom.comp_preimage]
  let o := f ⁻¹ᵁ U.1
  let l := j ⁻¹ᵁ o
  let r := k ⁻¹ᵁ (i ⁻¹ᵁ U.1)
  have heL (n : Γ(N, o)) :
      affineSectionEquiv N V.2
        (rho (J.presheaf.map (eqToHom ej.symm).op ((b.unit.app N).app o n))) =
      N.presheaf.map (homOfLE h).op n := by
    let i₁ : op o ⟶ op (j ''ᵁ l) := (homOfLE (j.image_preimage_le o)).op
    let i₂ : op (j ''ᵁ l) ⟶ op (j ''ᵁ r) := (j.opensFunctor.map (eqToHom ej.symm)).op
    let i₃ : op (j ''ᵁ r) ⟶ op (j ''ᵁ ⊤) := (j.opensFunctor.map (homOfLE ht)).op
    let i₄ : op (j ''ᵁ ⊤) ⟶ op V.1 := (eqToHom (affineChart_image_top V.2).symm).op
    have eq : i₁ ≫ i₂ ≫ i₃ ≫ i₄ = (homOfLE h).op := Subsingleton.elim _ _
    change N.presheaf.map i₄ (N.presheaf.map i₃
      (N.presheaf.map i₂ (N.presheaf.map i₁ n))) = N.presheaf.map (homOfLE h).op n
    rw [← N.presheaf.map_comp_apply, ← N.presheaf.map_comp_apply, ← N.presheaf.map_comp_apply, eq]
  exact heR.symm.trans (e'.symm.trans (heL ((a.unit.app M).app U.1 m)))


set_option backward.isDefEq.respectTransparency false in
/-- The sections of inverse image on a compatible affine pair are the scalar
extension of the sections of the original module. -/
theorem affinePairTensor (f : T ⟶ S) (U : S.affineOpens) (V : T.affineOpens)
    (h : V.1 ≤ f ⁻¹ᵁ U.1) (M : S.Modules) (hM : M.IsQuasicoherent) :
    letI := (f.appLE U.1 V.1 h).hom.toAlgebra
    let N := (Scheme.Modules.pullback f).obj M
    ∃ e : Γ(T, V.1) ⊗[Γ(S, U.1)] Γ(M, U.1) ≃ₗ[Γ(T, V.1)] Γ(N, V.1),
      ∀ (s : Γ(T, V.1)) (m : Γ(M, U.1)),
        e (s ⊗ₜ m) = s • N.presheaf.map (homOfLE h).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U.1 m) := by
  letI := (f.appLE U.1 V.1 h).hom.toAlgebra
  let φ := f.appLE U.1 V.1 h
  let N := (Scheme.Modules.pullback f).obj M
  let L := moduleOnAffine M U.2
  haveI : M.IsQuasicoherent := hM
  haveI : L.IsQuasicoherent := inferInstanceAs
    ((Scheme.Modules.restrictFunctor U.2.fromSpec).obj M).IsQuasicoherent
  obtain ⟨e, he⟩ := spectrumPullbackTensor φ L inferInstance
  let α := affineSectionEquiv M U.2
  let β := affineSectionEquiv N V.2
  let ψ := ((moduleSpecΓFunctor (R := Γ(T, V.1))).mapIso
    ((affinePairPullback f U V h).app M)).toLinearEquiv
  refine ⟨(α.symm.baseChange Γ(S, U.1) Γ(T, V.1)).trans (e.trans (ψ.trans β)), ?_⟩
  intro s m
  change β (ψ (e (s ⊗ₜ α.symm m))) = _
  rw [he, map_smul, map_smul]
  exact congrArg (s • ·) (affinePairPullback_unit f U V h M m)

set_option backward.isDefEq.respectTransparency false in
/-- The section coordinates of a pulled-back degree agree with the corresponding
homogeneous submodule of the tensor product of section rings. -/
private theorem pullbackDegreeCoordinates (pieces : GradingStatement.{u})
    (f : T ⟶ S) (B : QCGradedAlgebra S) (p : AffinePair f) (n : ℕ) :
    letI := (f.appLE p.target.1 p.source.1 p.le_preimage).hom.toAlgebra
    let N := (Scheme.Modules.pullback f).obj (B.degree n)
    ∃ e : grading Γ(T, p.source.1) (B.grading p.target.1) n ≃ₗ[Γ(T, p.source.1)] Γ(N, p.source.1),
      ∀ (s : Γ(T, p.source.1)) (b : B.grading p.target.1 n),
        e ⟨s ⊗ₜ (b : B.ring p.target.1), Submodule.tmul_mem_baseChange_of_mem s b.2⟩ =
          s • N.presheaf.map (homOfLE p.le_preimage).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (B.degree n)).app
              p.target.1 ((B.degreeSections p.target.1 n).symm b)) := by
  letI := (f.appLE p.target.1 p.source.1 p.le_preimage).hom.toAlgebra
  obtain ⟨d, hd⟩ := pieces (S := Γ(T, p.source.1)) (B.grading p.target.1) n
  obtain ⟨e, he⟩ := affinePairTensor f p.target p.source p.le_preimage (B.degree n) (B.qc n)
  let E := (B.degreeSections p.target.1 n).symm.baseChange Γ(S, p.target.1) Γ(T, p.source.1)
  refine ⟨d.symm.trans (E.trans e), ?_⟩
  intro s b
  have eq : d (s ⊗ₜ b) =
      ⟨s ⊗ₜ (b : B.ring p.target.1), Submodule.tmul_mem_baseChange_of_mem s b.2⟩ :=
    Subtype.ext (hd s b)
  change e (E (d.symm _)) = _
  rw [← eq, LinearEquiv.symm_apply_apply]
  exact he s ((B.degreeSections p.target.1 n).symm b)


private abbrev pullbackDegree (f : T ⟶ S) (B : QCGradedAlgebra S) (n : ℕ) :=
  (Scheme.Modules.pullback f).obj (B.degree n)

private def pullbackDegreeMap (f : T ⟶ S) (B : QCGradedAlgebra S)
    (p : AffinePair f) (n : ℕ) (b : B.grading p.target.1 n) :
    Γ(pullbackDegree f B n, p.source.1) :=
  (pullbackDegree f B n).presheaf.map (homOfLE p.le_preimage).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (B.degree n)).app
      p.target.1 ((B.degreeSections p.target.1 n).symm b))

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackDegreeMap_res (f : T ⟶ S) (B : QCGradedAlgebra S)
    {p q : AffinePair f} (h : p ≤ q) (n : ℕ) (b : B.grading q.target.1 n) :
    (pullbackDegree f B n).presheaf.map
        (homOfLE (show p.source.1 ≤ q.source.1 from h.2)).op (pullbackDegreeMap f B q n b) =
      pullbackDegreeMap f B p n
        ((B.res (show p.target.1 ≤ q.target.1 from h.1)).gradedAddHom n b) := by
  let N := pullbackDegree f B n
  let M := B.degree n
  let u := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  let x := (B.degreeSections q.target.1 n).symm b
  let hU : p.target.1 ≤ q.target.1 := h.1
  let hV : p.source.1 ≤ q.source.1 := h.2
  have eq : (B.degreeSections p.target.1 n).symm ((B.res hU).gradedAddHom n b) =
      M.presheaf.map (homOfLE hU).op x := by
    apply (B.degreeSections p.target.1 n).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [B.degreeSections_res]
    exact congrArg ((B.sections.map (homOfLE hU).op).hom)
      (congrArg Subtype.val ((B.degreeSections q.target.1 n).apply_symm_apply b)).symm
  change N.presheaf.map (homOfLE hV).op
      (N.presheaf.map (homOfLE q.le_preimage).op (u.app q.target.1 x)) =
    N.presheaf.map (homOfLE p.le_preimage).op
      (u.app p.target.1 ((B.degreeSections p.target.1 n).symm ((B.res hU).gradedAddHom n b)))
  have hu : N.presheaf.map (homOfLE (f.preimage_mono hU)).op (u.app q.target.1 x) =
      u.app p.target.1 (M.presheaf.map (homOfLE hU).op x) :=
    moduleMap_res u hU x
  rw [eq, ← hu]
  rw [← N.presheaf.map_comp_apply, ← N.presheaf.map_comp_apply]
  rfl



private def moduleSectionsIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U) where
  toFun := e.hom.app U
  invFun := e.inv.app U
  left_inv x := congrArg (fun k : M ⟶ M => k.app U x) e.hom_inv_id
  right_inv x := congrArg (fun k : N ⟶ N => k.app U x) e.inv_hom_id
  map_add' x y := (e.hom.app U).hom.map_add x y
  map_smul' r x := e.hom.app_smul r x

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise pullback test implies the affine scalar-extension formula. -/
theorem isAffineTensor_of_isDegreewisePullback {f : T ⟶ S}
    {B : QCGradedAlgebra S} {C : QCGradedAlgebra T} (a : SectionMap f B C)
    (ha : a.IsDegreewisePullback) : a.IsAffineTensor := by
  intro U V h n
  letI := (f.appLE U.1 V.1 h).hom.toAlgebra
  obtain ⟨d, hd⟩ := ha n
  obtain ⟨e, he⟩ := affinePairTensor f U V h (B.degree n) (B.qc n)
  let b := (B.degreeSections U.1 n).symm
  let c := moduleSectionsIso d V.1
  refine ⟨(b.baseChange Γ(S, U.1) Γ(T, V.1)).trans
    (e.trans (c.trans (C.degreeSections V.1 n))), ?_⟩
  intro s m
  change (C.degreeSections V.1 n (c (e (s ⊗ₜ b m))) : C.ring V.1) = _
  rw [he, map_smul, map_smul, SetLike.val_smul, Algebra.smul_def]
  congr 1
  let unit := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (B.degree n)
  let t := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ d.hom
  have h₁ : c (((Scheme.Modules.pullback f).obj (B.degree n)).presheaf.map
      (homOfLE h).op (unit.app U.1 (b m))) =
      (C.degree n).presheaf.map (homOfLE h).op (t.app U.1 (b m)) := by
    have eq : t = unit ≫ (Scheme.Modules.pushforward f).map d.hom :=
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit _ _ _
    rw [eq]
    exact (moduleMap_res d.hom h (unit.app U.1 (b m))).symm
  rw [h₁, C.degreeSections_res, hd]
  change C.sections.map (homOfLE h).op (a.app U.1 (B.degreeSections U.1 n (b m) : B.ring U.1)) = _
  rw [show B.degreeSections U.1 n (b m) = m from (B.degreeSections U.1 n).apply_symm_apply m]
  rfl

end PullbackModules

private theorem gradedPieces : GradingStatement.{u} :=
  fun G => SchemeFoundations.ProjAffineBaseChange.gradedPieces G

private theorem affineProjPullback : PullbackStatement.{u} :=
  fun G => SchemeFoundations.ProjAffineBaseChange.isPullback G

theorem affineRestrictions : RestrictionStatement.{u} :=
  affineRestrictions_conditional gradedPieces affineProjPullback

theorem gluing : GluingStatement.{u} :=
  gluing_conditional gradedPieces affineProjPullback

theorem uniqueGluing : UniquenessStatement.{u} :=
  uniqueGluing_conditional

theorem baseChange : BaseChangeStatement.{u} :=
  baseChange_conditional gradedPieces affineProjPullback

theorem baseChange_comp : IterationStatement.{u} :=
  baseChange_comp_conditional

section GradedPullback

variable {S T : Scheme.{u}} (f : T ⟶ S) (B : QCGradedAlgebra S)

private abbrev pairAlgebra (p : AffinePair f) : Algebra Γ(S, p.target.1) Γ(T, p.source.1) :=
  (f.appLE p.target.1 p.source.1 p.le_preimage).hom.toAlgebra

private abbrev pairRing (p : AffinePair f) : Type u :=
  letI := pairAlgebra f p
  Γ(T, p.source.1) ⊗[Γ(S, p.target.1)] B.ring p.target.1

private abbrev pairGrade (p : AffinePair f) :=
  letI := pairAlgebra f p
  grading Γ(T, p.source.1) (B.grading p.target.1)

private def pairCoordinates (p : AffinePair f) (n : ℕ) :
    pairGrade f B p n ≃ₗ[Γ(T, p.source.1)] Γ(pullbackDegree f B n, p.source.1) :=
  (pullbackDegreeCoordinates gradedPieces f B p n).choose

private theorem pairCoordinates_tmul (p : AffinePair f) (n : ℕ)
    (s : Γ(T, p.source.1)) (b : B.grading p.target.1 n) :
    letI := pairAlgebra f p
    pairCoordinates f B p n ⟨s ⊗ₜ (b : B.ring p.target.1),
      Submodule.tmul_mem_baseChange_of_mem s b.2⟩ = s • pullbackDegreeMap f B p n b := by
  letI := pairAlgebra f p
  exact (pullbackDegreeCoordinates gradedPieces f B p n).choose_spec s b

private def pairRes {p q : AffinePair f} (h : p ≤ q) :
    pairRing f B q →+* pairRing f B p := by
  letI := pairAlgebra f p
  letI := pairAlgebra f q
  let hU : p.target.1 ≤ q.target.1 := h.1
  let hV : p.source.1 ≤ q.source.1 := h.2
  refine Algebra.TensorProduct.mapRingHom
    (S.presheaf.map (homOfLE hU).op).hom (T.presheaf.map (homOfLE hV).op).hom
    (B.res hU).toRingHom ?_ ?_
  · exact congrArg CommRingCat.Hom.hom
      ((f.appLE_map q.le_preimage (homOfLE hV).op).trans
        (f.map_appLE p.le_preimage (homOfLE hU).op).symm)
  · exact congrArg CommRingCat.Hom.hom (B.scalar.naturality (homOfLE hU).op).symm

private theorem pairRes_tmul {p q : AffinePair f} (h : p ≤ q)
    (s : Γ(T, q.source.1)) (b : B.ring q.target.1) :
    letI := pairAlgebra f p
    letI := pairAlgebra f q
    pairRes f B h (s ⊗ₜ b) =
      (T.presheaf.map (homOfLE (show p.source.1 ≤ q.source.1 from h.2)).op s) ⊗ₜ
        B.res (show p.target.1 ≤ q.target.1 from h.1) b := by
  letI := pairAlgebra f p
  letI := pairAlgebra f q
  unfold pairRes
  apply Algebra.TensorProduct.mapRingHom_tmul

set_option backward.isDefEq.respectTransparency false in
private theorem pairCoordinates_res {p q : AffinePair f} (h : p ≤ q) (n : ℕ)
    (x : Γ(pullbackDegree f B n, q.source.1)) :
    ((pairCoordinates f B p n).symm ((pullbackDegree f B n).presheaf.map
      (homOfLE (show p.source.1 ≤ q.source.1 from h.2)).op x) : pairRing f B p) =
        pairRes f B h ((pairCoordinates f B q n).symm x : pairRing f B q) := by
  letI := pairAlgebra f p
  letI := pairAlgebra f q
  obtain ⟨e, he⟩ := gradedPieces (S := Γ(T, q.source.1)) (B.grading q.target.1) n
  obtain ⟨z, rfl⟩ := (e.trans (pairCoordinates f B q n)).surjective x
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hx hy
  | tmul s b =>
    let hU : p.target.1 ≤ q.target.1 := h.1
    let hV : p.source.1 ≤ q.source.1 := h.2
    have hb : e (s ⊗ₜ b) = ⟨s ⊗ₜ (b : B.ring q.target.1),
        Submodule.tmul_mem_baseChange_of_mem s b.2⟩ := Subtype.ext (he s b)
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [hb, pairCoordinates_tmul, Scheme.Modules.map_smul (pullbackDegree f B n)
      (homOfLE hV), pullbackDegreeMap_res f B h n, pairRes_tmul]
    let a := T.presheaf.map (homOfLE hV).op s
    let b' := (B.res hU).gradedAddHom n b
    exact congrArg Subtype.val ((pairCoordinates f B p n).symm_apply_eq.mpr
      (pairCoordinates_tmul f B p n a b').symm)

/-- The restrictions to the affine pairs inside an open detect equality of sections. -/
private theorem affinePairs_section_ext (W : T.Opens) (N : T.Modules) {x y : Γ(N, W)}
    (h : ∀ (p : AffinePair f) (hp : p.source.1 ≤ W),
      N.presheaf.map (homOfLE hp).op x = N.presheaf.map (homOfLE hp).op y) : x = y := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} T := ⟨N.presheaf, N.isSheaf⟩
  let U (p : {p : AffinePair f // p.source.1 ≤ W}) := p.1.source.1
  refine F.eq_of_locally_eq' U W (fun p => homOfLE p.2) ?_ x y (fun p => h p.1 p.2)
  intro t ht
  obtain ⟨p, hp, htp⟩ := AffinePair.exists_mem_le f ht
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨p, hp⟩, htp⟩

end GradedPullback

set_option backward.isDefEq.respectTransparency false in
private theorem composeSectionMaps_isDegreewisePullback
    {S T W : Scheme.{u}} {f : T ⟶ S} {g : W ⟶ T}
    {B : QCGradedAlgebra S} {C : QCGradedAlgebra T} {D : QCGradedAlgebra W}
    (a : SectionMap f B C) (b : SectionMap g C D)
    (ha : a.IsDegreewisePullback) (hb : b.IsDegreewisePullback) :
    (composeSectionMaps a b).IsDegreewisePullback := by
  intro n
  obtain ⟨i, hi⟩ := ha n
  obtain ⟨j, hj⟩ := hb n
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  let E := Scheme.Modules.pullbackPushforwardAdjunction g
  let H := Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)
  let m := B.degree n
  let k := D.degree n
  let p := (Scheme.Modules.pullbackComp g f).symm.app m
  let e := p ≪≫ (Scheme.Modules.pullback g).mapIso i ≪≫ j
  refine ⟨e, fun U x => ?_⟩
  have hunit := unit_conjugateEquiv (A.comp E) H
    (Scheme.Modules.pullbackComp g f).inv m
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hunit
  let t := (Scheme.Modules.pullback g).map i.hom ≫ j.hom
  have he : H.homEquiv m k e.hom =
      (A.comp E).homEquiv m k t ≫ (Scheme.Modules.pushforwardComp g f).hom.app k := by
    rw [H.homEquiv_unit, (A.comp E).homEquiv_unit]
    change H.unit.app m ≫ (Scheme.Modules.pushforward (g ≫ f)).map ((Scheme.Modules.pullbackComp g f).inv.app m ≫ t) =
      ((A.comp E).unit.app m ≫
        (Scheme.Modules.pushforward g ⋙ Scheme.Modules.pushforward f).map t) ≫ _
    rw [Functor.map_comp, ← Category.assoc, ← hunit, Category.assoc, Category.assoc]
    rw [← (Scheme.Modules.pushforwardComp g f).hom.naturality]
  have ht : (A.comp E).homEquiv m k t =
      A.homEquiv m (C.degree n) i.hom ≫
        (Scheme.Modules.pushforward f).map (E.homEquiv (C.degree n) k j.hom) := by
    rw [Adjunction.comp_homEquiv]
    change A.homEquiv m _ (E.homEquiv _ _ ((Scheme.Modules.pullback g).map i.hom ≫ j.hom)) = _
    rw [E.homEquiv_naturality_left, A.homEquiv_naturality_right]
  change (D.degreeSections ((g ≫ f) ⁻¹ᵁ U) n ((H.homEquiv m k e.hom).app U x) :
    D.ring ((g ≫ f) ⁻¹ᵁ U)) = b.app (f ⁻¹ᵁ U) (a.app U (B.degreeSections U n x))
  rw [he, ht]
  change (D.degreeSections (g ⁻¹ᵁ (f ⁻¹ᵁ U)) n
    ((E.homEquiv _ _ j.hom).app (f ⁻¹ᵁ U) ((A.homEquiv _ _ i.hom).app U x)) :
      D.ring (g ⁻¹ᵁ (f ⁻¹ᵁ U))) = _
  rw [hj, hi]


/-- Two successive degreewise inverse images realize the inverse image of the composite. -/
theorem gradedPullback_comp : GradedPullbackCompositionStatement.{u} := by
  intro S T W f g B C D a b ha hb
  have h := composeSectionMaps_isDegreewisePullback a b ha hb
  exact ⟨composeSectionMaps a b, h, isAffineTensor_of_isDegreewisePullback _ h, fun _ _ => rfl⟩

section SectionRings

open scoped DirectSum

variable {S T : Scheme.{u}} (f : T ⟶ S) (B : QCGradedAlgebra S)

private abbrev PairsIn (W : T.Opens) := {p : AffinePair f // p.source.1 ≤ W}

private abbrev DegreeOn (W : T.Opens) (n : ℕ) := Γ(pullbackDegree f B n, W)

private def degreeEval {W : T.Opens} (p : PairsIn f W) (n : ℕ) :
    DegreeOn f B W n →+ pairGrade f B p.1 n :=
  (pairCoordinates f B p.1 n).symm.toAddMonoidHom.comp
    ((pullbackDegree f B n).presheaf.map (homOfLE p.2).op).hom

private def sectionEval (W : T.Opens) (p : PairsIn f W) :
    (⨁ n, DegreeOn f B W n) →+ pairRing f B p.1 :=
  DirectSum.toAddMonoid fun n => (pairGrade f B p.1 n).subtype.toAddMonoidHom.comp
    (degreeEval f B p n)

@[simp] private theorem sectionEval_of (W : T.Opens) (p : PairsIn f W) (n : ℕ)
    (x : DegreeOn f B W n) :
    sectionEval f B W p (DirectSum.of _ n x) = (degreeEval f B p n x : pairRing f B p.1) :=
  DirectSum.toAddMonoid_of ..

private def sectionsEval (W : T.Opens) :
    (⨁ n, DegreeOn f B W n) →+ ∀ p : PairsIn f W, pairRing f B p.1 :=
  AddMonoidHom.pi (sectionEval f B W)

private theorem sectionEval_decompose (W : T.Opens) (p : PairsIn f W)
    (x : ⨁ i, DegreeOn f B W i) :
    DirectSum.decompose (pairGrade f B p.1) (sectionEval f B W p x) =
      DirectSum.map (degreeEval f B p) x := by
  have he : (DirectSum.decomposeAddEquiv (pairGrade f B p.1)).toAddMonoidHom.comp
      (sectionEval f B W p) = DirectSum.map (degreeEval f B p) := by
    apply DirectSum.addHom_ext
    intro i a
    change DirectSum.decompose (pairGrade f B p.1)
      (sectionEval f B W p (DirectSum.of _ i a)) = DirectSum.map (degreeEval f B p) (DirectSum.of _ i a)
    rw [sectionEval_of f B W p i a, DirectSum.map_of]
    exact DirectSum.decompose_of_mem _ (degreeEval f B p i a).2
  exact congrArg (fun k => k x) he

set_option backward.isDefEq.respectTransparency false in
private theorem sectionsEval_injective (W : T.Opens) :
    Function.Injective (sectionsEval f B W) := by
  intro x y h
  apply DirectSum.ext
  intro n
  apply affinePairs_section_ext f W (pullbackDegree f B n)
  intro p hp
  let q : PairsIn f W := ⟨p, hp⟩
  have hq : sectionEval f B W q x = sectionEval f B W q y :=
    congrArg (fun z : ∀ r : PairsIn f W, pairRing f B r.1 => z q) h
  have eq : DirectSum.map (degreeEval f B q) x = DirectSum.map (degreeEval f B q) y := by
    rw [← sectionEval_decompose f B W q x, ← sectionEval_decompose f B W q y, hq]
  apply (pairCoordinates f B p n).symm.injective
  change degreeEval f B q n (x n) = degreeEval f B q n (y n)
  exact ((DirectSum.map_eq_iff (degreeEval f B q) x y).mp eq) n

set_option backward.isDefEq.respectTransparency false in
private theorem degreeEval_compatible {W : T.Opens} {p q : PairsIn f W} (h : p ≤ q)
    (n : ℕ) (x : DegreeOn f B W n) :
    pairRes f B h (degreeEval f B q n x : pairRing f B q.1) =
      (degreeEval f B p n x : pairRing f B p.1) := by
  let N := pullbackDegree f B n
  have H := pairCoordinates_res f B h n (N.presheaf.map (homOfLE q.2).op x)
  change _ = pairRes f B h (degreeEval f B q n x : pairRing f B q.1) at H
  rw [← N.presheaf.map_comp_apply] at H
  exact H.symm

private theorem realizeDegree (W : T.Opens) (n : ℕ)
    (z : ∀ p : PairsIn f W, pairGrade f B p.1 n)
    (hz : ∀ {p q : PairsIn f W} (h : p ≤ q),
      pairRes f B h (z q : pairRing f B q.1) = (z p : pairRing f B p.1)) :
    ∃ x : DegreeOn f B W n, ∀ p, degreeEval f B p n x = z p := by
  have hs {p q : PairsIn f W} (h : p ≤ q) :
      (pullbackDegree f B n).presheaf.map (homOfLE
        (show p.1.source.1 ≤ q.1.source.1 from h.2)).op (pairCoordinates f B q.1 n (z q)) =
        pairCoordinates f B p.1 n (z p) := by
    apply (pairCoordinates f B p.1 n).symm.injective
    apply Subtype.ext
    rw [LinearEquiv.symm_apply_apply, pairCoordinates_res f B h,
      LinearEquiv.symm_apply_apply]
    exact hz h
  obtain ⟨x, hx, -⟩ := gluingSectionsOnAffinePairs f (pullbackDegree f B n) W
    (fun p => pairCoordinates f B p.1 n (z p)) @hs
  exact ⟨x, fun p => (pairCoordinates f B p.1 n).symm_apply_eq.mpr (hx p)⟩

private def pairScalar (p : AffinePair f) : Γ(T, p.source.1) →+* pairRing f B p :=
  letI := pairAlgebra f p
  Algebra.TensorProduct.includeLeftRingHom

private theorem pairScalar_res {p q : AffinePair f} (h : p ≤ q)
    (a : Γ(T, q.source.1)) :
    pairRes f B h (pairScalar f B q a) =
      pairScalar f B p (T.presheaf.map (homOfLE
        (show p.source.1 ≤ q.source.1 from h.2)).op a) := by
  letI := pairAlgebra f p
  letI := pairAlgebra f q
  change pairRes f B h (a ⊗ₜ 1) = _ ⊗ₜ 1
  rw [pairRes_tmul, map_one]

private theorem sectionScalar_mem (W : T.Opens) (a : Γ(T, W)) :
    ∃ x : DegreeOn f B W 0, ∀ p : PairsIn f W,
      (degreeEval f B p 0 x : pairRing f B p.1) =
        pairScalar f B p.1 (T.presheaf.map (homOfLE p.2).op a) := by
  let z (p : PairsIn f W) : pairGrade f B p.1 0 :=
    ⟨pairScalar f B p.1 (T.presheaf.map (homOfLE p.2).op a),
      SetLike.algebraMap_mem_graded (pairGrade f B p.1) _⟩
  obtain ⟨x, hx⟩ := realizeDegree f B W 0 z (by
    intro p q h
    rw [pairScalar_res f B h]
    congr 1
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl)
  exact ⟨x, fun p => congrArg Subtype.val (hx p)⟩

private theorem sectionProduct_mem (W : T.Opens) (i j : ℕ)
    (x : DegreeOn f B W i) (y : DegreeOn f B W j) :
    ∃ z : DegreeOn f B W (i + j), ∀ p : PairsIn f W,
      (degreeEval f B p (i + j) z : pairRing f B p.1) =
        (degreeEval f B p i x : pairRing f B p.1) * (degreeEval f B p j y : pairRing f B p.1) := by
  let z (p : PairsIn f W) : pairGrade f B p.1 (i + j) :=
    ⟨(degreeEval f B p i x : pairRing f B p.1) * (degreeEval f B p j y : pairRing f B p.1),
      SetLike.mul_mem_graded (degreeEval f B p i x).2 (degreeEval f B p j y).2⟩
  obtain ⟨w, hw⟩ := realizeDegree f B W (i + j) z (by
    intro p q h
    change pairRes f B h (_ * _) = _ * _
    rw [map_mul, degreeEval_compatible f B h, degreeEval_compatible f B h])
  exact ⟨w, fun p => congrArg Subtype.val (hw p)⟩

/-- The direct sum of the pulled-back homogeneous sections, realized inside the
product of the compatible affine tensor rings. -/
private def gluedSections (W : T.Opens) : Subring (∀ p : PairsIn f W, pairRing f B p.1) where
  __ := (sectionsEval f B W).range
  one_mem' := by
    obtain ⟨x, hx⟩ := sectionScalar_mem f B W 1
    refine ⟨DirectSum.of _ 0 x, funext fun p => ?_⟩
    change sectionEval f B W p (DirectSum.of _ 0 x) = 1
    rw [sectionEval_of, hx, map_one, map_one]
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      rw [map_add, add_mul]
      exact (sectionsEval f B W).range.add_mem hx hx'
    | of i x =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add y y' hy hy' =>
        rw [map_add, mul_add]
        exact (sectionsEval f B W).range.add_mem hy hy'
      | of j y =>
        obtain ⟨z, hz⟩ := sectionProduct_mem f B W i j x y
        refine ⟨DirectSum.of _ (i + j) z, funext fun p => ?_⟩
        simpa only [sectionsEval, AddMonoidHom.pi_apply, Pi.mul_apply, sectionEval_of] using hz p


private def sectionScalar (W : T.Opens) : Γ(T, W) →+* gluedSections f B W where
  toFun a := ⟨fun p => pairScalar f B p.1 (T.presheaf.map (homOfLE p.2).op a), by
    obtain ⟨x, hx⟩ := sectionScalar_mem f B W a
    exact ⟨DirectSum.of _ 0 x, funext fun p => (sectionEval_of ..).trans (hx p)⟩⟩
  map_zero' := Subtype.ext (funext fun p => by simp)
  map_one' := Subtype.ext (funext fun p => by simp)
  map_add' _ _ := Subtype.ext (funext fun p => by simp)
  map_mul' _ _ := Subtype.ext (funext fun p => by simp)

private instance gluedSectionsAlgebra (W : T.Opens) : Algebra Γ(T, W) (gluedSections f B W) :=
  (sectionScalar f B W).toAlgebra

private theorem degreeEval_smul (W : T.Opens) (p : PairsIn f W) (n : ℕ)
    (a : Γ(T, W)) (x : DegreeOn f B W n) :
    (degreeEval f B p n (a • x) : pairRing f B p.1) =
      pairScalar f B p.1 (T.presheaf.map (homOfLE p.2).op a) * (degreeEval f B p n x) := by
  change ((pairCoordinates f B p.1 n).symm ((pullbackDegree f B n).presheaf.map
    (homOfLE p.2).op (a • x)) : pairRing f B p.1) = _
  rw [Scheme.Modules.map_smul (pullbackDegree f B n) (homOfLE p.2),
    map_smul, Submodule.coe_smul_of_tower, Algebra.smul_def]
  rfl

private def degreeEmbedding (W : T.Opens) (n : ℕ) :
    DegreeOn f B W n →ₗ[Γ(T, W)] gluedSections f B W where
  toFun x := ⟨fun p => degreeEval f B p n x, ⟨DirectSum.of _ n x, funext fun p => sectionEval_of ..⟩⟩
  map_add' _ _ := Subtype.ext (funext fun p => by simp)
  map_smul' a x := Subtype.ext (funext fun p => degreeEval_smul f B W p n a x)

private theorem degreeEmbedding_injective (W : T.Opens) (n : ℕ) :
    Function.Injective (degreeEmbedding f B W n) := by
  intro x y h
  apply DirectSum.of_injective n
  apply sectionsEval_injective f B W
  funext p
  rw [show sectionsEval f B W (DirectSum.of _ n x) p = _ from sectionEval_of ..,
    show sectionsEval f B W (DirectSum.of _ n y) p = _ from sectionEval_of ..]
  exact congrArg (fun z : gluedSections f B W => z.1 p) h

private def gluedGrade (W : T.Opens) (n : ℕ) :
    Submodule Γ(T, W) (gluedSections f B W) :=
  (degreeEmbedding f B W n).range

private def gluedDegreeSections (W : T.Opens) (n : ℕ) :
    DegreeOn f B W n ≃ₗ[Γ(T, W)] gluedGrade f B W n :=
  LinearEquiv.ofInjective _ (degreeEmbedding_injective f B W n)

private instance gluedGradeMonoid (W : T.Opens) : SetLike.GradedMonoid (gluedGrade f B W) where
  one_mem := by
    obtain ⟨x, hx⟩ := sectionScalar_mem f B W 1
    refine ⟨x, Subtype.ext (funext fun p => ?_)⟩
    change (degreeEval f B p 0 x : pairRing f B p.1) = 1
    rw [hx, map_one, map_one]
  mul_mem i j a b ha hb := by
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    obtain ⟨z, hz⟩ := sectionProduct_mem f B W i j x y
    exact ⟨z, Subtype.ext (funext hz)⟩

set_option maxHeartbeats 450000 in
@[instance_reducible] private def gluedGraded (W : T.Opens) : GradedAlgebra (gluedGrade f B W) := by
  apply DirectSum.IsInternal.gradedAlgebra
  let d := DirectSum.map (fun n => (gluedDegreeSections f B W n).toAddEquiv.toAddMonoidHom)
  have hd : Function.Bijective d :=
    ⟨(DirectSum.map_injective _).mpr (fun n => (gluedDegreeSections f B W n).injective),
     (DirectSum.map_surjective _).mpr (fun n => (gluedDegreeSections f B W n).surjective)⟩
  let E : (⨁ n, DegreeOn f B W n) →+ gluedSections f B W :=
    (sectionsEval f B W).rangeRestrict
  have he : Function.Bijective E :=
    ⟨fun _ _ h => sectionsEval_injective f B W (congrArg Subtype.val h), by
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩⟩
  have hcomp : (DirectSum.coeAddMonoidHom (gluedGrade f B W)).comp d = E := by
    apply DirectSum.addHom_ext
    intro n x
    simp only [d, AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
    exact Subtype.ext (funext fun p => (sectionEval_of ..).symm)
  apply (Function.Bijective.of_comp_iff _ hd).mp
  change Function.Bijective ((DirectSum.coeAddMonoidHom (gluedGrade f B W)).comp d)
  rw [hcomp]
  exact he

private abbrev PairsIn.restrict {V W : T.Opens} (h : V ≤ W) (p : PairsIn f V) :
    PairsIn f W := ⟨p.1, p.2.trans h⟩

private theorem degreeEval_restrict {V W : T.Opens} (h : V ≤ W)
    (p : PairsIn f V) (n : ℕ) (x : DegreeOn f B W n) :
    degreeEval f B p n ((pullbackDegree f B n).presheaf.map (homOfLE h).op x) =
      degreeEval f B (PairsIn.restrict f h p) n x := by
  change (pairCoordinates f B p.1 n).symm ((pullbackDegree f B n).presheaf.map
    (homOfLE p.2).op ((pullbackDegree f B n).presheaf.map (homOfLE h).op x)) = _
  rw [← (pullbackDegree f B n).presheaf.map_comp_apply]
  rfl

private def gluedRes {V W : T.Opens} (h : V ≤ W) :
    gluedSections f B W →+* gluedSections f B V where
  toFun z := ⟨fun p => z.1 (PairsIn.restrict f h p), by
    obtain ⟨x, hx⟩ := z.2
    refine ⟨DirectSum.map (fun n => ((pullbackDegree f B n).presheaf.map
      (homOfLE h).op).hom) x, funext fun p => ?_⟩
    rw [← hx]
    clear hx
    induction x using DirectSum.induction_on with
    | zero => simp [sectionsEval]
    | add x y hx hy =>
      simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hx hy
    | of n x =>
      simp only [DirectSum.map_of, sectionsEval, AddMonoidHom.pi_apply, sectionEval_of]
      exact congrArg Subtype.val (degreeEval_restrict f B h p n x)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem gluedRes_embedding {V W : T.Opens} (h : V ≤ W)
    (n : ℕ) (x : DegreeOn f B W n) :
    gluedRes f B h (degreeEmbedding f B W n x) =
      degreeEmbedding f B V n ((pullbackDegree f B n).presheaf.map (homOfLE h).op x) :=
  Subtype.ext (funext fun p => congrArg Subtype.val (degreeEval_restrict f B h p n x).symm)

private def gluedPresheaf : T.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj W := CommRingCat.of (gluedSections f B W.unop)
  map g := CommRingCat.ofHom (gluedRes f B g.unop.le)
  map_id _ := CommRingCat.hom_ext rfl
  map_comp _ _ := CommRingCat.hom_ext rfl

private def gluedScalar : T.presheaf ⟶ gluedPresheaf f B where
  app W := CommRingCat.ofHom (sectionScalar f B W.unop)
  naturality {W V} g := by
    ext a
    apply Subtype.ext
    funext p
    change pairScalar f B p.1 (T.presheaf.map (homOfLE p.2).op (T.presheaf.map g a)) =
      pairScalar f B p.1 (T.presheaf.map (homOfLE (p.2.trans g.unop.le)).op a)
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl

private def scalarGradeZero (W : T.Opens) (a : Γ(T, W)) : gluedGrade f B W 0 :=
  ⟨sectionScalar f B W a, by
    obtain ⟨x, hx⟩ := sectionScalar_mem f B W a
    exact ⟨x, Subtype.ext (funext hx)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pairScalar_bijective (p : AffinePair f) :
    Function.Bijective (fun a : Γ(T, p.source.1) =>
      (⟨pairScalar f B p a, SetLike.algebraMap_mem_graded (pairGrade f B p) a⟩ :
        pairGrade f B p 0)) := by
  letI := pairAlgebra f p
  let R := Γ(S, p.target.1)
  let A := Γ(T, p.source.1)
  let E : R ≃ₗ[R] B.grading p.target.1 0 := LinearEquiv.ofBijective
    { toFun := scalarToZero (B.grading p.target.1)
      map_add' := map_add _
      map_smul' := fun r s => by
        apply Subtype.ext
        change algebraMap _ _ (r * s) = _
        rw [map_mul, SetLike.val_smul, Algebra.smul_def]
        rfl }
    (B.zero_bijective p.target.1)
  obtain ⟨d, hd⟩ := gradedPieces (S := A) (B.grading p.target.1) 0
  let e := (AlgebraTensorModule.rid R A A).symm.trans ((E.baseChange R A).trans d)
  convert e.bijective using 1
  funext a
  apply Subtype.ext
  change pairScalar f B p a = (d (a ⊗ₜ E 1) : pairRing f B p)
  rw [hd]
  change a ⊗ₜ (1 : B.ring p.target.1) = a ⊗ₜ algebraMap R (B.ring p.target.1) 1
  rw [map_one]

private abbrev structureModule (T : Scheme.{u}) : T.Modules :=
  SheafOfModules.unit T.ringCatSheaf

private theorem scalarGradeZero_bijective (W : T.Opens) :
    Function.Bijective (scalarGradeZero f B W) := by
  let atom (p : PairsIn f W) (a : Γ(T, p.1.source.1)) : pairGrade f B p.1 0 :=
    ⟨pairScalar f B p.1 a, SetLike.algebraMap_mem_graded (pairGrade f B p.1) a⟩
  have ha (p : PairsIn f W) : Function.Bijective (atom p) := pairScalar_bijective f B p.1
  constructor
  · intro a b eq
    apply affinePairs_section_ext f W (structureModule T)
    intro p hp
    apply (ha ⟨p, hp⟩).injective
    apply Subtype.ext
    exact congrArg (fun z : gluedGrade f B W 0 => z.1.1 ⟨p, hp⟩) eq
  · rintro ⟨_, x, rfl⟩
    let s (p : PairsIn f W) := (ha p).surjective (degreeEval f B p 0 x) |>.choose
    have hs (p : PairsIn f W) : atom p (s p) = degreeEval f B p 0 x :=
      (ha p).surjective (degreeEval f B p 0 x) |>.choose_spec
    have hc {p q : PairsIn f W} (h : p ≤ q) :
        T.presheaf.map (homOfLE (show p.1.source.1 ≤ q.1.source.1 from h.2)).op (s q) = s p := by
      apply (ha p).injective
      apply Subtype.ext
      change pairScalar f B p.1 _ = pairScalar f B p.1 _
      rw [← pairScalar_res f B h]
      exact (congrArg (fun z : pairGrade f B q.1 0 => pairRes f B h (z : pairRing f B q.1)) (hs q)).trans
        ((degreeEval_compatible f B h 0 x).trans (congrArg Subtype.val (hs p)).symm)
    obtain ⟨a, he, -⟩ := gluingSectionsOnAffinePairs f (structureModule T) W s @hc
    refine ⟨a, Subtype.ext (Subtype.ext (funext fun p => ?_))⟩
    change pairScalar f B p.1 (T.presheaf.map (homOfLE p.2).op a) =
      (degreeEval f B p 0 x : pairRing f B p.1)
    rw [show T.presheaf.map (homOfLE p.2).op a = s p from he p]
    exact congrArg Subtype.val (hs p)

set_option backward.isDefEq.respectTransparency false in
private def gradedInverseImage : QCGradedAlgebra T where
  sections := gluedPresheaf f B
  scalar := gluedScalar f B
  grading := gluedGrade f B
  graded := gluedGraded f B
  degree := pullbackDegree f B
  qc n := isQuasicoherent_pullback f (B.degree n) (B.qc n)
  degreeSections := gluedDegreeSections f B
  map_mem h := by
    intro n y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨_, gluedRes_embedding f B h _ x |>.symm⟩
  degreeSections_res h n x := (gluedRes_embedding f B h n x).symm
  zero_bijective := scalarGradeZero_bijective f B

end SectionRings

section InverseImageMap


open scoped DirectSum

variable {S T : Scheme.{u}} (f : T ⟶ S) (B : QCGradedAlgebra S)

private def unitOnDegree (U : S.Opens) (n : ℕ) :
    B.grading U n →+ DegreeOn f B (f ⁻¹ᵁ U) n :=
  (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (B.degree n)).app U).hom.comp
    (B.degreeSections U n).symm.toAddMonoidHom

private def unitOnSections (U : S.Opens) :
    B.ring U →+ gluedSections f B (f ⁻¹ᵁ U) :=
  ((sectionsEval f B (f ⁻¹ᵁ U)).rangeRestrict.comp (DirectSum.map (unitOnDegree f B U))).comp
    (DirectSum.decomposeAddEquiv (B.grading U)).toAddMonoidHom

private theorem unitOnSections_of (U : S.Opens) (n : ℕ) (b : B.grading U n) :
    unitOnSections f B U b = degreeEmbedding f B (f ⁻¹ᵁ U) n (unitOnDegree f B U n b) := by
  apply Subtype.ext
  funext p
  change sectionEval f B (f ⁻¹ᵁ U) p
    (DirectSum.map (unitOnDegree f B U) (DirectSum.decompose (B.grading U) (b : B.ring U))) = _
  rw [DirectSum.decompose_of_mem _ b.2, DirectSum.map_of, sectionEval_of]
  rfl

private abbrev pairInPreimage {U : S.Opens} (p : AffinePair f) (hp : p.target.1 ≤ U) :
    PairsIn f (f ⁻¹ᵁ U) := ⟨p, p.le_preimage.trans (f.preimage_mono hp)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem unitOnDegree_eval {U : S.Opens} (p : AffinePair f) (h : p.target.1 ≤ U)
    (n : ℕ) (b : B.grading U n) :
    letI := pairAlgebra f p
    (degreeEval f B (pairInPreimage f p h) n (unitOnDegree f B U n b) : pairRing f B p) =
      (1 : Γ(T, p.source.1)) ⊗ₜ B.res h (b : B.ring U) := by
  letI := pairAlgebra f p
  let q := pairInPreimage f p h
  let N := pullbackDegree f B n
  let a := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (B.degree n)
  let b' := (B.res h).gradedAddHom n b
  have hb : (B.degreeSections p.target.1 n).symm b' =
      (B.degree n).presheaf.map (homOfLE h).op ((B.degreeSections U n).symm b) := by
    apply (B.degreeSections p.target.1 n).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [B.degreeSections_res, LinearEquiv.apply_symm_apply]
    rfl
  have hr : N.presheaf.map (homOfLE q.2).op (unitOnDegree f B U n b) =
      pullbackDegreeMap f B p n b' := by
    change N.presheaf.map (homOfLE q.2).op (a.app U ((B.degreeSections U n).symm b)) =
      N.presheaf.map (homOfLE p.le_preimage).op (a.app p.target.1 ((B.degreeSections p.target.1 n).symm b'))
    have hu : N.presheaf.map (homOfLE (f.preimage_mono h)).op
        (a.app U ((B.degreeSections U n).symm b)) =
        a.app p.target.1 ((B.degree n).presheaf.map (homOfLE h).op ((B.degreeSections U n).symm b)) :=
      moduleMap_res a h ((B.degreeSections U n).symm b)
    rw [hb, ← hu, ← N.presheaf.map_comp_apply]
    rfl
  have H := pairCoordinates_tmul f B p n 1 b'
  rw [one_smul] at H
  change ((pairCoordinates f B p n).symm
    (N.presheaf.map (homOfLE q.2).op (unitOnDegree f B U n b)) : pairRing f B p) = _
  rw [hr, ← H, LinearEquiv.symm_apply_apply]
  rfl

private def pairGerm {U : S.Opens} (p : AffinePair f) (h : p.target.1 ≤ U) :
    B.ring U →+* pairRing f B p :=
  letI := pairAlgebra f p
  (Algebra.TensorProduct.includeRight (R := Γ(S, p.target.1)) (A := Γ(T, p.source.1))).toRingHom.comp
    (B.res h).toRingHom

private def gluedEval {W : T.Opens} (p : PairsIn f W) :
    gluedSections f B W →+* pairRing f B p.1 where
  toFun x := x.1 p
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem unitOnSections_eval {U : S.Opens} (p : AffinePair f) (h : p.target.1 ≤ U)
    (b : B.ring U) :
    gluedEval f B (pairInPreimage f p h) (unitOnSections f B U b) = pairGerm f B p h b := by
  let A := (gluedEval f B (pairInPreimage f p h)).toAddMonoidHom.comp (unitOnSections f B U)
  let K := DirectSum.decomposeAddEquiv (B.grading U)
  let C := (pairGerm f B p h).toAddMonoidHom
  have e : A.comp K.symm.toAddMonoidHom = C.comp K.symm.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro n x
    change A (K.symm (DirectSum.of _ n x)) = C (K.symm (DirectSum.of _ n x))
    rw [show K.symm (DirectSum.of _ n x) = x from DirectSum.decompose_symm_of _ x]
    change gluedEval f B _ (unitOnSections f B U x) = _
    rw [unitOnSections_of f B U n x]
    exact unitOnDegree_eval f B p h n x
  have eb := congrArg (fun v : (⨁ n, B.grading U n) →+ pairRing f B p => v (K b)) e
  change A (K.symm (K b)) = C (K.symm (K b)) at eb
  change A b = C b
  have hk := K.symm_apply_apply b
  exact (congrArg A hk).symm.trans (eb.trans (congrArg C hk))

private theorem pairInPreimage_cover (U : S.Opens) :
    f ⁻¹ᵁ U ≤ ⨆ p : {p : AffinePair f // p.target.1 ≤ U}, p.1.source.1 := by
  intro t ht
  obtain ⟨U', ht', hU'⟩ := affineNeighborhood (f t) U ht
  obtain ⟨V, hV, h⟩ := affineNeighborhood t (f ⁻¹ᵁ U'.1) ht'
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨(U', V), h⟩, hU'⟩, hV⟩

private theorem gluedSections_ext_preimage (U : S.Opens)
    {x y : gluedSections f B (f ⁻¹ᵁ U)}
    (h : ∀ (p : AffinePair f) (hp : p.target.1 ≤ U),
      gluedEval f B (pairInPreimage f p hp) x = gluedEval f B (pairInPreimage f p hp) y) :
    x = y := by
  obtain ⟨x, a, rfl⟩ := x
  obtain ⟨y, b, rfl⟩ := y
  apply Subtype.ext
  suffices a = b by rw [this]
  apply DirectSum.ext
  intro n
  let N := pullbackDegree f B n
  let F : TopCat.Sheaf AddCommGrpCat.{u} T := ⟨N.presheaf, N.isSheaf⟩
  let V (p : {p : AffinePair f // p.target.1 ≤ U}) := p.1.source.1
  refine F.eq_of_locally_eq' V _ (fun p => homOfLE (pairInPreimage f p.1 p.2).2)
    (pairInPreimage_cover f U) _ _ (fun p => ?_)
  let q := pairInPreimage f p.1 p.2
  apply (pairCoordinates f B p.1 n).symm.injective
  have hq : sectionEval f B (f ⁻¹ᵁ U) q a = sectionEval f B (f ⁻¹ᵁ U) q b := h p.1 p.2
  have eq : DirectSum.map (degreeEval f B q) a = DirectSum.map (degreeEval f B q) b := by
    rw [← sectionEval_decompose f B _ q a, ← sectionEval_decompose f B _ q b, hq]
  change degreeEval f B q n (a n) = degreeEval f B q n (b n)
  exact ((DirectSum.map_eq_iff (degreeEval f B q) a b).mp eq) n

private def inverseImageRingHom (U : S.Opens) : B.ring U →+* gluedSections f B (f ⁻¹ᵁ U) where
  __ := unitOnSections f B U
  map_one' := by
    apply gluedSections_ext_preimage f B U
    intro p h
    change gluedEval f B _ (unitOnSections f B U 1) = _
    rw [unitOnSections_eval f B p h, map_one, map_one]
  map_mul' x y := by
    apply gluedSections_ext_preimage f B U
    intro p h
    change gluedEval f B _ (unitOnSections f B U (x * y)) =
      gluedEval f B _ (unitOnSections f B U x * unitOnSections f B U y)
    simp only [map_mul, unitOnSections_eval f B p h]

private theorem pairGerm_scalar {U : S.Opens} (p : AffinePair f) (h : p.target.1 ≤ U)
    (a : Γ(S, U)) :
    pairGerm f B p h (B.scalar.app (op U) a) =
      pairScalar f B p (f.appLE U p.source.1 (pairInPreimage f p h).2 a) := by
  letI := pairAlgebra f p
  let v := S.presheaf.map (homOfLE h).op a
  have hs : B.res h (B.scalar.app (op U) a) = B.scalar.app (op p.target.1) v :=
    congrArg (fun k : Γ(S, U) ⟶ B.ring p.target.1 => k a)
      (B.scalar.naturality (homOfLE h).op).symm
  have hf : f.appLE p.target.1 p.source.1 p.le_preimage v =
      f.appLE U p.source.1 (pairInPreimage f p h).2 a :=
    congrArg (fun k : Γ(S, U) ⟶ Γ(T, p.source.1) => k a)
      (f.map_appLE p.le_preimage (homOfLE h).op)
  change (1 : Γ(T, p.source.1)) ⊗ₜ B.res h (B.scalar.app (op U) a) = _
  rw [hs, ← hf]
  let R := Γ(S, p.target.1)
  let A := Γ(T, p.source.1)
  change (1 : A) ⊗ₜ algebraMap R (B.ring p.target.1) v =
    algebraMap R A v ⊗ₜ (1 : B.ring p.target.1)
  simpa only [Algebra.smul_def, mul_one] using
    (TensorProduct.smul_tmul v (1 : Γ(T, p.source.1)) (1 : B.ring p.target.1)).symm

set_option backward.isDefEq.respectTransparency false in
private def inverseImageMap : SectionMap f B (gradedInverseImage f B) where
  app U :=
    { __ := inverseImageRingHom f B U
      map_mem := by
        intro n x hx
        exact ⟨_, (unitOnSections_of f B U n ⟨x, hx⟩).symm⟩ }
  scalar U a := by
    apply gluedSections_ext_preimage f B U
    intro p h
    change gluedEval f B (pairInPreimage f p h) (unitOnSections f B U (B.scalar.app (op U) a)) = _
    rw [unitOnSections_eval f B p h]
    exact pairGerm_scalar f B p h a
  naturality {U V} h := by
    apply GradedRingHom.ext
    intro b
    apply gluedSections_ext_preimage f B V
    intro p hp
    change gluedEval f B (pairInPreimage f p (hp.trans h)) (unitOnSections f B U b) =
      gluedEval f B (pairInPreimage f p hp) (unitOnSections f B V (B.res h b))
    rw [unitOnSections_eval f B p (hp.trans h), unitOnSections_eval f B p hp]
    letI := pairAlgebra f p
    change (1 : Γ(T, p.source.1)) ⊗ₜ B.res (hp.trans h) b = 1 ⊗ₜ B.res hp (B.res h b)
    rw [← GradedRingHom.comp_apply, sectionRes_comp]

private theorem inverseImageMap_isDegreewisePullback :
    (inverseImageMap f B).IsDegreewisePullback := by
  intro n
  refine ⟨Iso.refl _, fun U x => ?_⟩
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  let N := pullbackDegree f B n
  change degreeEmbedding f B (f ⁻¹ᵁ U) n ((A.homEquiv (B.degree n) N (𝟙 N)).app U x) =
    unitOnSections f B U (B.degreeSections U n x : B.ring U)
  rw [A.homEquiv_id (B.degree n), unitOnSections_of f B U n]
  apply congrArg (degreeEmbedding f B (f ⁻¹ᵁ U) n)
  change (A.unit.app (B.degree n)).app U x =
    (A.unit.app (B.degree n)).app U ((B.degreeSections U n).symm (B.degreeSections U n x))
  rw [LinearEquiv.symm_apply_apply]

theorem existsGradedPullback : GradedPullbackStatement.{u} := by
  intro S T f B
  exact ⟨gradedInverseImage f B, inverseImageMap f B,
    inverseImageMap_isDegreewisePullback f B,
    isAffineTensor_of_isDegreewisePullback _ (inverseImageMap_isDegreewisePullback f B)⟩

end InverseImageMap

end

end SchemeFoundations.RelativeProj
