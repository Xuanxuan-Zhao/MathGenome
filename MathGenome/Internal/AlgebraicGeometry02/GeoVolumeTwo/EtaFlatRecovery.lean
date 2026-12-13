import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatCharts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatRecovery
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Limits
open Specs.GeoVolumeTwo.EtaTorsorParam
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open SchemeFoundations.LineBundles (tensorSection)
open private tensorSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private Frame Frame.power Frame.sec Frame.isFrame Frame.power_change Frame.restrict Frame.restrict_power from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
  (W : (total Z (test R A)).Etale)
namespace Chart

lemma value_read {D : Probe C} (t : D.overBase ⟶ test R A) (e : ℤ)
    (x : Γ(twisted G W e,⊤)) :
    Specs.GeoVolumeTwo.EtaFlatRecovery.value G W t e x = read G W t e x := by
  let L := untwist (pushed G W) G.q D.i e
  let y := restrictModule (show chart G D.i ≤ ⊤ from le_top) x
  change (fst W t).appLE _ ⊤ (inside G W t) (Function.invFun L.symm y) =
    (fst W t).appLE _ ⊤ (inside G W t) (L y)
  exact congrArg _ (L.symm.injective (by rw [Function.invFun_eq (L.symm.surjective y),
    LinearEquiv.symm_apply_apply]))

lemma overlap_affine (i j : Fin 2) : IsAffineOpen (chart G i ⊓ chart G j) := by
  obtain ⟨D,_,hd⟩ := G.coordinates
  have hi : chart G i = D.opens i := (hd i).choose
  have hj : chart G j = D.opens j := (hd j).choose
  have h := chart_affine G i
  rw [hi] at h
  rw [hi,hj,← SchemeFoundations.RelativeProjectiveSpace.standardCharts_overlapOpen]
  exact h.basicOpen _

lemma cover : iSup (chart G) = ⊤ := by
  simp only [funext (chart_eq G), ← Scheme.Hom.preimage_iSup, C.cover, Scheme.Hom.preimage_top]

variable {W} {r s : ℕ} {e : ℤ} {a : Coeff r s (test R A).left}
  (Q : Quotients W e a C) (m : Fin r)
def column {D : Probe C} (t : D.overBase ⟶ test R A) :=
  Q.b D t (Submodule.Quotient.mk (Pi.single m 1))

lemma column_change {D F : Probe C} (t : D.overBase ⟶ test R A)
    (v : F.overBase ⟶ test R A) (f : F.V ⟶ D.V)
    (h : f ≫ D.p = F.p) (k : f ≫ t.left = v.left)
    (u : F.ringˣ) (hu : (u : F.ring) = F.coord D.i) :
    (transition W t v f h k).appTop (column Q m t) =
      (snd W v).appTop (↑(u ^ e) : F.ring) * column Q m v := by
  obtain ⟨w,hw,H⟩ := Q.natural D F t v f h k
  have : w = u := Units.ext (hw.trans hu.symm)
  subst w
  unfold column
  rw [H]
  have eq : (fun j => (↑(u ^ e) : F.ring) * f.appTop ((Pi.single m (1 : D.ring) : Fin r → D.ring) j)) =
      (↑(u ^ e) : F.ring) • (Pi.single m (1 : F.ring) : Fin r → F.ring) := by
    funext j
    by_cases hj : j = m
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [eq, Submodule.Quotient.mk_smul, Q.scalar]
  simp only [snd,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,inclusion]

def piece (i : Fin 2) : Γ(twisted G W e,chart G i) :=
  (standardEval G W i e).symm (column Q m (standardParam G i))

lemma extend {D : Probe C} (t : D.overBase ⟶ test R A) (x : Γ(twisted G W e,⊤))
    (hx : restrictModule (show chart G D.i ≤ ⊤ from le_top) x = piece G Q m D.i) :
    column Q m t = read G W t e x := by
  let U := chart G D.i
  have hr : Set.range (point G t) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨z,rfl⟩
    exact inside_point G t (show z ∈ (⊤ : D.V.Opens) from trivial)
  let f := IsOpenImmersion.lift U.ι (point G t) hr
  have hf : f ≫ U.ι = point G t := IsOpenImmersion.lift_fac _ _ _
  have h : f ≫ (standardProbe G D.i).p = D.p := by
    change f ≫ U.ι ≫ G.p = _
    rw [← Category.assoc,hf,point_p]
  have k : f ≫ (standardParam G D.i).left = t.left := by
    change f ≫ U.ι ≫ (P (.of A)).hom = _
    rw [← Category.assoc,hf]
    exact G.pb.lift_snd ..
  obtain ⟨u,hu,H⟩ := read_change G W (standardParam G D.i) e t f h k
  have eq : column Q m (standardParam G D.i) = read G W (standardParam G D.i) e x := by
    unfold standardParam
    rw [← eval_read,hx]
    exact ((standardEval G W D.i e).apply_symm_apply _).symm
  have E := column_change Q m (standardParam G D.i) t f h k u hu
  rw [eq,H] at E
  exact ((u ^ e).isUnit.map (snd W t).appTop.hom).mul_left_cancel E.symm

lemma untwist_ratio {i j : Fin 2} {U : (P (.of A)).left.Opens}
    (hi : U ≤ chart G i) (hj : U ≤ chart G j)
    (u : Γ((P (.of A)).left,U)ˣ)
    (hu : restrictModule (show U ≤ ⊤ from le_top) (G.q.sectionAt i) =
      (u : Γ((P (.of A)).left,U)) • restrictModule (show U ≤ ⊤ from le_top) (G.q.sectionAt j))
    (x : Γ(twisted G W e,U)) :
    localUntwist G W hi e x =
      (↑(u ^ e) : Γ((P (.of A)).left,U)) • localUntwist G W hj e x := by
  let b := Frame.restrict (coord G.q i) hi
  let c := Frame.restrict (coord G.q j) hj
  have res (k : Fin 2) (hk : U ≤ chart G k) :
      Frame.sec (Frame.restrict (coord G.q k) hk) =
        restrictModule (show U ≤ ⊤ from le_top) (G.q.sectionAt k) := by
    change restrictModule hk (restrictModule le_top (G.q.sectionAt k)) = _
    unfold restrictModule
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
    rfl
  have hb : Frame.sec b = (u : Γ((P (.of A)).left,U)) • Frame.sec c := by rw [res,res,hu]
  have form (k : Fin 2) (hk : U ≤ chart G k) (y : Γ(pushed G W,U)) :
      (localUntwist G W hk e).symm y =
        tensorSection (pushed G W) _ U y
          (Frame.sec (Frame.power (Frame.restrict (coord G.q k) hk) (-e))) := by
    rw [← Frame.restrict_power]
    rfl
  apply (localUntwist G W hi e).symm.injective
  rw [LinearEquiv.symm_apply_apply,form, Frame.power_change c b u hb,tensorSection_smul,
    zpow_neg,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul,← form,
    LinearEquiv.symm_apply_apply]

lemma on_subopen {i j : Fin 2} {U : (P (.of A)).left.Opens}
    (b : IsAffineOpen U) (hi : U ≤ chart G i) (hj : U ≤ chart G j) :
    eval G W b hj e (restrictModule hi (piece G Q m i)) = column Q m (param G b hj) := by
  obtain ⟨u,hu,he⟩ := ratio G i j U hi hj
  let v := param G b hj
  let t := standardParam G i
  let f := (P (.of A)).left.homOfLE hi
  have h : f ≫ (standardProbe G i).p = (probe G b hj).p :=
    probe_inc G (chart_affine G i) le_rfl b hi
  have k : f ≫ t.left = v.left := param_inc G (chart_affine G i) le_rfl b hi
  let w : (probe G b hj).ringˣ := Units.map U.topIso.inv.hom.toMonoidHom u
  have hw : (w : (probe G b hj).ring) = (probe G b hj).coord (standardProbe G i).i := by
    change U.topIso.inv (u : Γ((P (.of A)).left,U)) = _
    rw [hu]
    have l : ⊤ ≤ U.ι ⁻¹ᵁ U := by simp
    have hm := Scheme.Hom.appLE_comp_appLE U.ι G.p (C.opens j) U ⊤
      (hj.trans (chart_eq G j).le) l
    rw [Scheme.Opens.ι_appLE] at hm
    exact ConcreteCategory.congr_hom hm _
  have H := column_change Q m t v f h k w hw
  have E : column Q m t = standardEval G W i e (piece G Q m i) :=
    ((standardEval G W i e).apply_symm_apply _).symm
  rw [E] at H
  let x := restrictModule hi (piece G Q m i)
  have HH : pushEval G W b hj (localUntwist G W hi e x) =
      (snd W v).appTop (↑(w ^ e) : (probe G b hj).ring) * column Q m v :=
    (eval_res G W (chart_affine G i) le_rfl b hi e (piece G Q m i)).symm.trans H
  rw [untwist_ratio G hi hj u he,pushEval_smul] at HH
  have wp : (↑(w ^ e) : (probe G b hj).ring) = U.topIso.inv (↑(u ^ e) : Γ((P (.of A)).left,U)) :=
    congrArg Units.val (map_zpow (Units.map U.topIso.inv.hom.toMonoidHom) u e).symm
  rw [← wp] at HH
  exact ((w ^ e).isUnit.map (snd W v).appTop.hom).mul_left_cancel HH

lemma recover_column :
    ∃! x : Γ(twisted G W e,⊤), ∀ (D : Probe C) (t : D.overBase ⟶ test R A),
      column Q m t = read G W t e x := by
  let S : TopCat.Sheaf Ab ((P (.of A)).left : TopCat.{u}) :=
    ⟨(twisted G W e).presheaf, (twisted G W e).isSheaf⟩
  have hc : TopCat.Presheaf.IsCompatible S.obj (chart G) (piece G Q m) := by
    intro i j
    have b := overlap_affine G i j
    apply (eval G W b (i := j) inf_le_right e).injective
    exact (on_subopen G Q m b inf_le_left inf_le_right).trans
      (on_subopen G Q m b inf_le_right inf_le_right).symm
  obtain ⟨x,hx,uniq⟩ := S.existsUnique_gluing' (chart G) ⊤ (fun _ => homOfLE le_top)
    (cover G).ge (piece G Q m) hc
  refine ⟨x,fun D t => extend G Q m t x (hx D.i),?_⟩
  intro y hy
  apply uniq
  intro i
  apply (standardEval G W i e).injective
  exact (eval_read G W (chart_affine G i) le_rfl e y).trans
    ((hy _ (standardParam G i)).symm.trans ((standardEval G W i e).apply_symm_apply _).symm)

theorem complete :
    ∃! v : Fin r → Γ(twisted G W e,⊤), ∀ D t j,
      Q.b D t (Submodule.Quotient.mk (Pi.single j 1)) = read G W t e (v j) := by
  choose v hv using fun j => (recover_column G Q j).exists
  refine ⟨v,fun D t j => hv j D t,?_⟩
  intro y hy
  funext j
  exact (recover_column G Q j).unique (fun D t => hy D t j) (hv j)
end Chart

theorem recovery : Specs.GeoVolumeTwo.EtaFlatRecovery.complete.{u} := by
  intro R _ C Z A _ _ G W e r s a Q
  simp only [Chart.value_read]
  exact Chart.complete G Q

end GeoVolumeTwo.EtaFlatLift
