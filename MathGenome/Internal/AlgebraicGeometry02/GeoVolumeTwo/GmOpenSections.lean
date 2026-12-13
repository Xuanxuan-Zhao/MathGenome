import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GmOpenSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EllipticData
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesTorsors
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesModules
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesModulesOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesModulesLocal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Elliptic
universe u
noncomputable section
namespace GeoVolumeTwo.GmOpenSections

namespace LineDescent
open Scheme.Modules
open DesModulesLocal (modules)
open SchemeFoundations.LineBundleSpecs (unit)
open SchemeFoundations.LineBundles (pullbackUnitIso)
open private pullbackUnitIso_section unitHom_ext_top globalSectionEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open DesModules.Affine (unitSection unit_natural iter_unit)
open scoped CategoryTheory.Obj MonObj GrpObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2500
variable {X Y Z S : Scheme.{u}}

abbrev gen (p : Y ⟶ X) : Γ((modulePullback p).obj (unit X),⊤) :=
  unitSection p (unit X) (1 : Γ(X,⊤))

lemma gen_one (p : Y ⟶ X) : (pullbackUnitIso p).hom.app ⊤ (gen p) = (1 : Γ(Y,⊤)) :=
  (pullbackUnitIso_section p ⊤ 1).trans (map_one p.appTop.hom)

lemma app_ext (p : Y ⟶ X) {M : Y.Modules} {f g : (modulePullback p).obj (unit X) ⟶ M}
    (e : f.app ⊤ (gen p) = g.app ⊤ (gen p)) : f = g := by
  apply (cancel_epi (pullbackUnitIso p).inv).mp
  apply unitHom_ext_top
  rw [← gen_one p]
  simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id_assoc, e]

def mult (r : Γ(X,⊤)) : unit X ⟶ unit X :=
  ((SheafOfModules.unitHomEquiv (show SheafOfModules X.ringCatSheaf from unit X)).trans
    (globalSectionEquiv (unit X))).symm r

lemma mult_one (r : Γ(X,⊤)) : (mult r).app ⊤ (1 : Γ(X,⊤)) = r :=
  ((SheafOfModules.unitHomEquiv (show SheafOfModules X.ringCatSheaf from unit X)).trans
    (globalSectionEquiv (unit X))).apply_symm_apply r

def scale (p q : Y ⟶ X) (r : Γ(Y,⊤)) :
    (modulePullback p).obj (unit X) ⟶ (modulePullback q).obj (unit X) :=
  (pullbackUnitIso p).hom ≫ mult r ≫ (pullbackUnitIso q).inv

lemma scale_gen (p q : Y ⟶ X) (r : Γ(Y,⊤)) :
    (scale p q r).app ⊤ (gen p) = r • gen q := by
  apply (ConcreteCategory.bijective_of_isIso ((pullbackUnitIso q).hom.app ⊤)).injective
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app,scale,Category.assoc,Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Hom.comp_app, ConcreteCategory.comp_apply,
    gen_one, mult_one, Hom.app_smul, gen_one]
  exact (mul_one r).symm

local notation "it" => DesModules.Affine.iter

lemma it_gen (p : Y ⟶ X) (k : Z ⟶ Y) (l : Z ⟶ X) (h : k ≫ p = l) :
    (DesModules.Affine.iter p k l h (unit X)).hom.app ⊤ (gen l) =
      unitSection k _ (gen p) :=
  iter_unit p k l h _ _

lemma section_smul (k : Z ⟶ Y) (M : Y.Modules) (r : Γ(Y,⊤)) (x : Γ(M,⊤)) :
    unitSection k M (r • x) = k.appTop r • unitSection k M x :=
  ((pullbackPushforwardAdjunction k).unit.app M).app_smul r x

lemma scale_pull (p q : Y ⟶ X) (r : Γ(Y,⊤)) (k : Z ⟶ Y) :
    pullHom (F := modules) (M₁ := unit X) (M₂ := unit X) (f₁ := p) (f₂ := q)
      (scale p q r) k (k ≫ p) (k ≫ q) rfl rfl =
    scale (k ≫ p) (k ≫ q) (k.appTop r) := by
  change (it p k _ rfl (unit X)).hom ≫ (modulePullback k).map (scale p q r) ≫
    (it q k _ rfl (unit X)).inv = _
  rw [← Category.assoc, Iso.comp_inv_eq]
  apply app_ext
  simp only [Hom.comp_app,ConcreteCategory.comp_apply,it_gen,unit_natural,scale_gen,section_smul]
  rw [Hom.app_smul, it_gen]

lemma scale_self (p : Y ⟶ X) : scale p p 1 = 𝟙 _ := by
  apply app_ext
  rw [scale_gen,one_smul]; rfl

lemma scale_comp (p q r : Y ⟶ X) (a b : Γ(Y,⊤)) :
    scale p q a ≫ scale q r b = scale p r (a*b) := by
  apply app_ext
  rw [Hom.comp_app,ConcreteCategory.comp_apply,scale_gen,Hom.app_smul,scale_gen,scale_gen,
    mul_smul]

variable (D : Stacks.Pair G U.{u})

def step {V : Over base.{u}} (p q : V ⟶ D.P) (e : p ≫ D.π = q ≫ D.π) : V ⟶ G :=
  (DesTorsors.orbit _ D.principal p q e).choose

lemma step_spec {V : Over base.{u}} (p q : V ⟶ D.P) (e : p ≫ D.π = q ≫ D.π) :
    D.act p (step D p q e) = q := (DesTorsors.orbit _ D.principal p q e).choose_spec.1

lemma step_pre {V W : Over base.{u}} (k : W ⟶ V) (p q : V ⟶ D.P)
    (e : p ≫ D.π = q ≫ D.π) :
    step D (k ≫ p) (k ≫ q) (by simp [e]) = k ≫ step D p q e := by
  symm
  apply (DesTorsors.orbit _ D.principal _ _ (by simp [e])).choose_spec.2
  rw [← D.natural,step_spec]

lemma step_comp {V : Over base.{u}} (p q r : V ⟶ D.P)
    (e : p ≫ D.π = q ≫ D.π) (l : q ≫ D.π = r ≫ D.π) :
    step D p r (e.trans l) = step D p q e * step D q r l := by
  symm
  apply (DesTorsors.orbit _ D.principal _ _ (e.trans l)).choose_spec.2
  rw [← D.mul,step_spec,step_spec]

def pt {V : Over base.{u}} (p : V.left ⟶ D.P.left) : V ⟶ D.P :=
  Over.homMk p (base_unique _ _)

def factor (p q : Y ⟶ D.P.left) (e : p ≫ D.π.left = q ≫ D.π.left) : Γ(Y,⊤)ˣ :=
  let V := Over.mk (p ≫ D.P.hom)
  gmEquiv V (step D (pt D p) (pt D q) (Over.OverMorphism.ext e))

lemma factor_eq {V : Over base.{u}} (p q : V ⟶ D.P) (e : p ≫ D.π = q ≫ D.π) :
    factor D p.left q.left (congrArg (fun t => t.left) e) = gmEquiv V (step D p q e) := by
  have aux {Y : Scheme.{u}} (i : Y ⟶ base) (a b : Y ⟶ D.P.left) (h : a ≫ D.π.left = b ≫ D.π.left) :
      factor D a b h = gmEquiv (Over.mk i) (step D (pt D a) (pt D b)
        (Over.OverMorphism.ext h)) := by
    have t := base_unique i (a ≫ D.P.hom)
    subst i; rfl
  exact aux V.hom p.left q.left _

lemma factor_pre (p q : Y ⟶ D.P.left) (e : p ≫ D.π.left = q ≫ D.π.left) (k : Z ⟶ Y) :
    (factor D (k ≫ p) (k ≫ q) (by simp [e])).val = k.appTop (factor D p q e).val := by
  let V := Over.mk (p ≫ D.P.hom)
  let P : V ⟶ D.P := pt D p
  let Q : V ⟶ D.P := pt D q
  let l : Over.mk (k ≫ V.hom) ⟶ V := Over.homMk k rfl
  have h : P ≫ D.π = Q ≫ D.π := Over.OverMorphism.ext e
  have u := factor_eq D (l ≫ P) (l ≫ Q) (by simp [h])
  rw [step_pre D l P Q h] at u
  exact congrArg Units.val u

lemma factor_comp (p q r : Y ⟶ D.P.left) (e : p ≫ D.π.left = q ≫ D.π.left)
    (d : q ≫ D.π.left = r ≫ D.π.left) :
    factor D p r (e.trans d) = factor D p q e * factor D q r d := by
  let V := Over.mk (p ≫ D.P.hom)
  let P : V ⟶ D.P := pt D p
  let Q : V ⟶ D.P := pt D q
  let R : V ⟶ D.P := pt D r
  have h : P ≫ D.π = Q ≫ D.π := Over.OverMorphism.ext e
  have l : Q ≫ D.π = R ≫ D.π := Over.OverMorphism.ext d
  have u := factor_eq D P R (h.trans l)
  rw [step_comp D P Q R h l] at u
  refine u.trans ?_
  change gmEquiv V _ = factor D P.left Q.left _ * factor D Q.left R.left _
  rw [factor_eq D P Q h,factor_eq D Q R l]
  exact ((gmIso base).hom.app (Opposite.op V)).hom.map_mul _ _

abbrev cover (_ : Unit) := D.π.left

/-- Descend the trivial line on P using the unit taking the first point to the second. -/
def datum : modules.DescentData (X := fun _ : Unit => D.P.left) (cover D) where
  obj _ := unit D.P.left
  hom _ _ _ _ p q h l := scale p q (factor D p q (h.trans l.symm)).val
  pullHom_hom := by
    intro Z Y k t t' et i j p q h l p' q' hp hq
    subst p' q'
    rw [scale_pull, factor_pre]
  hom_self := by
    intro Y t i p h
    have e : factor D p p (h.trans h.symm) = 1 := by
      have d := factor_comp D p p p (h.trans h.symm) (h.trans h.symm)
      exact mul_right_cancel (d.symm.trans (one_mul _).symm)
    rw [e,Units.val_one,scale_self]; rfl
  hom_comp := by
    intro Y t i j k p q r hp hq hr
    rw [scale_comp, factor_comp D p q r (hp.trans hq.symm) (hq.trans hr.symm)]
    rfl

def freeOne (Y : Scheme.{u}) :
    (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 1)) : Y.Modules) ≅ unit Y :=
  coproductUniqueIso _

lemma unitRank (Y : Scheme.{u}) : DesModules.Frames (some 1) (unit Y) := by
  apply (DesModules.frames_some _).mpr
  intro y
  exact ⟨⊤,trivial,⟨restrictUnitIso _ ≪≫ (freeOne _).symm⟩⟩


variable {B : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ B}

def coeffOf (a : (modulePullback p).obj (unit X) ⟶ (modulePullback q).obj (unit B)) :
    Γ(Y,⊤) := (pullbackUnitIso q).hom.app ⊤ (a.app ⊤ (gen p))

lemma coeff_gen (a : (modulePullback p).obj (unit X) ⟶ (modulePullback q).obj (unit B)) :
    a.app ⊤ (gen p) = coeffOf a • gen q := by
  apply (ConcreteCategory.bijective_of_isIso ((pullbackUnitIso q).hom.app ⊤)).injective
  rw [Hom.app_smul,gen_one]
  exact (mul_one (coeffOf a)).symm

lemma coeff_eq (a : (modulePullback p).obj (unit X) ⟶ (modulePullback q).obj (unit B))
    (r : Γ(Y,⊤)) (h : a.app ⊤ (gen p) = r • gen q) : coeffOf a = r := by
  rw [coeffOf,h,Hom.app_smul,gen_one]
  exact mul_one r

lemma coeff_comp {r : Y ⟶ S} (a : (modulePullback p).obj (unit X) ⟶ (modulePullback q).obj (unit B))
    (b : (modulePullback q).obj (unit B) ⟶ (modulePullback r).obj (unit S)) :
    coeffOf (a ≫ b) = coeffOf a * coeffOf b := by
  apply coeff_eq
  rw [Hom.comp_app,ConcreteCategory.comp_apply,coeff_gen a,Hom.app_smul,coeff_gen b,mul_smul]

lemma coeff_unit (a : (modulePullback p).obj (unit X) ≅ (modulePullback q).obj (unit B)) :
    IsUnit (coeffOf a.hom) := by
  refine isUnit_iff_exists_inv.mpr ⟨coeffOf a.inv, ?_⟩
  rw [← coeff_comp,Iso.hom_inv_id]
  exact gen_one _

lemma coeff_pull (a : (modulePullback p).obj (unit X) ⟶ (modulePullback q).obj (unit B))
    (k : Z ⟶ Y) :
    coeffOf (p := k ≫ p) (q := k ≫ q)
      (pullHom (F := modules) (M₁ := unit X) (M₂ := unit B) (f₁ := p) (f₂ := q)
        a k (k ≫ p) (k ≫ q) rfl rfl) = k.appTop (coeffOf a) := by
  apply coeff_eq
  apply (ConcreteCategory.bijective_of_isIso ((it q k _ rfl (unit B)).hom.app ⊤)).injective
  change (it q k _ rfl (unit B)).hom.app ⊤
    (((it p k _ rfl (unit X)).hom ≫ (modulePullback k).map a ≫ (it q k _ rfl (unit B)).inv).app ⊤ _) = _
  rw [← ConcreteCategory.comp_apply,← Hom.comp_app,Category.assoc,Category.assoc,
    Iso.inv_hom_id,Category.comp_id,Hom.comp_app,ConcreteCategory.comp_apply,
    it_gen,unit_natural,coeff_gen a,section_smul,Hom.app_smul,it_gen]

variable (D : Stacks.Pair G U.{u})


lemma cover_mem [Smooth G.{u}.hom] [IsAffineHom G.{u}.hom] : Presieve.ofArrows (fun _ : Unit => D.P.left) (cover D) ∈
    Descent.fpqcPrecoverage D.T.left := by
  obtain ⟨ha,hs,hu,_⟩ := DesTorsors.geometry _ D.principal
  rw [Presieve.ofArrows_of_unique]
  exact D.π.left.singleton_mem_fpqcPrecoverage

abbrev isoData (M : D.T.left.Modules) :=
  (modules.toDescentData (cover D)).obj M ≅ datum D

def front {M : D.T.left.Modules} (a : isoData D M) :
    (modulePullback D.π.left).obj M ≅ unit D.P.left where
  hom := a.hom.hom ()
  inv := a.inv.hom ()
  hom_inv_id := congrArg (fun f => f.hom ()) a.hom_inv_id
  inv_hom_id := congrArg (fun f => f.hom ()) a.inv_hom_id

lemma local_line [Smooth G.{u}.hom] [IsAffineHom G.{u}.hom] (t : D.T.left) :
    ∃ (M : D.T.left.Modules) (_ : isoData D M) (O : D.T.left.Opens), t ∈ O ∧
      Nonempty ((modulePullback O.ι).obj M ≅ unit O.toScheme) := by
  obtain ⟨M,hM,⟨a⟩⟩ := DesModules.descend_object (cover_mem D) (datum D)
    (fun _ => (unitRank _).qc)
  have h := DesModules.frames_fpqc (cover D) (cover_mem D) hM
    (fun _ => (unitRank _).iso (front D a))
  obtain ⟨O,ho,⟨e⟩⟩ := (DesModules.frames_some _).mp h t
  exact ⟨M,a,O,ho,⟨(restrictFunctorIsoPullback O.ι).symm.app M ≪≫ e ≪≫ freeOne _⟩⟩

open DesModulesLocal (expand component component_comm expand_nat pull_inv pull_comp)

variable {M : D.T.left.Modules} (a : isoData D M)
  {i : B ⟶ D.T.left} (b : (modulePullback i).obj M ≅ unit B)

/-- Compare a frame over the base open with the tautological frame at a torsor point. -/
def comparison (k : Y ⟶ B) (p : Y ⟶ D.P.left) (h : p ≫ D.π.left = k ≫ i) :
    (modulePullback k).obj (unit B) ≅ (modulePullback p).obj (unit D.P.left) :=
  (expand (F := modules) (M := M) (N := unit B) (p := i) b k (k ≫ i) rfl).symm ≪≫
    expand (component a ()) p (k ≫ i) h

def scalar (k : Y ⟶ B) (p : Y ⟶ D.P.left) (h : p ≫ D.π.left = k ≫ i) : Γ(Y,⊤)ˣ :=
  (coeff_unit (comparison D a b k p h)).unit

lemma scalar_change (k : Y ⟶ B) (p q : Y ⟶ D.P.left)
    (h : p ≫ D.π.left = k ≫ i) (l : q ≫ D.π.left = k ≫ i) :
    scalar D a b k q l = scalar D a b k p h * factor D p q (h.trans l.symm) := by
  have eq : (comparison D a b k p h).hom ≫ scale p q (factor D p q (h.trans l.symm)).val =
      (comparison D a b k q l).hom := by
    unfold comparison
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc]
    exact congrArg (fun x => _ ≫ x)
      (component_comm a (k ≫ i) (j := ()) (l := ()) p q h l)
  apply Units.ext
  change coeffOf (comparison D a b k q l).hom =
    coeffOf (comparison D a b k p h).hom * (factor D p q _).val
  rw [← eq, coeff_comp, coeff_eq _ _ (scale_gen _ _ _)]

lemma scalar_pre (k : Y ⟶ B) (p : Y ⟶ D.P.left) (h : p ≫ D.π.left = k ≫ i)
    (d : Z ⟶ Y) :
    (scalar D a b (d ≫ k) (d ≫ p) (by simp [h])).val = d.appTop (scalar D a b k p h).val := by
  change coeffOf (comparison D a b (d ≫ k) (d ≫ p) _).hom =
    d.appTop (coeffOf (comparison D a b k p h).hom)
  rw [← coeff_pull]
  let e := expand (F := modules) (M := M) (N := unit B) (p := i) b k (k ≫ i) rfl
  have he := expand_nat (F := modules) (M := M) (N := unit B) (p := i)
    b k (k ≫ i) rfl d ((d ≫ k) ≫ i) (d ≫ k) (Category.assoc ..).symm rfl
  simp only [comparison, Iso.trans_hom, Iso.symm_hom]
  rw [pull_comp _ _ d _ ((d ≫ k) ≫ i) _ rfl (Category.assoc ..).symm rfl,
    pull_inv e _ _ _ _ _ _ he, expand_nat]

section
variable {A V W : Over base.{u}} {j : A ⟶ D.T}
  (frame : (modulePullback j.left).obj M ≅ unit A.left)

def coordinate (k : V ⟶ A) (p : V ⟶ D.P) (h : p ≫ D.π = k ≫ j) : V ⟶ G :=
  (gmEquiv V).symm (scalar D a frame k.left p.left (congrArg (fun t => t.left) h))

lemma coordinate_change (k : V ⟶ A) (p q : V ⟶ D.P)
    (h : p ≫ D.π = k ≫ j) (l : q ≫ D.π = k ≫ j) :
    coordinate D a frame k q l =
      coordinate D a frame k p h * step D p q (h.trans l.symm) := by
  apply (gmEquiv V).injective
  have mul (x y : V ⟶ G) : gmEquiv V (x*y) = gmEquiv V x * gmEquiv V y :=
    ((gmIso base).hom.app (Opposite.op V)).hom.map_mul _ _
  rw [mul, coordinate, coordinate, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← factor_eq]
  exact scalar_change D a frame k.left p.left q.left _ _

lemma coordinate_pre (k : V ⟶ A) (p : V ⟶ D.P) (h : p ≫ D.π = k ≫ j) (d : W ⟶ V) :
    coordinate D a frame (d ≫ k) (d ≫ p) (by simp [h]) = d ≫ coordinate D a frame k p h := by
  apply (gmEquiv W).injective
  apply Units.ext
  change (gmEquiv W _).val = d.left.appTop (gmEquiv V (coordinate D a frame k p h)).val
  rw [coordinate, coordinate, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact scalar_pre D a frame k.left p.left _ d.left

/-- Acting by the inverse coordinate makes the result independent of the chosen lift. -/
def normalize (k : V ⟶ A) (p : V ⟶ D.P) (h : p ≫ D.π = k ≫ j) : V ⟶ D.P :=
  D.act p (coordinate D a frame k p h)⁻¹

lemma normalize_eq (k : V ⟶ A) (p q : V ⟶ D.P)
    (h : p ≫ D.π = k ≫ j) (l : q ≫ D.π = k ≫ j) :
    normalize D a frame k p h = normalize D a frame k q l := by
  unfold normalize
  rw [coordinate_change D a frame k p q h l, mul_inv_rev, ← D.mul]
  have e : D.act q (step D p q (h.trans l.symm))⁻¹ = p := by
    have hs := step_spec D p q (h.trans l.symm)
    exact (congrArg (fun z => D.act z (step D p q (h.trans l.symm))⁻¹) hs.symm).trans
      (by rw [D.mul, mul_inv_cancel, D.unit])
  rw [e]

include frame a in
lemma section_of_frame : ∃ s : A ⟶ D.P, s ≫ D.π = j := by
  obtain ⟨R,c,t⟩ := DesTorsors.trivialCover _ D.principal
  have cov := (DesTorsors.J base).pullback_stable j c
  have ex (V : Over base) (k : V ⟶ A) (e : R.pullback j k) :
      ∃ p : V ⟶ D.P, p ≫ D.π = k ≫ j := by
    obtain ⟨p,h,_⟩ := t (k ≫ j) e
    exact ⟨p,h⟩
  choose p hp using ex
  obtain ⟨s,hs⟩ := DesTorsors.glue cov
    (fun V k e => normalize D a frame k (p V k e) (hp V k e)) (by
      intro V k e W d
      refine Eq.trans ?_ (normalize_eq D a frame (d ≫ k) (d ≫ p V k e) _
        (by simp [hp]) _)
      unfold normalize
      rw [D.natural, GrpObj.comp_inv, coordinate_pre])
  refine ⟨s, DesTorsors.local_ext cov ?_⟩
  intro V k e
  rw [← Category.assoc, hs V k e, normalize, D.over, hp]
end

end LineDescent

theorem localSections (smoothG : Smooth G.{u}.hom) (affineG : IsAffineHom G.{u}.hom)
    (D : Stacks.Pair G.{u} U) (t : D.T.left) : ∃ O : D.T.left.Opens,
    t ∈ O ∧ ∃ s : Over.mk (O.ι ≫ D.T.hom) ⟶ D.P, s ≫ D.π = Over.homMk O.ι rfl := by
  obtain ⟨M,a,O,h,⟨b⟩⟩ := LineDescent.local_line D t
  exact ⟨O,h,LineDescent.section_of_frame D a (A := Over.mk (O.ι ≫ D.T.hom))
    (j := Over.homMk O.ι rfl) b⟩

end GeoVolumeTwo.GmOpenSections
