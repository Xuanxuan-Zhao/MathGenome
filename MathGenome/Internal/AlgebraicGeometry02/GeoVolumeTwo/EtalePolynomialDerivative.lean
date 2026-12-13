import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtalePolynomialDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.FibreTangentVectors
noncomputable section
namespace GeoVolumeTwo.EtalePolynomialDerivative
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}

abbrev C := CommRingCat.of ℂ
abbrev D := CommRingCat.of (TrivSqZeroExt ℂ ℂ)
abbrev R (d : ℕ) := Γ((A d).left, ⊤)
abbrev X (i : Fin d) : R d := AffineSpace.coord base i

def ev {B : CommRingCat} {Y : Scheme} (p : Spec B ⟶ Y) :
    Γ(Y, ⊤) →+* B := (p.appTop ≫ (Scheme.ΓSpecIso B).hom).hom

lemma ev_map {B B' : CommRingCat} {Y : Scheme} (p : Spec B ⟶ Y) (f : B ⟶ B')
    (s : Γ(Y, ⊤)) : ev (Spec.map f ≫ p) s = f (ev p s) := by
  unfold ev
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  rfl

def pt {B : CommRingCat} (g : Spec B ⟶ base) (x : Fin d → B) : Spec B ⟶ AffineSpace (Fin d) base :=
  AffineSpace.homOfVector g fun i => (Scheme.ΓSpecIso B).inv (x i)

lemma pt_coord {B : CommRingCat} (g : Spec B ⟶ base) (x : Fin d → B) (i : Fin d) :
    ev (pt g x) (X i) = x i := by
  change (Scheme.ΓSpecIso B).hom ((pt g x).appTop (AffineSpace.coord base i)) = _
  rw [pt, AffineSpace.homOfVector_appTop_coord]
  exact (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.apply_symm_apply _

abbrev origin := Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
abbrev thick := Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ) ≫ (constant (K := C)))

def point (x : E d) : FieldPoint (A d) ℂ :=
  Over.homMk (pt origin x) (AffineSpace.homOfVector_over _ _)

lemma coords_point (x : E d) : coords (point x) = x := funext (pt_coord origin x)

lemma exists_tangent (p : FieldPoint (A d) ℂ) (v : E d) :
    ∃ t : Tangent p, ∀ i, (ev t.val (X i) : TrivSqZeroExt ℂ ℂ).snd = v i := by
  let x : Fin d → TrivSqZeroExt ℂ ℂ := fun i => ⟨coords p i, v i⟩
  refine ⟨⟨pt thick x, ?_, AffineSpace.homOfVector_over _ _⟩, fun i => ?_⟩
  · apply AffineSpace.hom_ext
    · change (Spec.map (reduction (K := C)) ≫ pt thick x) ≫ (A d).hom = p.left ≫ (A d).hom
      rw [Category.assoc, show pt thick x ≫ (A d).hom = thick from
          AffineSpace.homOfVector_over _ _, Over.w p]
      unfold thick
      rw [← Spec.map_comp,Category.assoc]
      rfl
    · intro i
      apply (Scheme.ΓSpecIso C).commRingCatIsoToRingEquiv.injective
      change ev (Spec.map (reduction (K := C)) ≫ pt thick x) (X i) = ev p.left (X i)
      rw [ev_map, pt_coord]
      rfl
  · change (ev (pt thick x) (X i) : TrivSqZeroExt ℂ ℂ).snd = _
    rw [pt_coord]
    rfl

lemma section_induction (P : R d → Prop)
    (hc : ∀ a, P ((A d).hom.appTop a)) (hx : ∀ i, P (X i))
    (ha : ∀ a b, P a → P b → P (a+b)) (hm : ∀ a b, P a → P b → P (a*b))
    (s : R d) : P s := by
  let e := AffineSpace.isoOfIsAffine (Fin d) base
  have eq := congrArg (fun f : (A d).left ⟶ (A d).left => f.appTop s) e.hom_inv_id
  dsimp only at eq
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.comp_apply] at eq
  unfold e at eq
  rw [AffineSpace.isoOfIsAffine_hom_appTop, CommRingCat.comp_apply] at eq
  suffices ∀ p : MvPolynomial (Fin d) Γ(base,⊤),
      P (MvPolynomial.eval₂Hom (A d).hom.appTop.hom (AffineSpace.coord base) p) by
    exact (congrArg P eq).mp (this _)
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂Hom_C]; exact hc _
  | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact hm _ _ hp (hx i)

def line (x v : E d) (z : ℂ) : E d := fun i => x i + z * v i

lemma line_deriv (x v : E d) : HasDerivAt (line x v) v 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [one_mul,line] using ((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).const_add (x i)

def value (x : E d) : R d →+* ℂ := ev (point x).left

lemma ev_thick (a : Γ(base, ⊤)) :
    (ev thick a : TrivSqZeroExt ℂ ℂ).snd = 0 := by
  unfold thick
  rw [Spec.map_comp, ev_map]
  rfl

lemma value_base (x : E d) (a : Γ(base, ⊤)) :
    value x ((A d).hom.appTop a) = ev origin a := by
  change ev ((point x).left ≫ (A d).hom) a = _
  rw [Over.w]
  rfl

lemma value_coord (x : E d) (i : Fin d) : value x (X i) = x i :=
  congrFun (coords_point x) i

abbrev jet {p : FieldPoint (A d) ℂ} (t : Tangent p) : R d →+* TrivSqZeroExt ℂ ℂ :=
  ev t.val

def velocity {p : FieldPoint (A d) ℂ} (t : Tangent p) : E d :=
  fun i => (jet t (X i)).snd

lemma section_deriv {p : FieldPoint (A d) ℂ} (t : Tangent p) (s : R d) :
    let L := line (coords p) (velocity t)
    value (L 0) s = (jet t s).fst ∧
    HasDerivAt (fun z => value (L z) s) (jet t s).snd 0 := by
  let L := line (coords p) (velocity t)
  apply section_induction (d := d) (fun a => value (L 0) a = (jet t a).fst ∧
    HasDerivAt (fun z => value (L z) a) (jet t a).snd 0)
  · intro a
    have e : jet t ((A d).hom.appTop a) = ev thick a := by
      change ev (t.val ≫ (A d).hom) a = _
      rw [t.property.2]
    simp only [value_base, e]
    refine ⟨?_, ?_⟩
    case refine_2 =>
      exact (ev_thick a).symm ▸ (hasDerivAt_const (0 : ℂ) (ev origin a))
    unfold thick
    rw [Spec.map_comp, ev_map]
    rfl
  · intro i
    simp only [value_coord]
    refine ⟨?_, hasDerivAt_pi.mp (line_deriv _ _) i⟩
    simp only [L,line,zero_mul,add_zero]
    change ev p.left (X i) = reduction (K := C) (ev t.val (X i))
    rw [← ev_map, t.property.1]
  · rintro a b ⟨ea,ha⟩ ⟨eb,hb⟩
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, ea, eb]
    exact ⟨trivial,ha.add hb⟩
  · rintro a b ⟨ea,ha⟩ ⟨eb,hb⟩
    simp only [map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ea, eb]
    refine ⟨trivial,?_⟩
    have h := ha.mul hb
    rw [ea,eb,add_comm] at h
    exact h

lemma derivative_velocity (H : A d ⟶ A d) (h : E d → E d)
    (ha : ∀ x, AnalyticAt ℂ h x)
    (hh : ∀ t : FieldPoint (A d) ℂ, h (coords t) = coords (t ≫ H))
    (p : FieldPoint (A d) ℂ) (t : Tangent p) :
    fderiv ℂ h (coords p) (velocity t) = velocity (tangentMap H p t) := by
  let L := line (coords p) (velocity t)
  have hl : L 0 = coords p := by ext i; simp [L,line]
  have hd : HasFDerivAt h (fderiv ℂ h (coords p)) (L 0) := by
    rw [hl]
    exact (ha _).differentiableAt.hasFDerivAt
  apply (hd.comp_hasDerivAt 0 (line_deriv _ _)).unique
  apply hasDerivAt_pi.mpr
  intro i
  have eq : (fun z => (h ∘ L) z i) = fun z => value (L z) (H.left.appTop (X i)) := by
    funext z
    have e := hh (point (L z))
    rw [coords_point] at e
    exact congrFun e i
  rw [eq]
  exact (section_deriv t (H.left.appTop (X i))).2

theorem invertible : Specs.GeoVolumeTwo.EtalePolynomialDerivative.invertible := by
  intro d W l H _ het w h ha hh
  let F := (fderiv ℂ h (coords (w ≫ l))).toLinearMap
  have hs : Function.Surjective F := by
    intro v
    obtain ⟨t,ht⟩ := exists_tangent (w ≫ (l ≫ H)) v
    have hb := Local.tangentBijectiveOfEtaleAt (l ≫ H) w
      ((SchemeFoundations.SmoothEtaleLoci.memEtaleLocus _ _).mpr ⟨⊤, trivial, inferInstance⟩)
    obtain ⟨s,rfl⟩ := hb.2 t
    refine ⟨velocity (tangentMap l w s), ?_⟩
    exact (derivative_velocity H h ha hh (w ≫ l) (tangentMap l w s)).trans (funext ht)
  exact ⟨(LinearEquiv.ofBijective F ⟨LinearMap.injective_iff_surjective.mpr hs,
    hs⟩).toContinuousLinearEquiv, rfl⟩

end GeoVolumeTwo.EtalePolynomialDerivative
