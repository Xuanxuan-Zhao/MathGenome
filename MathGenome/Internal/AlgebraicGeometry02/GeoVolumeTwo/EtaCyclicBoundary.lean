import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsorCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsor
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.CategoryTheory.Abelian.Refinements
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCyclicBoundary
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDerived
import Mathlib.CategoryTheory.Sites.EpiMono

namespace GeoVolumeTwo.EtaCyclicBoundary
noncomputable section
open Polynomial
variable {l : ℕ} [Fact l.Prime] {A : Type*} [AddCommGroup A] [Module (ZMod l) A]

lemma norm_poly : ((X : (ZMod l)[X]) - 1) ^ (l-1) = ∑ j ∈ Finset.range l, X ^ j := by
  apply mul_right_cancel₀ (X_sub_C_ne_zero (1 : ZMod l))
  rw [map_one, ← pow_succ, Nat.sub_add_cancel (Nat.Prime.pos Fact.out), geom_sum_mul,
    sub_pow_char, one_pow]

lemma norm_end (s : Module.End (ZMod l) A) :
    (s - 1) ^ (l-1) = ∑ j ∈ Finset.range l, s ^ j := by
  simpa using congrArg (aeval s) (norm_poly (l := l))

def rotate : Module.End (ZMod l) (ZMod l → A) where
  toFun x i := x (i-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rotate_pow (n : ℕ) (x : ZMod l → A) (i : ZMod l) :
    (rotate ^ n) x i = x (i - n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (rotate ^ n) x (i-1) = _
    rw [ih, Nat.cast_succ, sub_sub, add_comm (1 : ZMod l)]

lemma norm_rotate (x : ZMod l → A) (i : ZMod l) :
    ((rotate (A := A) (l := l) - 1) ^ (l-1)) x i = ∑ j, x j := by
  rw [norm_end, LinearMap.sum_apply, Finset.sum_apply]
  simp only [rotate_pow]
  refine Finset.sum_bij (fun j _ => i - (j : ZMod l)) (by simp) ?_ ?_ (by simp)
  · intro j hj k hk h
    have e := congrArg ZMod.val (sub_right_inj.mp h)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hk)] at e
    exact e
  · intro a _
    exact ⟨(i-a).val, Finset.mem_range.mpr (ZMod.val_lt _), by simp⟩

lemma sum_rotate (x : ZMod l → A) :
    ∑ i, (rotate x i - x i) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.subRight (1 : ZMod l)).sum_comp x

omit [Module (ZMod l) A] in
lemma rotate_exact (x : ZMod l → A) (h : ∑ i, x i = 0) :
    ∃ y : ZMod l → A, ∀ i, y (i-1) - y i = x i := by
  let e (j : ZMod l) (a : A) := fun i : ZMod l => if i = j then a else 0
  have aux (n : ℕ) (a : A) : ∃ y : ZMod l → A,
      ∀ i, y (i-1) - y i = e n a i - e 0 a i := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      refine ⟨y + e n a,fun i => ?_⟩
      have he : e n a (i-1) = e (↑(n+1 : ℕ)) a i := by
        simp only [e, Nat.cast_succ, sub_eq_iff_eq_add]
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, hy, he]
      abel
  choose y hy using fun j : ZMod l => aux j.val (x j)
  refine ⟨∑ j, y j,fun i => ?_⟩
  simp only [Finset.sum_apply, ← Finset.sum_sub_distrib, hy, ZMod.natCast_zmod_val]
  rw [Finset.sum_sub_distrib]
  by_cases hi : i = 0 <;> simp [e,hi,h]

lemma rotate_nil :
    (rotate (A := A) (l := l) - 1) ^ l = 0 := by
  have hl : l.Prime := Fact.out
  calc
    _ = (rotate (A := A) (l := l) - 1) * (rotate - 1) ^ (l-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hl.pos]
    _ = 0 := by
      apply LinearMap.ext
      intro x
      funext i
      change ((rotate (A := A) (l := l) - 1) ^ (l-1)) x (i-1) -
        ((rotate (A := A) (l := l) - 1) ^ (l-1)) x i = 0
      rw [norm_rotate, norm_rotate, sub_self]

end
end GeoVolumeTwo.EtaCyclicBoundary

open AlgebraicGeometry CategoryTheory Limits DerivedCategory.Plus Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Cyclic
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.EtaCyclicBoundary

variable {X : Scheme.{u}} {M A B D₂ : AbSheaf X}

lemma vanish {l : ℕ} {t : M ⟶ M} {b : M ⟶ A} {D : ℕ → AbSheaf X}
    {i : ∀ j, D j ⟶ M} {q : ∀ j, M ⟶ D j} {g : ∀ j, D j ⟶ A}
    (fil : Filtration l t b D i q g) (hz : IsZero ((H AddCommGrpCat.{u} X 3).obj A)) :
    ∀ j, j ≤ l → IsZero ((H AddCommGrpCat.{u} X 3).obj (D j)) := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact (H AddCommGrpCat.{u} X 3).map_isZero fil.2.1
  | of_succ j hj ih =>
    obtain ⟨_,u,_,w,h⟩ := fil.2.2 j hj
    have tr := (RGamma AddCommGrpCat.{u} X).map_distinguished _
      ((EtaDerived.exactness.{u,u+1} _).1 h)
    exact ((homologyFunctor AddCommGrpCat.{u} 0).homologySequence_exact₂ _ tr 3).isZero_of_both_isZero ih hz

lemma onto {a : A ⟶ B} {z : B ⟶ A} {w : a ≫ z = 0}
    (h : (ShortComplex.mk a z w).ShortExact)
    {i : D₂ ⟶ M} {π : M ⟶ B} {v : i ≫ π = 0}
    (hπ : (ShortComplex.mk i π v).ShortExact)
    (hz : IsZero ((H AddCommGrpCat.{u} X 3).obj D₂)) (hb : IsIso ((H AddCommGrpCat.{u} X 2).map (π ≫ z))) :
    Function.Surjective (delta h) := by
  let F := homologyFunctor AddCommGrpCat.{u} 0
  have tr := (RGamma AddCommGrpCat.{u} X).map_distinguished _
    ((EtaDerived.exactness.{u,u+1} _).1 hπ)
  have he : Epi ((H AddCommGrpCat.{u} X 2).map π) :=
    (F.homologySequence_exact₃ _ tr 2 3 rfl).epi_f_iff.mpr (hz.eq_of_tgt _ _)
  rw [Functor.map_comp] at hb
  have hm : Mono ((H AddCommGrpCat.{u} X 2).map π) := mono_of_mono _ ((H AddCommGrpCat.{u} X 2).map z)
  have hi := isIso_of_mono_of_epi ((H AddCommGrpCat.{u} X 2).map π)
  have iz : IsIso ((H AddCommGrpCat.{u} X 2).map z) := IsIso.of_isIso_comp_left ((H AddCommGrpCat.{u} X 2).map π) _
  have tr' := (RGamma AddCommGrpCat.{u} X).map_distinguished _
    ((EtaDerived.exactness.{u,u+1} _).1 h)
  apply (AddCommGrpCat.epi_iff_surjective _).mp
  apply (F.homologySequence_exact₁ _ tr' 1 2 rfl).epi_f_iff.mpr
  change (H AddCommGrpCat.{u} X 2).map a = 0
  rw [← cancel_mono ((H AddCommGrpCat.{u} X 2).map z), ← Functor.map_comp, w, Functor.map_zero, zero_comp]


lemma extensionOfFlag {D₁ : AbSheaf X} {i : D₁ ⟶ M} {b : M ⟶ A}
    {u : D₂ ⟶ D₁} {g : D₁ ⟶ A} {v : i ≫ b = 0} {w : u ≫ g = 0}
    (h : (ShortComplex.mk i b v).ShortExact) (k : (ShortComplex.mk u g w).ShortExact)
    (hz : IsZero ((H AddCommGrpCat.{u} X 3).obj D₂)) (hb : IsIso ((H AddCommGrpCat.{u} X 2).map b)) :
    Extension b i (u ≫ i) g := by
  have mi : Mono i := h.mono_f
  have mu : Mono u := k.mono_f
  have eb : Epi b := h.epi_g
  have eg : Epi g := k.epi_g
  let π := cokernel.π (u ≫ i)
  have vp : (u ≫ i) ≫ π = 0 := cokernel.condition _
  have hp : (ShortComplex.mk _ _ vp).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      (inferInstanceAs (Mono (u ≫ i))) (inferInstanceAs (Epi π))
  obtain ⟨a,ha⟩ : ∃ a : A ⟶ cokernel (u ≫ i), g ≫ a = i ≫ π :=
    k.exact.desc' (i ≫ π) (by change u ≫ i ≫ π = 0; rw [← Category.assoc, vp])
  obtain ⟨z,hz'⟩ : ∃ z : cokernel (u ≫ i) ⟶ A, π ≫ z = b :=
    hp.exact.desc' b (by change (u ≫ i) ≫ b = 0; rw [Category.assoc, v, comp_zero])
  have ez : Epi z := epi_of_epi_fac hz'
  have az : a ≫ z = 0 := by
    rw [← cancel_epi g, ← Category.assoc, ha, Category.assoc, hz', v, comp_zero]
  have ma : Mono a := by
    apply Preadditive.mono_of_cancel_zero
    intro T x hx
    obtain ⟨S,p,ep,y,hy⟩ := surjective_up_to_refinements_of_epi g x
    have hy' : (y ≫ i) ≫ π = 0 := by
      rw [Category.assoc, ← ha, ← Category.assoc, ← hy, Category.assoc, hx, comp_zero]
    obtain ⟨r,hr⟩ : ∃ r : S ⟶ D₂, r ≫ u ≫ i = y ≫ i := hp.exact.lift' _ hy'
    rw [← Category.assoc, cancel_mono] at hr
    rw [← cancel_epi p, hy, ← hr, Category.assoc, w, comp_zero, comp_zero]
  have hs : (ShortComplex.mk a z az).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ma ez
    apply (ShortComplex.exact_iff_exact_up_to_refinements _).mpr
    intro T x hx
    change x ≫ z = 0 at hx
    obtain ⟨S,p,ep,y,hy⟩ := surjective_up_to_refinements_of_epi π x
    have yb : y ≫ b = 0 := by
      rw [← hz', ← Category.assoc, ← hy, Category.assoc, hx, comp_zero]
    obtain ⟨r,hr⟩ : ∃ r : S ⟶ D₁, r ≫ i = y := h.exact.lift' y yb
    exact ⟨S,p,ep,r ≫ g,by change p ≫ x = (r ≫ g) ≫ a;
                            rw [hy, Category.assoc, ha, ← Category.assoc, hr]⟩
  exact ⟨_,π,a,z,vp,az,hs,hp,ha.symm,hz',onto hs hp hz (by rw [hz']; exact hb)⟩

lemma power_add (t : M ⟶ M) (j k : ℕ) :
    power t (j+k) = power t j ≫ power t k := by
  induction j with
  | zero => simp [power]
  | succ j ih => simp only [Nat.succ_add, power, ih, Category.assoc]

lemma buildFiltration {l : ℕ} (t : M ⟶ M) (b : M ⟶ A) [Epi b]
    (w : t ≫ b = 0) (ex : (ShortComplex.mk t b w).Exact)
    (nil : power t l = 0) (norm : ∃ d : A ⟶ M, Mono d ∧ power t (l-1) = b ≫ d) :
    ∃ (D : ℕ → AbSheaf X) (i : ∀ j, D j ⟶ M) (q : ∀ j, M ⟶ D j) (g : ∀ j, D j ⟶ A),
      Filtration l t b D i q g := by
  classical
  let D (j : ℕ) := Abelian.image (power t j)
  let i (j : ℕ) : D j ⟶ M := Abelian.image.ι (power t j)
  let q (j : ℕ) : M ⟶ D j := Abelian.factorThruImage (power t j)
  have mi (j) : Mono (i j) := by unfold i; infer_instance
  have eq (j) : Epi (q j) := by unfold q; infer_instance
  have qi (j) : q j ≫ i j = power t j := Abelian.image.fac _
  have fac (j : ℕ) (hj : j < l) : ∃ g : D j ⟶ A, q j ≫ g = b := by
    obtain ⟨d,md,hd⟩ := norm
    have hk : kernel.ι (q j) ≫ b = 0 := by
      rw [← cancel_mono d, Category.assoc, ← hd, show l-1 = j+(l-1-j) by omega,
        power_add, ← qi j, ← Category.assoc, ← Category.assoc, kernel.condition,
        zero_comp, zero_comp, zero_comp]
    exact ⟨Abelian.epiDesc _ b hk, Abelian.comp_epiDesc _ _ _⟩
  let g (j : ℕ) := if h : j < l then (fac j h).choose else 0
  refine ⟨D,i,q,g,fun j => ⟨mi j,eq j,qi j⟩,?_,?_⟩
  · rw [IsZero.iff_id_eq_zero, ← cancel_epi (q l), ← cancel_mono (i l),
      Category.comp_id, qi, nil, comp_zero, zero_comp]
  intro j hj
  have f : q j ≫ g j = b := by unfold g; rw [dite_eq_left hj]; exact (fac j hj).choose_spec
  have kt : t ≫ q j ≫ i j = q (j+1) ≫ i (j+1) := by rw [qi, qi, power]
  have hk : i (j+1) ≫ cokernel.π (i j) = 0 := by
    rw [← cancel_epi (q (j+1)), ← Category.assoc, ← kt, Category.assoc, Category.assoc,
      cokernel.condition, comp_zero, comp_zero, comp_zero]
  let u := Abelian.monoLift (i j) (i (j+1)) hk
  have hu : u ≫ i j = i (j+1) := Abelian.monoLift_comp _ _ _
  have tq : t ≫ q j = q (j+1) ≫ u := by
    rw [← cancel_mono (i j), Category.assoc, Category.assoc, hu, kt]
  have ug : u ≫ g j = 0 := by
    rw [← cancel_epi (q (j+1)), ← Category.assoc, ← tq, Category.assoc, f, w, comp_zero]
  refine ⟨f,u,hu,ug,ShortComplex.ShortExact.mk' ?_ (mono_of_mono_fac hu) (epi_of_epi_fac f)⟩
  apply (ShortComplex.exact_iff_exact_up_to_refinements _).mpr
  intro T x hx
  change x ≫ g j = 0 at hx
  obtain ⟨S,p,ep,y,hy⟩ := surjective_up_to_refinements_of_epi (q j) x
  have yb : y ≫ b = 0 := by rw [← f, ← Category.assoc, ← hy, Category.assoc, hx, comp_zero]
  obtain ⟨R,r,er,z,hz⟩ := ex.exact_up_to_refinements y yb
  change r ≫ y = z ≫ t at hz
  refine ⟨R,r ≫ p,inferInstance,z ≫ q (j+1),?_⟩
  change (r ≫ p) ≫ x = (z ≫ q (j+1)) ≫ u
  rw [Category.assoc, hy, ← Category.assoc, hz, Category.assoc, tq, Category.assoc]


lemma ofNorm {l : ℕ} (hl : l.Prime) (t : M ⟶ M) (b : M ⟶ A) [Epi b]
    (w : t ≫ b = 0) (ex : (ShortComplex.mk t b w).Exact)
    (nil : power t l = 0) (norm : ∃ d : A ⟶ M, Mono d ∧ power t (l-1) = b ≫ d)
    (hz : IsZero ((H AddCommGrpCat.{u} X 3).obj A))
    (hb : IsIso ((H AddCommGrpCat.{u} X 2).map b)) :
    ∃ (D : ℕ → AbSheaf X) (i : ∀ j, D j ⟶ M) (q : ∀ j, M ⟶ D j) (g : ∀ j, D j ⟶ A),
      Filtration l t b D i q g ∧ IsZero ((H AddCommGrpCat.{u} X 3).obj (D 2)) ∧
      Extension b (i 1) (i 2) (g 1) := by
  obtain ⟨D,i,q,g,fil⟩ := buildFiltration t b w ex nil norm
  have hz' := vanish fil hz 2 hl.two_le
  refine ⟨D,i,q,g,fil,hz',?_⟩
  obtain ⟨mi,eq,qi⟩ := fil.1 1
  change q 1 ≫ i 1 = t ≫ 𝟙 M at qi
  rw [Category.comp_id] at qi
  have v : i 1 ≫ b = 0 := by rw [← cancel_epi (q 1), ← Category.assoc, qi, w, comp_zero]
  have h : (ShortComplex.mk _ _ v).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ mi (inferInstanceAs (Epi b))
    apply (ShortComplex.exact_iff_exact_up_to_refinements _).mpr
    intro T x hx
    obtain ⟨S,p,ep,y,hy⟩ := ex.exact_up_to_refinements x hx
    refine ⟨S,p,ep,y ≫ q 1,?_⟩
    change p ≫ x = (y ≫ q 1) ≫ i 1
    rw [Category.assoc, qi]
    exact hy
  obtain ⟨_,u,hu,_,k⟩ := fil.2.2 1 hl.one_lt
  rw [← hu]
  exact extensionOfFlag h k hz' hb

open GeoVolumeTwo.Etale.Transfer
variable {l : ℕ} {Y : X.Etale}
def shiftMap (r : GroupOf X l → (Y ⟶ Y)) (U : X.Etale) :=
  pullback.map U.hom Y.hom U.hom Y.hom (𝟙 _) (r (Multiplicative.ofAdd (-1))).left
    (𝟙 _) (by simp) (by simp)

def shift (d : rootsDescent.{u}) (c : continuousChange.{u})
    (r : GroupOf X l → (Y ⟶ Y)) :
    (F c Y.hom).obj (rootsSheaf d Y.left l) ⟶ (F c Y.hom).obj (rootsSheaf d Y.left l) where
  hom := {
    app U := AddCommGrpCat.ofHom (resRoot l (shiftMap r U.unop))
    naturality := by
      intro U V g
      ext x
      let a := ((change Y.hom).map g.unop).left
      change resRoot l (shiftMap r V.unop) (resRoot l a x) =
        resRoot l a (resRoot l (shiftMap r U.unop) x)
      refine (resRoot_comp l (shiftMap r V.unop) a x).symm.trans
        (Eq.trans ?_ (resRoot_comp l a (shiftMap r U.unop) x))
      apply congrArg (fun f : pullback V.unop.hom Y.hom ⟶ pullback U.unop.hom Y.hom => resRoot l f x)
      apply pullback.hom_ext <;> simp [shiftMap, a, change] }

lemma removeIso {W X Y Z : AddCommGrpCat.{u}} {f : W ⟶ X} {g : X ⟶ Y} {i : Y ⟶ Z}
    [IsIso f] [IsIso g] (h : IsIso (f ≫ g ≫ i)) : IsIso i := by
  have := IsIso.of_isIso_comp_left f (g ≫ i)
  exact IsIso.of_isIso_comp_left g i

lemma transferIso (d : rootsDescent.{u}) (c : continuousChange.{u})
    {Z : Scheme.{u}} (f : Z ⟶ X) [CompIso c f] (h : ExactUnit c f)
    (b : NormMap d c f l) (hb : IsIso (cohom d c f h l b 2)) :
    IsIso ((H AddCommGrpCat.{u} X 2).map b) := by
  unfold cohom at hb
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at hb
  exact removeIso hb

def LocalLaw : Prop :=
  ∀ (d : rootsDescent.{u}) (c : continuousChange.{u}) {X : Scheme.{u}} {l : ℕ}, l.Prime →
    ∀ (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)), EtaTorsor.SchemeTorsor Y r →
    ∀ b : NormMap d c Y.hom l, SheetSum d c Y.hom l b →
      let t := shift d c r - 𝟙 _
      Epi b ∧ (∃ w : t ≫ b = 0, (ShortComplex.mk t b w).Exact) ∧
      power t l = 0 ∧ Mono (rootsDirect d c Y.hom l) ∧
      power t (l-1) = b ≫ rootsDirect d c Y.hom l

def Geometry : Prop :=
  ∀ {X : Scheme.{u}} [ConnectedSpace X] {l : ℕ}, l.Prime →
    ∀ P : Torsor (Λ X l), IsEmpty (Pts P (topObj X)) →
    (∃ (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)), Cyclic.Realizes P Y r) ∧
      ∀ (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)), Cyclic.Realizes P Y r →
        ConnectedSpace Y.left

theorem reduce (clsf : Specs.GeoVolumeTwo.EtaTorsorCoh.classification.{u})
    (tr : Specs.GeoVolumeTwo.EtaTrace.result.{u})
    (transfer : Specs.GeoVolumeTwo.EtaTransfer.result.{u})
    (geo : Geometry.{u}) (law : LocalLaw.{u}) :
    Specs.GeoVolumeTwo.EtaCyclicBoundary.result.{u} := by
  intro d c k _ _ X p _ _ _ hd l hl hu a ha
  obtain ⟨cl,sur,_,zero,_,_,cech⟩ := clsf X
  constructor
  · obtain ⟨P,hP⟩ := sur (Λ X l) a
    exact ⟨P, fun V hV s => (cech _ P V hV s a).mpr hP.symm⟩
  intro P hp
  have empty : IsEmpty (Pts P (topObj X)) := by
    constructor
    intro x
    let V : PUnit.{u+1} → Over (topObj X) := fun _ => Over.mk (𝟙 _)
    have hv : Cech.Covers V := by
      apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
      ext y
      exact iff_of_true (Set.mem_iUnion.mpr ⟨PUnit.unit, y, rfl⟩) trivial
    exact ha (((cech _ P V hv (fun _ => x) a).mp (hp V hv _)).trans ((zero _ P).mpr ⟨x⟩))
  obtain ⟨represented,conn⟩ := geo hl P empty
  refine ⟨represented,?_⟩
  intro Y r hr
  have hy := conn Y r hr
  have fin := hr.1.1
  obtain ⟨_,_,_,_,_,_,trace⟩ := tr d
  have hz := (((trace p hd).2.2 l hl hu).1 3 (by decide)).1
  obtain ⟨_,_,_,_,_,norm⟩ := transfer d
  obtain ⟨_,_,_,_,cmp,h,_,b,_,hs,_,_,_,_,iso,_⟩ := norm c (Y := Y.left) p hd Y.hom l hl hu
  have hb := transferIso d c Y.hom h b iso
  obtain ⟨eb,⟨w,ex⟩,nil,mono,eq⟩ := law d c hl Y r hr.1 b hs
  obtain ⟨D,i,q,g,hg⟩ := ofNorm hl _ b w ex nil ⟨_,mono,eq⟩ hz hb
  exact ⟨hy,shift d c r,b,D,i,q,g,fun _ _ => rfl,hs,hb,hg⟩

variable {U V : X.Etale} {r : GroupOf X l → (Y ⟶ Y)}
open EtaTorsor

/- Equality, epimorphisms and exactness can be tested on objects admitting a map to Y. -/
lemma glueAb {ι : Type u} {V : ι → X.Etale} (f : ∀ i, V i ⟶ U)
    (hf : Sieve.ofArrows V f ∈ X.smallEtaleTopology U) (x : ∀ i, Sec M (V i))
    (hx : ∀ i j (W : X.Etale) (a : W ⟶ V i) (b : W ⟶ V j), a ≫ f i = b ≫ f j →
      M.obj.map a.op (x i) = M.obj.map b.op (x j)) :
    ∃! y : Sec M U, ∀ i, M.obj.map (f i).op y = x i := by
  have h : Presieve.IsSheaf X.smallEtaleTopology (M.obj ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj M).property
  exact (Presieve.isSheafFor_arrows_iff _ _).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (h _ hf)) x hx

lemma testCover (hy : Surjective Y.hom) (U : X.Etale) :
    ∃ (V : X.Etale) (f : V ⟶ U) (_ : V ⟶ Y),
      Sieve.ofArrows (fun _ : PUnit.{u+1} => V) (fun _ => f) ∈ X.smallEtaleTopology U := by
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst U.hom Y.hom ≫ U.hom)
    (by infer_instance)
  let f : V ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom Y.hom) rfl
  let s : V ⟶ Y := MorphismProperty.Over.homMk (pullback.snd U.hom Y.hom) pullback.condition.symm
  refine ⟨V,f,s,(Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr ?_⟩
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr
    ⟨PUnit.unit,(pullback.fst U.hom Y.hom).surjective x⟩

lemma testExt (hy : Surjective Y.hom) {f g : M ⟶ A}
    (e : ∀ (U : X.Etale) (_ : U ⟶ Y) (x : Sec M U),
      f.hom.app (op U) x = g.hom.app (op U) x) : f = g := by
  ext U x
  obtain ⟨V,p,s,h⟩ := testCover hy U.unop
  have r (a : M ⟶ A) : A.obj.map p.op (a.hom.app U x) =
      a.hom.app (op V) (M.obj.map p.op x) :=
    (ConcreteCategory.congr_hom (a.hom.naturality p.op) x).symm
  have hh := glueAb (M := A) _ h (fun _ => A.obj.map p.op (g.hom.app U x)) (by
    intro i j W a b hab
    change a ≫ p = b ≫ p at hab
    exact ConcreteCategory.congr_hom (show A.obj.map p.op ≫ A.obj.map a.op = A.obj.map p.op ≫ A.obj.map b.op by rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hab]) (g.hom.app U x))
  exact hh.unique (fun _ => (r f).trans ((e V s _).trans (r g).symm)) (fun _ => rfl)

lemma testEpi (hy : Surjective Y.hom) (f : M ⟶ A)
    (e : ∀ (U : X.Etale) (_ : U ⟶ Y), Function.Surjective (f.hom.app (op U))) :
    Epi f := by
  apply (Sheaf.isLocallySurjective_iff_epi' _ f).mp
  constructor
  intro U x
  obtain ⟨V,p,s,h⟩ := testCover hy U
  refine X.smallEtaleTopology.superset_covering ?_ h
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact fun _ => e V s (A.obj.map p.op x)

lemma testExact (hy : Surjective Y.hom) (t : M ⟶ M) (b : M ⟶ A) (w : t ≫ b = 0)
    (e : ∀ (U : X.Etale) (_ : U ⟶ Y) (x : Sec M U), b.hom.app (op U) x = 0 →
      ∃ y, t.hom.app (op U) y = x) : (ShortComplex.mk t b w).Exact := by
  apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
  change Epi (kernel.lift b t w)
  apply testEpi hy
  intro U s x
  let ev := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (evaluation _ _).obj (op U)
  have mi : Mono (ev.map (kernel.ι b)) := by unfold ev; infer_instance
  have z : b.hom.app (op U) ((kernel.ι b).hom.app (op U) x) = 0 :=
    ConcreteCategory.congr_hom (ev.congr_map (kernel.condition b)) x
  obtain ⟨y,hy'⟩ := e U s _ z
  refine ⟨y,(AddCommGrpCat.mono_iff_injective _).mp mi ?_⟩
  exact (ConcreteCategory.congr_hom (ev.congr_map (kernel.lift_ι b t w)) y).trans hy'

/- The inverse shear supplies disjoint local labels for the two projections. -/
lemma hit {S : Sieve U} (h : S ∈ X.smallEtaleTopology U) (x : U.left) :
    ∃ (W : X.Etale) (a : W ⟶ U), S a ∧ ∃ w, a.left w = x := by
  obtain ⟨C, _, _, hc⟩ := (Scheme.mem_smallGrothendieckTopology _ _).mp h
  obtain ⟨i, y, hy⟩ := C.exists_eq x
  exact ⟨_, _, hc _ _ ⟨i⟩, y, hy⟩

abbrev elt (X : Scheme.{u}) {l : ℕ} (j : ZMod l) : GroupOf X l :=
  Multiplicative.ofAdd (ULift.up j)

lemma coordinates (hr : SchemeTorsor Y r) (a b : U ⟶ Y) :
    ∃ (G : X.Etale) (δ : U ⟶ G) (label : ZMod l → (U ⟶ G)),
      (∀ i j x, (label i).left x = (label j).left x → i = j) ∧
      (∀ (V : X.Etale) (p : V ⟶ U) j, p ≫ δ = p ≫ label j ↔
        p ≫ b = p ≫ a ≫ r (elt X j)) ∧
      ∀ x : U.left, ∃ (V : X.Etale) (p : V ⟶ U) (v : V.left) (j : ZMod l),
        p.left v = x ∧ p ≫ δ = p ≫ label j := by
  obtain ⟨_,_,_,D,e,h,k⟩ := hr
  let δ := prod.lift a b ≫ e.inv ≫ prod.snd
  have eq : prod.lift a δ ≫ e.hom = prod.lift a b := by
    have fst : e.inv ≫ prod.fst = prod.fst := by rw [← h,e.inv_hom_id_assoc]
    have he : prod.lift a δ = prod.lift a b ≫ e.inv := by
      apply prod.hom_ext <;> simp [fst,δ]
    rw [he, Category.assoc, e.inv_hom_id, Category.comp_id]
  refine ⟨D.G,δ,fun j => D.label U (elt X j),?_,?_,?_⟩
  · intro i j x hx
    exact congrArg (fun m : GroupOf X l => m.toAdd.down)
      (D.disjoint (elt X i) (elt X j) ((D.t.from U).left x) ((D.t.from U).left x) hx)
  · intro V p j
    have he : prod.lift a (D.label U (elt X j)) ≫ e.hom =
        prod.lift a (a ≫ r (elt X j)) := by
      apply prod.hom_ext
      · simp [h]
      · rw [prod.lift_snd, Category.assoc, ← k, ← Category.assoc, ← Category.assoc,
          prod.comp_lift, Category.comp_id]
        unfold Sheets.label
        rw [← Category.assoc a, D.t.hom_ext (a ≫ _) (D.t.from U), Category.assoc]
    have hh := congrArg (fun m => p ≫ m) he
    have hh' := congrArg (fun m => p ≫ m) eq
    rw [← Category.assoc, prod.comp_lift, prod.comp_lift] at hh hh'
    constructor
    · intro w
      rw [w,hh] at hh'
      exact (congrArg (· ≫ prod.snd) hh' |>.trans (prod.lift_snd ..)).symm.trans
        (prod.lift_snd ..)
    · intro w
      rw [w, ← hh, cancel_mono] at hh'
      simpa only [prod.lift_snd] using congrArg (· ≫ prod.snd) hh'
  · intro x
    have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff D.i).mpr D.cover
    obtain ⟨V,p,⟨Z,g,_,⟨m⟩,w⟩,v,hv⟩ := hit (X.smallEtaleTopology.pullback_stable δ hc) x
    refine ⟨V,p,v,m.toAdd.down,hv,?_⟩
    change p ≫ δ = p ≫ D.t.from U ≫ D.i m
    rw [← Category.assoc p (D.t.from U),D.t.hom_ext (p ≫ _) g,w]

def sheet (r : GroupOf X l → (Y ⟶ Y)) (s : U ⟶ Y) (j : ZMod l) :
    U.left ⟶ pullback U.hom Y.hom :=
  pullback.lift (𝟙 _) (s ≫ r (elt X j)).left (by rw [Category.id_comp,MorphismProperty.Over.w])

lemma sheets (hr : SchemeTorsor Y r) (s : U ⟶ Y) :
    (∀ x : U.left, Function.Injective (fun j => sheet r s j x)) ∧
    ∀ z : (pullback U.hom Y.hom : Scheme.{u}), ∃ j, sheet r s j (pullback.fst U.hom Y.hom z) = z := by
  let W : X.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst U.hom Y.hom ≫ U.hom) (by infer_instance)
  let p : W ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom Y.hom) rfl
  let b : W ⟶ Y := MorphismProperty.Over.homMk (pullback.snd U.hom Y.hom) pullback.condition.symm
  let i (j : ZMod l) : U ⟶ W := MorphismProperty.Over.homMk (sheet r s j) (by change sheet r s j ≫ pullback.fst U.hom Y.hom ≫ U.hom = U.hom; simp [sheet])
  obtain ⟨G,δ,L,inj,eq,cov⟩ := coordinates hr (p ≫ s) b
  have hi (j) : i j ≫ δ = i j ≫ L j := by
    apply (eq _ _ _).mpr
    apply MorphismProperty.Over.Hom.ext
    change sheet r s j ≫ pullback.snd U.hom Y.hom =
      sheet r s j ≫ pullback.fst U.hom Y.hom ≫ s.left ≫ (r (elt X j)).left
    simp [sheet]; rfl
  constructor
  · intro x j k h
    change (i j).left x = (i k).left x at h
    have e (m) : δ.left ((i m).left x) = (L m).left ((i m).left x) :=
      congrArg (fun a => a.left x) (hi m)
    apply inj j k ((i j).left x)
    rw [← e, h, e]
  · intro z
    obtain ⟨V,a,v,j,hv,hj⟩ := cov z
    have ha := (eq V a j).mp hj
    have h : a.left ≫ pullback.fst U.hom Y.hom ≫ sheet r s j = a.left := by
      apply pullback.hom_ext
      · simp [sheet]
      · unfold sheet; rw [Category.assoc,Category.assoc,pullback.lift_snd]
        exact congrArg (fun m => m.left) ha.symm
    refine ⟨j,?_⟩
    have h' := congrArg (fun m => m v) h
    change sheet r s j (pullback.fst U.hom Y.hom (a.left v)) = a.left v at h'
    rw [hv] at h'
    exact h'

/- Glue roots on each sheet and identify the norm with summation. -/
lemma emptySec (h : IsEmpty U.left) (x y : Sec M U) : x = y := by
  let f : ∀ _ : PEmpty.{u+1}, U ⟶ U := fun _ => 𝟙 _
  have hf := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    (Set.eq_univ_of_forall fun z => (h.false z).elim)
  exact (glueAb (M := M) f hf (fun _ => x) (fun i => i.elim)).unique
    (fun i => i.elim) (fun i => i.elim)

def evalSheets (r : GroupOf X l → (Y ⟶ Y)) (s : U ⟶ Y) :
    Roots l (pullback U.hom Y.hom) →+ (ZMod l → Roots l U.left) :=
  AddMonoidHom.mk' (fun x j => resRoot l (sheet r s j) x)
    (fun _ _ => funext fun _ => map_add _ _ _)

lemma bijectiveSheets (d : rootsDescent.{u}) (hr : SchemeTorsor Y r) (s : U ⟶ Y) :
    Function.Bijective (evalSheets r s) := by
  let W : X.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst U.hom Y.hom ≫ U.hom) (by infer_instance)
  let i (j : cyclicCoefficients X l) : U ⟶ W := MorphismProperty.Over.homMk (sheet r s j.down)
    (by change sheet r s j.down ≫ pullback.fst U.hom Y.hom ≫ U.hom = U.hom; simp [sheet])
  obtain ⟨inj,cov⟩ := sheets hr s
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff i).mpr (Set.eq_univ_of_forall fun z => by
    obtain ⟨j,hj⟩ := cov z
    exact Set.mem_iUnion.mpr ⟨ULift.up j,_,hj⟩)
  have unique (x : ZMod l → Roots l U.left) :
      ∃! y, evalSheets r s y = x := by
    have h := glueAb (M := rootsSheaf d X l) i hc (fun j => x j.down) (by
      intro j k V a b hab
      by_cases hn : Nonempty V.left
      · obtain ⟨v⟩ := hn
        have he : a.left ≫ sheet r s j.down = b.left ≫ sheet r s k.down :=
          congrArg (fun m => m.left) hab
        have ab := congrArg (· ≫ pullback.fst U.hom Y.hom) he
        simp only [sheet, Category.assoc, pullback.lift_fst, Category.comp_id] at ab
        obtain rfl := MorphismProperty.Over.Hom.ext ab
        have jk : j.down = k.down := inj (a.left v) (congrArg (fun m => m v) he)
        rw [jk]
      · exact emptySec (not_nonempty_iff.mp hn) _ _)
    obtain ⟨y,hy,hu⟩ := h
    exact ⟨y,funext fun j => hy (ULift.up j),fun z hz => hu z (fun j => congrFun hz j.down)⟩
  exact ⟨fun x y h => (unique _).unique h rfl,fun x => (unique x).exists⟩

lemma evalSum [Fact l.Prime] {d : rootsDescent.{u}} {c : continuousChange.{u}}
    (hr : SchemeTorsor Y r) (s : U ⟶ Y) {b : NormMap d c Y.hom l} (hs : SheetSum d c Y.hom l b)
    (x : Roots l (pullback U.hom Y.hom)) :
    (show Roots l U.left from b.hom.app (op U) x) = ∑ j, evalSheets r s x j := by
  let e : cyclicCoefficients X l ≃ ZMod l := Equiv.ulift
  obtain ⟨inj,cov⟩ := sheets hr s
  have h := hs U (cyclicCoefficients X l) (fun j => sheet r s (e j))
    (fun _ => pullback.lift_fst ..) (fun x => (inj x).comp e.injective)
    (fun z => by obtain ⟨j,hj⟩ := cov z; exact ⟨ULift.up j,hj⟩) x
  exact h.trans (e.sum_comp (evalSheets r s x))

/- Pullback along translation by −1 acts on tuples by the positive cyclic shift. -/
lemma evalShift (d : rootsDescent.{u}) (c : continuousChange.{u})
    (hr : SchemeTorsor Y r) (s : U ⟶ Y)
    (x : Roots l (pullback U.hom Y.hom)) (j : ZMod l) :
    evalSheets r s ((shift d c r).hom.app (op U) x) j = evalSheets r s x (j-1) := by
  have eq : sheet r s j ≫ shiftMap r U = sheet r s (j-1) := by
    apply pullback.hom_ext
    · simp [sheet,shiftMap]
    · have hh : s ≫ r (elt X (j-1)) = (s ≫ r (elt X j)) ≫ r (Multiplicative.ofAdd (-1)) := by
        rw [Category.assoc, ← hr.2.2.1.2]
        rw [sub_eq_add_neg]; rfl
      simp [sheet,shiftMap,hh] ; rfl
  exact (resRoot_comp l (sheet r s j) (shiftMap r U) x).symm.trans
    (congrArg (fun a => resRoot l a x) eq)

lemma evalDirect (d : rootsDescent.{u}) (c : continuousChange.{u})
    (r : GroupOf X l → (Y ⟶ Y)) (s : U ⟶ Y) (x : Roots l U.left) (j : ZMod l) :
    evalSheets r s ((rootsDirect d c Y.hom l).hom.app (op U) x) j = x := by
  refine (resRoot_comp l (sheet r s j) (pullback.fst U.hom Y.hom) x).symm.trans ?_
  simp [sheet]

lemma evalPower [Fact l.Prime] (d : rootsDescent.{u}) (c : continuousChange.{u})
    (hr : SchemeTorsor Y r) (s : U ⟶ Y) (n : ℕ) (x : Roots l (pullback U.hom Y.hom)) :
    evalSheets r s ((power (shift d c r - 𝟙 _) n).hom.app (op U) x) =
      ((rotate (l := l) (A := Roots l U.left) - 1) ^ n) (evalSheets r s x) := by
  induction n generalizing x with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [power, pow_succ]
    refine (ih ((show Roots l (pullback U.hom Y.hom) from (shift d c r).hom.app (op U) x) - x)).trans ?_
    rw [map_sub]
    apply congrArg (fun y => ((rotate (l := l) (A := Roots l U.left) - 1) ^ n) y)
    funext i
    exact congrArg (· - evalSheets r s x i) (evalShift d c hr s x i)

theorem localLaw : LocalLaw.{u} := by
  intro d c X l hl Y r hr b hs t
  let : Fact l.Prime := ⟨hl⟩
  have hy := hr.2.1
  have et (U : X.Etale) (s : U ⟶ Y) (x : Roots l (pullback U.hom Y.hom)) (j : ZMod l) :
      evalSheets r s (t.hom.app (op U) x) j = evalSheets r s x (j-1) - evalSheets r s x j := by
    change evalSheets r s ((show Roots l (pullback U.hom Y.hom) from
      (shift d c r).hom.app (op U) x) - x) j = _
    rw [map_sub, Pi.sub_apply, evalShift d c hr]
  refine ⟨testEpi hy b ?_,?_,testExt hy ?_,?_,testExt hy ?_⟩
  · intro U s x
    let a : Roots l U.left := x
    obtain ⟨y,h⟩ := (bijectiveSheets d hr s).surjective (fun j => if j = 0 then a else 0)
    refine ⟨y,(evalSum hr s hs y).trans ?_⟩
    change (∑ j, evalSheets r s y j) = a
    simp [h]
  · have w : t ≫ b = 0 := by
      apply testExt hy
      intro U s x
      refine (evalSum hr s hs (t.hom.app (op U) x)).trans ?_
      simp only [et]
      exact sum_rotate (evalSheets r s x)
    refine ⟨w,testExact hy t b w ?_⟩
    intro U s x hx
    obtain ⟨y,hy⟩ := rotate_exact (evalSheets r s x) ((evalSum hr s hs x).symm.trans hx)
    obtain ⟨z,hz⟩ := (bijectiveSheets d hr s).surjective y
    refine ⟨z,(bijectiveSheets d hr s).injective ?_⟩
    funext j
    rw [et,hz,hy]
  · intro U s x
    apply (bijectiveSheets d hr s).injective
    refine (evalPower d c hr s l x).trans ?_
    rw [rotate_nil (l := l) (A := Roots l U.left)]
    exact (map_zero (evalSheets r s)).symm
  · constructor
    intro B f g h
    apply testExt hy
    intro U s x
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun q => q.hom) h) (op U)) x
    exact (evalDirect d c r s (f.hom.app (op U) x) 0).symm.trans
      ((congrArg (fun y => evalSheets r s y 0) hw).trans
        (evalDirect d c r s (g.hom.app (op U) x) 0))
  · intro U s x
    apply (bijectiveSheets d hr s).injective
    refine (evalPower d c hr s (l-1) x).trans ?_
    funext j
    exact (norm_rotate (evalSheets r s x) j).trans ((evalSum hr s hs x).symm.trans
      (evalDirect d c r s (b.hom.app (op U) x) j).symm)

/- A proper nonempty clopen determines a section by recording membership of every translate. -/
lemma uniqueSheet {P : Torsor (Λ X l)} (hr : Cyclic.Realizes P Y r)
    (S : Set Y.left)
    (free : ∀ y ∈ S, ∀ j, (r (elt X j)).left y ∈ S → j = 0)
    (a b : U ⟶ Y) (ha : ∀ x, a.left x ∈ S) (hb : ∀ x, b.left x ∈ S) : a = b := by
  obtain ⟨ht,e,en,_⟩ := hr
  obtain ⟨_,_,_,_,eq,cov⟩ := coordinates ht a b
  choose V p v j hv hj using cov
  have h : Sieve.ofArrows V p ∈ X.smallEtaleTopology U :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,v x,hv x⟩)
  apply (e U).injective
  have sh := (isSheaf_iff_isSheaf_of_type _ _).mp P.carrier.property
  apply ((Presieve.isSheafFor_iff_generate _).mpr (sh _ h)).isSeparatedFor.ext
  rintro W f ⟨x⟩
  have he := (eq _ _ _).mp (hj x)
  have hx : (r (elt X (j x))).left (a.left ((p x).left (v x))) = b.left ((p x).left (v x)) :=
    congrArg (fun m => m.left (v x)) he.symm
  have h0 := free _ (ha _) (j x) (hx.symm ▸ hb _)
  rw [h0, show elt X (0 : ZMod l) = 1 from rfl,ht.2.2.1.1,Category.comp_id] at he
  exact (en U _ (p x) a).symm.trans ((congrArg (e _) he.symm).trans (en U _ (p x) b))

lemma hasSection {P : Torsor (Λ X l)} (hr : Cyclic.Realizes P Y r)
    (S : Set Y.left) (ho : IsOpen S) (hs : Y.hom '' S = Set.univ)
    (free : ∀ y ∈ S, ∀ j, (r (elt X j)).left y ∈ S → j = 0) :
    Nonempty (Pts P (topObj X)) := by
  let O : Y.left.Opens := ⟨S,ho⟩
  let U : X.Etale := MorphismProperty.Over.mk ⊤ (O.ι ≫ Y.hom) (by infer_instance)
  let a : U ⟶ Y := MorphismProperty.Over.homMk O.ι rfl
  let p : U ⟶ topObj X := MorphismProperty.Over.homMk U.hom (Category.comp_id _)
  let f : ∀ _ : PUnit.{u+1}, U ⟶ topObj X := fun _ => p
  have hc : Sieve.ofArrows _ f ∈ X.smallEtaleTopology _ := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,hy,hyx⟩ := Set.eq_univ_iff_forall.mp hs x
    exact Set.mem_iUnion.mpr ⟨PUnit.unit, (⟨y,hy⟩ : O), hyx⟩
  obtain ⟨e,en,_⟩ := hr.2
  have sh := (isSheaf_iff_isSheaf_of_type _ _).mp P.carrier.property
  obtain ⟨x,_⟩ := ((Presieve.isSheafFor_arrows_iff _ _).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (sh _ hc)) (fun _ => e U a) (by
      intro i j W b c _
      have hab : b ≫ a = c ≫ a := uniqueSheet hr S free _ _
        (fun w => (show O from b.left w).property) (fun w => (show O from c.left w).property)
      exact (en _ _ b a).symm.trans ((congrArg (e _) hab).trans (en _ _ c a)))).exists
  exact ⟨x⟩

lemma transitive (hr : SchemeTorsor Y r) (x y : Y.left) (h : Y.hom x = Y.hom y) :
    ∃ j, (r (elt X j)).left x = y := by
  obtain ⟨z,hx,hy⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  obtain ⟨j,hj⟩ := (sheets hr (𝟙 Y)).2 z
  refine ⟨j,?_⟩
  have a : sheet r (𝟙 Y) j x = z := (congrArg (sheet r (𝟙 Y) j) hx.symm).trans hj
  have h1 : sheet r (𝟙 Y) j ≫ pullback.snd Y.hom Y.hom = (r (elt X j)).left := by simp [sheet]
  exact (congrArg (fun m => m x) h1.symm).trans ((congrArg (pullback.snd Y.hom Y.hom) a).trans hy)

lemma imageAll [ConnectedSpace X] (hr : SchemeTorsor Y r)
    {S : Set Y.left} (hs : IsClopen S) (hn : S.Nonempty) : Y.hom '' S = Set.univ := by
  have := hr.1
  have : PreconnectedSpace ((Functor.fromPUnit X).obj Y.right : Scheme.{u}) := inferInstanceAs (PreconnectedSpace X)
  exact IsClopen.eq_univ ⟨Y.hom.isClosedMap _ hs.1,Y.hom.isOpenMap _ hs.2⟩ (hn.image _)

lemma connected [ConnectedSpace X] (hl : l.Prime) {P : Torsor (Λ X l)}
    (no : IsEmpty (Pts P (topObj X))) (hr : Cyclic.Realizes P Y r) :
    ConnectedSpace Y.left := by
  classical
  let : Fact l.Prime := ⟨hl⟩
  have ht := hr.1
  obtain ⟨y,_⟩ := ht.2.1.surj (Classical.arbitrary X)
  refine connectedSpace_iff_clopen.mpr ⟨⟨y⟩,?_⟩
  intro S hs
  by_cases hem : S = ∅
  · exact Or.inl hem
  right
  by_contra hne
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hem
  obtain ⟨z,hz,he⟩ := Set.eq_univ_iff_forall.mp
    (imageAll ht hs.compl (Set.nonempty_iff_ne_empty.mpr (by simpa using hne))) (Y.hom x)
  obtain ⟨k,hk⟩ := transitive ht x z he.symm
  let R (i : ZMod l) := (r (elt X i)).left
  let C (i : ZMod l) := (R i) ⁻¹' S
  let B (i : ZMod l) : Set Y.left := if x ∈ C i then C i else (C i)ᶜ
  have hb (i) : IsClopen (B i) := by
    have hc : IsClopen (C i) := hs.preimage (R i).continuous
    unfold B
    split <;> first | exact hc | exact hc.compl
  have hc := isClopen_iInter_of_finite hb
  have hx' : x ∈ ⋂ i, B i := Set.mem_iInter.mpr fun i => by unfold B; split <;> assumption
  have same {w} (h : w ∈ ⋂ i, B i) (i) : R i w ∈ S ↔ R i x ∈ S := by
    have hi := Set.mem_iInter.mp h i
    change w ∈ C i ↔ x ∈ C i
    unfold B at hi
    split at hi <;> tauto
  apply no.false
  refine (hasSection hr _ hc.2 (imageAll ht hc ⟨x,hx'⟩) ?_).some
  intro w hw j hj
  by_contra h
  have step (i : ZMod l) : R (j+i) x ∈ S ↔ R i x ∈ S := by
    have eq : R (j+i) w = R i (R j w) := by
      change (r (elt X j * elt X i)).left w = _
      rw [ht.2.2.1.2]
      rfl
    rw [← same hw, eq]
    exact same hj i
  have good (n : ℕ) : R (n • j) x ∈ S := by
    induction n with
    | zero =>
      rw [zero_smul]
      have h0 : R 0 = 𝟙 Y.left := congrArg (fun m => m.left) ht.2.2.1.1
      rw [h0]
      exact hx
    | succ n ih =>
      rw [succ_nsmul,add_comm,step]
      exact ih
  have last := good (k/j).val
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ h] at last
  exact hz (hk ▸ (show (r (elt X k)).left x ∈ S from last))

/- Identify sections of the constant abelian sheaf with maps into the scheme of labels. -/
abbrev constSec (U : X.Etale) (m : GroupOf X l) : Sec (Λ X l) U :=
  (toSheafify X.smallEtaleTopology (cyclicPre X l)).app (op U) m.toAdd

lemma restrictConst (p : V ⟶ U) (m : GroupOf X l) :
    (Λ X l).obj.map p.op (constSec U m) = constSec V m :=
  (ConcreteCategory.congr_hom ((toSheafify X.smallEtaleTopology
    (cyclicPre X l)).naturality p.op) m.toAdd).symm

def translate (P : Torsor (Λ X l)) (m : GroupOf X l) : P.carrier ⟶ P.carrier where
  hom := {
    app U := ↾(P.act (constSec U.unop m))
    naturality := by
      intro U V f
      ext x
      exact ((P.restrict f.unop (constSec U.unop m) x).trans
        (congrArg (fun a => P.act a _) (restrictConst f.unop m))).symm }

lemma actionLaws (P : Torsor (Λ X l)) : RightLaws (translate P) := by
  constructor
  · ext U x
    change P.act ((toSheafify X.smallEtaleTopology (cyclicPre X l)).app U
      (0 : cyclicCoefficients X l)) x = x
    rw [map_zero,P.zero]
  · intro m n
    ext U x
    change P.act ((toSheafify X.smallEtaleTopology (cyclicPre X l)).app U
      (m.toAdd + n.toAdd)) x = P.act (constSec U.unop n) (P.act (constSec U.unop m) x)
    rw [map_add,add_comm,P.add]

lemma compareConstant [X.smallEtaleTopology.Subcanonical] (D : Sheets X (GroupOf X l)) :
    ∃ e : ∀ U : X.Etale, (U ⟶ D.G) ≃ Sec (Λ X l) U,
      (∀ U m, e U (D.label U m) = constSec U m) ∧
      ∀ (U V : X.Etale) (p : V ⟶ U) g, e V (p ≫ g) = (Λ X l).obj.map p.op (e U g) := by
  let J := X.smallEtaleTopology
  let L := cyclicPre X l ⋙ forget AddCommGrpCat.{u}
  let A := (Λ X l).obj ⋙ forget AddCommGrpCat.{u}
  let α : L ⟶ yoneda.obj D.G := {
    app U := ↾fun a => D.label U.unop (Multiplicative.ofAdd a)
    naturality := by
      intro U V p
      ext m
      change D.label V.unop _ = p.unop ≫ D.label U.unop _
      unfold Sheets.label
      rw [← Category.assoc,D.t.hom_ext (p.unop ≫ _) (D.t.from V.unop)]
      rfl }
  let β : L ⟶ A := Functor.whiskerRight (toSheafify J (cyclicPre X l)) (forget _)
  have ha : J.W α := by
    apply (J.W_iff_isLocallyBijective α).mpr
    constructor
    · constructor
      intro U x y h
      by_cases hn : Nonempty U.unop.left
      · obtain ⟨z⟩ := hn
        have he := D.disjoint (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
          ((D.t.from U.unop).left z) ((D.t.from U.unop).left z)
          (congrArg (fun m : U.unop ⟶ D.G => m.left z) h)
        obtain rfl : x = y := congrArg Multiplicative.toAdd he
        simp
      · let p : ∀ _ : PEmpty.{u+1}, U.unop ⟶ U.unop := fun _ => 𝟙 _
        have hp := (Scheme.ofArrows_mem_smallEtaleTopology_iff p).mpr
          (Set.eq_univ_of_forall fun z => (hn ⟨z⟩).elim)
        refine J.superset_covering ?_ hp
        rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
        exact fun i => i.elim
    · constructor
      intro U g
      have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff D.i).mpr D.cover
      refine J.superset_covering ?_ (J.pullback_stable (show U ⟶ D.G from g) hc)
      rintro W p ⟨Z,a,_,⟨m⟩,he⟩
      exact ⟨m.toAdd,(congrArg (· ≫ D.i m) (D.t.hom_ext (D.t.from W) a)).trans he⟩
  have hb : J.W β := by
    apply (J.W_iff_isLocallyBijective β).mpr
    constructor
    · constructor
      intro U x y h
      exact Presheaf.equalizerSieve_mem J (toSheafify J (cyclicPre X l)) (X := U) x y h
    · constructor
      intro U x
      exact Presheaf.imageSieve_mem J (toSheafify J (cyclicPre X l)) (U := op U) x
  have sa : Presheaf.IsSheaf J A := ((sheafCompose J (forget AddCommGrpCat.{u})).obj
    (Λ X l)).property
  have sg : Presheaf.IsSheaf J (yoneda.obj D.G) := ((rep X).obj D.G).property
  obtain ⟨f,hf⟩ := (ha A sa).2 β
  obtain ⟨g,hg⟩ := (hb _ sg).2 α
  change α ≫ f = β at hf
  change β ≫ g = α at hg
  let i : yoneda.obj D.G ≅ A := ⟨f,g,
    (ha _ sg).1 (by change α ≫ f ≫ g = α ≫ 𝟙 _; rw [← Category.assoc,hf,hg,Category.comp_id]),
    (hb _ sa).1 (by change β ≫ g ≫ f = β ≫ 𝟙 _; rw [← Category.assoc,hg,hf,Category.comp_id])⟩
  exact ⟨fun U => (i.app (op U)).toEquiv,fun U m =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hf (op U)) m.toAdd,
    fun U V p g => f.naturality_apply p.op g⟩

def ConstantCovers : Prop := ∀ (X : Scheme.{u}) (A : Type u) [Finite A],
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X), IsFinite p ∧ AlgebraicGeometry.Etale p ∧
      ∃ i : A → (X ⟶ Y), (∀ a, i a ≫ p = 𝟙 X) ∧
      (∀ y : Y, ∃ a x, i a x = y) ∧
      ∀ a b x y, i a x = i b y → a = b

lemma translatedTorsor [X.smallEtaleTopology.Subcanonical] [NeZero l]
    (cc : ConstantCovers.{u}) (P : Torsor (Λ X l)) :
    SheafTorsor P.carrier (translate P) := by
  obtain ⟨Z,p,_,he,i,w,c,d⟩ := cc X (GroupOf X l)
  let G : X.Etale := MorphismProperty.Over.mk ⊤ p he
  let D : Sheets X (GroupOf X l) := ⟨topObj X,
    MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale X, G,
    fun a => MorphismProperty.Over.homMk (i a) (w a),
    Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (c y),d⟩
  obtain ⟨e,lab,nat⟩ := compareConstant D
  refine ⟨actionLaws P,?_,D,fun U s => (e U).trans (Equiv.ofBijective _ (P.principal s)),?_,?_⟩
  · intro x
    obtain ⟨V,g,hg,y,hy⟩ := hit (P.localSections (topObj X)) x
    have h : g.left = V.hom := by
      have hh := MorphismProperty.Over.w g
      change g.left ≫ 𝟙 X = V.hom at hh
      simpa using hh
    exact ⟨V,y,(congrArg (fun m => m y) h.symm).trans hy,hg⟩
  · intro U s m
    exact congrArg (fun x => P.act x s) (lab U m)
  · intro U V a s g
    exact (congrArg (fun x => P.act x (res P a s)) (nat U V a g)).trans
      (P.restrict a (e U g) s).symm

lemma representation (sc : Specs.GeoVolumeTwo.EtaLocSys.subcanonical.{u})
    (cc : ConstantCovers.{u}) (cl : Specs.GeoVolumeTwo.EtaTorsor.classification.{u})
    (hl : l.Prime) (P : Torsor (Λ X l)) :
    ∃ (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)), Cyclic.Realizes P Y r := by
  have := sc X
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨Y,r,hr,i,w⟩ := (cl X (GroupOf X l) P.carrier (translate P)).mp
    (translatedTorsor cc P)
  refine ⟨Y,r,hr,fun U => (((sheafToPresheaf _ _).mapIso i).app (op U)).toEquiv,?_,?_⟩
  · intro U V f s
    exact i.hom.hom.naturality_apply f.op s
  · intro U s m
    exact congrArg (fun b : (rep X).obj Y ⟶ P.carrier => b.hom.app (op U) s) (w m)

theorem geometry (sc : Specs.GeoVolumeTwo.EtaLocSys.subcanonical.{u})
    (cc : ConstantCovers.{u}) (cl : Specs.GeoVolumeTwo.EtaTorsor.classification.{u}) :
    Geometry.{u} := by
  intro X _ l hl P h
  exact ⟨representation sc cc cl hl P, fun _ _ hr => connected hl h hr⟩

theorem result : Specs.GeoVolumeTwo.EtaCyclicBoundary.result.{u} :=
  reduce EtaTorsorCoh.classification EtaTrace.result EtaTransfer.result
    (geometry EtaLocSys.subcanonical EtaLocSys.sheets EtaTorsor.classification) localLaw
end GeoVolumeTwo.EtaCyclicBoundary
