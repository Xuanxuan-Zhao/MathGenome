import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFrameCohomology
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLineSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open SchemeFoundations.LineBundleSpecs (restrictSection nonvanishing)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule restrictRing)
open Specs.GeoVolumeTwo.EtaLineSections
open SchemeFoundations.RepresentableProjectivePoints
open private chartCoordinates_pullback chartCoordinates_of_iso coefficient
  coefficient_injective coefficient_spec coefficient_mul coefficient_basicOpen
  coefficient_self exists_chart_hom chart_hom_ext
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFrameCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
variable {A B : CommRingCat.{u}} {X : Scheme.{u}}
open Polynomial

abbrev base (p : X ⟶ Spec B) (U : X.Opens) :=
  (Scheme.ΓSpecIso B).inv ≫ p.appLE ⊤ U le_top

private lemma topApp (f : X ⟶ Spec B) (h : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop := (Scheme.Hom.app_eq_appLE f (U := ⊤)).symm

private lemma basePoint {D : CommRingCat.{u}} (p : X ⟶ Spec B)
    {U : X.Opens} (f : Spec D ⟶ X) (h : ⊤ ≤ f ⁻¹ᵁ U)
    (c : B ⟶ D) (hc : f ≫ p = Spec.map c) :
    base p U ≫ f.appLE U ⊤ h = c ≫ (Scheme.ΓSpecIso D).inv := by
  unfold base
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, topApp, hc,
    Scheme.ΓSpecIso_inv_naturality]

private lemma chartPoint {D : CommRingCat.{u}} (C : StandardCharts (Spec A) 1)
    {φ : A ⟶ B} (T : BaseExtension (line A).hom φ) (i j : Fin 2) (hne : j ≠ i)
    {U : T.scheme.Opens} (hu : U = T.projection ⁻¹ᵁ C.opens i)
    (c : B ⟶ D) (d : D) :
    ∃ f : Spec D ⟶ T.scheme, ∃ h : ⊤ ≤ f ⁻¹ᵁ U,
      f ≫ T.structureMap = Spec.map c ∧
      f.appLE U ⊤ h (T.projection.appLE _ U hu.le (C.coord i j)) =
        (Scheme.ΓSpecIso D).inv d := by
  let r : Fin 2 → Γ(Spec D,⊤) := fun k => if k = i then 1 else (Scheme.ΓSpecIso D).inv d
  obtain ⟨a, ha, he, hx⟩ := exists_chart_hom C i (Spec.map c ≫ Spec.map φ) r (by simp [r])
  let f := T.cartesian.lift a (Spec.map c) he
  have hf : f ≫ T.projection = a := T.cartesian.lift_fst _ _ _
  have h : ⊤ ≤ f ⁻¹ᵁ U := by rw [hu, ← Scheme.Hom.comp_preimage, hf]; exact ha
  refine ⟨f, h, T.cartesian.lift_snd _ _ _, ?_⟩
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  generalize_proofs h'
  revert h'
  rw [hf]
  intro _
  simpa [r, hne] using hx j

private lemma chartExt {D : CommRingCat.{u}} (C : StandardCharts (Spec A) 1)
    {φ : A ⟶ B} (T : BaseExtension (line A).hom φ) (i j : Fin 2) (hne : j ≠ i)
    {U : T.scheme.Opens} (hu : U = T.projection ⁻¹ᵁ C.opens i)
    (f g : Spec D ⟶ T.scheme) (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U)
    (hb : f ≫ T.structureMap = g ≫ T.structureMap)
    (hx : f.appLE U ⊤ hf (T.projection.appLE _ U hu.le (C.coord i j)) =
      g.appLE U ⊤ hg (T.projection.appLE _ U hu.le (C.coord i j))) : f = g := by
  refine T.cartesian.hom_ext (chart_hom_ext C i (by rw [Scheme.Hom.comp_preimage, ← hu]; exact hf)
    (by rw [Scheme.Hom.comp_preimage, ← hu]; exact hg) ?_ ?_) hb
  · change (f ≫ T.projection) ≫ (line A).hom = (g ≫ T.projection) ≫ (line A).hom
    rw [Category.assoc, Category.assoc, T.cartesian.w, ← Category.assoc, hb, Category.assoc]
  intro k
  have : k = i ∨ k = j := by omega
  rcases this with rfl | rfl
  · rw [C.self, map_one, map_one]
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE] at hx
  exact hx

private lemma fromSpecApp {U : X.Opens} (ha : IsAffineOpen U) (h : ⊤ ≤ ha.fromSpec ⁻¹ᵁ U) :
    ha.fromSpec.appLE U ⊤ h = (Scheme.ΓSpecIso Γ(X,U)).inv := by
  unfold Scheme.Hom.appLE
  rw [ha.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  change _ ≫ _root_.CategoryTheory.Functor.map _ (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

private lemma fromSpecBase {U : X.Opens} (ha : IsAffineOpen U) (p : X ⟶ Spec B) :
    ha.fromSpec ≫ p = Spec.map (base p U) := by
  obtain ⟨c,hc⟩ := Spec.map_surjective (ha.fromSpec ≫ p)
  have e := basePoint p _ ha.fromSpec_preimage_self.ge c hc.symm
  rw [fromSpecApp, cancel_mono] at e
  rw [e,hc]

/-- The pulled coordinate represents the indeterminate over B. The inverse
is obtained by testing the chart on the universal polynomial point. -/
theorem chartPolynomial (C : StandardCharts (Spec A) 1)
    {φ : A ⟶ B} (T : BaseExtension (line A).hom φ) (i j : Fin 2) (hne : j ≠ i)
    {U : T.scheme.Opens} (hu : U = T.projection ⁻¹ᵁ C.opens i) (ha : IsAffineOpen U) :
    Function.Bijective (eval₂RingHom (base T.structureMap U).hom
      (T.projection.appLE _ U hu.le (C.coord i j))) := by
  let D := CommRingCat.of (Polynomial B)
  let c : B ⟶ D := CommRingCat.ofHom Polynomial.C
  let b := base T.structureMap U
  let x := T.projection.appLE _ U hu.le (C.coord i j)
  let ev : D ⟶ Γ(T.scheme,U) := CommRingCat.ofHom (eval₂RingHom b.hom x)
  have ec : c ≫ ev = b := CommRingCat.hom_ext (RingHom.ext fun a => eval₂_C _ _)
  have ex : ev Polynomial.X = x := eval₂_X _ _
  obtain ⟨f,hf,hb,hx⟩ := chartPoint C T i j hne hu c Polynomial.X
  let ρ := f.appLE U ⊤ hf ≫ (Scheme.ΓSpecIso D).hom
  have rb : b ≫ ρ = c := by
    unfold ρ b
    rw [← Category.assoc, basePoint _ _ _ c hb, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have rx : ρ x = Polynomial.X := by
    unfold ρ x
    rw [CommRingCat.comp_apply, hx, CommRingCat.hom_inv_apply]
  have left : Function.LeftInverse ρ ev := by
    have h : ρ.hom.comp ev.hom = RingHom.id (Polynomial B) := by
      apply Polynomial.ringHom_ext
      · intro a
        change (c ≫ ev ≫ ρ) a = c a
        rw [← Category.assoc, ec, rb]
      · change ρ (ev Polynomial.X) = Polynomial.X
        rw [ex, rx]
    exact fun a => DFunLike.congr_fun h a
  refine ⟨left.injective, ?_⟩
  let g := Spec.map ev ≫ f
  have hg : ⊤ ≤ g ⁻¹ᵁ U := by
    unfold g
    rw [Scheme.Hom.comp_preimage, eq_top_iff.mpr hf]
    exact le_rfl
  have app : g.appLE U ⊤ hg = ρ ≫ ev ≫ (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality]
    unfold ρ
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    unfold Scheme.Hom.appTop
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rfl
  have eq : g = ha.fromSpec := by
    apply chartExt C T i j hne hu g ha.fromSpec hg ha.fromSpec_preimage_self.ge
    · unfold g
      rw [Category.assoc, hb, ← Spec.map_comp, ec, fromSpecBase]
    rw [app, fromSpecApp, CommRingCat.comp_apply, CommRingCat.comp_apply]
    change (Scheme.ΓSpecIso _).inv (ev (ρ x)) = (Scheme.ΓSpecIso _).inv x
    rw [rx, ex]
  have right : ρ ≫ ev = 𝟙 _ := by
    rw [← cancel_mono (Scheme.ΓSpecIso _).inv, Category.assoc, ← app, Category.id_comp]
    clear app
    revert hg
    rw [eq]
    exact fromSpecApp ha
  exact fun a => ⟨ρ a, congrArg (fun m : Γ(T.scheme,U) ⟶ Γ(T.scheme,U) => m a) right⟩


section Laurent
variable {R S L K : Type*} [CommRing R] [CommRing S] [CommRing L] [CommRing K]

private lemma polyRegular (p q : Polynomial K) (h : p * Polynomial.X = q * Polynomial.X) :
    p = q := by
  ext i
  simpa using congrArg (fun w : Polynomial K => w.coeff (i+1)) h

private lemma common (f g : Polynomial K →+* L) (hf : Function.Injective f)
    (hc : ∀ a, f (C a) = g (C a)) (hu : f Polynomial.X * g Polynomial.X = 1)
    (p q : Polynomial K) (he : f p = g q) : ∃ a, p = C a ∧ q = C a := by
  induction q using Polynomial.recOnHorner generalizing p with
  | M0 => exact ⟨0, by rw [map_zero]; exact hf (he.trans (map_zero g |>.trans (map_zero f).symm)), (map_zero _).symm⟩
  | MC q a hq _ ih =>
    obtain ⟨b,hb,eq⟩ := ih (p - C a) (by rw [map_sub, hc, he, map_add, add_sub_cancel_right])
    exact ⟨b+a, by rw [map_add, ← hb, sub_add_cancel], by rw [eq,map_add]⟩
  | MX q _ ih =>
    obtain ⟨b,hb,eq⟩ := ih (p * Polynomial.X) (by
      rw [map_mul, he, map_mul, mul_assoc, mul_comm (g Polynomial.X), hu, mul_one])
    have h0 : b = 0 := by simpa using (congrArg (fun w : Polynomial K => w.coeff 0) hb).symm
    rw [h0,map_zero] at eq hb
    exact ⟨0, polyRegular _ _ (by rw [hb,map_zero,zero_mul]), by rw [eq,zero_mul,map_zero]⟩

/-- The two charts meet in the localization at x, and y is its inverse. -/
structure Charts (a : K →+* R) (b : K →+* S) (f : R →+* L) (g : S →+* L)
    (x : R) (y : S) : Prop where
  left : Function.Bijective (eval₂RingHom a x)
  right : Function.Bijective (eval₂RingHom b y)
  scalars : ∀ k, f (a k) = g (b k)
  inv : f x * g y = 1
  frac : ∀ z, ∃ n : ℕ, ∃ r, z * f x ^ n = f r
  inj : Function.Injective f

namespace Charts
variable {a : K →+* R} {b : K →+* S} {f : R →+* L} {g : S →+* L}
    {x : R} {y : S} (H : Charts a b f g x y)
include H

lemma constants (r : R) (s : S) (he : f r = g s) : ∃ k, a k = r ∧ b k = s := by
  obtain ⟨p,rfl⟩ := H.left.surjective r
  obtain ⟨q,rfl⟩ := H.right.surjective s
  obtain ⟨k,rfl,rfl⟩ := common (f.comp (eval₂RingHom a x)) (g.comp (eval₂RingHom b y))
    (H.inj.comp H.left.injective)
    (fun k => by simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]; exact H.scalars k)
    (by simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]; exact H.inv) p q he
  exact ⟨k, (eval₂_C _ _).symm, (eval₂_C _ _).symm⟩

lemma regular (r t : R) (he : r * x = t * x) : r = t := by
  apply H.inj
  have hh := congrArg f he
  rw [map_mul,map_mul] at hh
  simpa only [mul_assoc,H.inv,mul_one] using congrArg (· * g y) hh

/-- A section of the negative twist on both charts vanishes. -/
lemma negative (r : R) (s : S) (he : f r = g y * g s) : r = 0 ∧ s = 0 := by
  obtain ⟨k,hk,hk'⟩ := H.constants (r*x) s (by
    rw [map_mul,he,mul_comm (g y),mul_assoc,mul_comm (g y),H.inv,mul_one])
  obtain ⟨p,rfl⟩ := H.left.surjective r
  have hp : C k = p * Polynomial.X := H.left.injective (by
    rw [map_mul]; change (C k).eval₂ a x = _ * Polynomial.X.eval₂ a x
    rw [eval₂_X,eval₂_C]; exact hk)
  have h0 : k = 0 := by simpa using congrArg (fun w : Polynomial K => w.coeff 0) hp
  rw [h0,map_zero] at hk hk'
  exact ⟨H.regular _ _ (by rw [zero_mul,hk]),hk'.symm⟩

/-- Split a Laurent section into a polynomial and a strictly negative part. -/
lemma split (z : L) : ∃ r s, f r - g y * g s = z := by
  obtain ⟨n,r,hr⟩ := H.frac z
  induction n generalizing z r with
  | zero =>
    exact ⟨r,0,by simpa using hr.symm⟩
  | succ n ih =>
    obtain ⟨u,v,hu⟩ := ih (z * f x) r (by rw [mul_assoc,← pow_succ']; exact hr)
    obtain ⟨p,rfl⟩ := H.left.surjective u
    let t := eval₂RingHom a x p.divX
    have hp : eval₂RingHom a x p = t*x + a (p.coeff 0) := by
      simpa [t,eval₂RingHom] using (congrArg (eval₂RingHom a x) (divX_mul_X_add p)).symm
    rw [hp,map_add,map_mul,H.scalars] at hu
    refine ⟨t, y*v - b (p.coeff 0), ?_⟩
    rw [map_sub,map_mul]
    calc
      _ = (f t * f x + g (b (p.coeff 0)) - g y * g v) * g y +
          f t * (1 - f x * g y) := by ring
      _ = z := by rw [hu,mul_assoc,H.inv,mul_one,sub_self,mul_zero,add_zero]

end Charts
end Laurent

abbrev res {U V : X.Opens} (h : V ≤ U) := (X.presheaf.map (homOfLE h).op).hom

lemma res_base (p : X ⟶ Spec B) {U V : X.Opens} (h : V ≤ U) (k : B) :
    res h ((base p U).hom k) = (base p V).hom k := by
  exact congrArg (fun f : B ⟶ Γ(X,V) => f.hom k)
    (show base p U ≫ X.presheaf.map (homOfLE h).op = base p V by
      unfold base; rw [Category.assoc, Scheme.Hom.appLE_map])

abbrev patch (t : Tuple X 1) (i : Fin 2) := nonvanishing (t.sectionAt i)

private lemma ofPolynomial {t : Tuple X 1} (p : X ⟶ Spec B)
    (ha : IsAffineOpen (patch t 0))
    (hp : ∀ i j : Fin 2, j ≠ i →
      Function.Bijective (eval₂RingHom (base p (patch t i)).hom (coefficient t i j))) :
    Charts (base p (patch t 0)).hom (base p (patch t 1)).hom
      (res (inf_le_left : patch t 0 ⊓ patch t 1 ≤ _)) (res inf_le_right)
      (coefficient t 0 1) (coefficient t 1 0) := by
  let W := patch t 0 ⊓ patch t 1
  let x := coefficient t 0 1
  letI : Algebra Γ(X,patch t 0) Γ(X,W) := (res inf_le_left).toAlgebra
  let : IsLocalization.Away x Γ(X,W) :=
    ha.isLocalization_of_eq_basicOpen x (homOfLE inf_le_left) (coefficient_basicOpen t 0 1).symm
  refine ⟨hp 0 1 (by decide),hp 1 0 (by decide),fun k => by rw [res_base,res_base],
    ?_, IsLocalization.Away.surj x, ?_⟩
  · have h := coefficient_mul t 1 0 1 (W := W) inf_le_right inf_le_left
    rw [coefficient_self,show restrictRing (inf_le_right : W ≤ patch t 1) 1 = 1 from
      map_one (res _)] at h
    exact h
  intro r s he
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers x) Γ(X,W)).mp he
  let e := eval₂RingHom (base p (patch t 0)).hom x
  have eh : Function.Bijective e := hp 0 1 (by decide)
  obtain ⟨a,rfl⟩ := eh.surjective r
  obtain ⟨b,rfl⟩ := eh.surjective s
  have eq : a * Polynomial.X ^ n = b * Polynomial.X ^ n := eh.injective (by
    rw [map_mul,map_mul,map_pow,show e Polynomial.X = x from eval₂_X _ _,mul_comm,mul_comm (e b)]
    exact hn)
  clear hn
  apply congrArg e
  induction n with
  | zero => simpa using eq
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc] at eq
    exact ih (polyRegular _ _ eq)

theorem pulledCharts {q : Tuple (line A).left 1} {C : StandardCharts (Spec A) 1}
    (hq : HasChartCoordinates C q (𝟙 (line A))) {φ : A ⟶ B}
    (T : BaseExtension (line A).hom φ) (t : Tuple T.scheme 1)
    (ht : IsPulledBack T.projection q t) (ha : ∀ i, IsAffineOpen (patch t i)) :
    Charts (base T.structureMap (patch t 0)).hom (base T.structureMap (patch t 1)).hom
      (res (inf_le_left : patch t 0 ⊓ patch t 1 ≤ _)) (res inf_le_right)
      (coefficient t 0 1) (coefficient t 1 0) := by
  let g : Over.mk (T.projection ≫ (line A).hom) ⟶ line A := Over.homMk T.projection rfl
  have h := chartCoordinates_pullback q _ hq g
  rw [Category.comp_id] at h
  have hc : HasChartCoordinates C t g := by
    apply chartCoordinates_of_iso _ h
    exact ht
  apply ofPolynomial T.structureMap (ha 0)
  intro i j hij
  obtain ⟨hu,hc'⟩ := hc i
  have eq : coefficient t i j = T.projection.appLE _ _ hu.le (C.coord i j) :=
    coefficient_injective t i le_rfl ((coefficient_spec t i j).trans (hc' j))
  rw [eq]
  exact chartPolynomial C T i j hij hu (ha i)

section Matrix
variable {R S L K : Type*} [CommRing R] [CommRing S] [CommRing L] [CommRing K]
    {a : K →+* R} {b : K →+* S} {f : R →+* L} {g : S →+* L}
    {x : R} {y : S} {r s : ℕ}

def mat (M : Fin r → Fin s → R) : (Fin s → R) →ₗ[R] (Fin r → R) where
  toFun z i := ∑ j, M i j * z j
  map_add' u v := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c u := by ext; simp [Finset.mul_sum,mul_left_comm]

def vec (f : R →+* L) (z : Fin r → R) : Fin r → L := fun i => f (z i)

lemma mat_map (f : R →+* L) (M : Fin r → Fin s → R) (z : Fin s → R) :
    vec f (mat M z) = mat (fun i j => f (M i j)) (vec f z) := by
  ext i
  simp [vec,mat]

lemma mat_transition (M : Fin r → Fin s → R) (N : Fin r → Fin s → S)
    (h : ∀ i j, g (N i j) = g y * f (M i j)) (z : Fin s → S) :
    vec g (mat N z) = mat (fun i j => f (M i j)) (g y • vec g z) := by
  ext i
  simp [vec,mat,h,mul_left_comm,mul_assoc,Finset.mul_sum]

namespace Charts
variable (H : Charts a b f g x y)
include H

lemma clearDenom (z : Fin r → L) : ∃ n : ℕ, ∃ d : Fin r → R,
    f x ^ n • z = vec f d := by
  choose k w hw using fun i => H.frac (z i)
  let n := Finset.univ.sup k
  refine ⟨n,fun i => w i * x ^ (n - k i),?_⟩
  ext i
  have hi : k i ≤ n := Finset.le_sup (f := k) (Finset.mem_univ i)
  change f x ^ n * z i = f _
  rw [map_mul,map_pow,← hw,mul_assoc,← pow_add,Nat.add_sub_of_le hi,mul_comm]

lemma extendInj (M : Fin r → Fin s → R) (hi : Function.Injective (mat M)) :
    Function.Injective (mat (fun i j => f (M i j))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨n,d,hd⟩ := H.clearDenom z
  have hm : mat M d = 0 := by
    have e := mat_map f M d
    rw [← hd,map_smul,hz,smul_zero] at e
    exact funext fun i => H.inj ((congrFun e i).trans (map_zero f).symm)
  have he : d = 0 := hi (hm.trans (map_zero _).symm)
  have hu : g y ^ n * f x ^ n = 1 := by rw [← mul_pow,mul_comm,H.inv,one_pow]
  calc
    z = g y ^ n • f x ^ n • z := by rw [← mul_smul,hu,one_smul]
    _ = 0 := by rw [hd,he]; ext; simp [vec]

lemma uniqueRel (M : Fin r → Fin s → R) (N : Fin r → Fin s → S)
    (hi : Function.Injective (mat M)) (h : ∀ i j, g (N i j) = g y * f (M i j))
    (u : Fin s → R) (v : Fin s → S) (he : vec f (mat M u) = vec g (mat N v)) :
    u = 0 := by
  rw [mat_map, mat_transition M N h] at he
  have eq := H.extendInj M hi he
  exact funext fun i => (H.negative _ _ (congrFun eq i)).1

/-- Correct the two local lifts by relations until their coordinates agree. -/
lemma descend (M : Fin r → Fin s → R) (N : Fin r → Fin s → S)
    (h : ∀ i j, g (N i j) = g y * f (M i j))
    (u : Fin r → R) (v : Fin r → S)
    (he : ∃ w, mat (fun i j => f (M i j)) w = vec f u - vec g v) :
    ∃ (k : Fin r → K) (d : Fin s → R) (e : Fin s → S),
      vec a k = u - mat M d ∧ vec b k = v - mat N e := by
  obtain ⟨w,hw⟩ := he
  choose d e de using fun i => H.split (w i)
  have eq : vec f d - g y • vec g e = w := funext de
  rw [← eq,map_sub,← mat_map,← mat_transition M N h] at hw
  have ht (i) : f ((u - mat M d) i) = g ((v - mat N e) i) := by
    simp only [Pi.sub_apply,map_sub]
    have hh := congrFun hw i
    simp only [Pi.sub_apply,vec] at hh
    rw [sub_eq_iff_eq_add.mp hh]
    abel
  choose k hk hk' using fun i => H.constants _ _ (ht i)
  exact ⟨k,d,e,funext hk,funext hk'⟩

end Charts
end Matrix

open SchemeFoundations.SectionDenominators
open private affine_denominators from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private cover_of_generates from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

variable {r s : ℕ} {F : X.Modules}

def ev (v : Fin r → Γ(F,⊤)) (U : X.Opens) :
    (Fin r → Γ(X,U)) →ₗ[Γ(X,U)] Γ(F,U) where
  toFun z := ∑ i, z i • restrictModule le_top (v i)
  map_add' u w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum, mul_smul]

abbrev rs {U V : X.Opens} (F : X.Modules) (h : V ≤ U) :=
  F.presheaf.map (homOfLE h).op

lemma res_ev (v : Fin r → Γ(F,⊤)) {U V : X.Opens} (h : V ≤ U) (z : Fin r → Γ(X,U)) :
    rs F h (ev v U z) = ev v V (vec (res h) z) := by
  change rs F h (∑ i, z i • restrictModule le_top (v i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  refine (F.val.map_smul (homOfLE h).op (z i) (restrictModule le_top (v i))).trans ?_
  exact congrArg (fun a : Γ(F,V) => res h (z i) • a) (restrictModule_comp _ _ _)

lemma res_global (v : Fin r → Γ(F,⊤)) (p : X ⟶ Spec B) (U : X.Opens) (k : Fin r → B) :
    rs F (le_top : U ≤ ⊤) (∑ i, (base p ⊤).hom (k i) • v i) =
      ev v U (vec (base p U).hom k) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  refine (F.val.map_smul (homOfLE (le_top : U ≤ ⊤)).op _ _).trans ?_
  exact congrArg (fun c : Γ(X,U) => c • restrictModule le_top (v i)) (res_base p _ _)

/-- Clear denominators in the vector and then in its evaluation. -/
lemma overlapExact {U V : X.Opens} (p : X ⟶ Spec B)
    {x : Γ(X,U)} {y : Γ(X,V)}
    (H : Charts (base p U).hom (base p V).hom
      (res (inf_le_left : U ⊓ V ≤ U)) (res inf_le_right) x y)
    (ha : IsAffineOpen U) (hop : U ⊓ V = X.basicOpen x)
    (hF : F.IsQuasicoherent) (v : Fin r → Γ(F,⊤))
    (M : Fin r → Fin s → Γ(X,U))
    (hex : ∀ a, ev v U a = 0 ↔ ∃ b, mat M b = a)
    (z : Fin r → Γ(X,U ⊓ V)) (hz : ev v _ z = 0) :
    ∃ w, mat (fun i j => res (inf_le_left : U ⊓ V ≤ U) (M i j)) w = z := by
  let f := res (inf_le_left : U ⊓ V ≤ U)
  let g := res (inf_le_right : U ⊓ V ≤ V)
  obtain ⟨n,d,hd⟩ := H.clearDenom z
  have h0 : rs F (inf_le_left : U ⊓ V ≤ U) (ev v U d) = 0 := by
    rw [res_ev,← hd,map_smul,hz,smul_zero]
  obtain ⟨m,hm⟩ := (affine_denominators hF ha x hop inf_le_left).2 _ h0
  obtain ⟨w,hw⟩ := (hex (x^m • d)).mp (by rw [map_smul]; exact hm)
  have hh := mat_map f M w
  have hvec : vec f (x^m • d) = f x ^ m • vec f d := by ext; simp [vec]
  rw [hw,hvec,← hd,← mul_smul,← pow_add] at hh
  refine ⟨g y ^ (m+n) • vec f w, ?_⟩
  rw [map_smul,← hh,← mul_smul,← mul_pow,mul_comm (g y),H.inv,one_pow,one_smul]


lemma basisOfCharts (p : X ⟶ Spec B) (t : Tuple X 1)
    (H : Charts (base p (patch t 0)).hom (base p (patch t 1)).hom
      (res (inf_le_left : patch t 0 ⊓ patch t 1 ≤ _)) (res inf_le_right)
      (coefficient t 0 1) (coefficient t 1 0))
    (ha : IsAffineOpen (patch t 0))
    (hF : F.IsQuasicoherent) (v : Fin r → Γ(F,⊤))
    (M : Fin r → Fin s → Γ(X,patch t 0)) (N : Fin r → Fin s → Γ(X,patch t 1))
    (h : ∀ i j, res (inf_le_right : patch t 0 ⊓ patch t 1 ≤ _) (N i j) =
      res inf_le_right (coefficient t 1 0) * res inf_le_left (M i j))
    (hi : Function.Injective (mat M))
    (hu : Function.Surjective (ev v (patch t 0)))
    (hv : Function.Surjective (ev v (patch t 1)))
    (he : ∀ a, ev v (patch t 0) a = 0 ↔ ∃ b, mat M b = a)
    (he' : ∀ a, ev v (patch t 1) a = 0 ↔ ∃ b, mat N b = a) :
    basis p v := by
  let U := patch t 0
  let V := patch t 1
  let W := U ⊓ V
  let a := (base p U).hom
  let b := (base p V).hom
  let f := res (inf_le_left : W ≤ U)
  let g := res (inf_le_right : W ≤ V)
  let l := fun k : Fin r → B => ∑ i, (base p ⊤).hom (k i) • v i
  change Function.Bijective l
  constructor
  · intro k m hkm
    have eq (D : X.Opens) :
        ev v D (vec (base p D).hom (k-m)) = 0 := by
      have hv' : vec (base p D).hom (k-m) =
          vec (base p D).hom k - vec (base p D).hom m := by ext; simp [vec]
      rw [hv',map_sub,← res_global,← res_global,sub_eq_zero]
      exact congrArg (rs F (le_top : D ≤ ⊤)) hkm
    obtain ⟨u,hu'⟩ := (he _).mp (eq U)
    obtain ⟨w,hw⟩ := (he' _).mp (eq V)
    have hz := H.uniqueRel M N hi h u w (by
      rw [hu',hw]; exact funext fun i => H.scalars _)
    rw [hz,map_zero] at hu'
    ext i
    have hai : Function.Injective a := by
      intro c d e
      apply Polynomial.C_injective
      exact H.left.injective (by rw [coe_eval₂RingHom,eval₂_C,eval₂_C]; exact e)
    exact sub_eq_zero.mp (hai ((congrFun hu'.symm i).trans (map_zero a).symm))
  intro w
  obtain ⟨u,hu'⟩ := hu (rs F le_top w)
  obtain ⟨z,hz⟩ := hv (rs F le_top w)
  have hh : ev v W (vec f u - vec g z) = 0 := by
    unfold f g
    rw [map_sub,← res_ev,← res_ev,hu',hz,sub_eq_zero]
    exact (restrictModule_comp _ _ _).trans (restrictModule_comp _ _ _).symm
  obtain ⟨k,d,e,hk,heq⟩ := H.descend M N h u z
    (overlapExact p H ha (coefficient_basicOpen t 0 1).symm hF v M he _ hh)
  refine ⟨k,?_⟩
  let D : TopCat.Sheaf Ab (X : TopCat.{u}) := ⟨F.presheaf,F.isSheaf⟩
  apply D.eq_of_locally_eq' (patch t) ⊤ (fun _ => homOfLE le_top) (cover_of_generates t).ge
  intro i
  change rs F (le_top : patch t i ≤ ⊤) (l k) = rs F le_top w
  unfold l
  rw [res_global]
  fin_cases i
  · change ev v U (vec a k) = _
    rw [hk,map_sub,hu',(he _).mpr ⟨d,rfl⟩,sub_zero]
    rfl
  · change ev v V (vec b k) = _
    rw [heq,map_sub,hz,(he' _).mpr ⟨e,rfl⟩,sub_zero]
    rfl


def entry (p : X ⟶ Spec B) (t : Tuple X 1) (M : Fin r → Fin s → Fin 2 → B)
    (i : Fin 2) (j : Fin r) (l : Fin s) :=
  ∑ k, (base p (patch t i)).hom (M j l k) * coefficient t i k

lemma transition (p : X ⟶ Spec B) (t : Tuple X 1) (M : Fin r → Fin s → Fin 2 → B)
    (j : Fin r) (l : Fin s) :
    res (inf_le_right : patch t 0 ⊓ patch t 1 ≤ _) (entry p t M 1 j l) =
      res inf_le_right (coefficient t 1 0) * res inf_le_left (entry p t M 0 j l) := by
  simp only [entry,map_sum,map_mul,res_base,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm, mul_comm (res inf_le_right _)]
  exact congrArg ((base p _).hom (M j l k) * ·)
    (coefficient_mul t 1 0 k inf_le_right inf_le_left).symm

lemma overlapSum (p : X ⟶ Spec B) (t : Tuple X 1)
    (H : Charts (base p (patch t 0)).hom (base p (patch t 1)).hom
      (res (inf_le_left : patch t 0 ⊓ patch t 1 ≤ _)) (res inf_le_right)
      (coefficient t 0 1) (coefficient t 1 0))
    (ha : IsAffineOpen (patch t 0)) (hF : F.IsQuasicoherent)
    (v : Fin r → Γ(F,⊤)) (hu : Function.Surjective (ev v (patch t 0)))
    (w : Γ(F,patch t 0 ⊓ patch t 1)) :
    ∃ (u : Γ(F,patch t 0)) (z : Γ(F,patch t 1)),
      rs F inf_le_left u + rs F inf_le_right z = w := by
  let W := patch t 0 ⊓ patch t 1
  let f := res (inf_le_left : W ≤ patch t 0)
  let g := res (inf_le_right : W ≤ patch t 1)
  let x := coefficient t 0 1
  let y := coefficient t 1 0
  obtain ⟨n,d,hd⟩ := (affine_denominators hF ha x
    (coefficient_basicOpen t 0 1).symm inf_le_left).1 w
  obtain ⟨u,rfl⟩ := hu d
  change rs F inf_le_left (ev v _ u) = f x ^ n • w at hd
  rw [res_ev] at hd
  let l := g y ^ n • vec f u
  have hl : ev v W l = w := by
    unfold l f
    rw [map_smul,hd,← mul_smul,← mul_pow,mul_comm (g y),H.inv,one_pow,one_smul]
  choose m k hk using fun i => H.split (l i)
  refine ⟨ev v _ m,ev v _ (-(y • k)),?_⟩
  rw [res_ev,res_ev,← map_add,← hl]
  apply congrArg
  ext i
  simpa [vec, sub_eq_add_neg,y] using hk i

open Specs.SchemeFoundations.AffineCoverCohomology
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open HomologicalComplex
open SchemeFoundations.ProperPerfectCohomologyModel
open private sheafCech_d_apply from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

abbrev pair (D : Bool → X.Opens) (b : ULift.{u} Bool) := D b.down

private lemma comp_rs {U V W : X.Opens} (h : W ≤ V) (k : V ≤ U) (x : Γ(F,U)) :
    rs F h (rs F k x) = rs F (h.trans k) x := restrictModule_comp h k x

-- General two-open version of the ordered Čech calculation in
-- MathGenome PointBlowupColengthDescent, for an arbitrary coefficient.
private theorem twoChart_indices (e : Fin 2 ↪o ULift.{u} Bool) :
    (e 0).down = false ∧ (e 1).down = true := by
  have h : (e 0).down < (e 1).down := e.strictMono (by decide)
  cases h0 : (e 0).down <;> cases h1 : (e 1).down <;> simp_all
  exact (by decide : ¬ true < false) h

private theorem twoChart_tupleOpen (D : Bool → X.Opens) (e : Fin 2 ↪o ULift.{u} Bool) :
    tupleOpen (pair D) e = (D false ⊓ D true) := by
  rcases twoChart_indices e with ⟨h0, h1⟩
  unfold tupleOpen
  apply le_antisymm
  · apply le_inf
    · simpa only [pair, h0] using iInf_le (fun j => pair D (e j)) 0
    · simpa only [pair, h1] using iInf_le (fun j => pair D (e j)) 1
  · apply le_iInf
    intro j
    fin_cases j
    · change (D false ⊓ D true) ≤ D (e 0).down
      rw [h0]
      exact inf_le_left
    · change (D false ⊓ D true) ≤ D (e 1).down
      rw [h1]
      exact inf_le_right

private theorem degreeOne_surjective (p : X ⟶ Spec B) (D : Bool → X.Opens)
    (hadd : ∀ w : Γ(F, D false ⊓ D true), ∃ (x : Γ(F,D false)) (y : Γ(F,D true)),
      rs F inf_le_left x + rs F inf_le_right y = w) :
    Function.Surjective ((cechNat p (pair D) F).d 0 1) := by
  let U := pair D
  let e : Fin 2 ↪o ULift.{u} Bool :=
    OrderEmbedding.ofStrictMono (fun i => ⟨i == 1⟩) (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all)
  have he (f : Fin 2 ↪o ULift.{u} Bool) : f = e := by
    ext i
    have h := twoChart_indices f
    have h' := twoChart_indices e
    fin_cases i
    · exact h.1.trans h'.1.symm
    · exact h.2.trans h'.2.symm
  intro w
  let w' : Γ(F, (D false ⊓ D true)) := rs F (twoChart_tupleOpen D e).ge (w e)
  obtain ⟨x, y, hxy⟩ := hadd w'
  let r (b : Bool) : Γ(F, D b) := Bool.rec (-x) y b
  let vertexLE (f : Fin 1 ↪o ULift.{u} Bool) :
      tupleOpen U f ≤ D (f 0).down := iInf_le (fun i => U (f i)) 0
  let v (f : Fin 1 ↪o ULift.{u} Bool) : Γ(F, tupleOpen U f) :=
    rs F (vertexLE f) (r (f 0).down)
  refine ⟨v, ?_⟩
  change (SheafCech (X := Over.mk p) U F).d 0 (0 + 1) v = w
  refine (sheafCech_d_apply (X := Over.mk p) U F 0 v).trans ?_
  funext f
  rw [he f]
  have hh := twoChart_tupleOpen D e
  have hrefl (V : X.Opens) (x : Γ(F,V)) : rs F (le_refl V) x = x :=
    congrArg (fun f : Γ(F,V) ⟶ Γ(F,V) => f x) (F.presheaf.map_id _)
  have hinj : Function.Injective (rs F hh.ge) := by
    intro l r hlr
    have hlr' := congrArg (rs F hh.le) hlr
    rwa [comp_rs, comp_rs, hrefl, hrefl] at hlr'
  apply hinj
  let face := LinearAlgebraicGroups.Specs.OrderedCechInjectiveRows.face e
  let faceLE (i : Fin 2) : tupleOpen U e ≤ tupleOpen U (face i) :=
    LinearAlgebraicGroups.Specs.OrderedCechInjectiveRows.tupleOpen_le_face U e i
  let summand (i : Fin 2) : Γ(F, tupleOpen U e) :=
    (-1 : ℤ) ^ (i : ℕ) • rs F (faceLE i) (v (face i))
  change rs F hh.ge (∑ i, summand i) = w'
  rw [Fin.sum_univ_two]
  have hres (i : Fin 2) :
      rs F hh.ge (rs F (faceLE i) (v (face i))) =
        rs F ((hh.ge.trans (faceLE i)).trans (vertexLE (face i))) (r ((face i) 0).down) :=
    (comp_rs hh.ge (faceLE i) (v (face i))).trans
      (comp_rs _ (vertexLE (face i)) _)
  have hsum₀ : rs F hh.ge (summand 0) = rs F inf_le_right y := by
    change rs F hh.ge ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • rs F (faceLE 0) (v (face 0))) = _
    rw [Fin.val_zero, pow_zero, one_zsmul, hres 0]
    rfl
  have hsum₁ : rs F hh.ge (summand 1) = rs F inf_le_left x := by
    change rs F hh.ge ((-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • rs F (faceLE 1) (v (face 1))) = _
    rw [show ((1 : Fin 2) : ℕ) = 1 from rfl, pow_one, neg_one_zsmul, map_neg, hres 1]
    change -(rs F inf_le_left (-x)) = _
    rw [map_neg, neg_neg]
  rw [map_add, hsum₀, hsum₁, add_comm]
  exact hxy


private lemma transportEpi {R : CommRingCat.{u}}
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (e : K ≅ L)
    [Epi (K.d 0 1)] : Epi (L.d 0 1) := by
  have h : Epi (e.hom.f 0 ≫ L.d 0 1) := by rw [e.hom.comm]; infer_instance
  exact epi_of_epi (e.hom.f 0) _

private lemma epiExtend {R : CommRingCat.{u}} (K : CochainComplex (ModuleCat.{u} R) ℕ) :
    Epi ((K.extend intEmbedding).d 0 1) ↔ Epi (K.d 0 1) := by
  rw [extend_d_eq K intEmbedding (i := 0) (j := 1) (by simp [intEmbedding]) (by simp [intEmbedding])]
  simp

open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)

/-- The two-open differential stays surjective under extension of scalars.
The Čech comparison identifies the result with actual first cohomology. -/
lemma baseHOne (p : X ⟶ Spec B) [IsSeparated p]
    (D : Bool → X.Opens) (hc : iSup (pair D) = ⊤) (ha : ∀ b, IsAffineOpen (pair D b))
    (hF : F.IsQuasicoherent)
    (hadd : ∀ w : Γ(F, D false ⊓ D true), ∃ (x : Γ(F,D false)) (y : Γ(F,D true)),
      rs F inf_le_left x + rs F inf_le_right y = w)
    {R : CommRingCat.{u}} {ψ : B ⟶ R} (S : BaseExtension p ψ) :
    IsZero ((baseCohomologyValue S.structureMap ⊤ 1).obj (S.coefficient F)) := by
  have hs : IsSeparated S.structureMap :=
    MorphismProperty.of_isPullback (P := @IsSeparated) S.cartesian inferInstance
  have hp := affine_projection S
  have hq := base_coefficient_quasicoherent S F hF _ hc ha
  obtain ⟨e,_,_⟩ := SchemeFoundations.AffineCoverCohomology.separatedCoverComparison
    S.structureMap (S.cover (pair D)) (S.projection.iSup_preimage_eq_top hc)
    (fun j => (ha j).preimage S.projection)
  let K := cechNat p (pair D) F
  let L := cechNat S.structureMap (S.cover (pair D)) (S.coefficient F)
  have hk : Epi ((K.extend intEmbedding).d 0 1) := (epiExtend (R := B) K).mpr
    ((ModuleCat.epi_iff_surjective _).mpr (degreeOne_surjective p D hadd))
  have hm : Epi (((extendComplex ψ).obj (K.extend intEmbedding)).d 0 1) := by
    change Epi ((extension ψ).map _)
    infer_instance
  obtain ⟨c,_⟩ := exists_cech_base_tensor p S F (pair D)
    (SchemeFoundations.AffineCoverCohomology.affineIntersections p _ ha)
  have hl : Epi (L.d 0 1) := (epiExtend (R := R) L).mp (transportEpi (R := R) c)
  have hz : IsZero (L.X 2) :=
    isZero_sheafCech_X_of_card_le (X := Over.mk S.structureMap) (S.cover (pair D))
      (S.coefficient F) 2 (by simp)
  have he : L.ExactAt 1 := by
    rw [L.exactAt_iff' 0 1 2 (ComplexShape.prev_eq' (ComplexShape.up ℕ) (by rfl : 0 + 1 = 1))
      (ComplexShape.next_eq' (ComplexShape.up ℕ) (by rfl : 1 + 1 = 2))]
    exact ((L.sc' 0 1 2).exact_iff_epi (hz.eq_zero_of_tgt _)).mpr hl
  exact he.isZero_homology.of_iso (e _ hq 1)


open Specs.SchemeFoundations.CoherentBaseChange

/-- Compare a further base change of F with a specified base change of G
through the given quotient identification and the cartesian squares. -/
lemma factorHOne {p : X ⟶ Spec A} {φ : A ⟶ B}
    (T : BaseExtension p φ) (G : X.Modules) {F : T.scheme.Modules} (e : T.coefficient G ≅ F)
    {R : CommRingCat.{u}} (ψ : B ⟶ R) {χ : A ⟶ R} (h : φ ≫ ψ = χ)
    (S : BaseExtension p χ)
    (hz : ∀ D : BaseExtension T.structureMap ψ,
      IsZero ((baseCohomologyValue D.structureMap ⊤ 1).obj (D.coefficient F))) :
    IsZero ((baseCohomologyValue S.structureMap ⊤ 1).obj (S.coefficient G)) := by
  have sq : IsPullback S.projection S.structureMap p (Spec.map ψ ≫ Spec.map φ) := by
    rw [← Spec.map_comp,h]
    exact S.cartesian
  let D : BaseExtension T.structureMap ψ :=
    ⟨S.scheme, _, S.structureMap, sq.of_right' T.cartesian⟩
  have he : D.projection ≫ T.projection = S.projection := T.cartesian.lift_fst _ _ _
  let i : D.coefficient (T.coefficient G) ≅ S.coefficient G :=
    (Scheme.Modules.pullbackComp D.projection T.projection).app G ≪≫
      eqToIso (congrArg (fun f : S.scheme ⟶ X => (Scheme.Modules.pullback f).obj G) he)
  exact (hz D).of_iso ((baseCohomologyValue S.structureMap ⊤ 1).mapIso
    (i.symm ≪≫ (Scheme.Modules.pullback D.projection).mapIso e))

lemma specialOfSum [IsLocalRing A] [IsLocalRing B]
    {φ : A ⟶ B} (hs : Function.Surjective φ.hom)
    (T : BaseExtension (line A).hom φ) (G : (line A).left.Modules)
    {F : T.scheme.Modules} (e : T.coefficient G ≅ F)
    (t : Tuple T.scheme 1) (ha : ∀ i, IsAffineOpen (patch t i))
    (hF : F.IsQuasicoherent)
    (hadd : ∀ w : Γ(F,patch t 0 ⊓ patch t 1),
      ∃ (x : Γ(F,patch t 0)) (y : Γ(F,patch t 1)),
      rs F inf_le_left x + rs F inf_le_right y = w) : special G := by
  let s : PrimeSpectrum A := ⟨IsLocalRing.maximalIdeal A,inferInstance⟩
  let χ := algebraMap A s.asIdeal.ResidueField
  have hk : RingHom.ker φ.hom ≤ RingHom.ker χ := by
    rw [show RingHom.ker χ = s.asIdeal from Ideal.ker_algebraMap_residueField _]
    apply IsLocalRing.le_maximalIdeal
    intro he
    have h1 : φ.hom 1 = 0 := RingHom.mem_ker.mp (by rw [he]; exact Submodule.mem_top)
    exact one_ne_zero ((map_one φ.hom).symm.trans h1)
  let ψ := CommRingCat.ofHom (φ.hom.liftOfSurjective hs ⟨χ,hk⟩)
  have he : φ ≫ ψ = CommRingCat.ofHom χ :=
    CommRingCat.hom_ext (RingHom.liftOfSurjective_comp _ hs ⟨χ,hk⟩)
  apply factorHOne T G e ψ he (residueExtension (line A).hom s)
  have hp : IsProper (line A).hom := SchemeFoundations.ProperProjectiveSpace.isProper (Spec A) 1
  have hsep : IsSeparated T.structureMap :=
    MorphismProperty.of_isPullback (P := @IsSeparated) T.cartesian inferInstance
  let D : Bool → T.scheme.Opens := fun b => patch t (if b then 1 else 0)
  have hc : iSup (pair D) = ⊤ := by
    apply top_unique
    rw [← show iSup (patch t) = ⊤ from cover_of_generates t]
    apply iSup_le
    intro i
    fin_cases i
    · exact le_iSup (pair D) ⟨false⟩
    · exact le_iSup (pair D) ⟨true⟩
  exact fun S => baseHOne T.structureMap D hc (fun b => ha _) hF hadd S

/-- The quotient frame is a basis and the lifted bundle has vanishing
first cohomology on its closed fibre (ETA-A09). -/
theorem frame : Specs.GeoVolumeTwo.EtaFrameCohomology.frame.{u} := by
  intro A B _ _ _ _ φ hs _ q hq T t ht G hg F e r s v M hm
  obtain ⟨C,_,hc⟩ := hq
  have ha : ∀ i, IsAffineOpen (patch t i) := fun i => (hm i).1
  have H := pulledCharts hc T t ht ha
  have hG := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent G hg
  have hF : F.IsQuasicoherent := (SheafOfModules.isQuasicoherent T.scheme.ringCatSheaf).prop_of_iso e
    (SchemeFoundations.RelativeProj.isQuasicoherent_pullback T.projection G hG)
  have exactChart (i : Fin 2) :
      Function.Injective (mat (entry T.structureMap t M i)) ∧
      Function.Surjective (ev v (patch t i)) ∧
      ∀ a, ev v (patch t i) a = 0 ↔ ∃ b, mat (entry T.structureMap t M i) b = a := by
    obtain ⟨_,_,z,hz,rest⟩ := hm i
    have eq : z = coefficient t i := by
      funext k
      exact coefficient_injective t i le_rfl ((hz k).trans (coefficient_spec t i k).symm)
    subst z
    obtain ⟨⟨d,hd⟩,h1,h2⟩ := rest
    exact ⟨Function.LeftInverse.injective (g := d) hd,h1,h2⟩
  obtain ⟨hi,hu,he⟩ := exactChart 0
  obtain ⟨_,hv,he'⟩ := exactChart 1
  exact ⟨basisOfCharts T.structureMap t H (ha 0) hF v _ _ (transition _ t M) hi hu hv he he',
    specialOfSum hs T G e t ha hF (overlapSum T.structureMap t H (ha 0) hF v hu)⟩

end GeoVolumeTwo.EtaFrameCohomology
