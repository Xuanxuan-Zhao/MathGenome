import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EllipticPoles
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ShortCubicOrders
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo.Elliptic
open Specs.GeoVolumeTwo.LineMaps
open Specs.GeoVolumeTwo.EllipticPoles (powerSection res)
open SchemeFoundations.LineBundleSpecs (tensorPower sectionMap Generates IsLineBundle nonvanishing)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple HasChartCoordinates)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

universe u
noncomputable section
namespace GeoVolumeTwo.ShortCubicOrders
set_option backward.isDefEq.respectTransparency false
variable {B X : Scheme.{u}} {U V W : X.Opens}

private abbrev rr (h : W ≤ V) : Γ(X,V) →+* Γ(X,W) :=
  (X.presheaf.map (homOfLE h).op).hom

private lemma twice (i : W ≤ U) (j : U ≤ V) (a : Γ(X,V)) :
    rr i (rr j a) = rr (i.trans j) a :=
  (X.presheaf.map_comp_apply (homOfLE j).op (homOfLE i).op a).symm

private lemma retract (p : X ⟶ B) (o : B ⟶ X) (ho : o ≫ p = 𝟙 _)
    (hw : ⊤ ≤ o ⁻¹ᵁ W) (r : Γ(B,⊤)) :
    o.appLE W ⊤ hw (p.appLE ⊤ W le_top r) = r := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  have aux (g : B ⟶ B) (hg : g = 𝟙 B) (a : ⊤ ≤ g ⁻¹ᵁ ⊤) :
      g.appLE ⊤ ⊤ a = 𝟙 _ := by
    subst g
    exact (Scheme.Hom.appLE_eq_app (𝟙 B) (U := ⊤)).trans (Scheme.Hom.id_app ⊤)
  rw [aux _ ho]
  rfl

private lemma originRes (o : B ⟶ X) (hw : ⊤ ≤ o ⁻¹ᵁ W) (hv : ⊤ ≤ o ⁻¹ᵁ V)
    (i : W ≤ V) (r : Γ(X,V)) :
    (o.appLE W ⊤ hw).hom (rr i r) = o.appLE V ⊤ hv r := by
  change o.appLE W ⊤ hw (X.presheaf.map (homOfLE i).op r) = _
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma compat (p : X ⟶ B) (i : W ≤ U) (j : W ≤ V) :
    (rr i).comp (p.appLE ⊤ U le_top).hom = (rr j).comp (p.appLE ⊤ V le_top).hom := by
  ext r
  change X.presheaf.map (homOfLE i).op (p.appLE ⊤ U le_top r) =
    X.presheaf.map (homOfLE j).op (p.appLE ⊤ V le_top r)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.appLE_map]

private lemma restrictCoeff {M : X.Modules} {t : Γ(M,⊤)} {e : Γ(M,V)}
    {a : Γ(X,V)} (h : res V t = a • e) (i : W ≤ V) :
    res W t = rr i a • M.presheaf.map (homOfLE i).op e := by
  have eq := congrArg (M.presheaf.map (homOfLE i).op) h
  rw [M.map_smul] at eq
  exact (M.presheaf.map_comp_apply (homOfLE (show V ≤ ⊤ from le_top)).op
    (homOfLE i).op t).trans eq

private lemma ratio {M : X.Modules} {t s : Γ(M,⊤)} {e : Γ(M,V)}
    (he : IsIso (sectionMap e)) {a b : Γ(X,V)} (ha : res V t = a • e)
    (hb : res V s = b • e) {c : Γ(X,U)} (hc : res U t = c • res U s)
    (i : W ≤ U) (j : W ≤ V) :
    rr i c * rr j b = rr j a := by
  apply ((isIso_sectionMap_iff _).mp he W j).1
  change (rr i c * rr j b) • M.presheaf.map (homOfLE j).op e =
    rr j a • M.presheaf.map (homOfLE j).op e
  rw [mul_smul, ← restrictCoeff hb j, ← restrictCoeff ha j]
  exact (congrArg (fun v => rr i c • v)
    (M.presheaf.map_comp_apply (homOfLE (show U ≤ ⊤ from le_top)).op
      (homOfLE i).op s)).trans (restrictCoeff hc i).symm

private lemma chartEq {Y : Scheme.{u}} (p : X ⟶ Y) {A : Y.Opens} (c : Γ(Y,A))
    {M : X.Modules} {t s : Γ(M,⊤)} (h : U = p ⁻¹ᵁ A)
    (hc : res U t = p.appLE A U h.le c • res U s) :
    res (p ⁻¹ᵁ A) t = p.app A c • res (p ⁻¹ᵁ A) s := by
  subst U
  rwa [Scheme.Hom.appLE_eq_app] at hc

private lemma basicUnit (a : Γ(X,V)) (h : W ≤ X.basicOpen a) (i : W ≤ V) :
    IsUnit (rr i a) := by
  rw [← twice h (X.basicOpen_le a)]
  exact (RingedSpace.isUnit_res_basicOpen X.toRingedSpace a).map (rr h)

private lemma localInj (A : X.affineOpens) (a : Γ(X,A.1))
    (ha : a ∈ nonZeroDivisors Γ(X,A.1)) :
    Function.Injective (rr (X.basicOpen_le a)) := by
  have := A.2.isLocalization_basicOpen a
  exact IsLocalization.injective (Γ(X,X.basicOpen a)) (Submonoid.powers_le.mpr ha)

private lemma algebra {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (o : S →+* R) (g : S →+* T) (d a b : S)
    (hd : o d = 0) (ha : o a = 1) (hb : o b = 1)
    (ub : IsUnit b) (ud : IsUnit (g d)) (x t : T) (j k : Fin 3)
    (hjk : (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1))
    (hx : x * g (![a*d,b,d^3] j) = g (a*d))
    (ht : t * g (![a*d,b,d^3] j) = g (![a*d,b,d^3] k)) :
    ∃ D₀ A₀ B₀ : S, o D₀ = 0 ∧ o A₀ = 1 ∧ o B₀ = 1 ∧ IsUnit (g D₀) ∧
      (j = 1 → x = g A₀ * g D₀ ∧ t = g B₀ * (g D₀)^3) ∧
      (j = 2 → x * (g D₀)^2 = g A₀ ∧ t * (g D₀)^3 = g B₀) := by
  rcases hjk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change x * g b = g (a*d) at hx
    change t * g b = g (d^3) at ht
    obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp ub
    have oc := congrArg o hc
    rw [map_mul,hb,one_mul,map_one] at oc
    refine ⟨d,a*c,c,hd,by rw [map_mul,ha,oc,one_mul],oc,ud,fun _ => ⟨?_,?_⟩,by simp⟩
    · rw [← map_mul, mul_right_comm a c d, map_mul _ (a*d), ← hx, mul_assoc,
        ← map_mul,hc,map_one,mul_one]
    · rw [mul_comm, ← map_pow, ← ht, mul_assoc, ← map_mul,hc,map_one,mul_one]
  · change x * g (d^3) = g (a*d) at hx
    change t * g (d^3) = g b at ht
    refine ⟨d,a,b,hd,ha,hb,ud,by simp,fun _ => ⟨ud.mul_left_inj.mp ?_,?_⟩⟩
    · rw [mul_assoc, ← pow_succ, ← map_pow, hx, map_mul]
    · rwa [← map_pow]


/-- Schematic density tested on affine opens with regular local equations. -/
private lemma dense (i : U ≤ W)
    (patch : ∀ x ∈ W, ∃ A : X.affineOpens, A.1 ≤ W ∧ x ∈ A.1 ∧
      ∃ a : Γ(X,A.1), a ∈ nonZeroDivisors Γ(X,A.1) ∧ X.basicOpen a ≤ U) :
    Function.Injective (rr i) := by
  intro r s h
  refine X.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨A,j,hx',a,ha,k⟩ := patch x hx
  refine ⟨A.1,j,hx',localInj A a ha ?_⟩
  change rr (X.basicOpen_le a) (rr j r) = rr (X.basicOpen_le a) (rr j s)
  have eq := congrArg (rr k) h
  rw [twice,twice] at eq ⊢
  exact eq

private lemma tripleMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (a b d : R) (j : Fin 3) :
    ![f a * f d,f b,f d ^ 3] j = f (![a*d,b,d^3] j) := by
  fin_cases j <;> simp

set_option maxHeartbeats 800000 in
private lemma compareOnOpen (p : X ⟶ B) (o : B ⟶ X) (ho : o ≫ p = 𝟙 _)
    {M : X.Modules} (v : Fin 3 → Γ(M,⊤))
    (C : StandardCharts B 2) (i : Over.mk p ⟶ projectiveSpace B 2)
    (h : IsLineBundle M)
    (gen : Generates M (fun j : ULift.{u} (Fin 3) => v j.down))
    (hi : HasChartCoordinates C (T := Over.mk p) (⟨⟨_,h⟩,v,gen⟩ : Tuple X 2) i)
    (e : Γ(M,V)) (he : IsIso (sectionMap e)) (hv : ⊤ ≤ o ⁻¹ᵁ V)
    (d a b : Γ(X,V)) (hd : o.appLE V ⊤ hv d = 0)
    (ha : o.appLE V ⊤ hv a = 1) (hb : o.appLE V ⊤ hv b = 1)
    (hc : ∀ l, res V (v l) = ![a*d,b,d^3] l • e)
    (hy : X.basicOpen b ≤ nonvanishing (v 1))
    (hz : W ≤ nonvanishing (v 2)) (wd : W ≤ X.basicOpen d)
    (wb : W ≤ X.basicOpen b) (hinj : Function.Injective (rr wb)) :
    ∀ j k : Fin 3, (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) →
    let U := i.left ⁻¹ᵁ C.opens j
    let fj := (p.appLE ⊤ U le_top).hom
    let xj := i.left.app (C.opens j) (C.coord j 0)
    let tj := i.left.app (C.opens j) (C.coord j k)
    ∃ (S T : Type u) (_ : CommRing S) (_ : CommRing T)
      (f : Γ(B,⊤) →+* S) (o : S →+* Γ(B,⊤)) (g : S →+* T) (ρ : Γ(X,U) →+* T),
      (∀ r, o (f r) = r) ∧ Function.Injective g ∧ ρ.comp fj = g.comp f ∧
      ∃ D₀ A₀ B₀ : S, o D₀ = 0 ∧ o A₀ = 1 ∧ o B₀ = 1 ∧ IsUnit (g D₀) ∧
        (j = 1 → ρ xj = g A₀ * g D₀ ∧ ρ tj = g B₀ * (g D₀)^3) ∧
        (j = 2 → ρ xj * (g D₀)^2 = g A₀ ∧ ρ tj * (g D₀)^3 = g B₀) := by
  intro j k hjk U fj xj tj
  obtain ⟨eq,coords⟩ := hi j
  have wu : W ≤ U := by
    refine le_trans ?_ eq.le
    change W ≤ nonvanishing (v j)
    rcases hjk with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact wb.trans hy
    · exact hz
  have ob : ⊤ ≤ o ⁻¹ᵁ X.basicOpen b := by
    have hw := Scheme.basicOpen_appLE o ⊤ V hv b
    rw [hb,Scheme.basicOpen_one,top_inf_eq] at hw
    exact hw.le
  let bv := X.basicOpen_le b
  refine ⟨Γ(X,X.basicOpen b),Γ(X,W),inferInstance,inferInstance,
    (p.appLE ⊤ _ le_top).hom,(o.appLE _ ⊤ ob).hom,rr wb,rr wu,
    retract p o ho ob,hinj,compat p wu wb,?_⟩
  have rat (l : Fin 3) :
      rr wu (i.left.app (C.opens j) (C.coord j l)) *
        rr wb (![rr bv a * rr bv d,rr bv b,rr bv d ^ 3] j) =
        rr wb (![rr bv a * rr bv d,rr bv b,rr bv d ^ 3] l) := by
    rw [tripleMap, tripleMap, twice, twice]
    exact ratio he (hc l) (hc j)
      (chartEq i.left (C.coord j l) (t := v l) (s := v j) eq (coords l)) wu (wb.trans bv)
  refine algebra _ _ (rr bv d) (rr bv a) (rr bv b)
    ((originRes o ob hv bv d).trans hd) ((originRes o ob hv bv a).trans ha)
    ((originRes o ob hv bv b).trans hb) (basicUnit b le_rfl bv) ?_ _ _ j k hjk
    (rat 0) (rat k)
  rw [twice]
  exact basicUnit d wd _

open EllipticPoles (poleFrame powerFrame resPower coeffOpen basicOfFactor)
open private nonvanishing_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

private lemma powerOpen {L : X.Modules} (z : Γ(L,⊤)) :
    nonvanishing z ≤ nonvanishing (powerSection z 3) := by
  have hv : IsIso (sectionMap (res (nonvanishing z) (powerSection z 3))) := by
    rw [resPower]
    exact powerFrame _ (nonvanishing_frame z) _
  exact le_sSup ⟨le_top, hv⟩

/-- Restriction to the Z-chart is injective on sections over any open.
On a pole frame it suffices to restrict further to the principal open
of a regular generator of the Cartier ideal. -/
private lemma puncture (D : EffectiveCartier X) (s : RegularSection X) (hs : Defines s D)
    (A : X.Opens) :
    Function.Injective (rr (show A ⊓ nonvanishing (powerSection (asSection _ s.eval) 3) ≤ A
      from inf_le_left)) := by
  apply dense
  intro q hq
  obtain ⟨U,le,hu,e,he,r,hr,hi⟩ := poleFrame s D hs A q hq
  exact ⟨U,le,hu,r,DivFamilies.regular_generator D.property U r hi,
    le_inf ((X.basicOpen_le r).trans le) ((coeffOpen _ e he r hr).trans (powerOpen _))⟩

set_option maxHeartbeats 800000 in
/-- Compare the Y- and Z-chart coordinates in the common punctured
neighbourhood where both the Y coefficient and the pole parameter are units. -/
theorem comparison : Specs.GeoVolumeTwo.ShortCubicOrders.comparison.{u} := by
  intro B _ _ F D _ s hs L z x y v C i h gen hi V e he hv d a b hd ha hb h₀ h₁ h₂
  let W := F.E.basicOpen b ⊓ nonvanishing (v 2)
  have he₃ := powerFrame e he 3
  have wd : W ≤ F.E.basicOpen d := by
    rw [← F.E.basicOpen_pow d (show 0 < 3 by decide)]
    exact fun q hq => basicOfFactor h (v 2) _ _ h₂ q (F.E.basicOpen_le b hq.1) hq.2
  refine compareOnOpen F.π F.origin F.section_eq v C i h gen hi (powerSection e 3) he₃
    hv d a b hd ha hb ?_ (coeffOpen _ _ he₃ _ h₁) inf_le_right wd inf_le_left
    (puncture D s hs _)
  intro l
  fin_cases l
  · exact h₀
  · exact h₁
  · exact h₂

end GeoVolumeTwo.ShortCubicOrders
