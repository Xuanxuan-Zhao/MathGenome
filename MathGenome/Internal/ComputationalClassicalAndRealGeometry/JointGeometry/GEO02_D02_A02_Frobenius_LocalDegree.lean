import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Frobenius_LocalDegree
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Simple
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace JointGeometry.ShortWeierstrass.Frobenius.LocalDegree

open Specs.JointGeometry.ShortWeierstrass
open Specs.JointGeometry.ShortWeierstrass.Cubic (originValue chartRatio)
open Specs.JointGeometry.ShortWeierstrass.Frobenius.LocalDegree (DegreeOfOriginChartAction)
open SchemeFoundations.Specs.IntegralCurves (nonconstant)

open private chart imagePoint chartPull_mem specPoint_chart specPoint_ratio chartZ_of_ne_origin
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic
open private closedFibreOrder endo_originValue from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Simple

attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false

local notation "Data" => Specs.JointGeometry.ShortWeierstrass.Data
local notation "Point" => Specs.JointGeometry.ShortWeierstrass.Point
local notation "specPoint" => Specs.JointGeometry.ShortWeierstrass.specPoint
local notation "scheme" => Specs.JointGeometry.ShortWeierstrass.scheme
local notation "Endomorphism" => Specs.JointGeometry.ShortWeierstrass.Endomorphism
local notation "degree" => Specs.JointGeometry.ShortWeierstrass.degree

/-- Transport a section germ along an equality of its two points. -/
private theorem germ_transport {X : Scheme.{u}} {U : X.Opens} {x y : X}
    (e : x = y) (hx : x ∈ U) (hy : y ∈ U) (s : Γ(X, U)) :
    (eqToHom (congrArg X.presheaf.stalk e) : _ ⟶ _) (X.presheaf.germ U x hx s) =
      X.presheaf.germ U y hy s := by
  subst y
  rfl

/-- A local element of order one at a fixed point whose pullback is its power. -/
private def HasParameterPower {X : Scheme.{u}} (f : X ⟶ X) {o : X}
    (ho : f o = o) (q : ℕ) : Prop :=
  ∃ t : X.presheaf.stalk o,
    t ≠ 0 ∧ Ideal.span {t} = IsLocalRing.maximalIdeal (X.presheaf.stalk o) ∧
      f.stalkMap o ((eqToHom (congrArg X.presheaf.stalk ho.symm)).hom t) = t ^ q

/-- On a singleton fibre the order of the pulled-back parameter is the degree. -/
private theorem degree_of_parameter_power {K : Type u} [Field K] [IsAlgClosed K]
    {W : Data K} [IsIntegral (scheme W)] (f : Endomorphism W)
    (hnc : nonconstant f.hom) (o : scheme W) (hc : IsClosed ({o} : Set (scheme W)))
    (ho : f.hom o = o) (hunique : ∀ x, f.hom x = o → x = o)
    (q : ℕ) (hparam : HasParameterPower f.hom ho q) :
    degree f = q := by
  obtain ⟨t, hne, hp, hg⟩ := hparam
  obtain ⟨hN, hF⟩ := JointGeometry.ShortWeierstrass.CurveDegree.fibreOrders W f.hom f.over_base hnc
  let := hN
  have H := (hF o hc).2 t hp
  let s : {x : scheme W // f.hom x = o} := ⟨o, ho⟩
  have hh (x : {x : scheme W // f.hom x = o}) : x = s :=
    Subtype.ext (hunique x.val x.property)
  rw [finsum_eq_single _ s (fun x hx => (hx (hh x)).elim)] at H
  change Scheme.ord (algebraMap ((scheme W).presheaf.stalk o) (scheme W).functionField
    (f.hom.stalkMap o ((eqToHom (congrArg (scheme W).presheaf.stalk ho.symm)).hom t))) o =
      _ at H
  rw [hg, map_pow] at H
  let z := algebraMap ((scheme W).presheaf.stalk o) (scheme W).functionField t
  have hz : z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hne
  have htord : Scheme.ord z o = 1 := closedFibreOrder o hc t hp
  have hpow (n : ℕ) : Scheme.ord (z ^ n) o = (n : ℤ) := by
    induction n with
    | zero =>
      have h := Scheme.ord_mul (x := o) (one_ne_zero : (1 : (scheme W).functionField) ≠ 0) one_ne_zero
      simp only [one_mul] at h
      simpa using (show Scheme.ord (1 : (scheme W).functionField) o = 0 by omega)
    | succ n ih =>
      rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hz) hz, ih, htord, Nat.cast_succ]
  change Scheme.ord (z ^ q) o = _ at H
  rw [hpow] at H
  rw [JointGeometry.ShortWeierstrass.CurveDegree.endomorphismDegreeEq]
  exact Int.ofNat_inj.mp H.symm

private theorem origin_not_on_z_chart {K : Type u} [Field K] (W : Data K) :
    originValue W ∉ chart W 2 := by
  let P : Point W K := 0
  change imagePoint (specPoint P) ∉ chart W 2
  rw [chartPull_mem (specPoint P) (specPoint_chart P), specPoint_ratio]
  exact not_ne_iff.mpr rfl

private theorem origin_fibre_of_chart_preserving {K : Type u} [Field K] {W : Data K}
    (f : Endomorphism W) (hf : chart W 2 ≤ f.hom ⁻¹ᵁ chart W 2) :
    ∀ x, f.hom x = originValue W → x = originValue W := by
  intro x hx
  by_contra hn
  have hm : f.hom x ∈ chart W 2 := hf (chartZ_of_ne_origin W x hn)
  exact origin_not_on_z_chart W (hx ▸ hm)

private theorem nonconstant_of_origin_fibre {K : Type u} [Field K] {W : Data K}
    [IsIntegral (scheme W)] (f : Endomorphism W)
    (hf : ∀ x, f.hom x = originValue W → x = originValue W) :
    nonconstant f.hom := by
  obtain ⟨_, hz, _⟩ := JointGeometry.ShortWeierstrass.Cubic.xPole W
  refine ⟨genericPoint (scheme W), originValue W, fun he => ?_⟩
  have hη := hf _ (he.trans (endo_originValue f))
  exact origin_not_on_z_chart W (hη ▸ hz)

private theorem stalkMap_transport_germ_power {X : Scheme.{u}} (f : X ⟶ X)
    {U : X.Opens} {x : X} (h : f x = x) (hx : x ∈ U) (hy : f x ∈ U)
    (s : Γ(X, U)) (n : ℕ)
    (hp : f.stalkMap x (X.presheaf.germ U (f x) hy s) = (X.presheaf.germ U x hx s) ^ n) :
    f.stalkMap x ((eqToHom (congrArg X.presheaf.stalk h.symm)).hom
      (X.presheaf.germ U x hx s)) = (X.presheaf.germ U x hx s) ^ n :=
  (congrArg (fun r => f.stalkMap x r) (germ_transport h.symm hx hy s)).trans hp

open private origin_on_chart origin_closed from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A01_Cubic
open private parameter_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_A02_Simple

private theorem origin_germ_parameter {K : Type u} [Field K] (W : Data K)
    (hx : originValue W ∈ chart W 1) :
    let t := (scheme W).presheaf.germ (chart W 1) (originValue W) hx (chartRatio W 1 0)
    t ≠ 0 ∧ Ideal.span {t} = IsLocalRing.maximalIdeal ((scheme W).presheaf.stalk (originValue W)) := by
  exact ⟨(parameter_spec W).1, (parameter_spec W).2.symm⟩

private theorem hasParameterPower_of_germ {X : Scheme.{u}} (f : X ⟶ X) {U : X.Opens} {o : X}
    (ho : f o = o) (hx : o ∈ U) (hy : f o ∈ U) (s : Γ(X, U)) (q : ℕ)
    (hne : X.presheaf.germ U o hx s ≠ 0)
    (hspan : Ideal.span {X.presheaf.germ U o hx s} = IsLocalRing.maximalIdeal (X.presheaf.stalk o))
    (hpow : f.stalkMap o (X.presheaf.germ U (f o) hy s) = (X.presheaf.germ U o hx s) ^ q) :
    HasParameterPower f ho q :=
  ⟨_, hne, hspan, stalkMap_transport_germ_power f ho hx hy s q hpow⟩

private theorem degree_at_origin_of_parameter_power {K : Type u} [Field K] [IsAlgClosed K]
    {W : Data K} [IsIntegral (scheme W)] (f : Endomorphism W) (q : ℕ)
    (hchart : chart W 2 ≤ f.hom ⁻¹ᵁ chart W 2)
    (hparam : HasParameterPower f.hom (endo_originValue f) q) :
    degree f = q := by
  have huniq := origin_fibre_of_chart_preserving f hchart
  exact degree_of_parameter_power f (nonconstant_of_origin_fibre f huniq) (originValue W)
    (origin_closed W) (endo_originValue f) huniq q hparam

private theorem origin_ratio_power {K : Type u} [Field K] {W : Data K}
    (f : Endomorphism W) (q : ℕ)
    (hx : originValue W ∈ chart W 1) (hy : f.hom (originValue W) ∈ chart W 1)
    (hpow : f.hom.stalkMap (originValue W)
        ((scheme W).presheaf.germ _ _ hy (chartRatio W 1 0)) =
          ((scheme W).presheaf.germ _ _ hx (chartRatio W 1 0)) ^ q) :
    HasParameterPower f.hom (endo_originValue f) q :=
  hasParameterPower_of_germ f.hom (endo_originValue f) hx hy (chartRatio W 1 0) q
    (origin_germ_parameter W hx).1 (origin_germ_parameter W hx).2 hpow

/-- A geometric endomorphism with the Frobenius chart action has degree `q`. -/
theorem degreeOfOriginChartAction : DegreeOfOriginChartAction.{u} := by
  intro k _ _ _ E _ π h
  have hx := origin_on_chart (Specs.JointGeometry.ShortWeierstrass.Frobenius.geometric E)
  obtain ⟨hy, hg⟩ := h.2 hx
  exact degree_at_origin_of_parameter_power π (Fintype.card k) h.1
    (origin_ratio_power π (Fintype.card k) hx hy hg)

end JointGeometry.ShortWeierstrass.Frobenius.LocalDegree
