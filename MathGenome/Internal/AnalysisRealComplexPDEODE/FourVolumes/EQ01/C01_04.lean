import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Inertia
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.CurveLabels
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace FourVolumes.EQ01.Characteristics
open Filter Topology

private theorem invert {κ : Plane → Plane} {p : Plane}
    (h : ContDiffAt ℝ 2 κ p) (hi : Function.Injective (fderiv ℝ κ p)) :
    ∃ ι : Plane → Plane, ContDiffAt ℝ 2 ι (κ p) ∧
      (∀ᶠ y in 𝓝 (κ p), κ (ι y) = y) ∧ ∀ᶠ q in 𝓝 p, ι (κ q) = q := by
  let L := (fderiv ℝ κ p).toLinearMap
  have hb : Function.Bijective L := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let E := (LinearEquiv.ofBijective L hb).toContinuousLinearEquiv
  have hd : HasFDerivAt κ (E : Plane →L[ℝ] Plane) p :=
    (h.differentiableAt (by decide)).hasFDerivAt
  have hs := h.hasStrictFDerivAt' hd (by decide)
  exact ⟨_, h.to_localInverse hd (by decide), hs.eventually_right_inverse,
    hs.eventually_left_inverse⟩

private def shear (t : ℝ) : Plane →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ) + t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma unshear (t : ℝ) (z : Plane) : shear (-t) (shear t z) = z := by
  change (z.1 + t*z.2 + -t*z.2,z.2) = z
  ext <;> simp

private lemma label (t : ℝ) (p : Plane) (f : Plane → ℝ) (hf : ContDiffAt ℝ 2 f p) :
    ∃ r : Plane → ℝ, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 r q ∧
      ∃ d : ℝ, 0 < d ∧ ∀ w : Plane,
        fderiv ℝ r q w = d * (f q * (w.1 + t*w.2) + w.2) := by
  have h : ContDiffAt ℝ 2 (fun z => -f (shear (-t) z)) (shear t p) :=
    ((show ContDiffAt ℝ 2 f (shear (-t) (shear t p)) by rwa [unshear]).comp _
      (shear (-t)).contDiff.contDiffAt).neg
  obtain ⟨r, hr⟩ := curveLabels _ _ h
  refine ⟨r ∘ shear t, ?_⟩
  filter_upwards [((shear t).continuous.continuousAt (x := p)).eventually hr] with q hq
  obtain ⟨hd,_,hp,he⟩ := hq
  rw [unshear] at he
  refine ⟨hd.comp q (shear t).contDiff.contDiffAt, _, hp, fun w => ?_⟩
  rw [fderiv_comp q (hd.differentiableAt (by decide)) (shear t).differentiableAt,
    (shear t).fderiv, ContinuousLinearMap.comp_apply]
  have hw : shear t w = (w.1 + t*w.2) • ((1,-f q) : Plane) +
      (f q * (w.1 + t*w.2) + w.2) • ((0,1) : Plane) := by
    change (w.1+t*w.2,w.2) = _
    ext <;> simp <;> ring
  rw [hw,map_add,map_smul,map_smul,he]
  simp [mul_comm]

private lemma square (a b c t A B z l m R S : ℝ)
    (ha : A = a + 2*b*t + c*t^2) (hb : B = b + c*t)
    (hz : z^2 = b^2 - a*c) (hl : A*l = -B+z) (hm : A*m = -B-z) :
    let X := R*l + S*m
    let Y := t*X + (R+S)
    A*(a*X^2 + 2*b*X*Y + c*Y^2) = -4*z^2*R*S := by
  intro X Y
  have e : A*X + B*(R+S) = z*(R-S) := by
    unfold X
    linear_combination R*hl + S*hm
  calc
    _ = (A*X + B*(R+S))^2 - z^2*(R+S)^2 := by
      rw [hz,ha,hb]
      unfold Y
      ring
    _ = _ := by rw [e]; ring

private lemma rows (a b c t A B z l m r s : ℝ)
    (ha : A = a + 2*b*t + c*t^2) (hb : B = b + c*t)
    (hz : z^2 = b^2 - a*c) (hl : A*l = -B+z) (hm : A*m = -B-z)
    (hA : A ≠ 0) (hZ : 0 < z) (hr : 0 < r) (hs : 0 < s)
    (D : Plane →L[ℝ] Plane)
    (hD : ∀ w : Plane, D w =
      (r*(l*(w.1+t*w.2)+w.2), s*(m*(w.1+t*w.2)+w.2))) :
    Function.Injective D ∧ Mixed a b c D := by
  have hne : l ≠ m := by intro h; rw [h] at hl; linarith
  constructor
  · intro x y h
    rw [hD,hD,Prod.mk.injEq] at h
    have e := mul_left_cancel₀ hr.ne' h.1
    have f := mul_left_cancel₀ hs.ne' h.2
    have g : x.1+t*x.2 = y.1+t*y.2 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
      linear_combination e - f
    rw [g] at e
    have i := add_left_cancel e
    rw [i] at g
    exact Prod.ext (add_right_cancel g) i
  refine ⟨-4*z^2*r*s/A, by exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hZ.ne')) hr.ne') hs.ne') hA, ?_⟩
  intro u v X Y
  have hx : X = (u*r)*l + (v*s)*m := by unfold X; rw [hD]; dsimp; ring
  have hy : Y = t*((u*r)*l + (v*s)*m) + (u*r+v*s) := by
    unfold Y
    rw [hD]
    dsimp
    ring
  rw [hx,hy]
  apply mul_left_cancel₀ hA
  rw [square a b c t A B z l m (u*r) (v*s) ha hb hz hl hm]
  field_simp
  <;> ring

theorem variableType : VariableType := by
  intro x q
  have h := Inertia.planar 1 0 x (.inl one_ne_zero)
  dsimp only at h
  simp only [zero_pow (by decide : 2 ≠ 0), zero_sub, one_mul, mul_zero, zero_mul,
    add_zero, neg_lt_zero, neg_pos, neg_eq_zero] at h
  refine ⟨fun hx => ?_, fun hx => (h.2.1 hx).1, fun hx => (h.2.2 hx).1⟩
  rcases (h.1 hx).1 with hp | hn
  · exact hp
  · have := hn ![1,0] (by intro e; simpa using congrFun e 0)
    norm_num at this

private lemma chooseShear (a b c : ℝ) (hd : 0 < b^2-a*c) :
    ∃ t : ℝ, a + 2*b*t + c*t^2 ≠ 0 := by
  by_contra! h
  have ha : a = 0 := by simpa using h 0
  have hb : b = 0 := by linarith [h 1,h (-1)]
  simp [ha,hb] at hd

theorem localCoordinates : LocalCoordinates := by
  intro a b c p ha hb hc hd
  obtain ⟨t,ht⟩ := chooseShear _ _ _ hd
  let A := fun q => a q + 2*b q*t + c q*t^2
  let B := fun q => b q + c q*t
  let d := fun q => b q^2 - a q*c q
  let z := fun q => Real.sqrt (d q)
  have hA : ContDiffAt ℝ 2 A p :=
    (ha.add ((contDiffAt_const.mul hb).mul contDiffAt_const)).add (hc.mul contDiffAt_const)
  have hB : ContDiffAt ℝ 2 B p := hb.add (hc.mul contDiffAt_const)
  have hD : ContDiffAt ℝ 2 d p := (hb.pow 2).sub (ha.mul hc)
  have hz : ContDiffAt ℝ 2 z p := hD.sqrt hd.ne'
  let l := fun q => (-B q + z q)/A q
  let m := fun q => (-B q - z q)/A q
  obtain ⟨r,hr⟩ := label t p l ((hB.neg.add hz).div hA ht)
  obtain ⟨s,hs⟩ := label t p m ((hB.neg.sub hz).div hA ht)
  let κ := fun q => (r q,s q)
  have H : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 κ q ∧
      Function.Injective (fderiv ℝ κ q) ∧ Mixed (a q) (b q) (c q) (fderiv ℝ κ q) := by
    filter_upwards [hr,hs,hA.continuousAt.eventually_ne ht,
      hD.continuousAt.eventually (lt_mem_nhds hd)] with q h1 h2 h3 h4
    obtain ⟨dr,R,hR,e⟩ := h1
    obtain ⟨ds,S,hS,f⟩ := h2
    refine ⟨dr.prodMk ds, rows _ _ _ t (A q) (B q) (z q) (l q) (m q) R S
      rfl rfl (Real.sq_sqrt (le_of_lt h4)) (mul_div_cancel₀ _ h3)
      (mul_div_cancel₀ _ h3) h3 (Real.sqrt_pos.2 h4) hR hS _ ?_⟩
    intro w
    have hκ := (dr.differentiableAt (by decide)).hasFDerivAt.prodMk
      (ds.differentiableAt (by decide)).hasFDerivAt
    unfold κ
    rw [hκ.fderiv, ContinuousLinearMap.prod_apply, e, f]
  obtain ⟨ι,hi,hi',hin⟩ := invert H.self_of_nhds.1 H.self_of_nhds.2.1
  exact ⟨κ,ι,hi,hi',hin.and H⟩

theorem result : Result :=
  ⟨Inertia.planar, Inertia.classification, Inertia.signatures, Inertia.ellipticity,
    variableType, localCoordinates⟩

end FourVolumes.EQ01.Characteristics
