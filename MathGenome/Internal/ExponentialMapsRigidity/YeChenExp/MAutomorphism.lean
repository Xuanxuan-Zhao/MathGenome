import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAutomorphism
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LAut
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DiskAut
import Mathlib.Analysis.Normed.Module.Connected
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenExp.MAutomorphism

open Set Metric D12Complex D12Complex.HalfplaneAutomorphisms Aut
open scoped Matrix
local notation "ℍ" => D12Complex.upperHalfPlane

open private upper_to_right upper_to_strip from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DiskAut

private theorem upper_open : IsOpen ℍ :=
  isOpen_lt continuous_const Complex.continuous_im

private theorem disk_open : IsOpen 𝔻 := Metric.isOpen_ball

private theorem I_mem : Complex.I ∈ ℍ := by simp [upperHalfPlane]

theorem disk_normal_forms : Specs.YeChenExp.MAutomorphism.disk_normal_forms_type := by
  intro f hf
  have hp := biholomorphicPair disk_open f
  have hn : ¬ EqOn (toPlaneMap f) id 𝔻 := by
    intro h
    exact hf ((ext_iff f 1).mpr (fun _ hz => (h hz).trans (one_apply hz).symm))
  have hc : IsSimplyConnected 𝔻 := by
    let : ContractibleSpace 𝔻 := Metric.contractibleSpace_ball (x := (0 : ℂ)) zero_lt_one
    exact SimplyConnectedSpace.ofContractible 𝔻
  have hproper : 𝔻 ≠ univ := by
    intro h
    have hm : (1 : ℂ) ∈ 𝔻 := h ▸ mem_univ _
    have hn := mem_ball_zero_iff.mp hm
    simp at hn
  rcases automorphism_normal_forms disk_open hc hproper ⟨_, hp⟩ hn with he | ⟨_, ht | hd⟩
  · exact Or.inl he.2
  · obtain ⟨p, q, b, hpq, hb, he⟩ := ht
    refine Or.inr (Or.inl ⟨_, _, -b, pair_comp hpq (pair_symm upper_to_right), neg_ne_zero.mpr hb, ?_⟩)
    intro z hz
    change Complex.I * p (toPlaneMap f z) = Complex.I * p z + ((-b : ℝ) : ℂ)
    rw [show p (toPlaneMap f z) = p z + (b : ℂ) * Complex.I from he hz]
    simp [mul_add, mul_left_comm Complex.I]
  · obtain ⟨p, q, b, hpq, hb, he⟩ := hd
    refine Or.inr (Or.inr ⟨_, _, Real.exp (-b), pair_comp hpq (pair_symm upper_to_strip),
      Real.exp_pos _, ?_, ?_⟩)
    · intro h
      exact hb (neg_eq_zero.mp ((Real.exp_eq_one_iff _).1 h))
    · intro z hz
      change Complex.exp (Complex.I * p (toPlaneMap f z)) =
        (Real.exp (-b) : ℂ) * Complex.exp (Complex.I * p z)
      rw [show p (toPlaneMap f z) = p z + (b : ℂ) * Complex.I from he hz,
        mul_add, show Complex.I * ((b : ℂ) * Complex.I) = -(b : ℂ) by
          rw [mul_left_comm, Complex.I_mul_I, mul_neg_one],
        Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

theorem chart_conjugacy : Specs.YeChenExp.MAutomorphism.chart_conjugacy_type := by
  intro A B p q hpq
  let e := homeomorphOfPair hpq
  let he := holomorphicEquiv_homeomorphOfPair hpq
  let E := Aut.congr e he
  refine ⟨E, continuous_congr e he, (congrHomeomorph e he).continuous_symm, ?_⟩
  intro f F
  have ev (w : ℂ) (hw : w ∈ B) :
      toPlaneMap (E f) w = p (toPlaneMap f (q w)) := by
    rw [toPlaneMap_apply_of_mem _ hw, congr_apply]
    have hq : q w ∈ A := hpq.2.2.2.1 hw
    rw [toPlaneMap_apply_of_mem _ hq]
    rfl
  constructor
  · intro h w hw
    exact (ev w hw).trans ((h (hpq.2.2.2.1 hw)).trans
      (congrArg F (hpq.2.2.2.2.2 hw)))
  · intro h z hz
    have eq := ev (p z) (hpq.2.2.1 hz)
    rw [hpq.2.2.2.2.1 hz] at eq
    exact eq.symm.trans (h (hpq.2.2.1 hz))

private theorem commute_on {A : Set ℂ} {T D : Aut A} :
    Commute T D ↔ EqOn (toPlaneMap T ∘ toPlaneMap D) (toPlaneMap D ∘ toPlaneMap T) A := by
  rw [show Commute T D ↔ T * D = D * T from Iff.rfl, ext_iff]
  constructor <;> intro h z hz <;> simpa only [Aut.mul_apply _ _ hz, Function.comp_apply] using h hz

private theorem compose_value {A : Set ℂ} {F G : Aut A} {f g : ℂ → ℂ}
    (hF : EqOn (toPlaneMap F) f A) (hG : EqOn (toPlaneMap G) g A)
    {z : ℂ} (hz : z ∈ A) : toPlaneMap F (toPlaneMap G z) = f (g z) :=
  (hF (Aut.mapsTo G hz)).trans (congrArg f (hG hz))

theorem elliptic_centralizer : Specs.YeChenExp.MAutomorphism.elliptic_centralizer_type := by
  intro D T u _ hu hD
  rw [commute_on]
  constructor
  · intro h
    have h0 : (0 : ℂ) ∈ 𝔻 := Metric.mem_ball_self zero_lt_one
    have hz : toPlaneMap T 0 = u * toPlaneMap T 0 := by
      simpa [Function.comp_apply, hD h0, hD (Aut.mapsTo T h0)] using h h0
    have ht : toPlaneMap T 0 = 0 := by
      apply (mul_eq_zero.mp (show (u - 1) * toPlaneMap T 0 = 0 by
        rw [sub_mul, one_mul, ← hz, sub_self])).resolve_left (sub_ne_zero.mpr hu)
    exact DiskAutomorphisms.rotation_of_pair_fix_zero (biholomorphicPair disk_open T) ht
  · rintro ⟨v, _, hT⟩ z hz
    simp only [Function.comp_apply]
    rw [compose_value hT hD hz, compose_value hD hT hz]
    ring

private theorem matrix_rep (T : Aut ℍ) :
    ∃ M : RealCoefficients, 0 < M.det ∧ EqOn (toPlaneMap T) (realFraction M) ℍ :=
  (classification _).mp ⟨_, biholomorphicPair upper_open T⟩

private theorem diagonal_form {M : RealCoefficients} (hM : 0 < M.det)
    (hb : M 0 1 = 0) (hc : M 1 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ EqOn (realFraction M) (fun z => (r : ℂ) * z) ℍ := by
  have hp : 0 < M 0 0 * M 1 1 := by simpa [Matrix.det_fin_two, hb, hc] using hM
  refine ⟨M 0 0 / M 1 1, (div_pos_iff.mpr (mul_pos_iff.mp hp)), ?_⟩
  intro z _
  simp [realFraction, hb, hc, div_mul_eq_mul_div]

private theorem antidiagonal_form {M : RealCoefficients} (hM : 0 < M.det)
    (ha : M 0 0 = 0) (hd : M 1 1 = 0) :
    ∃ r : ℝ, 0 < r ∧ EqOn (realFraction M) (fun z => -(r : ℂ) / z) ℍ := by
  have hp : 0 < -M 0 1 * M 1 0 := by simpa [Matrix.det_fin_two, ha, hd] using hM
  refine ⟨-M 0 1 / M 1 0, div_pos_iff.mpr (mul_pos_iff.mp hp), ?_⟩
  intro z _
  simp [realFraction, ha, hd, neg_div, div_div]

def PreservesAxisEndpoints : Specs.YeChenExp.MAutomorphism.PreservesAxisEndpoints_type  := Specs.YeChenExp.MAutomorphism.PreservesAxisEndpoints

theorem axis_endpoint_stabilizer : Specs.YeChenExp.MAutomorphism.axis_endpoint_stabilizer_type := by
  intro T
  constructor
  · rintro ⟨M, hM, hT, hdiag | hanti⟩
    · obtain ⟨r, hr, he⟩ := diagonal_form hM hdiag.1 hdiag.2
      exact Or.inl ⟨r, hr, hT.trans he⟩
    · obtain ⟨r, hr, he⟩ := antidiagonal_form hM hanti.1 hanti.2
      exact Or.inr ⟨r, hr, hT.trans he⟩
  · rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
    · refine ⟨!![r, 0; 0, 1], by simpa [Matrix.det_fin_two], ?_, Or.inl ⟨rfl, rfl⟩⟩
      intro z hz
      simpa [realFraction] using he hz
    · refine ⟨!![0, -r; 1, 0], by simpa [Matrix.det_fin_two], ?_, Or.inr ⟨rfl, rfl⟩⟩
      intro z hz
      simpa [realFraction] using he hz

/-- The two compositions with real affine maps have proportional matrices. -/
private theorem affine_intertwining {M : RealCoefficients} (hM : 0 < M.det)
    {p q r s : ℝ} (hp : 0 < p) (hr : 0 < r)
    (he : ∀ z ∈ ℍ, realFraction M ((p : ℂ) * z + q) = (r : ℂ) * realFraction M z + s) :
    ∃ t : ℝ, t ≠ 0 ∧
      M 0 0 * p = t * (r * M 0 0 + s * M 1 0) ∧
      M 0 0 * q + M 0 1 = t * (r * M 0 1 + s * M 1 1) ∧
      M 1 0 * p = t * M 1 0 ∧
      M 1 0 * q + M 1 1 = t * M 1 1 := by
  let L : RealCoefficients :=
    !![M 0 0 * p, M 0 0 * q + M 0 1; M 1 0 * p, M 1 0 * q + M 1 1]
  let R : RealCoefficients :=
    !![r * M 0 0 + s * M 1 0, r * M 0 1 + s * M 1 1; M 1 0, M 1 1]
  have hL : 0 < L.det := by
    convert mul_pos hp hM using 1
    simp [L, Matrix.det_fin_two]
    ring
  have hR : 0 < R.det := by
    convert mul_pos hr hM using 1
    simp [R, Matrix.det_fin_two]
    ring
  obtain ⟨t, ht, htM⟩ := (real_scalar_iff L R hL.ne' hR.ne').mp (by
    intro z hz
    have hd := denominator_ne_zero M hM.ne' z hz
    calc
      realFraction L z = realFraction M ((p : ℂ) * z + q) := by
        simp [L, realFraction]
        congr 1 <;> ring
      _ = (r : ℂ) * realFraction M z + s := he z hz
      _ = realFraction R z := by
        simp [R, realFraction]
        apply (eq_div_iff hd).mpr
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd]
        ring)
  refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
  all_goals first
    | simpa [L, R] using congrArg (fun A : RealCoefficients => A 0 0) htM
    | simpa [L, R] using congrArg (fun A : RealCoefficients => A 0 1) htM
    | simpa [L, R] using congrArg (fun A : RealCoefficients => A 1 0) htM
    | simpa [L, R] using congrArg (fun A : RealCoefficients => A 1 1) htM


theorem parabolic_centralizer : Specs.YeChenExp.MAutomorphism.parabolic_centralizer_type := by
  intro D T b hb hD
  rw [commute_on]
  constructor
  · intro he
    obtain ⟨M, hM, hT⟩ := matrix_rep T
    obtain ⟨t, _, _, e01, e10, e11⟩ := affine_intertwining hM
      (show 0 < (1 : ℝ) by norm_num) (show 0 < (1 : ℝ) by norm_num) (q := b) (s := b)
      (by
        intro z hz
        have h := (compose_value hT hD hz).symm.trans ((he hz).trans (compose_value hD hT hz))
        simpa using h)
    simp only [mul_one, one_mul] at e01 e10 e11
    have hc : M 1 0 = 0 := by
      by_contra hn
      have ht : t = 1 := mul_right_cancel₀ hn (by simpa using e10.symm)
      rw [ht, one_mul, add_eq_right] at e11
      exact (mul_ne_zero hn hb) e11
    have hdet : 0 < M 0 0 * M 1 1 := by simpa [Matrix.det_fin_two, hc] using hM
    have hd : M 1 1 ≠ 0 := right_ne_zero_of_mul hdet.ne'
    have ht : t = 1 := mul_right_cancel₀ hd (by simpa [hc] using e11.symm)
    have had : M 0 0 = M 1 1 := mul_right_cancel₀ hb (by
      rw [ht, one_mul] at e01
      linarith only [e01])
    refine ⟨M 0 1 / M 1 1, hT.trans ?_⟩
    intro z _
    simp [realFraction, hc, had, add_div, hd]
  · rintro ⟨a, hT⟩ z hz
    simp only [Function.comp_apply]
    rw [compose_value hT hD hz, compose_value hD hT hz]
    ring

/-- A dilation intertwined with another positive dilation has its factors
equal for a diagonal intertwiner and reciprocal for an antidiagonal one. -/
private theorem dilation_intertwining {M : RealCoefficients} (hM : 0 < M.det)
    {p r : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) (hr : 0 < r)
    (he : ∀ z ∈ ℍ, realFraction M ((p : ℂ) * z) = (r : ℂ) * realFraction M z) :
    (M 0 1 = 0 ∧ M 1 0 = 0 ∧ p = r) ∨
      (M 0 0 = 0 ∧ M 1 1 = 0 ∧ r = p⁻¹) := by
  obtain ⟨t, _, e00, e01, e10, e11⟩ := affine_intertwining hM hp hr (q := 0) (s := 0)
    (by simpa using he)
  simp only [mul_zero, zero_mul, zero_add, add_zero] at e00 e01 e10 e11
  by_cases hd : M 1 1 = 0
  · have hpbc : 0 < -(M 0 1 * M 1 0) := by simpa [Matrix.det_fin_two, hd] using hM
    have hbc : M 0 1 * M 1 0 ≠ 0 := by exact neg_ne_zero.mp hpbc.ne'
    have ht : t = p := mul_right_cancel₀ (right_ne_zero_of_mul hbc)
      (by rw [mul_comm p]; exact e10.symm)
    have hpr : p * r = 1 := mul_right_cancel₀ (left_ne_zero_of_mul hbc)
      (by simpa [ht, mul_assoc] using e01.symm)
    have hrp : r = p⁻¹ := by
      rw [← one_div]
      apply (eq_div_iff hp.ne').mpr
      rwa [mul_comm]
    have ha : M 0 0 = 0 := by
      rw [ht, ← mul_assoc, hpr, one_mul] at e00
      exact (mul_eq_zero.mp (show M 0 0 * (p - 1) = 0 by rw [mul_sub, mul_one, e00, sub_self])).resolve_right
        (sub_ne_zero.mpr hp1)
    exact Or.inr ⟨ha, hd, hrp⟩
  · have ht : t = 1 := mul_right_cancel₀ hd (by simpa using e11.symm)
    have hc : M 1 0 = 0 := by
      rw [ht, one_mul] at e10
      exact (mul_eq_zero.mp (show M 1 0 * (p - 1) = 0 by rw [mul_sub, mul_one, e10, sub_self])).resolve_right
        (sub_ne_zero.mpr hp1)
    have hdet : 0 < M 0 0 * M 1 1 := by simpa [Matrix.det_fin_two, hc] using hM
    have hpr : p = r := mul_right_cancel₀ (left_ne_zero_of_mul hdet.ne') (by
      simpa [ht, mul_comm] using e00)
    have hb : M 0 1 = 0 := by
      rw [ht, one_mul, ← hpr] at e01
      exact (mul_eq_zero.mp (show (p - 1) * M 0 1 = 0 by rw [sub_mul, one_mul, ← e01, sub_self])).resolve_left
        (sub_ne_zero.mpr hp1)
    exact Or.inl ⟨hb, hc, hpr⟩

theorem hyperbolic_centralizer : Specs.YeChenExp.MAutomorphism.hyperbolic_centralizer_type := by
  intro D T r hr hr1 hD
  rw [commute_on]
  constructor
  · intro he
    obtain ⟨M, hM, hT⟩ := matrix_rep T
    rcases dilation_intertwining hM hr hr1 hr (by
      intro z hz
      exact (compose_value hT hD hz).symm.trans ((he hz).trans (compose_value hD hT hz)))
        with ⟨hb, hc, _⟩ | ⟨_, _, hinv⟩
    · obtain ⟨a, ha, h⟩ := diagonal_form hM hb hc
      exact ⟨a, ha, hT.trans h⟩
    · have hsq : r * r = 1 := (eq_div_iff hr.ne').mp (by simpa using hinv)
      exact (hr1 (by nlinarith)).elim
  · rintro ⟨a, _, hT⟩ z hz
    simp only [Function.comp_apply]
    rw [compose_value hT hD hz, compose_value hD hT hz]
    ring


private def affine (a b : ℝ) (ha : 0 < a) : Aut ℍ :=
  ofPair (positive_biholomorphicPair !![a, b; 0, 1] (by simpa [Matrix.det_fin_two]))

private theorem affine_apply (a b : ℝ) (ha : 0 < a) {z : ℂ} (hz : z ∈ ℍ) :
    toPlaneMap (affine a b ha) z = (a : ℂ) * z + (b : ℂ) := by
  rw [toPlaneMap_apply_of_mem _ hz]
  change realFraction !![a, b; 0, 1] z = _
  simp [realFraction]

private def translations : Multiplicative ℝ →* Aut ℍ where
  toFun b := affine 1 b.toAdd one_pos
  map_one' := (ext_iff _ _).mpr (fun _ hz => by
    simp [affine_apply, one_apply hz, hz])
  map_mul' a b := (ext_iff _ _).mpr (fun _ hz => by
    rw [mul_apply _ _ hz, affine_apply _ _ _ (Aut.mapsTo _ hz), affine_apply _ _ _ hz,
      affine_apply _ _ _ hz]
    change (1 : ℂ) * _ + ((a.toAdd + b.toAdd : ℝ) : ℂ) =
      (1 : ℂ) * ((1 : ℂ) * _ + (b.toAdd : ℂ)) + (a.toAdd : ℂ)
    push_cast
    ring)

private def dilations : Multiplicative ℝ →* Aut ℍ where
  toFun a := affine (Real.exp a.toAdd) 0 (Real.exp_pos _)
  map_one' := (ext_iff _ _).mpr (fun _ hz => by
    rw [affine_apply _ _ _ hz, one_apply hz]
    change (Real.exp 0 : ℂ) * _ + (0 : ℝ) = _
    simp)
  map_mul' a b := (ext_iff _ _).mpr (fun _ hz => by
    rw [mul_apply _ _ hz, affine_apply _ _ _ (Aut.mapsTo _ hz), affine_apply _ _ _ hz,
      affine_apply _ _ _ hz]
    change (Real.exp (a.toAdd + b.toAdd) : ℂ) * _ + (0 : ℝ) =
      (Real.exp a.toAdd : ℂ) * ((Real.exp b.toAdd : ℂ) * _ + (0 : ℝ)) + (0 : ℝ)
    simp [Real.exp_add, mul_assoc])

private theorem translations_apply (a : Multiplicative ℝ) {z : ℂ} (hz : z ∈ ℍ) :
    toPlaneMap (translations a) z = z + (a.toAdd : ℂ) := by
  change toPlaneMap (affine 1 a.toAdd one_pos) z = _
  simp [affine_apply, hz]

private theorem dilations_apply (a : Multiplicative ℝ) {z : ℂ} (hz : z ∈ ℍ) :
    toPlaneMap (dilations a) z = (Real.exp a.toAdd : ℂ) * z := by
  change toPlaneMap (affine _ 0 (Real.exp_pos _)) z = _
  simp [affine_apply, hz]

private theorem eq_dilations {D : Aut ℍ} {r : ℝ} (hr : 0 < r)
    (hD : EqOn (toPlaneMap D) (fun z => (r : ℂ) * z) ℍ) :
    D = dilations (Multiplicative.ofAdd (Real.log r)) :=
  (ext_iff _ _).mpr (fun _ hz => by rw [hD hz, dilations_apply _ hz]; simp [Real.exp_log hr])

theorem hyperbolic_cyclic_normalizer :
    Specs.YeChenExp.MAutomorphism.hyperbolic_cyclic_normalizer_type := by
  intro D T r hr hr1 hD hsub
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hsub D (Subgroup.mem_zpowers D))
  let a := Multiplicative.ofAdd (Real.log r)
  let p := Real.exp (a ^ n).toAdd
  have hp : 0 < p := Real.exp_pos _
  have hpow : EqOn (toPlaneMap (D ^ n)) (fun z => (p : ℂ) * z) ℍ := by
    intro z hz
    rw [eq_dilations hr hD, ← map_zpow]
    exact dilations_apply _ hz
  have hDT : T * D ^ n = D * T := by
    rw [hn]
    group
  obtain ⟨M, hM, hT⟩ := matrix_rep T
  have he (z : ℂ) (hz : z ∈ ℍ) :
      realFraction M ((p : ℂ) * z) = (r : ℂ) * realFraction M z := by
    have h := (ext_iff _ _).mp hDT hz
    simp only [mul_apply _ _ hz] at h
    exact (compose_value hT hpow hz).symm.trans (h.trans (compose_value hD hT hz))
  have hp1 : p ≠ 1 := by
    intro hp1
    have hi := he Complex.I I_mem
    have hR : realFraction M Complex.I ≠ 0 := by
      intro h
      have ht : toPlaneMap T Complex.I ∈ ℍ := Aut.mapsTo T I_mem
      rw [hT I_mem, h] at ht
      simp [upperHalfPlane] at ht
    rw [hp1, Complex.ofReal_one, one_mul] at hi
    have hc : (r : ℂ) = 1 := mul_right_cancel₀ hR (by simpa using hi.symm)
    exact hr1 (by exact_mod_cast hc)
  have hInv : EqOn (toPlaneMap D⁻¹) (fun z => ((r⁻¹ : ℝ) : ℂ) * z) ℍ := by
    intro z hz
    have h := calc
      (r : ℂ) * toPlaneMap D⁻¹ z = toPlaneMap D (toPlaneMap D⁻¹ z) :=
        (hD (Aut.mapsTo D⁻¹ hz)).symm
      _ = z := by rw [← mul_apply _ _ hz, mul_inv_cancel, one_apply hz]
    change toPlaneMap D⁻¹ z = _
    push_cast
    calc
      toPlaneMap D⁻¹ z = (r : ℂ)⁻¹ * ((r : ℂ) * toPlaneMap D⁻¹ z) :=
        (inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne') _).symm
      _ = (r : ℂ)⁻¹ * z := congrArg ((r : ℂ)⁻¹ * ·) h
  refine ⟨⟨M, hM, hT, ?_⟩, ?_⟩ <;>
    rcases dilation_intertwining hM hp hp1 hr he with ⟨hb, hc, hpr⟩ | ⟨ha, hd, hrp⟩
  · exact Or.inl ⟨hb, hc⟩
  · exact Or.inr ⟨ha, hd⟩
  · rw [← hn]
    exact Or.inl ((ext_iff _ _).mpr (hpow.trans (hpr ▸ hD.symm)))
  · have hpr : p = r⁻¹ := by rw [hrp, inv_inv]
    rw [← hn]
    exact Or.inr ((ext_iff _ _).mpr (hpow.trans (hpr ▸ hInv.symm)))

private theorem continuous_plane_family (F : Multiplicative ℝ → Aut ℍ)
    (h : Continuous (fun x : Multiplicative ℝ × ℍ => toPlaneMap (F x.1) (x.2 : ℂ))) :
    Continuous F := by
  apply (isEmbedding_toContinuousMap (A := ℍ)).continuous_iff.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Continuous.subtype_mk (by simpa [Function.uncurry, Function.comp_def] using h) _

private theorem cyclic_of_real_parameters (H : Subgroup (Aut ℍ)) [DiscreteTopology H]
    (F : Multiplicative ℝ →* Aut ℍ) (hc : Continuous F) (hi : Function.Injective F)
    (hs : (H : Set (Aut ℍ)) ⊆ Set.range F) :
    IsCyclic H ∧ (H ≠ ⊥ → Nonempty (H ≃* Multiplicative ℤ)) := by
  let K : AddSubgroup ℝ := Subgroup.toAddSubgroup' (H.comap F)
  have : DiscreteTopology K :=
    DiscreteTopology.preimage_of_continuous_injective (H : Set (Aut ℍ)) hc hi
  have : IsAddCyclic K := AddSubgroup.isAddCyclic_iff_discreteTopology.mpr inferInstance
  let : IsCyclic (H.comap F) := inferInstanceAs (IsCyclic (Multiplicative K))
  have surj : Function.Surjective (F.subgroupComap H) := by
    intro T
    obtain ⟨a, ha⟩ := hs T.property
    exact ⟨⟨a, by change F a ∈ H; rw [ha]; exact T.property⟩, Subtype.ext ha⟩
  refine ⟨isCyclic_of_surjective (F.subgroupComap H) surj, ?_⟩
  intro h
  let e := MulEquiv.ofBijective (F.subgroupComap H) ⟨F.subgroupComap_injective H hi, surj⟩
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr h
  have : Nontrivial (H.comap F) := e.surjective.nontrivial
  have : Nontrivial K := inferInstanceAs (Nontrivial (H.comap F))
  obtain ⟨g⟩ := LinearOrderedAddCommGroup.isAddCyclic_iff_nonempty_equiv_int.mp
    (show IsAddCyclic K from inferInstance)
  exact ⟨e.symm.trans (AddEquiv.toMultiplicative g.toAddEquiv)⟩

theorem discrete_translation_subgroup_cyclic :
    Specs.YeChenExp.MAutomorphism.discrete_translation_subgroup_cyclic_type := by
  intro H hdisc hT
  let : DiscreteTopology H := hdisc
  apply cyclic_of_real_parameters H translations
  · apply continuous_plane_family
    simp only [translations_apply _ (Subtype.property _)]
    exact
      (continuous_subtype_val.comp continuous_snd).add
        (Complex.continuous_ofReal.comp ((show Continuous (fun x : Multiplicative ℝ × ℍ => x.1.toAdd) from continuous_fst)) :
          Continuous (fun x : Multiplicative ℝ × ℍ => (x.1.toAdd : ℂ)))
  · intro a b he
    have h := (ext_iff _ _).mp he I_mem
    simpa [translations_apply _ I_mem] using h
  · intro T ht
    obtain ⟨a, ha⟩ := hT T ht
    exact ⟨Multiplicative.ofAdd a, (ext_iff _ _).mpr (fun _ hz =>
      (translations_apply _ hz).trans (ha hz).symm)⟩

theorem discrete_dilation_subgroup_cyclic :
    Specs.YeChenExp.MAutomorphism.discrete_dilation_subgroup_cyclic_type := by
  intro H hdisc hT
  let : DiscreteTopology H := hdisc
  apply cyclic_of_real_parameters H dilations
  · apply continuous_plane_family
    simp only [dilations_apply _ (Subtype.property _)]
    exact
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((show Continuous (fun x : Multiplicative ℝ × ℍ => x.1.toAdd) from continuous_fst))) :
          Continuous (fun x : Multiplicative ℝ × ℍ => (Real.exp x.1.toAdd : ℂ))).mul
        (continuous_subtype_val.comp continuous_snd)
  · intro a b he
    have h := (ext_iff _ _).mp he I_mem
    rw [dilations_apply _ I_mem, dilations_apply _ I_mem] at h
    have hc := mul_right_cancel₀ Complex.I_ne_zero h
    exact Real.exp_injective (Complex.ofReal_injective hc)
  · intro T ht
    obtain ⟨a, ha, he⟩ := hT T ht
    exact ⟨_, (eq_dilations ha he).symm⟩

end YeChenExp.MAutomorphism
