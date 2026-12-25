import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C05_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Klein
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_05
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace JointGeometry.KleinDistance

open SpaceFormSpecs KleinSpecs KleinDistanceSpecs Set
open P202.HyperboloidData (Ambient)
open P202.Geometry.HyperboloidModel (lorentz_smul_left lorentz_smul_right lorentz_add_left
  lorentz_add_right)

local notation "lorentzForm" => P202.Geometry.HyperboloidModel.lorentz
open private project_mem lift_mem project_lift lift_project norm_sq_coordinates
  scale_timeOne timeOne_combination norm_one_null null_pair_neg lorentz_combination_pair
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Klein
open private lorentz_self from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_LorentzDistance

theorem central_projection : centralProjection := by
  intro n _
  refine ⟨fun X _ => project_mem X, ?_, ?_⟩
  · intro X _ Y _ h
    apply Subtype.ext
    exact (lift_project X).symm.trans ((congrArg lift h).trans (lift_project Y))
  · intro k hk
    exact ⟨⟨lift k, lift_mem hk⟩, mem_univ _, project_lift hk⟩

theorem geodesics_to_chords : geodesicsToChords := Klein.geodesicLine_iff

theorem from_poincare : fromPoincare := by
  intro n _ p X hX
  have hp := p.property
  change PoincareBallSpecs.normSq p.val < 1 at hp
  have hp₀ : 0 ≤ PoincareBallSpecs.normSq p.val := by
    rw [PoincareBallSpecs.normSq, ← norm_sq_coordinates p.val]
    positivity
  rw [show ‖spatialCoordinates n p.val‖ ^ 2 = PoincareBallSpecs.normSq p.val
    from norm_sq_coordinates p.val]
  unfold project
  rw [hX]
  change ((1 + PoincareBallSpecs.normSq p.val) / (1 - PoincareBallSpecs.normSq p.val))⁻¹ •
    spatialCoordinates n ((2 / (1 - PoincareBallSpecs.normSq p.val)) • p.val) = _
  rw [map_smul, smul_smul]
  congr 1
  have hm : 1 - PoincareBallSpecs.normSq p.val ≠ 0 := by linarith
  have ha : 1 + PoincareBallSpecs.normSq p.val ≠ 0 := by linarith
  field_simp

theorem to_poincare : toPoincare := by
  intro n _ X
  have hmem := project_mem X
  rw [Metric.mem_ball, dist_zero_right] at hmem
  let r := Real.sqrt (1 - ‖project X‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (project X)])
  have h := (lift_project X).symm
  have ht : X.val.2 = r⁻¹ := by
    simpa [lift, r] using congrArg Prod.snd h
  have hs : X.val.1 = r⁻¹ • (spatialCoordinates n).symm (project X) := congrArg Prod.fst h
  change spatialCoordinates n ((X.val.2 + 1)⁻¹ • X.val.1) = (1 + r)⁻¹ • project X
  rw [ht, hs, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
  congr 1
  have h₀ : r⁻¹ + 1 ≠ 0 := by linarith [inv_pos.mpr hr]
  have h₁ : 1 + r ≠ 0 := by linarith
  field_simp

private theorem chord_quotient_lineMap {n : ℕ} {u v : E n} (huv : u ≠ v)
    {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    chordQuotient u v (AffineMap.lineMap u v t) (AffineMap.lineMap u v s) =
      (t * (1 - s)) / ((1 - t) * s) := by
  have norms (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ‖AffineMap.lineMap u v r - u‖ = r * ‖v - u‖ ∧
      ‖AffineMap.lineMap u v r - v‖ = (1 - r) * ‖v - u‖ := by
    constructor
    · rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      rw [show r • (v - u) + u - u = r • (v - u) by abel, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr.1]
    · rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      rw [show r • (v - u) + u - v = (r - 1) • (v - u) by
        rw [sub_smul, one_smul]
        abel]
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
  obtain ⟨htu, htv⟩ := norms t ht
  obtain ⟨hsu, hsv⟩ := norms s hs
  rw [chordQuotient, htu, htv, hsu, hsv]
  have hD : ‖v - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv.symm)
  have ht' : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hs' : s ≠ 0 := hs.1.ne'
  field_simp

private theorem arcosh_of_products {A B N : ℝ} (hA : 0 < A) (hB : 0 < B) (hN : 0 < N)
    (h : (2 * N * A) * (2 * N * B) = 1) :
    Real.arcosh (N * (A + B)) = (1 / 2 : ℝ) * |Real.log (A / B)| := by
  let z := Real.log (A / B) / 2
  have hsq : (Real.exp z)^2 = A / B := by
    rw [pow_two, ← Real.exp_add, show z + z = Real.log (A / B) by dsimp [z]; ring,
      Real.exp_log (div_pos hA hB)]
  have hX : (2 * N * A)^2 = A / B := by
    apply (eq_div_iff hB.ne').2
    calc
      (2 * N * A)^2 * B = A * ((2 * N * A) * (2 * N * B)) := by ring
      _ = A := by rw [h, mul_one]
  have he : Real.exp z = 2 * N * A :=
    (sq_eq_sq₀ (Real.exp_pos z).le (by positivity)).mp (hsq.trans hX.symm)
  have he' : Real.exp (-z) = 2 * N * B := by
    rw [Real.exp_neg, he]
    apply (mul_left_cancel₀ (show 2 * N * A ≠ 0 by positivity))
    rw [mul_inv_cancel₀ (by positivity), h]
  have hc : Real.cosh |z| = N * (A + B) := by
    rw [Real.cosh_abs, Real.cosh_eq, he, he']
    ring
  rw [← hc, Real.arcosh_cosh (abs_nonneg z)]
  change |Real.log (A / B) / 2| = _
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem chord_lift_lineMap {n : ℕ} (u v : E n) (t : ℝ) :
    chordLift u v ![1 - t, t] = ((spatialCoordinates n).symm (AffineMap.lineMap u v t), 1) := by
  apply timeOne_combination.mpr
  exact ⟨show 1 - t + t = 1 by ring, (AffineMap.lineMap_apply_module u v t).symm⟩

private theorem lift_chord_lorentz {n : ℕ} {u v : E n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (X Y : Hyperboloid n) {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hX : AffineMap.lineMap u v t = project X)
    (hY : AffineMap.lineMap u v s = project Y) :
    Real.arcosh (-lorentz X.val Y.val) =
      (1 / 2 : ℝ) * |Real.log ((t * (1 - s)) / ((1 - t) * s))| := by
  let U : Ambient n := ((spatialCoordinates n).symm u, 1)
  let V : Ambient n := ((spatialCoordinates n).symm v, 1)
  let M := -lorentz U V
  have hM : 0 < M := neg_pos.mpr (null_pair_neg u v hu hv huv)
  have hU : lorentz U U = 0 := norm_one_null hu
  have hV : lorentz V V = 0 := norm_one_null hv
  have decomp (P : Hyperboloid n) (r : ℝ) (hP : AffineMap.lineMap u v r = project P) :
      P.val = P.val.2 • ((1 - r) • U + r • V) := by
    have he := chord_lift_lineMap u v r
    rw [hP] at he
    change (1 - r) • U + r • V = _ at he
    have he' := he.trans (scale_timeOne P)
    rw [he', smul_smul, mul_inv_cancel₀ P.property.2.ne', one_smul]
  have form (P Q : Hyperboloid n) (r w : ℝ) (hP : AffineMap.lineMap u v r = project P)
      (hQ : AffineMap.lineMap u v w = project Q) :
      -lorentz P.val Q.val = (P.val.2 * Q.val.2 * M) * (r * (1 - w) + (1 - r) * w) := by
    conv_lhs =>
      rw [decomp P r hP, decomp Q w hQ]
    change -lorentzForm _ _ = _
    rw [lorentz_smul_left, lorentz_smul_right, lorentz_combination_pair]
    rw [show lorentzForm U U = 0 from hU,
      show lorentzForm V V = 0 from hV]
    dsimp [M, lorentz]
    ring
  have hXX := form X X t t hX hX
  have hYY := form Y Y s s hY hY
  rw [lorentz_self X] at hXX
  rw [lorentz_self Y] at hYY
  let N := X.val.2 * Y.val.2 * M
  have hN : 0 < N := mul_pos (mul_pos X.property.2 Y.property.2) hM
  have hprod : (2 * N * (t * (1 - s))) * (2 * N * ((1 - t) * s)) = 1 := calc
    _ = (X.val.2 * X.val.2 * M * (t * (1 - t) + (1 - t) * t)) *
        (Y.val.2 * Y.val.2 * M * (s * (1 - s) + (1 - s) * s)) := by
      dsimp [N]
      ring
    _ = 1 := by rw [← hXX, ← hYY]; norm_num
  rw [form X Y t s hX hY]
  exact arcosh_of_products (mul_pos ht.1 (sub_pos.mpr hs.2))
    (mul_pos (sub_pos.mpr ht.2) hs.1) hN hprod

theorem distance_on_chord : distanceOnChord := by
  intro n S g C _ hS hg hC u v hu hv huv X Y hx hy
  rw [openSegment_eq_image_lineMap] at hx hy
  obtain ⟨t, ht, hX⟩ := hx
  obtain ⟨s, hs, hY⟩ := hy
  rw [LorentzDistance.distance_eq hS hg hC X Y, ← hX, ← hY,
    chord_quotient_lineMap huv ht hs]
  exact lift_chord_lorentz hu hv huv X Y ht hs hX hY


private theorem chord_point_injective : Function.Injective chordPoint := by
  intro t s h
  change Projectivization.mk ℝ ![1 - t, t] _ = Projectivization.mk ℝ ![1 - s, s] _ at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h.symm
  have h₀ : (a : ℝ) * (1 - t) = 1 - s := congrFun ha 0
  have h₁ : (a : ℝ) * t = s := congrFun ha 1
  have he : (a : ℝ) = 1 := by linarith only [h₀, h₁]
  rw [he, one_mul] at h₁
  exact h₁

private theorem coordinate_cross_ratio {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) (hts : t ≠ s) :
    CrossRatioSpec.crossRatio ![chordPoint 1, chordPoint 0, chordPoint s] (chordPoint t) =
      some ((t * (1 - s)) / ((1 - t) * s)) := by
  let r : Fin 4 → ℝ := ![1, 0, s, t]
  have hr : Function.Injective r := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [r] at h ⊢ <;>
      first | exact hts h | exact hts h.symm | linarith only [ht.1, ht.2, hs.1, hs.2, h]
  let w : Fin 4 → (Fin 2 → ℝ) := fun i => ![1 - r i, r i]
  have hw (i : Fin 4) : w i ≠ 0 := by
    intro h
    have h₀ : 1 - r i = 0 := congrFun h 0
    have h₁ : r i = 0 := congrFun h 1
    linarith
  let q : Fin 4 → Projectivization ℝ (Fin 2 → ℝ) := chordPoint ∘ r
  have hq : Function.Injective q := chord_point_injective.comp hr
  have he := (Projective.crossRatio_determinant (Pi.basisFun ℝ (Fin 2)) w hw hq).2.2
  change CrossRatioSpec.crossRatio (q ∘ Fin.castSucc) (q (Fin.last 3)) = _ at he
  have hp : q ∘ Fin.castSucc = ![chordPoint 1, chordPoint 0, chordPoint s] := by
    funext i
    fin_cases i <;> rfl
  rw [hp] at he
  have hval : t * (s - 1) / ((t - 1) * s) = t * (1 - s) / ((1 - t) * s) := by
    have ht₁ := (sub_pos.mpr ht.2).ne'
    have ht₂ := (sub_neg.mpr ht.2).ne
    have hs₀ := hs.1.ne'
    field_simp [ht₁, ht₂, hs₀]
    ring
  simpa [q, r, w, CrossRatioSpec.lineDet, Projective.lineDet, hval] using he

private theorem chord_lift_injective {n : ℕ} {u v : E n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Function.Injective (chordLift u v) := by
  let U : Ambient n := ((spatialCoordinates n).symm u, 1)
  let V : Ambient n := ((spatialCoordinates n).symm v, 1)
  have hU : lorentzForm U U = 0 := norm_one_null hu
  have hV : lorentzForm V V = 0 := norm_one_null hv
  have hUV : lorentzForm U V ≠ 0 := (null_pair_neg u v hu hv huv).ne
  intro a b h
  change a 0 • U + a 1 • V = b 0 • U + b 1 • V at h
  have he (i : Fin 2) : a i = b i := by
    fin_cases i
    · have hh := congrArg (fun z => lorentzForm z V) h
      simp only [lorentz_add_left, lorentz_smul_left, hV,
        mul_zero, add_zero] at hh
      exact mul_right_cancel₀ hUV hh
    · have hh := congrArg (fun z => lorentzForm U z) h
      simp only [lorentz_add_right, lorentz_smul_right, hU,
        mul_zero, zero_add] at hh
      exact mul_right_cancel₀ hUV hh
  exact funext he

theorem chord_cross_ratio : chordCrossRatio := by
  intro n _ u v hu hv huv t s ht hs hxy
  have hts : t ≠ s := fun e => hxy (congrArg (AffineMap.lineMap u v) e)
  let e := LinearEquiv.ofInjective (chordLift u v) (chord_lift_injective hu hv huv)
  have he (r : ℝ) : ProjectiveSpec.projectivity e (chordPoint r) = affineChordPoint u v r := by
    exact Projective.projectivity_mk e _ _
  let p : Fin 3 → Projectivization ℝ (Fin 2 → ℝ) :=
    ![chordPoint 1, chordPoint 0, chordPoint s]
  have hp : Function.Injective p := by
    have hp' : p = chordPoint ∘ (![1, 0, s] : Fin 3 → ℝ) := by
      funext i
      fin_cases i <;> rfl
    rw [hp']
    apply chord_point_injective.comp
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith only [hs.1, hs.2, h]
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have hdim' : Module.finrank ℝ (LinearMap.range (chordLift u v)) = 2 :=
    e.finrank_eq.symm.trans hdim
  have he' : ProjectiveSpec.projectivity e ∘ p =
      ![affineChordPoint u v 1, affineChordPoint u v 0, affineChordPoint u v s] := by
    funext i
    fin_cases i
    · exact he 1
    · exact he 0
    · exact he s
  rw [← he', ← he t, chord_quotient_lineMap huv ht hs]
  exact (Projective.crossRatio_invariant hdim hdim' p hp e (chordPoint t)).trans
    (coordinate_cross_ratio ht hs hts)

end JointGeometry.KleinDistance
