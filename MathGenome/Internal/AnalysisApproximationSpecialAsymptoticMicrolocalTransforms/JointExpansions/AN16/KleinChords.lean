import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.KleinChords
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module
noncomputable section
open JointExpansions.AN19 Real
open scoped ContDiff
namespace JointExpansions.AN16.KleinChords

private lemma sq (X : Hyperboloid) : lorentz X.val X.val = -1 := by
  simpa [lorentz, dot, real_inner_self_eq_norm_sq, pow_two] using X.property.1

private lemma small (X : Hyperboloid) : ‖X.val.2‖ < X.val.1 := by
  nlinarith [X.property.1, X.property.2, norm_nonneg X.val.2]

theorem positive : Expected.positive := by
  intro X V hn
  have ht : X.val.1 * V.val.1 = dot X.val.2 V.val.2 := by
    have h : lorentz X.val V.val = 0 := V.property
    unfold lorentz at h
    linarith
  have hx := X.property.2
  have hv : V.val.2 ≠ 0 := by
    intro h
    rw [h, dot, inner_zero_right] at ht
    exact hn (Prod.ext ((mul_eq_zero.mp ht).resolve_left hx.ne') h)
  have hl := (abs_real_inner_le_norm X.val.2 V.val.2).trans_lt
    (mul_lt_mul_of_pos_right (small X) (norm_pos_iff.mpr hv))
  rw [← show X.val.1 * V.val.1 = inner ℝ X.val.2 V.val.2 from ht,
    abs_mul, abs_of_pos hx] at hl
  have hh := (mul_lt_mul_iff_right₀ hx).mp hl
  unfold hyperbolicMetric lorentz dot
  rw [real_inner_self_eq_norm_sq]
  nlinarith [abs_nonneg V.val.1, sq_abs V.val.1]

private lemma proj (X : Hyperboloid) :
    kleinProjection X ∈ kleinDisk ∧ kappaAmbient (kleinProjection X) = X.val := by
  have h := X.property.2
  have e : ‖kleinProjection X‖ = X.val.1⁻¹ * ‖X.val.2‖ := by
    rw [kleinProjection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
  constructor
  · change ‖kleinProjection X‖ < 1
    rw [e, inv_mul_lt_iff₀ h, mul_one]
    exact small X
  have a : 1 - ‖kleinProjection X‖ ^ 2 = (X.val.1⁻¹)^2 := by
    rw [e]
    field_simp
    nlinarith [X.property.1]
  rw [kappaAmbient, a, sqrt_sq (inv_pos.mpr h).le, inv_inv]
  exact Prod.ext (mul_one _) (smul_inv_smul₀ h.ne' _)

private lemma rightInv (x : ↥kleinDisk) : kleinProjection (kappa x) = x.val := by
  have hx : ‖x.val‖ < 1 := x.property
  have h : 0 < 1 - ‖x.val‖ ^ 2 := by nlinarith [norm_nonneg x.val]
  simp [kleinProjection, kappa, kappaAmbient, smul_inv_smul₀ (sqrt_pos.mpr h).ne']

theorem disk : Expected.disk := by
  refine ⟨proj, rightInv, ?_, ?_⟩
  · have h : ∀ x : E 2, 0 < 1 + ‖x‖^2 := fun x => by positivity
    exact (((contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt
      (fun x => (h x).ne')).inv (fun x => (sqrt_pos.mpr (h x)).ne')).smul contDiff_id
  · intro x hx
    change ‖x‖ < 1 at hx
    have h : 0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
    apply ContDiffAt.contDiffWithinAt
    exact (((contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt h.ne').inv
      (sqrt_pos.mpr h).ne').smul (contDiffAt_const.prodMk contDiffAt_id)

private lemma lm (X Y : Minkowski) (a : ℝ) : lorentz X (a • Y) = a * lorentz X Y := by
  simp [lorentz, dot, real_inner_smul_right]
  ring

theorem normal : Expected.normal := by
  intro γ t
  unfold inducedDerivative tangentProjection
  constructor
  · intro h
    exact ⟨-lorentz (γ t).val (deriv (hyperbolicVelocity γ) t), by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h⟩
  · rintro ⟨a, ha⟩
    rw [ha, lm, sq, mul_neg_one, neg_smul, add_neg_cancel]

private lemma comm (X Y : Minkowski) : lorentz X Y = lorentz Y X := by
  unfold lorentz dot
  rw [real_inner_comm, mul_comm]

private lemma la (X Y Z : Minkowski) : lorentz X (Y + Z) = lorentz X Y + lorentz X Z := by
  simp [lorentz, dot, inner_add_right]
  ring

private lemma form {X : Hyperboloid} {V : Minkowski} (ht : lorentz X.val V = 0)
    (hu : lorentz V V = 1) (a b : ℝ) :
    lorentz (a • X.val + b • V) (a • X.val + b • V) = b^2 - a^2 := by
  rw [la, lm, lm, comm _ X.val, comm _ V, la, la, lm, lm, lm, lm,
    comm V X.val, ht, hu, sq]
  ring

private lemma ld {f g : ℝ → Minkowski} {u v : Minkowski} {t : ℝ}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => lorentz (f s) (g s)) (lorentz (f t) v + lorentz u (g t)) t := by
  let A := ContinuousLinearMap.fst ℝ ℝ (E 2)
  let B := ContinuousLinearMap.snd ℝ ℝ (E 2)
  have h := (((A.hasFDerivAt.comp_hasDerivAt t hf).mul
    (A.hasFDerivAt.comp_hasDerivAt t hg)).neg).add
    ((B.hasFDerivAt.comp_hasDerivAt t hf).inner ℝ (B.hasFDerivAt.comp_hasDerivAt t hg))
  convert h using 1
  · rfl
  change -( (f t).1 * v.1) + dot (f t).2 v.2 + (-(u.1 * (g t).1) + dot u.2 (g t).2) =
    -(u.1 * (g t).1 + (f t).1 * v.1) + (dot (f t).2 v.2 + dot u.2 (g t).2)
  ring

variable {γ : ℝ → Hyperboloid}

private lemma vel (h : IsCompleteUnitGeodesic γ) (t : ℝ) :
    HasDerivAt (fun s => (γ s).val) (hyperbolicVelocity γ t) t :=
  (h.1.differentiable (by decide) t).hasDerivAt

private lemma tanG (h : IsCompleteUnitGeodesic γ) (t : ℝ) :
    lorentz (γ t).val (hyperbolicVelocity γ t) = 0 := by
  have e := ld (vel h t) (vel h t)
  simp only [sq] at e
  have a := e.unique (hasDerivAt_const t (-1 : ℝ))
  rw [comm (hyperbolicVelocity γ t)] at a
  linarith

private lemma acc (h : IsCompleteUnitGeodesic γ) (t : ℝ) :
    HasDerivAt (hyperbolicVelocity γ) (γ t).val t := by
  have hd : ContDiff ℝ 1 (hyperbolicVelocity γ) :=
    (contDiff_succ_iff_deriv (n := 1) |>.mp h.1).2.2
  have d := (hd.differentiable (by decide) t).hasDerivAt
  have e := ld (vel h t) d
  simp only [tanG h] at e
  have he := e.unique (hasDerivAt_const t (0 : ℝ))
  obtain ⟨a, ha⟩ := (normal γ t).mp (h.2 t).2
  rw [ha, lm, sq, (h.2 t).1] at he
  have : a = 1 := by linarith
  rwa [ha, this, one_smul] at d

private lemma constant {f : ℝ → Minkowski} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

private lemma formula (h : IsCompleteUnitGeodesic γ) (t : ℝ) :
    (γ t).val = cosh t • (γ 0).val + sinh t • hyperbolicVelocity γ 0 := by
  have h₁ := constant (f := fun s => cosh s • (γ s).val - sinh s • hyperbolicVelocity γ s)
    (fun s => by
      convert ((hasDerivAt_cosh s).smul (vel h s)).sub
        ((hasDerivAt_sinh s).smul (acc h s)) using 1
      module) t
  have h₂ := constant (f := fun s => cosh s • hyperbolicVelocity γ s - sinh s • (γ s).val)
    (fun s => by
      convert ((hasDerivAt_cosh s).smul (acc h s)).sub
        ((hasDerivAt_sinh s).smul (vel h s)) using 1
      module) t
  simp only [cosh_zero, sinh_zero, zero_smul, one_smul, sub_zero] at h₁ h₂
  rw [← h₁, ← h₂]
  calc
    _ = (cosh t ^ 2 - sinh t ^ 2) • (γ t).val := by rw [cosh_sq_sub_sinh_sq, one_smul]
    _ = _ := by module

theorem solution : Expected.solution := by
  intro X V ht hu
  let f : ℝ → Minkowski := fun t => cosh t • X.val + sinh t • V
  let g : ℝ → Minkowski := fun t => sinh t • X.val + cosh t • V
  have hc : ContDiff ℝ 2 f := (contDiff_cosh.smul contDiff_const).add
    (contDiff_sinh.smul contDiff_const)
  have hs (t : ℝ) : -(f t).1 ^ 2 + ‖(f t).2‖ ^ 2 = -1 := by
    have e : lorentz (f t) (f t) = -1 := by
      unfold f
      rw [form (X := X) ht hu]
      linarith [cosh_sq_sub_sinh_sq t]
    simpa [lorentz, dot, real_inner_self_eq_norm_sq, pow_two] using e
  have h0 : f 0 = X.val := by simp [f]
  have hp (t : ℝ) : 0 < (f t).1 := by
    by_contra! hn
    obtain ⟨s, hs'⟩ := intermediate_value_univ t 0 hc.continuous.fst
      (show (0 : ℝ) ∈ Set.Icc (f t).1 (f 0).1 from ⟨hn, by rw [h0]; exact X.property.2.le⟩)
    change (f s).1 = 0 at hs'
    nlinarith [hs s, sq_nonneg ‖(f s).2‖]
  let c : ℝ → Hyperboloid := fun t => ⟨f t, hs t, hp t⟩
  have hv : hyperbolicVelocity c = g := by
    funext t
    exact (((hasDerivAt_cosh t).smul_const X.val).add
      ((hasDerivAt_sinh t).smul_const V)).deriv
  have hc0 : c 0 = X := Subtype.ext h0
  have hv0 : hyperbolicVelocity c 0 = V := by simp [hv, g]
  refine ⟨c, ⟨hc, ?_⟩, hc0, hv0, fun _ => rfl, ?_⟩
  · intro t
    constructor
    · rw [hv]
      unfold g
      rw [form (X := X) ht hu, cosh_sq_sub_sinh_sq]
    · apply (normal c t).mpr
      refine ⟨1, ?_⟩
      rw [one_smul, hv]
      exact (((hasDerivAt_sinh t).smul_const X.val).add
        ((hasDerivAt_cosh t).smul_const V)).deriv
  · intro δ hd hx hy
    funext t
    apply Subtype.ext
    rw [formula hd, hx, hy]

private lemma orth (x : E 2) : ∃ w : Direction 2, dot x w.val = 0 := by
  let L : E 2 →ₗ[ℝ] ℝ := innerₛₗ ℝ x
  have a := L.finrank_range_add_finrank_ker
  have b := L.range.finrank_le
  simp [E] at a b
  have hk : 0 < Module.finrank ℝ L.ker := by linarith only [a,b]
  have : Nontrivial L.ker := Module.finrank_pos_iff.mp hk
  obtain ⟨u, hu⟩ := exists_ne (0 : L.ker)
  have hn : ‖u.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hu (Subtype.ext h))
  refine ⟨⟨‖u.val‖⁻¹ • u.val, ?_⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg
      (norm_nonneg _), inv_mul_cancel₀ hn]
  · have h : inner ℝ x u.val = 0 := u.property
    simp [dot, real_inner_smul_right, h]

private lemma unitW (w : Direction 2) : ‖w.val‖ = 1 := by
  simp

private def plane (w : Direction 2) (p : ℝ) : Minkowski →ₗ[ℝ] ℝ where
  toFun X := dot X.2 w.val - p * X.1
  map_add' X Y := by simp [dot, inner_add_left]; ring
  map_smul' a X := by simp [dot, real_inner_smul_left]; ring

private lemma planeSpan {X : Hyperboloid} {V : Minkowski} {w : Direction 2} {p : ℝ}
    (ht : lorentz X.val V = 0) (hu : lorentz V V = 1)
    (hx : plane w p X.val = 0) (hv : plane w p V = 0) :
    Submodule.span ℝ {X.val, V} = (plane w p).ker := by
  have hi : LinearIndependent ℝ ![X.val, V] := by
    apply linearIndependent_fin2.mpr
    change V ≠ 0 ∧ ∀ a : ℝ, a • V ≠ X.val
    constructor
    · rintro rfl
      simp [lorentz, dot] at hu
    · intro a ha
      have h := lm X.val V a
      rw [ha, sq, ht, mul_zero] at h
      norm_num at h
  have hr := finrank_span_eq_card hi
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at hr
  have hs : (plane w p).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨(0, a • w.val), by
      simp [plane, dot, real_inner_smul_left]⟩
  have hk := (plane w p).finrank_range_add_finrank_ker
  rw [hs] at hk
  simp [Minkowski, Module.finrank_prod, E] at hk
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  rotate_left
  · rw [hr]; linarith only [hk]
  apply Submodule.span_le.mpr
  rintro Z (rfl | h)
  · exact hx
  · rw [Set.mem_singleton_iff.mp h]
    exact hv

private lemma negative (X Y : Hyperboloid) : lorentz X.val Y.val < 0 := by
  have h := (real_inner_le_norm X.val.2 Y.val.2).trans_lt
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (small X).le (small Y)
      (norm_nonneg _) X.property.2)
  unfold lorentz dot
  linarith

private lemma full {w : Direction 2} {p : ℝ} (h : IsCompleteUnitGeodesic γ)
    (hx : plane w p (γ 0).val = 0) (hv : plane w p (hyperbolicVelocity γ 0) = 0) :
    Set.range γ = {X | dot X.val.2 w.val = p * X.val.1} := by
  have ht := tanG h 0
  have hu := (h.2 0).1
  ext Y
  change Y ∈ Set.range γ ↔ dot Y.val.2 w.val = p * Y.val.1
  rw [← sub_eq_zero]
  change _ ↔ Y.val ∈ (plane w p).ker
  rw [← planeSpan ht hu hx hv, Submodule.mem_span_pair]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, _, (formula h t).symm⟩
  · rintro ⟨a, b, he⟩
    have ha := negative (γ 0) Y
    rw [← he, la, lm, lm, sq, ht] at ha
    have hb := sq Y
    rw [← he, form ht hu] at hb
    have hc : cosh (arsinh b) = a := by
      rw [cosh_arsinh, show 1 + b ^ 2 = a ^ 2 by linarith, sqrt_sq (by linarith)]
    refine ⟨arsinh b, Subtype.ext ?_⟩
    rw [formula h, hc, sinh_arsinh, he]

private lemma projectPlane (X : Hyperboloid) (w : Direction 2) (p : ℝ) :
    dot (kleinProjection X) w.val = p ↔ dot X.val.2 w.val = p * X.val.1 := by
  have h := X.property.2
  unfold kleinProjection dot
  rw [real_inner_smul_left]
  field_simp

private lemma bij {w : Direction 2} {p : ℝ}
    (he : Set.range γ = {X | dot X.val.2 w.val = p * X.val.1}) :
    Set.BijOn kleinProjection (Set.range γ) {x ∈ kleinDisk | dot x w.val = p} := by
  rw [he]
  refine ⟨fun X hx => ⟨(proj X).1, (projectPlane X w p).mpr hx⟩, ?_, ?_⟩
  · intro X _ Y _ h
    exact Subtype.ext ((proj X).2.symm.trans ((congrArg kappaAmbient h).trans (proj Y).2))
  · rintro x ⟨hx, hp⟩
    have hr := rightInv ⟨x, hx⟩
    exact ⟨_, (projectPlane _ w p).mp (hr.symm ▸ hp : dot (kleinProjection (kappa ⟨x,hx⟩)) w.val = p), hr⟩

theorem chords : Expected.chords := by
  constructor
  · intro c
    let X := c.val 0
    let V := hyperbolicVelocity c.val 0
    obtain ⟨w, hw⟩ := orth (V.2 - V.1 • kleinProjection X)
    let p := dot (kleinProjection X) w.val
    have hp : |p| < 1 := by
      have h := abs_real_inner_le_norm (kleinProjection X) w.val
      rw [unitW, mul_one] at h
      exact h.trans_lt (proj X).1
    have hx : plane w p X.val = 0 := sub_eq_zero.mpr ((projectPlane X w p).mp rfl)
    have hv : plane w p V = 0 := by
      unfold dot at hw
      rw [inner_sub_left, real_inner_smul_left, mul_comm V.1] at hw
      exact hw
    have he := full c.property hx hv
    exact ⟨w, p, hp, he, bij he⟩
  · intro w p hp
    obtain ⟨u, hu⟩ := orth w.val
    have hm : p • w.val ∈ kleinDisk := by
      change ‖p • w.val‖ < 1
      rwa [norm_smul, unitW, mul_one, Real.norm_eq_abs]
    let X := kappa ⟨p • w.val, hm⟩
    let V : Minkowski := (0, u.val)
    have ht : V ∈ hyperbolicTangent X := by
      change lorentz (kappaAmbient (p • w.val)) (0, u.val) = 0
      unfold dot at hu
      simp [lorentz, kappaAmbient, dot, real_inner_smul_left, hu]
    have hv : lorentz V V = 1 := by simp [V, lorentz, dot]
    obtain ⟨δ, hd, h0, h1, _⟩ := solution X V ht hv
    have hx : plane w p (δ 0).val = 0 := by
      rw [h0]
      apply sub_eq_zero.mpr
      apply (projectPlane X w p).mp
      rw [show kleinProjection X = p • w.val from rightInv _]
      simp [dot, real_inner_smul_left]
    have hy : plane w p (hyperbolicVelocity δ 0) = 0 := by
      rw [h1]
      unfold dot at hu
      rw [real_inner_comm] at hu
      simp [plane, V, dot, hu]
    have he := full hd hx hy
    exact ⟨⟨δ, hd⟩, he, bij he⟩

end JointExpansions.AN16.KleinChords
