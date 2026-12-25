import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C03_02
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Basic.Real.Pointwise

namespace JointGeometry.GEO13

open MvPolynomial
open scoped Pointwise

open private const_mul_mem from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C03_02

local notation "Poly[" n "]" => MvPolynomial (Fin n) ℝ

variable {n : ℕ} {M : Set Poly[n]}

private theorem nonneg_smul_mem (hM : IsQuadraticModule M) {r : ℝ} (hr : 0 ≤ r)
    {a : Poly[n]} (ha : a ∈ M) : r • a ∈ M := by
  simpa only [smul_eq_C_mul] using const_mul_mem hM hr ha

private theorem nonneg_const_mem (hM : IsQuadraticModule M) {r : ℝ} (hr : 0 ≤ r) :
    (C r : Poly[n]) ∈ M := by
  simpa only [smul_eq_C_mul, mul_one] using nonneg_smul_mem hM hr hM.1

private theorem const_nonneg_of_mem (hM : IsQuadraticModule M)
    (hArch : HasArchimedeanProperty M) {f : Poly[n]} (hf : f ∉ M)
    {r : ℝ} (hr : (C r : Poly[n]) ∈ M) : 0 ≤ r := by
  by_contra! hneg
  obtain ⟨N, hN, hb, _⟩ := hArch f
  have hscale : 0 ≤ -N / r := (div_pos_of_neg_of_neg (neg_lt_zero.mpr hN) hneg).le
  have hNC : (C (-N) : Poly[n]) ∈ M := by
    simpa only [smul_eq_C_mul, ← map_mul, div_mul_cancel₀ _ hneg.ne] using
      nonneg_smul_mem hM hscale hr
  apply hf
  simpa only [← add_assoc, ← map_add, neg_add_cancel, map_zero, zero_add] using hM.2.1 hNC hb

private def moduleUpperBounds (M : Set Poly[n]) (a : Poly[n]) : Set ℝ :=
  {r | C r - a ∈ M}

private noncomputable def moduleGauge (M : Set Poly[n]) (a : Poly[n]) : ℝ :=
  sInf (moduleUpperBounds M a)

private theorem bounds_nonempty (hArch : HasArchimedeanProperty M) (a : Poly[n]) :
    (moduleUpperBounds M a).Nonempty := by
  obtain ⟨N, _, _, h⟩ := hArch a
  exact ⟨N, h⟩

private theorem bounds_bddBelow (hM : IsQuadraticModule M) (hArch : HasArchimedeanProperty M)
    {f : Poly[n]} (hf : f ∉ M) (a : Poly[n]) : BddBelow (moduleUpperBounds M a) := by
  obtain ⟨N, _, hN, _⟩ := hArch a
  refine ⟨-N, fun r hr => ?_⟩
  change C r - a ∈ M at hr
  have hconst : (C (r + N) : Poly[n]) ∈ M := by
    simpa only [sub_add_add_cancel, ← map_add] using hM.2.1 hr hN
  exact neg_le_iff_add_nonneg.mpr (const_nonneg_of_mem hM hArch hf hconst)

private theorem gauge_const (hM : IsQuadraticModule M) (hArch : HasArchimedeanProperty M)
    {f : Poly[n]} (hf : f ∉ M) (t : ℝ) : moduleGauge M (C t) = t := by
  have ht : t ∈ moduleUpperBounds M (C t) := by
    change C t - C t ∈ M
    simpa only [sub_self, map_zero] using nonneg_const_mem hM (le_refl (0 : ℝ))
  refine le_antisymm (csInf_le (bounds_bddBelow hM hArch hf _) ht) (le_csInf ⟨t, ht⟩ ?_)
  intro r hr
  change C r - C t ∈ M at hr
  rw [← map_sub] at hr
  exact sub_nonneg.mp (const_nonneg_of_mem hM hArch hf hr)

private theorem gauge_add_le (hM : IsQuadraticModule M) (hArch : HasArchimedeanProperty M)
    {f : Poly[n]} (hf : f ∉ M) (a b : Poly[n]) :
    moduleGauge M (a + b) ≤ moduleGauge M a + moduleGauge M b := by
  have bound_add {r s : ℝ} (hr : r ∈ moduleUpperBounds M a)
      (hs : s ∈ moduleUpperBounds M b) : moduleGauge M (a + b) ≤ r + s := by
    apply csInf_le (bounds_bddBelow hM hArch hf _)
    change C (r + s) - (a + b) ∈ M
    rw [map_add, add_sub_add_comm]
    exact hM.2.1 hr hs
  have bound_add_gauge {r : ℝ} (hr : r ∈ moduleUpperBounds M a) :
      moduleGauge M (a + b) ≤ r + moduleGauge M b := by
    rw [add_comm r, ← sub_le_iff_le_add]
    exact le_csInf (bounds_nonempty hArch b) fun s hs =>
      sub_le_iff_le_add.mpr ((bound_add hr hs).trans_eq (add_comm r s))
  rw [← sub_le_iff_le_add]
  exact le_csInf (bounds_nonempty hArch a) fun r hr => sub_le_iff_le_add.mpr (bound_add_gauge hr)

private theorem gauge_smul (hM : IsQuadraticModule M) (c : ℝ) (hc : 0 < c) (a : Poly[n]) :
    moduleGauge M (c • a) = c * moduleGauge M a := by
  have scale_bound {d r : ℝ} (hd : 0 ≤ d) {b : Poly[n]}
      (hr : r ∈ moduleUpperBounds M b) : d * r ∈ moduleUpperBounds M (d • b) := by
    change C (d * r) - d • b ∈ M
    rw [map_mul, ← smul_eq_C_mul, ← smul_sub]
    exact nonneg_smul_mem hM hd hr
  have bounds_eq : moduleUpperBounds M (c • a) = c • moduleUpperBounds M a := by
    ext r
    constructor
    · intro hr
      have hs := scale_bound (inv_nonneg.mpr hc.le) hr
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hs
      exact ⟨c⁻¹ * r, hs, by simp [hc.ne']⟩
    · rintro ⟨s, hs, rfl⟩
      exact scale_bound hc.le hs
  unfold moduleGauge
  rw [bounds_eq, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

/-- A quadratic module with the ball bound admits a normalized positive
linear functional separating any polynomial outside the module. -/
theorem exists_separating_state (M : Set Poly[n]) (hM : IsQuadraticModule M)
    {B : ℝ} (hB : 0 < B) (hball : C B - (∑ j : Fin n, X j ^ 2) ∈ M)
    (f : Poly[n]) (hf : f ∉ M) :
    ∃ L : Poly[n] →ₗ[ℝ] ℝ, L 1 = 1 ∧ (∀ m ∈ M, 0 ≤ L m) ∧ L f ≤ 0 := by
  have hArch := (archimedean_iff_ball M hM).mpr ⟨B, hB, hball⟩
  have hzero : (0 : Poly[n]) ∈ M := by
    simpa only [map_zero] using nonneg_const_mem hM (le_refl (0 : ℝ))
  have hnegf : -f ≠ 0 := by
    intro h
    exact hf ((neg_eq_zero.mp h).symm ▸ hzero)
  have hpneg : 0 ≤ moduleGauge M (-f) := by
    refine le_csInf (bounds_nonempty hArch (-f)) fun r hr => ?_
    change C r - -f ∈ M at hr
    by_contra! h
    apply hf
    have hcontra := hM.2.1 (nonneg_const_mem hM (neg_nonneg.mpr h.le)) hr
    simpa only [sub_neg_eq_add, ← add_assoc, ← map_add, neg_add_cancel, map_zero, zero_add]
      using hcontra
  let l : Poly[n] →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (-f) (moduleGauge M (-f)) hnegf
  have hdom : ∀ x : l.domain, l x ≤ moduleGauge M x := by
    rintro ⟨x, hx⟩
    change x ∈ Submodule.span ℝ {-f} at hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change l ⟨c • -f, _⟩ ≤ moduleGauge M (c • -f)
    have hvalue : l ⟨c • -f, hx⟩ = (RingHom.id ℝ) c • moduleGauge M (-f) := by
      exact LinearPMap.mkSpanSingleton'_apply _ _ _ _ _
    rw [hvalue, RingHom.id_apply, smul_eq_mul]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hsum := gauge_add_le hM hArch hf (-f) f
      rw [neg_add_cancel, ← map_zero C, gauge_const hM hArch hf] at hsum
      rw [show c • -f = (-c) • f by rw [smul_neg, neg_smul],
        gauge_smul hM (-c) (neg_pos.mpr hc)]
      calc
        c * moduleGauge M (-f) = (-c) * (-moduleGauge M (-f)) := by rw [neg_mul, mul_neg, neg_neg]
        _ ≤ (-c) * moduleGauge M f :=
          mul_le_mul_of_nonneg_left (neg_le_iff_add_nonneg'.mpr hsum) (neg_pos.mpr hc).le
    · simp only [zero_mul, zero_smul, ← map_zero C, gauge_const hM hArch hf, le_refl]
    · rw [gauge_smul hM c hc]
  obtain ⟨L, hLextends, hLdom⟩ :=
    exists_extension_of_le_sublinear l (moduleGauge M) (fun c hc a => gauge_smul hM c hc a)
      (gauge_add_le hM hArch hf) hdom
  have hLconst (t : ℝ) : L (C t) ≤ t :=
    (hLdom (C t)).trans_eq (gauge_const hM hArch hf t)
  refine ⟨L, le_antisymm (by simpa only [map_one] using hLconst 1) ?_, ?_, ?_⟩
  · have h := hLconst (-1)
    rw [map_neg, map_one, map_neg] at h
    exact neg_le_neg_iff.mp h
  · intro m hm
    have hbound : 0 ∈ moduleUpperBounds M (-m) := by
      change C 0 - -m ∈ M
      simpa only [map_zero, zero_sub, neg_neg] using hm
    have h := (hLdom (-m)).trans (csInf_le (bounds_bddBelow hM hArch hf _) hbound)
    rwa [map_neg, neg_nonpos] at h
  · have h := hLextends ⟨-f, Submodule.mem_span_singleton_self _⟩
    change L (-f) = l ⟨-f, _⟩ at h
    have hvalue : l ⟨-f, Submodule.mem_span_singleton_self _⟩ = moduleGauge M (-f) :=
      LinearPMap.mkSpanSingleton_apply ℝ ℝ hnegf _
    rw [hvalue, map_neg] at h
    exact neg_nonneg.mp (h.symm ▸ hpneg)

end JointGeometry.GEO13
