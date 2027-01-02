import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.LinearLoop
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.RieszCut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace IndexGeometry.AN10.D01.LinearLoop
open IndexGeometry.AN10.Riesz
universe u
variable {A : Type u} [CStarAlgebra A]

private lemma line (w : ℂ) : ‖w - 1‖ = ‖w‖ ↔ w.re = 1/2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero]
  constructor <;> intro h <;> linarith

private lemma factor (b : A) (z : Circle) (w : ℂ) (hw : (1 - (z : ℂ)) * w = 1) :
    IsUnit (loop b z) ↔ IsUnit (algebraMap ℂ A w - b) := by
  have hn : 1 - (z : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have he : loop b z = (1 - (z : ℂ)) • (algebraMap ℂ A w - b) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, hw, one_smul,
      loop, ← neg_sub 1 (z : ℂ), neg_smul, ← sub_eq_add_neg]
  rw [he]
  exact isUnit_smul_iff (Units.mk0 _ hn) _

theorem gap_iff (b : A) : admissible b ↔ Gap b := by
  constructor
  · intro hb w hw
    rcases lt_trichotomy w.re (1/2) with h|h|h
    · exact Or.inr h
    · have hn : w ≠ 0 := by intro e; simp [e] at h
      let z : Circle := ⟨(w-1)/w, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, (line w).mpr h, div_self (norm_ne_zero_iff.mpr hn)])⟩
      have hz : (1 - (z : ℂ)) * w = 1 := by
        change (1 - (w-1)/w) * w = 1
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hn, sub_sub_cancel]
      exact False.elim (hw ((factor b z w hz).mp (hb z)))
    · exact Or.inl h
  · intro hb z
    by_cases h : 1 - (z : ℂ) = 0
    · simp [loop, ← sub_eq_zero.mp h]
    let w := (1 - (z : ℂ))⁻¹
    have hw : (1 - (z : ℂ)) * w = 1 := mul_inv_cancel₀ h
    apply (factor b z w hw).mpr
    have he : w.re = 1/2 := (line w).mp (by
      rw [show w - 1 = (z : ℂ) * w by linear_combination hw, norm_mul, Circle.norm_coe, one_mul])
    by_contra hn
    rcases hb (show w ∈ spectrum ℂ b from hn) with hr|hl
    · exact (ne_of_gt (show 1/2 < w.re from hr)) he
    · exact (ne_of_lt (show w.re < 1/2 from hl)) he

open scoped CStarAlgebra in
private lemma hUnit {e : A} (he : e * e = e) : IsUnit (e + star e - 1) := by
  have hs : star e * star e = star e := by rw [← star_mul, he]
  apply isUnit_mul_self_iff.mp
  rw [show (e + star e - 1) * (e + star e - 1) =
      1 + star (e - star e) * (e - star e) by
    simp only [star_sub, star_star, sub_mul, add_mul, mul_sub, mul_add, he, hs]
    noncomm_ring]
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right (star_mul_self_nonneg _))

private lemma orthogonalize {e : A} (he : e * e = e) :
    let p := e * Ring.inverse (e + star e - 1)
    p * e = e ∧ e * p = p ∧ p * p = p ∧ star p = p := by
  let h := e + star e - 1
  have hu : IsUnit h := hUnit he
  have hs : star h = h := by simp [h, add_comm]
  have h₁ : h * e = star e * e := by
    rw [show h = e + star e - 1 from rfl, sub_mul, add_mul, he, one_mul]
    abel
  have h₂ : star e * h = star e * e := by
    simpa only [star_mul, star_star, hs] using congrArg star h₁
  let p := e * Ring.inverse h
  have hp : h * p = star e := by
    unfold p
    rw [← mul_assoc, h₁, ← h₂, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  have pe : p * e = e := hu.mul_right_inj.mp (by rw [← mul_assoc, hp, h₁])
  have ep : e * p = p := by unfold p; rw [← mul_assoc, he]
  refine ⟨pe, ep, ?_, ?_⟩
  · change p * (e * Ring.inverse h) = p
    rw [← mul_assoc, pe]
  · change star p = p
    apply hu.mul_left_inj.mp
    rw [show star p * h = e by simpa only [star_mul, hs, star_star] using congrArg star hp]
    unfold p
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

private lemma idemLoop {e : A} (he : e * e = e) : admissible e := by
  intro z
  have prod (x y : ℂ) (h : x * y = 1) :
      (1 + (x-1) • e) * (1 + (y-1) • e) = 1 := by
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, he,
      smul_smul, ← add_smul, add_assoc, ← add_smul,
      show y-1 + (x-1 + (x-1)*(y-1)) = 0 by linear_combination h, zero_smul, add_zero]
  exact isUnit_iff_exists.mpr ⟨1 + ((z : ℂ)⁻¹ - 1) • e,
    prod _ _ (mul_inv_cancel₀ z.coe_ne_zero), prod _ _ (inv_mul_cancel₀ z.coe_ne_zero)⟩

private lemma segment (a b : A)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, admissible (((1 : ℂ)-s) • a + (s : ℂ) • b)) :
    JoinedIn {x | admissible x} a b := by
  exact ⟨⟨⟨fun t => ((1 : ℂ)-(t.val : ℂ)) • a + (t.val : ℂ) • b, by fun_prop⟩,
    by simp, by simp⟩, fun t => h _ t.property⟩

private lemma deformProjection {e p : A} (he : e * e = e) (hp : p * p = p)
    (pe : p * e = e) (ep : e * p = p) : JoinedIn {x | admissible x} e p := by
  apply segment
  intro s _
  apply idemLoop
  rw [mul_add, mul_smul_comm, mul_smul_comm, add_mul, add_mul,
    smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, he, pe, ep, hp,
    ← add_smul, ← add_smul, sub_add_cancel, one_smul, one_smul]

theorem linearLoop : Expected.{u} := by
  intro A _
  have gap : ∀ b : A, admissible b → Gap b := fun b => (gap_iff b).mp
  have idem : ∀ b : A, admissible b → cut b * cut b = cut b :=
    fun b hb => (splitting A b (gap b hb)).1
  constructor
  · have hc : ContinuousOn (cut : A → A) {b | admissible b} :=
      (Riesz.continuity A).mono (fun b hb => gap b hb)
    have hh := (hc.add hc.star).sub (continuousOn_const (c := (1 : A)))
    apply hc.mul
    intro b hb
    have hu := hUnit (idem b hb)
    have hi : ContinuousAt Ring.inverse (cut b + star (cut b) - 1) :=
      NormedRing.inverse_continuousAt hu.unit
    exact hi.comp_continuousWithinAt_of_eq (hh b hb) rfl
  intro b hb
  obtain ⟨pe, ep, pp, ps⟩ := orthogonalize (idem b hb)
  refine ⟨gap b hb, pp, ps, ?_⟩
  have h₁ : JoinedIn {x | admissible x} b (cut b) :=
    segment _ _ fun s hs => (gap_iff _).mpr (deformation A b (gap b hb) s hs)
  have h₂ : JoinedIn {x | admissible x} (cut b) (projection b) :=
    deformProjection (idem b hb) pp pe ep
  obtain ⟨γ,hγ⟩ := h₁.trans h₂
  refine ⟨fun x => loop (γ x.1) x.2, ?_, fun x => hγ x.1 x.2, ?_, ?_, ?_⟩
  · unfold loop
    fun_prop
  · intro t
    simp [loop]
  · intro z
    simp
  · intro z
    simp

end IndexGeometry.AN10.D01.LinearLoop
