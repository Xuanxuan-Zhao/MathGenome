import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SeparatingHeight
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeApprox
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolynomialGrowth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealInstance
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set MvPolynomial Metric Filter
open scoped ContDiff Topology

namespace JointGeometry.SeparatingHeight

open RealAffine OrderedRing
open Specs.JointGeometry.RelativeApprox
open private smooth_eval QuotientIn QuotientIn.add from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeApprox
open private quantifyBlock realize_quantifyBlock from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_QE

noncomputable section

private def radiusSq (n : ℕ) : Poly n := ∑ j, X j ^ 2

@[simp] private theorem eval_radiusSq {n : ℕ} (x : Point n) :
    eval x (radiusSq n) = ∑ j, x j ^ 2 := by simp [radiusSq]

private theorem radiusSq_nonneg {n : ℕ} (x : Point n) : 0 ≤ eval x (radiusSq n) := by
  rw [eval_radiusSq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private theorem compact_sublevel {n : ℕ} (r : ℝ) :
    IsCompact {x : Point n | eval x (radiusSq n) ≤ r} := by
  let B := |r| + 1
  apply isCompact_Icc.of_isClosed_subset
    (s := Icc (fun _ : Fin n => -B) (fun _ => B))
    (isClosed_le (smooth_eval (radiusSq n)).continuous continuous_const)
  intro x hx
  change eval x (radiusSq n) ≤ r at hx
  rw [eval_radiusSq] at hx
  have hcoord (j : Fin n) : |x j| ≤ B := by
    have hj := (Finset.single_le_sum (f := fun i : Fin n => x i ^ 2)
      (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)).trans hx
    by_contra! hn
    dsimp [B] at hn
    nlinarith [sq_abs (x j), abs_nonneg r, le_abs_self r, sq_nonneg (|x j| - 1)]
  exact ⟨fun j => (abs_le.mp (hcoord j)).1, fun j => (abs_le.mp (hcoord j)).2⟩

private theorem sphere_nonempty {n : ℕ} (i : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    {x : Point n | eval x (radiusSq n) = r}.Nonempty := by
  refine ⟨Pi.single i (Real.sqrt r), ?_⟩
  change eval _ _ = _
  rw [eval_radiusSq, Finset.sum_eq_single i]
  · simpa using Real.sq_sqrt hr
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem polynomialAtom {n : ℕ} (s : Sign) (p : Poly n) :
    ∃ φ : Formula ℝ n, ∀ x, φ.realize (RingHom.id ℝ) x ↔ s.holds (eval x p) := by
  obtain ⟨t, rfl⟩ := Term.toPolynomial_surjective p
  refine ⟨.atom s t, fun x => ?_⟩
  change s.holds (t.eval (RingHom.id ℝ) x) ↔ _
  rw [← Term.eval_toPolynomial (RingHom.id ℝ) x]
  simp

/-- The reciprocal of the minimum is characterized by an attained value and
the absence of a smaller value on the same sphere. -/
private theorem reciprocalMinimum_semialgebraic {n : ℕ} (g : Poly n) (a : ℝ)
    (f : {z : Point 1 // z 0 ∈ Ioi a} → ℝ)
    (hf : ∀ z, ∃ x : Point n, eval x (radiusSq n) = z.val 0 ∧
      0 < eval x g ∧ f z * eval x g = 1 ∧
      ∀ y : Point n, eval y (radiusSq n) = z.val 0 → eval x g ≤ eval y g) :
    IsSemialgebraicMap (fun z (_ : Fin 1) => f z) := by
  let r : Poly (2 + n) := X (Fin.castAdd n (0 : Fin 2))
  let t : Poly (2 + n) := X (Fin.castAdd n (1 : Fin 2))
  let R := rename (Fin.natAdd 2) (radiusSq n)
  let G := rename (Fin.natAdd 2) g
  obtain ⟨tail, htail⟩ := polynomialAtom .positive (X (0 : Fin 2) - C a)
  obtain ⟨sphere, hsphere⟩ := polynomialAtom .zero (R - r)
  obtain ⟨root, hroot⟩ := polynomialAtom .zero (t * G - 1)
  obtain ⟨smaller, hsmaller⟩ := polynomialAtom .negative (t * G - 1)
  let φ := tail.conj ((quantifyBlock n (sphere.conj root)).conj
    (.neg (quantifyBlock n (sphere.conj smaller))))
  refine ⟨GEO13_QE.eliminate φ, GEO13_QE.eliminate_isQF φ, fun z => ?_⟩
  rw [GEO13_QE.eliminate_realize]
  have hr (x : Point n) : sphere.realize (RingHom.id ℝ) (Fin.append z x) ↔
      eval x (radiusSq n) = z 0 := by
    rw [hsphere]
    simp [Sign.holds, R, r, eval_rename, Function.comp_def, sub_eq_zero]
  have he (x : Point n) : root.realize (RingHom.id ℝ) (Fin.append z x) ↔
      z 1 * eval x g = 1 := by
    rw [hroot]
    simp [Sign.holds, t, G, eval_rename, Function.comp_def, sub_eq_zero]
  have hl (x : Point n) : smaller.realize (RingHom.id ℝ) (Fin.append z x) ↔
      z 1 * eval x g < 1 := by
    rw [hsmaller]
    simp [Sign.holds, t, G, eval_rename, Function.comp_def, sub_neg]
  have ht : tail.realize (RingHom.id ℝ) z ↔ a < z 0 := by
    rw [htail]
    simp [Sign.holds, sub_pos]
  change (∃ w : {z : Point 1 // z 0 ∈ Ioi a}, Fin.append w.val (fun _ : Fin 1 => f w) = z) ↔
    tail.realize (RingHom.id ℝ) z ∧
      (quantifyBlock n (sphere.conj root)).realize (RingHom.id ℝ) z ∧
      ¬ (quantifyBlock n (sphere.conj smaller)).realize (RingHom.id ℝ) z
  rw [ht, realize_quantifyBlock, realize_quantifyBlock]
  simp only [show ∀ x : Point n, (sphere.conj root).realize (RingHom.id ℝ) (Fin.append z x) ↔
    eval x (radiusSq n) = z 0 ∧ z 1 * eval x g = 1 from fun x => and_congr (hr x) (he x),
    show ∀ x : Point n, (sphere.conj smaller).realize (RingHom.id ℝ) (Fin.append z x) ↔
    eval x (radiusSq n) = z 0 ∧ z 1 * eval x g < 1 from fun x => and_congr (hr x) (hl x)]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨x, hx, hp, heq, hmin⟩ := hf w
    change w.val 0 ∈ Ioi a ∧ (∃ y, eval y (radiusSq n) = w.val 0 ∧
      f w * eval y g = 1) ∧ ¬ ∃ y, eval y (radiusSq n) = w.val 0 ∧ f w * eval y g < 1
    refine ⟨w.property, ⟨x, hx, heq⟩, ?_⟩
    rintro ⟨y, hy, hylt⟩
    have hfpos : 0 < f w := by nlinarith
    linarith [mul_le_mul_of_nonneg_left (hmin y hy) hfpos.le]
  · rintro ⟨hz, ⟨x, hx, hxe⟩, hsmall⟩
    let w : {z : Point 1 // z 0 ∈ Ioi a} := ⟨fun _ => z 0, hz⟩
    obtain ⟨y, hy, hypos, hye, hmin⟩ := hf w
    change eval y (radiusSq n) = z 0 at hy
    have hxy := hmin x hx
    have hxpos := hypos.trans_le hxy
    have hzpos : 0 < z 1 := by nlinarith
    have hle : 1 ≤ z 1 * eval y g :=
      le_of_not_gt fun h => hsmall ⟨y, hy, h⟩
    have hzye : z 1 * eval y g = 1 :=
      le_antisymm ((mul_le_mul_of_nonneg_left hxy hzpos.le).trans_eq hxe) hle
    have hz1 : f w = z 1 := mul_right_cancel₀ hypos.ne' (hye.trans hzye.symm)
    refine ⟨w, ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact hz1

private theorem eventually_large_product {n : ℕ} {P : Set (Point n)} (hP : IsCompact P)
    (g : Poly n) (hg : ∀ x ∉ P, 0 < eval x g) :
    ∃ (N : ℕ) (b : ℝ), ∀ x : Point n, b < eval x (radiusSq n) →
      1 ≤ eval x g * (1 + eval x (radiusSq n)) ^ N := by
  cases n with
  | zero =>
    exact ⟨0, 0, fun x hx => by simp at hx⟩
  | succ n =>
    obtain ⟨B, hB⟩ := hP.exists_bound_of_continuousOn
      (smooth_eval (radiusSq (n + 1))).continuous.continuousOn
    let a := max 1 B
    let D := {z : Point 1 // z 0 ∈ Ioi a}
    have hmin (z : D) : ∃ x : Point (n + 1), eval x (radiusSq (n + 1)) = z.val 0 ∧
        0 < eval x g ∧ ∀ y : Point (n + 1), eval y (radiusSq (n + 1)) = z.val 0 →
          eval x g ≤ eval y g := by
      have hz : 1 < z.val 0 := (le_max_left _ _).trans_lt z.property
      have hK : IsCompact {x : Point (n + 1) | eval x (radiusSq (n + 1)) = z.val 0} :=
        (compact_sublevel (z.val 0)).of_isClosed_subset
          (isClosed_eq (smooth_eval (radiusSq (n + 1))).continuous continuous_const)
          (fun _ hx => le_of_eq hx)
      obtain ⟨x, hx, hxmin⟩ := hK.exists_isMinOn
        (sphere_nonempty 0 (by linarith)) (smooth_eval g).continuous.continuousOn
      refine ⟨x, hx, hg x (fun hxP => ?_), fun y hy => hxmin hy⟩
      have h := hB x hxP
      change eval x (radiusSq (n + 1)) = z.val 0 at hx
      rw [Real.norm_eq_abs, abs_of_nonneg (radiusSq_nonneg x), hx] at h
      exact z.property.not_ge (h.trans (le_max_right _ _))
    choose x hx hxpos hsmall using hmin
    let f : D → ℝ := fun z => (eval (x z) g)⁻¹
    have hf : IsSemialgebraicMap (fun z (_ : Fin 1) => f z) :=
      reciprocalMinimum_semialgebraic g a f fun z =>
        ⟨x z, hx z, hxpos z, inv_mul_cancel₀ (hxpos z).ne', hsmall z⟩
    obtain ⟨N, _, b, hb, hbound⟩ :=
      GEO13_PolynomialGrowth.semialgebraic_polynomial_growth a f hf
    refine ⟨N, b, fun y hy => ?_⟩
    let z : D := ⟨fun _ => eval y (radiusSq (n + 1)), hb.trans_lt hy⟩
    have h := hbound z hy
    rw [abs_of_pos (inv_pos.mpr (hxpos z))] at h
    have h' : 1 ≤ z.val 0 ^ N * eval (x z) g :=
      (div_le_iff₀ (hxpos z)).mp (by simpa only [one_div] using h)
    have hbase : 0 ≤ z.val 0 := radiusSq_nonneg y
    change 1 ≤ eval y g * (1 + z.val 0) ^ N
    calc
      1 ≤ z.val 0 ^ N * eval (x z) g := h'
      _ ≤ (1 + z.val 0) ^ N * eval y g := by
        exact mul_le_mul (pow_le_pow_left₀ hbase (by linarith) N)
          (hsmall z y rfl) (hxpos z).le (by positivity)
      _ = _ := mul_comm _ _

private theorem positive_baseline {n : ℕ} {P T : Set (Point n)} (hP : IsCompact P)
    (hT : IsClosed T) (hdisj : Disjoint T P) (g : Poly n) (hgP : g ∈ vanishingIdeal P)
    (hgn : ∀ x, 0 ≤ eval x g) (hgp : ∀ x ∉ P, 0 < eval x g) :
    ∃ u : Point n → ℝ, ContDiff ℝ ∞ u ∧ QuotientIn (vanishingIdeal P) u ∧
      (∀ x ∈ P, u x = 0) ∧ (∀ x ∈ T, 2 ≤ u x) := by
  obtain ⟨N, b, hlarge⟩ := eventually_large_product hP g hgp
  let K := {x : Point n | eval x (radiusSq n) ≤ b} ∩ T
  have hcK : IsCompact K := (compact_sublevel b).inter_right hT
  -- Use compactness to control the part of the complement inside the growth threshold.
  obtain ⟨c, hc, hc1, hcg⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ K, c ≤ eval x g := by
    by_cases hne : K.Nonempty
    · obtain ⟨y, hy, hmin⟩ := hcK.exists_isMinOn hne (smooth_eval g).continuous.continuousOn
      have hgy := hgp y (fun hp => Set.disjoint_left.mp hdisj hy.2 hp)
      exact ⟨min 1 (eval y g), lt_min zero_lt_one hgy, min_le_left _ _,
        fun x hx => (min_le_right _ _).trans (hmin hx)⟩
    · exact ⟨1, zero_lt_one, le_rfl, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let B : Poly n := (1 + radiusSq n) ^ N
  let A : Poly n := g * B
  have hB (x : Point n) : 1 ≤ eval x B := by
    simp only [B, map_pow, map_add, map_one]
    exact one_le_pow₀ (by linarith [radiusSq_nonneg x])
  have hA (x : Point n) : 0 ≤ eval x A := by
    simp only [A, map_mul]
    exact mul_nonneg (hgn x) (zero_le_one.trans (hB x))
  have hAT (x : Point n) (hx : x ∈ T) : c ≤ eval x A := by
    by_cases hb : eval x (radiusSq n) ≤ b
    · exact (hcg x ⟨hb, hx⟩).trans (by
        simpa only [A, map_mul, mul_one] using mul_le_mul_of_nonneg_left (hB x) (hgn x))
    · exact hc1.trans (by simpa [A, B] using hlarge x (lt_of_not_ge hb))
  let d := A + C c
  let p := C 4 * A
  have hd (x : Point n) : 0 < eval x d := by
    simp only [d, map_add, eval_C]
    linarith [hA x]
  have hp : p ∈ vanishingIdeal P :=
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hgP)
  let u := fun x => eval x p / eval x d
  refine ⟨u, (smooth_eval p).div (smooth_eval d) (fun x => (hd x).ne'),
    ⟨p, d, hp, hd, fun _ => rfl⟩, ?_, ?_⟩
  · intro x hx
    simp [u, mem_vanishingIdeal.mp hp x hx]
  · intro x hx
    apply (le_div_iff₀ (hd x)).mpr
    simp only [p, d, map_mul, map_add, eval_C]
    linarith [hAT x hx]

private theorem squared_equations {n m : ℕ} {P : Set (Point n)} (hP : isAlgebraic P)
    (p : Fin m → Poly n) (hp : Ideal.span (range p) = vanishingIdeal P) :
    ∃ g : Poly n, g ∈ vanishingIdeal P ∧
      (∀ x, 0 ≤ eval x g) ∧ (∀ x ∉ P, 0 < eval x g) := by
  let g : Poly n := ∑ j, p j ^ 2
  have hgen (j : Fin m) : p j ∈ vanishingIdeal P := hp ▸ Ideal.subset_span (mem_range_self j)
  refine ⟨g, ?_, ?_, ?_⟩
  · exact (vanishingIdeal P).sum_mem fun j _ =>
      pow_two (p j) ▸ Ideal.mul_mem_right _ _ (hgen j)
  · intro x
    simp only [g, map_sum, map_pow]
    exact Finset.sum_nonneg fun j _ => sq_nonneg (eval x (p j))
  · intro x hx
    have hsome : ∃ j, eval x (p j) ≠ 0 := by
      by_contra! hall
      have hk : Ideal.span (range p) ≤ RingHom.ker (eval x) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact hall j
      apply hx
      rw [← zariskiClosure_eq hP]
      exact fun q hq => hk (hp ▸ hq)
    obtain ⟨j, hj⟩ := hsome
    simp only [g, map_sum, map_pow]
    exact (sq_pos_of_ne_zero hj).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (eval x (p j))) (Finset.mem_univ j))

private theorem branchCutoff {n : ℕ} {S T : Set (Point n)} (hS : IsCompact S)
    (hT : IsClosed T) (hST : Disjoint S T) :
    ∃ χ : Point n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x ∈ S, χ =ᶠ[𝓝 x] fun _ => 1) ∧ (∀ x ∈ T, χ x = 0) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball (0 : Point n)
  let U := ball (0 : Point n) R ∩ Tᶜ
  have hU : IsOpen U := isOpen_ball.inter hT.isOpen_compl
  have hSU : S ⊆ U := fun x hx => ⟨hR hx, fun ht => Set.disjoint_left.mp hST hx ht⟩
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hU hSU
  obtain ⟨χ, hχ, _, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff hU isClosed_cthickening hsub (n := (⊤ : ℕ∞))
  refine ⟨χ, hχ, ?_, ?_, ?_⟩
  · apply (isCompact_closedBall (0 : Point n) R).of_isClosed_subset isClosed_closure
    change closure (Function.support χ) ⊆ _
    rw [hsupp]
    exact closure_minimal (fun _ hx => ball_subset_closedBall hx.1) isClosed_closedBall
  · intro x hx
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ S hx)] with y hy
    exact (hone y).mp (thickening_subset_cthickening δ S hy)
  · intro x hx
    apply Function.notMem_support.mp
    rw [hsupp]
    exact fun h => h.2 hx

/-- A rational height with a globally positive denominator, interpolating the
preserved algebraic slice and separating the compact branch from its complement. -/
theorem separatingHeight : Specs.JointGeometry.SeparatingHeight.SeparatingHeightStatement := by
  intro n Z S P height _ _ hS hT hPS hP ha hn hheight ε hε
  obtain ⟨m, p, hp⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (vanishingIdeal P))
  obtain ⟨g, hg, hgn, hgp⟩ := squared_equations ha p hp
  have hdisj : Disjoint S (Z \ S) := Set.disjoint_left.mpr (fun _ hs ht => ht.2 hs)
  obtain ⟨u, hu, hur, huP, huT⟩ :=
    positive_baseline hP hT (hdisj.symm.mono_right hPS) g hg hgn hgp
  obtain ⟨χ, hχ, hχc, hχS, hχT⟩ := branchCutoff hS hT hdisj
  let F : Point n → ℝ := fun x => χ x * (height x - u x)
  have hF : ContDiff ℝ ∞ F := hχ.mul (height.contDiff.sub hu)
  have hFzero (x : Point n) (hx : x ∈ P) : F x = 0 := by simp [F, hheight x hx, huP x hx]
  have hFc : HasCompactSupport F := hχc.mul_right
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn
    (continuous_id : Continuous (id : Point n → Point n)).continuousOn
  have hbox (x : Point n) (hx : x ∈ S) :
      x ∈ Icc (fun _ : Fin n => -R) (fun _ => R) := by
    have hj (j : Fin n) : |x j| ≤ R :=
      (Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j).trans (hR x hx)
    exact ⟨fun j => (abs_le.mp (hj j)).1, fun j => (abs_le.mp (hj j)).2⟩
  obtain ⟨q, d, hq, hd, hglobal, hlocal⟩ := RelativeApprox.quotientApproximation
    p F hP ha hn hp hF hFzero hFc (fun _ => -R) (fun _ => R) 1 ε zero_lt_one hε
  let v : Point n → ℝ := fun x => eval x q / eval x d
  have hv : ContDiff ℝ ∞ v := (smooth_eval q).div (smooth_eval d) (fun x => (hd x).ne')
  obtain ⟨Q, D, hQ, hD, hrepr⟩ := QuotientIn.add hur
    (show QuotientIn (vanishingIdeal P) v from ⟨q, d, hq, hd, fun _ => rfl⟩)
  refine ⟨Q, D, hQ, hD, ?_, ?_⟩
  · intro x hx
    rw [← hrepr x]
    have hFx : F x = 0 := by simp [F, hχT x hx]
    have hvx : |v x| < 1 := by simpa only [hFx, sub_zero] using hglobal x
    linarith [neg_abs_le (v x), huT x hx]
  · rw [← funext hrepr]
    intro x hx
    obtain ⟨hval, hder⟩ := hlocal x (hbox x hx)
    change |v x - F x| < ε at hval
    change ∀ j : Fin n, |fderiv ℝ v x (Pi.single j 1) -
      fderiv ℝ F x (Pi.single j 1)| < ε at hder
    have heq : (fun y => u y + F y) =ᶠ[𝓝 x] height := by
      filter_upwards [hχS x hx] with y hy
      simp [F, hy]
    have huf := hu.differentiable (by simp) x
    have hvf := hv.differentiable (by simp) x
    have hFf := hF.differentiable (by simp) x
    refine ⟨?_, fun j => ?_⟩
    · rw [← heq.eq_of_nhds]
      simpa [add_sub_add_left_eq_sub] using hval
    · rw [← heq.fderiv_eq, fderiv_fun_add huf hvf, fderiv_fun_add huf hFf]
      simpa [add_apply, add_sub_add_left_eq_sub] using hder j

end
end JointGeometry.SeparatingHeight
