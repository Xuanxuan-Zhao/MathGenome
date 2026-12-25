import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D02_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ConjugationParity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D02_A03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompactEuler
import Mathlib.Topology.Algebra.MvPolynomial

namespace JointGeometry.GEO13_D02_06

open Set MvPolynomial
open Specs.JointGeometry.GEO13_D02_06
open Specs.JointGeometry.GEO13_ConjugationParity Specs.JointGeometry.GEO13_EulerIntegral
open Specs.JointGeometry.GEO13_ComplexEuler
open JointGeometry.RealAffine JointGeometry.OrderedRing
open private finite_equations from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ConjugationParity

private theorem punctured_interval_avoids {S : Set ℂ} (hS : S.Finite) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, t ≠ 0 → |t| < ρ → (t : ℂ) ∉ S := by
  let T : Set ℝ := (Complex.ofReal ⁻¹' S) \ {0}
  have hT : T.Finite := (hS.preimage Complex.ofReal_injective.injOn).sdiff
  have hzero : (0 : ℝ) ∉ T := fun h => h.2 rfl
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hT.isClosed.isOpen_compl.mem_nhds hzero)
  refine ⟨ρ, hρ, fun t ht habs hs => ?_⟩
  have hmem : t ∈ Metric.ball (0 : ℝ) ρ := by
    simpa [Metric.mem_ball, Real.dist_eq] using habs
  exact hball hmem ⟨hs, ht⟩

theorem regularFiberParity : regularFiberParityStatement := by
  intro n X f hX hf hnonneg hcompact
  obtain ⟨ε₀, hε₀, _⟩ := hcompact
  obtain ⟨d, k, g, p, q, _, hZ, _, hparity⟩ :=
    JointGeometry.GEO13_ConjugationParity.conjugationParity f hX hf
  let Z := clearedGraph Complex.ofRealHom d g p q
  obtain ⟨S, e, hS, he⟩ := JointGeometry.GEO13_D02_A03.fiberEulerGenericConstancy hZ
  obtain ⟨ρ, hρ, hav⟩ := punctured_interval_avoids hS
  refine ⟨min ρ ε₀, lt_min hρ hε₀, fun t ht hsmall => ?_⟩
  have htr : t < ρ := hsmall.trans_le (min_le_left _ _)
  have hpos := hav t ht.ne' (by rwa [abs_of_pos ht])
  have hneg := hav (-t) (neg_ne_zero.mpr ht.ne') (by rwa [abs_neg, abs_of_pos ht])
  have hempty : realFiber f (-t) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, heq⟩
    have h := hnonneg ⟨x, hx⟩
    rw [heq] at h
    exact (not_le_of_gt (neg_neg_of_pos ht)) h
  have hp := (hparity t).2
  have hm := (hparity (-t)).2
  change Int.ModEq 2 (complexEulerCharacteristic (complexFiber Z (t : ℂ))) _ at hp
  change Int.ModEq 2 (complexEulerCharacteristic (complexFiber Z ((-t : ℝ) : ℂ))) _ at hm
  rw [show complexEulerCharacteristic (complexFiber Z (t : ℂ)) = e from he _ hpos] at hp
  rw [show complexEulerCharacteristic (complexFiber Z ((-t : ℝ) : ℂ)) = e from he _ hneg,
    hempty, JointGeometry.GEO13.eulerCharacteristic_empty] at hm
  exact even_iff_two_dvd.mpr (Int.modEq_zero_iff_dvd.mp (hp.symm.trans hm))

private noncomputable def squaredDistancePoly {n : ℕ} (a : Point n) : Poly n :=
  ∑ i, (MvPolynomial.X i - MvPolynomial.C (a i)) ^ 2

private theorem eval_squaredDistancePoly {n : ℕ} (a x : Point n) :
    eval x (squaredDistancePoly a) = ‖WithLp.toLp 2 (x - a)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [squaredDistancePoly, Real.norm_eq_abs, sq_abs]

private theorem algebraic_isClosed {n : ℕ} {X : Set (Point n)} (hX : isAlgebraic X) :
    IsClosed X := by
  obtain ⟨A, rfl⟩ := hX
  have heq : Specs.JointGeometry.RealAffine.zeroLocus A = ⋂ p : A, {x : Point n | eval x p.val = 0} := by
    ext x
    simp [Specs.JointGeometry.RealAffine.zeroLocus]
  rw [heq]
  exact isClosed_iInter fun p => isClosed_eq (continuous_eval p.val) continuous_const

private theorem finite_zeroLocus_semialgebraic {n : ℕ} (d : Finset (Poly n)) :
    IsSemialgebraic {x : Point n | ∀ p ∈ d, eval x p = 0} := by
  classical
  induction d using Finset.induction_on with
  | empty => exact ⟨.verum, rfl, fun _ => by simp [Formula.realize, Formula.interpret]⟩
  | insert p d _ ih =>
    obtain ⟨φ, hφ, hdef⟩ := ih
    obtain ⟨s, rfl⟩ := Term.toPolynomial_surjective p
    refine ⟨(Formula.atom .zero s).conj φ, ?_, fun x => ?_⟩
    · change (true && φ.isQF) = true
      simpa only [Bool.true_and, Formula.IsQF] using hφ
    · change (∀ p ∈ insert s.toPolynomial d, eval x p = 0) ↔
        s.eval (RingHom.id ℝ) x = 0 ∧ φ.realize (RingHom.id ℝ) x
      rw [Finset.forall_mem_insert, ← hdef x, ← MvPolynomial.eval₂_id s.toPolynomial,
        Term.eval_toPolynomial]
      rfl

private theorem compact_of_euclidean_bound {n : ℕ} {A : Set (Point n)} {a : Point n}
    {r : ℝ} (hr : 0 ≤ r) (hA : IsClosed A)
    (hbound : ∀ x ∈ A, ‖WithLp.toLp 2 (x - a)‖ ≤ r) : IsCompact A := by
  apply (isCompact_closedBall a r).of_isClosed_subset hA
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  exact fun i => (PiLp.norm_apply_le (WithLp.toLp 2 (x - a)) i).trans (hbound x hx)

theorem linkParity : linkParityStatement := by
  intro n X a hX _
  let p := squaredDistancePoly a
  let f : X → ℝ := fun x => eval x.val p
  have heval (x : Point n) : eval x p = ‖WithLp.toLp 2 (x - a)‖ ^ 2 :=
    eval_squaredDistancePoly a x
  have hf : isRegular f := by
    apply isRegular_of_isGlobalQuotient
    refine ⟨p, 1, fun x _ => ?_⟩
    simp [f]
  have hnonneg (x : X) : 0 ≤ f x := by
    change 0 ≤ eval x.val p
    rw [heval]
    exact sq_nonneg _
  have hc := algebraic_isClosed hX
  let A : Set (Point n) := X ∩ (fun x => eval x p) ⁻¹' Icc 0 1
  have hA : IsCompact A := by
    apply compact_of_euclidean_bound (a := a) (r := 1) zero_le_one
      (hc.inter (isClosed_Icc.preimage (continuous_eval p)))
    intro x hx
    have hb : eval x p ≤ 1 := hx.2.2
    rw [heval] at hb
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hb)
  have hsub : IsCompact (f ⁻¹' Icc 0 1) := by
    convert hc.isClosedEmbedding_subtypeVal.isCompact_preimage hA using 1
    ext x
    exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
  obtain ⟨ε, hε, hlevels⟩ := regularFiberParity f hX hf hnonneg ⟨1, zero_lt_one, hsub⟩
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun r hr hrδ F _ => ?_⟩
  have hrsq : r ^ 2 < ε := by
    have hr1 : r < 1 := hrδ.trans_le (min_le_left _ _)
    have hre : r < ε := hrδ.trans_le (min_le_right _ _)
    nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have hL : link X a r = realFiber f (r ^ 2) := by
    ext x
    change x ∈ X ∧ ‖WithLp.toLp 2 (x - a)‖ = r ↔ ∃ hx : x ∈ X, eval x p = r ^ 2
    rw [heval, sq_eq_sq₀ (norm_nonneg _) hr.le]
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨hx, he⟩⟩
  have hLc : IsClosed (link X a r) := by
    have : link X a r = X ∩ {x : Point n | eval x p = r ^ 2} := by
      ext x
      rw [hL]
      exact ⟨fun ⟨hx, he⟩ => ⟨hx, he⟩, fun ⟨hx, he⟩ => ⟨hx, he⟩⟩
    rw [this]
    exact hc.inter (isClosed_eq (continuous_eval p) continuous_const)
  have hLcompact : IsCompact (link X a r) :=
    compact_of_euclidean_bound hr.le hLc fun _ hx => hx.2.le
  obtain ⟨d, hd⟩ := finite_equations hX
  let d' := insert (p - MvPolynomial.C (r ^ 2)) d
  have hLsa : IsSemialgebraic (link X a r) := by
    have hEq : link X a r = {x : Point n | ∀ e ∈ d', eval x e = 0} := by
      ext x
      rw [hL]
      change (∃ hx : x ∈ X, eval x p = r ^ 2) ↔ ∀ e ∈ d', eval x e = 0
      simp [d', hd x, sub_eq_zero, and_comm]
    rw [hEq]
    exact finite_zeroLocus_semialgebraic d'
  obtain ⟨h, he⟩ := JointGeometry.GEO13.compactEuler_eq_ordinaryEuler _ hLcompact hLsa F
  exact ⟨h, he ▸ (hL.symm ▸ hlevels (r ^ 2) (pow_pos hr 2) hrsq)⟩

end JointGeometry.GEO13_D02_06
