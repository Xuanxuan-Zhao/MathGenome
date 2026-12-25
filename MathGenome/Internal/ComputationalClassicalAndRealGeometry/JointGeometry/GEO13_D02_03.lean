import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_JetTruncation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Syntax
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13_D02_03

open OrderedRing Specs.GEO13_D02_03
open RealJets
open GEO13_JetTruncation

noncomputable section

abbrev jetSemialgebraic : JetSemialgebraicType := @RealJets.JetSemialgebraic
abbrev contact : ContactLocusType := @RealJets.contactLocus
abbrev signedContact : SignedContactLocusType := @RealJets.signedContactLocus
abbrev positive : FormalPositiveType := RealJets.formalPositive
abbrev lifts : LiftsType := @RealJets.Lifts
abbrev cusp : CuspPresentationType := RealJets.cuspPresentation
abbrev cuspFirstJet : CuspJetType := RealJets.cuspJet

theorem jet_equations : JetEquations := by
  intro n r m F a b
  simp only [RealJets.jets, Set.mem_ofPred_eq, evaluate_jetPolynomial a b]

private theorem semialgebraic_sign {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (s : Sign) :
    IsSemialgebraic {x | s.holds (MvPolynomial.eval x P)} := by
  obtain ⟨p, rfl⟩ := Term.toPolynomial_surjective P
  refine ⟨.atom s p, rfl, fun x => ?_⟩
  change s.holds (MvPolynomial.eval₂ (RingHom.id ℝ) x p.toPolynomial) ↔
    s.holds (p.eval (RingHom.id ℝ) x)
  rw [Term.eval_toPolynomial]

private theorem semialgebraic_compl {d : ℕ} {S : Set (Fin d → ℝ)}
    (h : IsSemialgebraic S) : IsSemialgebraic Sᶜ := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨.neg φ, hφ, fun x => not_congr (h x)⟩

private theorem semialgebraic_inter {d : ℕ} {S T : Set (Fin d → ℝ)}
    (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) : IsSemialgebraic (S ∩ T) := by
  obtain ⟨φ, hφ, hS⟩ := hS
  obtain ⟨ψ, hψ, hT⟩ := hT
  refine ⟨.conj φ ψ, ?_, fun x => and_congr (hS x) (hT x)⟩
  change (φ.isQF && ψ.isQF) = true
  rw [show φ.isQF = true from hφ, show ψ.isQF = true from hψ]
  rfl

private theorem semialgebraic_forall_fin {d k : ℕ} (S : Fin k → Set (Fin d → ℝ))
    (h : ∀ i, IsSemialgebraic (S i)) : IsSemialgebraic {x | ∀ i, x ∈ S i} := by
  induction k with
  | zero => exact ⟨.verum, rfl, fun x => iff_true_intro (fun i => i.elim0)⟩
  | succ k ih =>
    have heq : {x | ∀ i, x ∈ S i} = S 0 ∩ {x | ∀ i : Fin k, x ∈ S i.succ} := by
      ext x
      exact Fin.forall_fin_succ
    rw [heq]
    exact semialgebraic_inter (h 0) (ih (fun i => S i.succ) (fun i => h i.succ))

private theorem semialgebraic_jetCoeff {n m : ℕ} (a : Fin n → ℝ)
    (G : MvPolynomial (Fin n) ℝ) (j : ℕ) (s : Sign) (e : Fin m × Fin n ≃ Fin (m * n)) :
    IsSemialgebraic {x | s.holds (RealJets.jetCoeff a (x ∘ e) G j)} := by
  simpa only [MvPolynomial.eval_rename, evaluate_jetPolynomial a] using
    semialgebraic_sign (MvPolynomial.rename e (RealJets.jetPolynomial a m G j)) s

theorem jet_truncations : JetTruncations := by
  intro n r F a
  exact ⟨truncate_arc F a, fun h =>
    ⟨fun b hb => restrict_jet F a b hb h, fun γ => restrict_truncation γ h⟩⟩

theorem jets_semialgebraic : JetSemialgebraicity := by
  intro n r m F a e
  exact semialgebraic_forall_fin _ fun s =>
    semialgebraic_forall_fin (k := m + 1) _ fun j =>
      semialgebraic_jetCoeff a (F s) j .zero e

theorem contact_semialgebraic : ContactSemialgebraicity := by
  intro n m a G q _hq
  have hc : RealJets.JetSemialgebraic (RealJets.contactLocus a m G q) := by
    intro e
    have hz (j : ℕ) := semialgebraic_jetCoeff a G j .zero e
    convert semialgebraic_inter (semialgebraic_compl (hz q))
      (semialgebraic_forall_fin (k := q) _ fun j => hz j) using 1
    ext x
    change (_ ∧ ∀ j : ℕ, j < q → _) ↔ (_ ∧ ∀ j : Fin q, _)
    exact and_congr_right (fun _ =>
      ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j, hj⟩⟩)
  exact ⟨hc, fun s e => semialgebraic_inter (hc e) (semialgebraic_jetCoeff a G q s e)⟩

theorem contact_within_jets_semialgebraic : ContactWithinJetsSemialgebraicity := by
  intro n r m F a G q hq
  obtain ⟨hc, hs⟩ := contact_semialgebraic a G q hq
  have hj : RealJets.JetSemialgebraic (RealJets.jets F a m) := jets_semialgebraic F a
  exact ⟨fun e => semialgebraic_inter (hj e) (hc e),
    fun s e => semialgebraic_inter (hj e) (hs s e)⟩

theorem contact_restriction : ContactRestriction := by
  intro n k m a b G h q hq
  have he j (hj : j ≤ q) := coefficient_of_restriction a b G h j (hj.trans hq)
  have hc : RealJets.restrictData h b ∈ RealJets.contactLocus a k G q ↔
      b ∈ RealJets.contactLocus a m G q := by
    simp only [RealJets.contactLocus, Set.mem_ofPred_eq, he q le_rfl]
    exact and_congr_right (fun _ => forall_congr' fun j =>
      forall_congr' fun hj => by rw [he j (le_of_lt hj)])
  refine ⟨hc, fun s => ?_⟩
  simp only [RealJets.signedContactLocus, Set.mem_ofPred_eq, hc, he q le_rfl]

private theorem formalPositive_iff_of_order {f : PowerSeries ℝ} {q : ℕ}
    (h : f.order = q) : RealJets.formalPositive f ↔ 0 < PowerSeries.coeff q f := by
  have ⟨hne, hz⟩ := PowerSeries.order_eq_nat.mp h
  constructor
  · rintro ⟨j, hj, hp⟩
    have hj' := PowerSeries.order_eq_nat.mpr ⟨ne_of_gt hp, hj⟩
    have : j = q := by exact_mod_cast hj'.symm.trans h
    simpa only [this] using hp
  · exact fun hp => ⟨q, hz, hp⟩

theorem contact_of_arc : ContactOfArc := by
  intro n r m F a γ G q hγ hq
  dsimp only
  have he j (hj : j ≤ q) := coefficient_of_truncation a γ G hγ.1 j (hj.trans hq)
  have hc : RealJets.truncateData m γ ∈ RealJets.contactLocus a m G q ↔
      (RealJets.substitute γ G).order = q := by
    rw [PowerSeries.order_eq_nat]
    change (RealJets.jetCoeff a (RealJets.truncateData m γ) G q ≠ 0 ∧ _) ↔ _
    rw [he q le_rfl]
    exact and_congr_right (fun _ => forall_congr' fun j =>
      forall_congr' fun hj => by rw [he j (le_of_lt hj)])
  refine ⟨hc, ?_, ?_⟩
  · simp only [RealJets.signedContactLocus, Set.mem_ofPred_eq, hc, he q le_rfl, Sign.holds]
    exact and_congr_right (fun h => (formalPositive_iff_of_order h).symm)
  · simp only [RealJets.signedContactLocus, Set.mem_ofPred_eq, hc, he q le_rfl, Sign.holds]
    apply and_congr_right
    intro h
    have hn : (-(RealJets.substitute γ G)).order = q := by
      rw [PowerSeries.order_eq_nat] at h ⊢
      simpa only [map_neg, neg_ne_zero, neg_eq_zero] using h
    rw [formalPositive_iff_of_order hn, map_neg, neg_pos]

theorem lifts_iff_compatible_jets : LiftsIffCompatibleJets := by
  intro n r m F a b
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨fun k => RealJets.truncateData k γ, rfl, truncate_arc F a γ hγ,
      fun _ _ h => restrict_truncation γ h⟩
  · rintro ⟨B, hB, hjet, hcompat⟩
    obtain ⟨γ, ⟨hγ, htr⟩, _⟩ := arc_of_compatible_jets F a B hjet hcompat
    exact ⟨γ, hγ, (htr m).trans hB⟩

private theorem cusp_coefficient {m : ℕ} (b : RealJets.JetData 2 m) (q : ℕ) :
    RealJets.jetCoeff 0 b (RealJets.cuspPresentation 0) q =
      PowerSeries.coeff q ((RealJets.coordinateSeries (0 : Fin 2 → ℝ) b 0)^2 -
        (RealJets.coordinateSeries (0 : Fin 2 → ℝ) b 1)^3) := by
  unfold RealJets.jetCoeff RealJets.cuspPresentation RealJets.substitute
  rw [map_sub, map_pow, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']

private theorem coeff_zero_mul (x y : PowerSeries ℝ) :
    PowerSeries.coeff 0 (x * y) = PowerSeries.coeff 0 x * PowerSeries.coeff 0 y := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]

private theorem coeff_two_mul (x y : PowerSeries ℝ) :
    PowerSeries.coeff 2 (x * y) =
      PowerSeries.coeff 0 x * PowerSeries.coeff 2 y +
      (PowerSeries.coeff 1 x * PowerSeries.coeff 1 y +
        PowerSeries.coeff 2 x * PowerSeries.coeff 0 y) := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]

private theorem coeff_one_mul (x y : PowerSeries ℝ) :
    PowerSeries.coeff 1 (x * y) =
      PowerSeries.coeff 0 x * PowerSeries.coeff 1 y +
      PowerSeries.coeff 1 x * PowerSeries.coeff 0 y := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]

private theorem cusp_first_jet : RealJets.cuspJet ∈ RealJets.jets RealJets.cuspPresentation 0 1 := by
  intro s j
  have hs : s = 0 := Subsingleton.elim _ _
  subst s
  let x := RealJets.coordinateSeries (0 : Fin 2 → ℝ) RealJets.cuspJet 0
  let y := RealJets.coordinateSeries (0 : Fin 2 → ℝ) RealJets.cuspJet 1
  have hx : PowerSeries.coeff 0 x = 0 := by simp [x, RealJets.coordinateSeries]
  have hy : PowerSeries.coeff 0 y = 0 := by simp [y, RealJets.coordinateSeries]
  have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; omega
  change RealJets.jetCoeff 0 RealJets.cuspJet (RealJets.cuspPresentation 0) j.val = 0
  rw [cusp_coefficient]
  change PowerSeries.coeff j.val (x ^ 2 - y ^ 3) = 0
  rcases hj with hj | hj <;> rw [hj] <;>
    simp [pow_succ, map_sub, coeff_zero_mul, coeff_one_mul, hx, hy]

private theorem cusp_no_second_jet (b : RealJets.JetData 2 2)
    (hb : b ∈ RealJets.jets RealJets.cuspPresentation 0 2) :
    RealJets.restrictData (by decide : 1 ≤ 2) b ≠ RealJets.cuspJet := by
  intro h
  have hb0 : b (0, 0) = 1 := congrFun h (0, 0)
  have hb1 : b (0, 1) = 0 := congrFun h (0, 1)
  let x := RealJets.coordinateSeries (0 : Fin 2 → ℝ) b 0
  let y := RealJets.coordinateSeries (0 : Fin 2 → ℝ) b 1
  have hx0 : PowerSeries.coeff 0 x = 0 := by simp [x, RealJets.coordinateSeries]
  have hy0 : PowerSeries.coeff 0 y = 0 := by simp [y, RealJets.coordinateSeries]
  have hx1 : PowerSeries.coeff 1 x = 1 := by simpa [x, RealJets.coordinateSeries] using hb0
  have hy1 : PowerSeries.coeff 1 y = 0 := by simpa [y, RealJets.coordinateSeries] using hb1
  have h₂ := hb 0 (2 : Fin 3)
  change RealJets.jetCoeff 0 b (RealJets.cuspPresentation 0) 2 = 0 at h₂
  rw [cusp_coefficient] at h₂
  change PowerSeries.coeff 2 (x ^ 2 - y ^ 3) = 0 at h₂
  simp [pow_succ, map_sub, coeff_two_mul, coeff_one_mul,
    coeff_zero_mul, hx0, hy0, hx1, hy1] at h₂

theorem cusp_example : CuspExample := by
  refine ⟨?_, cusp_first_jet, cusp_no_second_jet, ?_⟩
  · simp [RealJets.cuspPresentation]
  · rintro ⟨γ, hγ, h⟩
    exact cusp_no_second_jet _ (truncate_arc _ _ γ hγ 2)
      ((restrict_truncation γ (by decide : 1 ≤ 2)).trans h)

private noncomputable def inY :
    Polynomial ℝ →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

private theorem eval_inY (p : Polynomial ℝ) (z : Fin 2 → ℝ) :
    MvPolynomial.eval z (inY p) = p.eval (z 1) := by
  change MvPolynomial.eval z (p.eval₂ MvPolynomial.C (MvPolynomial.X 1)) = _
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℝ := by
    ext c
    simp
  rw [hc, MvPolynomial.eval_X, Polynomial.eval₂_id]

private theorem cusp_normal_form (P : MvPolynomial (Fin 2) ℝ) :
    ∃ A B : Polynomial ℝ, ∃ Q : MvPolynomial (Fin 2) ℝ,
      P = inY A + MvPolynomial.X 0 * inY B + RealJets.cuspPresentation 0 * Q := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨Polynomial.C c, 0, 0, by simp [inY]⟩
  | add P R hP hR =>
    obtain ⟨A, B, Q, hP⟩ := hP
    obtain ⟨A', B', Q', hR⟩ := hR
    refine ⟨A + A', B + B', Q + Q', ?_⟩
    rw [hP, hR, map_add, map_add]
    ring
  | mul_X P i hP =>
    obtain ⟨A, B, Q, hP⟩ := hP
    have hY : inY Polynomial.X = MvPolynomial.X 1 := by simp [inY]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · refine ⟨Polynomial.X ^ 3 * B, A, Q * MvPolynomial.X 0 + inY B, ?_⟩
      rw [hP, map_mul, map_pow, hY]
      simp only [RealJets.cuspPresentation]
      ring
    · refine ⟨A * Polynomial.X, B * Polynomial.X, Q * MvPolynomial.X 1, ?_⟩
      rw [hP, map_mul, map_mul, hY]
      ring

private theorem eval_cusp (z : Fin 2 → ℝ) :
    MvPolynomial.eval z (RealJets.cuspPresentation 0) = z 0 ^ 2 - z 1 ^ 3 := by
  simp [RealJets.cuspPresentation]

theorem cusp_vanishing_ideal : CuspVanishingIdeal := by
  intro P
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨Q, rfl⟩ z hz
    rw [map_mul, hz, zero_mul]
  · intro hP
    obtain ⟨A, B, Q, hQ⟩ := cusp_normal_form P
    have h (u : ℝ) : A.eval (u ^ 2) + u ^ 3 * B.eval (u ^ 2) = 0 := by
      let z : Fin 2 → ℝ := fun i => if i = 0 then u ^ 3 else u ^ 2
      have hz : MvPolynomial.eval z (RealJets.cuspPresentation 0) = 0 := by
        rw [eval_cusp]
        simp only [z, ite_eq_left rfl, show (1 : Fin 2) ≠ 0 by decide, ite_false]
        ring
      simpa [hQ, hz, eval_inY, z, show (1 : Fin 2) ≠ 0 by decide] using hP z hz
    have hAB (v : ℝ) (hv : 0 < v) : A.eval v = 0 ∧ B.eval v = 0 := by
      let u := Real.sqrt v
      have hu : 0 < u := Real.sqrt_pos.2 hv
      have hs : u ^ 2 = v := Real.sq_sqrt hv.le
      have hp := h u
      have hn := h (-u)
      rw [hs] at hp
      rw [show (-u) ^ 2 = v by simpa only [neg_sq] using hs, show (-u) ^ 3 = -(u ^ 3) by ring] at hn
      have ha : A.eval v = 0 := by linarith only [hp, hn]
      have hb : u ^ 3 * B.eval v = 0 := by simpa only [ha, zero_add] using hp
      exact ⟨ha, (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hu.ne')⟩
    have ha : A = 0 :=
      A.eq_zero_of_infinite_isRoot ((Set.Ioi_infinite (0 : ℝ)).mono fun v hv =>
        (hAB v hv).1)
    have hb : B = 0 :=
      B.eq_zero_of_infinite_isRoot ((Set.Ioi_infinite (0 : ℝ)).mono fun v hv =>
        (hAB v hv).2)
    exact ⟨Q, by simpa only [ha, hb, map_zero, mul_zero, add_zero, zero_add] using hQ⟩

end

end JointGeometry.GEO13_D02_03
