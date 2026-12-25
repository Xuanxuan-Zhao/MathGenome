import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_JetTruncation

namespace JointGeometry.GEO13_JetTruncation

open Specs.GEO13_JetTruncation


-- Explicit aliases also expose the canonical objects to declaration-based consumers.
abbrev Presentation : PresentationType := RealJets.Presentation
abbrev JetData : JetDataType := RealJets.JetData
noncomputable abbrev coordinateSeries : coordinateSeriesType := @RealJets.coordinateSeries
noncomputable abbrev substitute : substituteType := @RealJets.substitute
noncomputable abbrev formalArcs : formalArcsType := @RealJets.formalArcs
noncomputable abbrev jetCoeff : jetCoeffType := @RealJets.jetCoeff
noncomputable abbrev jetPolynomial : jetPolynomialType := @RealJets.jetPolynomial
noncomputable abbrev jets : jetsType := @RealJets.jets
noncomputable abbrev jetIdeal : jetIdealType := RealJets.jetIdeal
noncomputable abbrev truncateData : truncateDataType := @RealJets.truncateData
noncomputable abbrev restrictData : restrictDataType := @RealJets.restrictData

private theorem truncateData_apply {n m : ℕ} (γ : Fin n → PowerSeries ℝ)
    (j : Fin m) (i : Fin n) :
    RealJets.truncateData m γ (j, i) = PowerSeries.coeff (j.val + 1) (γ i) := by
  change (PowerSeries.trunc (m + 1) (γ i)).coeff (j.val + 1) = _
  rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.succ_lt_succ j.isLt)]

theorem coefficient_congruence : CoefficientCongruence := by
  intro n γ δ G m h
  unfold RealJets.substitute
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add G H ihG ihH =>
    intro q hq
    simp only [map_add, ihG q hq, ihH q hq]
  | mul_X G i ih =>
    intro q hq
    simp only [map_mul, MvPolynomial.eval₂Hom_X', PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ huv
    have huv' : u + v = q := Finset.mem_antidiagonal.mp huv
    rw [ih u (by omega), h i v (by omega)]

private theorem evaluate_universal_coeff {σ : Type*} {n m : ℕ}
    (x : σ → ℝ) (A : Fin n → MvPolynomial σ ℝ) (B : Fin m × Fin n → MvPolynomial σ ℝ)
    (G : MvPolynomial (Fin n) ℝ) (q : ℕ) :
    MvPolynomial.eval x (PowerSeries.coeff q (MvPolynomial.eval₂
      (PowerSeries.C.comp MvPolynomial.C) (RealJets.coordinateSeries A B) G)) =
    RealJets.jetCoeff (fun i => MvPolynomial.eval x (A i))
      (fun p => MvPolynomial.eval x (B p)) G q := by
  let e := MvPolynomial.eval x
  have hc : (PowerSeries.map e).comp (PowerSeries.C.comp MvPolynomial.C) =
      (PowerSeries.C : ℝ →+* PowerSeries ℝ) := by
    ext c
    simp [e, PowerSeries.map_C]
  have hv (i : Fin n) :
      PowerSeries.map e (RealJets.coordinateSeries A B i) =
        RealJets.coordinateSeries (fun i => e (A i)) (fun p => e (B p)) i := by
    apply PowerSeries.ext
    intro j
    cases j with
    | zero => simp [RealJets.coordinateSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    | succ j =>
      by_cases hj : j < m <;>
        simp [RealJets.coordinateSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk, hj]
  unfold RealJets.jetCoeff RealJets.substitute
  change e _ = _
  rw [← PowerSeries.coeff_map, MvPolynomial.hom_eval₂, hc]
  simp only [hv, MvPolynomial.coe_eval₂Hom]
  rfl

theorem evaluate_jetPolynomial : EvaluateJetPolynomial := by
  intro n m a b G q
  simpa only [RealJets.jetPolynomial, MvPolynomial.eval_C, MvPolynomial.eval_X] using
    evaluate_universal_coeff b (fun i => MvPolynomial.C (a i)) MvPolynomial.X G q

theorem evaluate_jetPolynomial_with_base : EvaluateJetPolynomialWithBase := by
  intro n m G q
  let A : Fin n → MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℝ :=
    fun i => MvPolynomial.X (Sum.inl i)
  let B : Fin m × Fin n → MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℝ :=
    fun p => MvPolynomial.X (Sum.inr p)
  refine ⟨PowerSeries.coeff q (MvPolynomial.eval₂ (PowerSeries.C.comp MvPolynomial.C)
    (RealJets.coordinateSeries A B) G), ?_⟩
  intro a b
  simpa only [A, B, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr] using
    evaluate_universal_coeff (Sum.elim a b) A B G q

theorem jets_modulo_power : JetsModuloPower := by
  intro n r m F a b
  calc
    b ∈ RealJets.jets F a m ↔
        ∀ s (q : ℕ), q < m + 1 → RealJets.jetCoeff a b (F s) q = 0 :=
      ⟨fun h s q hq => h s ⟨q, hq⟩, fun h s q => h s q q.isLt⟩
    _ ↔ _ := by
      apply forall_congr'
      intro s
      rw [← MvPolynomial.hom_eval₂ (F s) PowerSeries.C
        (Ideal.Quotient.mk (RealJets.jetIdeal m)) (RealJets.coordinateSeries a b)]
      rw [RealJets.jetIdeal, Ideal.Quotient.eq_zero_iff_dvd, PowerSeries.X_pow_dvd_iff]
      rfl

theorem coefficient_of_truncation : CoefficientOfTruncation := by
  intro n m a γ G ha q hq
  apply coefficient_congruence _ _ G m _ q hq
  intro i j hj
  cases j with
  | zero => simpa [RealJets.coordinateSeries, PowerSeries.coeff_mk] using (ha i).symm
  | succ j =>
    have hj' : j < m := by omega
    simp only [RealJets.coordinateSeries, PowerSeries.coeff_mk, dite_eq_left hj']
    exact truncateData_apply γ ⟨j, hj'⟩ i

theorem coefficient_of_restriction : CoefficientOfRestriction := by
  intro n k m a b G h q hq
  apply coefficient_congruence _ _ G k _ q hq
  intro i j hj
  cases j with
  | zero => simp only [RealJets.coordinateSeries, PowerSeries.coeff_mk]
  | succ j =>
    have hk : j < k := by omega
    have hm : j < m := lt_of_lt_of_le hk h
    simp only [RealJets.coordinateSeries, PowerSeries.coeff_mk, dite_eq_left hk, dite_eq_left hm]
    rfl

theorem truncate_arc : TruncateArc := by
  intro n r F a γ hγ m
  change (∀ i, PowerSeries.coeff 0 (γ i) = a i) ∧ _ at hγ
  intro s q
  rw [coefficient_of_truncation a γ (F s) hγ.1 q (Nat.le_of_lt_succ q.isLt), hγ.2 s,
    map_zero]

theorem restrict_jet : RestrictJet := by
  intro n r k m F a b hb h s q
  rw [coefficient_of_restriction a b (F s) h q (Nat.le_of_lt_succ q.isLt)]
  exact hb s (Fin.castLE (Nat.succ_le_succ h) q)

theorem restrict_truncation : RestrictTruncation := by
  intro n k m γ h
  funext p
  obtain ⟨j, i⟩ := p
  change RealJets.truncateData m γ (Fin.castLE h j, i) = RealJets.truncateData k γ (j, i)
  rw [truncateData_apply, truncateData_apply]
  rfl

theorem arc_of_compatible_jets : ArcOfCompatibleJets := by
  intro n r F a b hb hc
  let γ : Fin n → PowerSeries ℝ := fun i => PowerSeries.mk fun
    | 0 => a i
    | j + 1 => b (j + 1) (⟨j, Nat.lt_succ_self j⟩, i)
  have ha (i : Fin n) : PowerSeries.coeff 0 (γ i) = a i := PowerSeries.coeff_mk _ _
  have ht (m : ℕ) : RealJets.truncateData m γ = b m := by
    funext p
    obtain ⟨j, i⟩ := p
    rw [truncateData_apply]
    change PowerSeries.coeff (j.val + 1) (PowerSeries.mk _) = _
    rw [PowerSeries.coeff_mk]
    exact (congrFun (hc (j.val + 1) m (Nat.succ_le_of_lt j.isLt))
      (⟨j.val, Nat.lt_succ_self j.val⟩, i)).symm
  refine ⟨γ, ⟨⟨ha, ?_⟩, ht⟩, ?_⟩
  · intro s
    apply PowerSeries.ext
    intro q
    rw [← coefficient_of_truncation a γ (F s) ha q (le_refl q), ht, map_zero]
    exact hb q s (Fin.last q)
  · intro δ hδ
    funext i
    apply PowerSeries.ext
    intro q
    cases q with
    | zero => exact (hδ.1.1 i).trans (ha i).symm
    | succ j =>
      let p : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
      have h := congrFun ((hδ.2 (j + 1)).trans (ht (j + 1)).symm) (p, i)
      rw [truncateData_apply, truncateData_apply] at h
      exact h

end JointGeometry.GEO13_JetTruncation
