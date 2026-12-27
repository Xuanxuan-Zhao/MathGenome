import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.JetBound
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PositiveJetLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.LastJetLift

noncomputable section
open P102.U4 P102.Trace MeasureTheory
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open scoped ENNReal
namespace JointAnalysis.AN11
open Expected
namespace Simultaneous

variable {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "W" => Sobolev ℂ (halfSpace n) m p

/-- Retain all derivatives up through the residual order. -/
theorem residual (j : Fin m) (u : W) :
    ∃ v : Sobolev ℂ (halfSpace n) (m-j.val) p,
      sobolevUnderlying v = sobolevDerivative u (normalIndex n j) ∧
      ‖v‖ ≤ (Fintype.card (SobolevIndex (n+1) (m-j.val)) : ℝ) * ‖u‖ := by
  have add (α : Multiset (Fin (n+1))) (ha : α.card ≤ m-j.val) :
      (α + (normalIndex n j).val).card ≤ m := by
    simp only [Multiset.card_add, normalIndex, normalIndexValue, Multiset.card_replicate]
    omega
  have h : sobolevDerivative u (normalIndex n j) ∈
      Set.range (@sobolevUnderlying (n+1) ℂ _ (halfSpace n) (m-j.val) p _) := by
    rw [sobolev_range]
    intro α ha
    refine ⟨sobolevDerivative u ⟨_, add α ha⟩, ?_⟩
    rw [← sobolev_derivative_distribution _ _ _ u (normalIndex n j), ← derivative_add]
    exact sobolev_derivative_distribution _ _ _ u ⟨_, add α ha⟩
  obtain ⟨v,hv⟩ := h
  refine ⟨v,hv,?_⟩
  rw [sobolev_norm, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun α _ => ?_
  let β : SobolevIndex (n+1) m := ⟨_, add α.val α.property⟩
  have e : sobolevDerivative u β = sobolevDerivative v α := by
    apply sobolev_derivative_unique
    rw [hv, ← sobolev_derivative_distribution _ _ _ u (normalIndex n j), ← derivative_add]
    exact sobolev_derivative_distribution _ _ _ u β
  rw [← e]
  exact PiLp.norm_apply_le u.val β

variable (hp : p ≠ ∞) (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)

theorem positiveBound (hn : 1 ≤ n) (r : InhomogeneousResolution n) (j : Fin m)
    (hs : 0 < jetSmoothnessValue p j) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : W,
      let b := inhomogeneousBesovNorm r (jetSmoothnessValue p j) p p
        (Tempered.regularLp (jetBoundBoundaryLp (flatJetValue hp T hT j u)))
      b < ∞ ∧ b.toReal ≤ A * ‖u‖ := by
  have hM : 1 ≤ m-j.val := by omega
  have es : ((m-j.val : ℕ) : ℝ) - 1 / p.toReal = jetSmoothnessValue p j := by
    rw [Nat.cast_sub j.isLt.le]; rfl
  obtain ⟨C,hC,bc⟩ := jetBound hn r _ hM p hp (es.symm ▸ hs)
  refine ⟨C.toReal * (Fintype.card (SobolevIndex (n+1) (m-j.val)) : ℝ),
    by positivity, fun u => ?_⟩
  obtain ⟨v,hv,hb⟩ := residual j u
  have e : flatJetValue hp T hT ⟨0,hM⟩ v = flatJetValue hp T hT j u := by
    apply congrArg T
    apply sobolevUnderlying_injective
    exact (JetEstimate.normal_zero hM v).trans (hv.trans (normalDerivative_underlying j u).symm)
  have b := bc T hT v
  rw [es, e] at b
  have fin := ENNReal.mul_ne_top hC (ENNReal.ofReal_ne_top (r := ‖v‖))
  refine ⟨lt_of_le_of_lt b (lt_top_iff_ne_top.mpr fin), ?_⟩
  refine (ENNReal.toReal_mono fin b).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg

def slotMap (hp : p ≠ ∞) (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T) (j : Fin m) : W →ₗ[ℂ] JetSlot n p where
  toFun := jetSlotTrace hp T hT j
  map_add' u v := by
    change jetSlotTrace hp T hT j (u+v) = jetSlotTrace hp T hT j u + jetSlotTrace hp T hT j v
    have e (w : W) : jetSlotTrace hp T hT j w =
        if jetSmoothnessValue p j = 0 then (0, T (normalDerivativeCLM j w))
        else (Tempered.regularLp (jetReindex n p (T (normalDerivativeCLM j w))), 0) := rfl
    simp only [e, map_add]
    split <;> simp
  map_smul' c u := by
    change jetSlotTrace hp T hT j (c • u) = c • jetSlotTrace hp T hT j u
    have e (w : W) : jetSlotTrace hp T hT j w =
        if jetSmoothnessValue p j = 0 then (0, T (normalDerivativeCLM j w))
        else (Tempered.regularLp (jetReindex n p (T (normalDerivativeCLM j w))), 0) := rfl
    simp only [e, map_smul]
    split <;> simp
    ext φ
    change (0 : ℂ) = c • (0 : ℂ)
    simp

lemma off {j : Fin m} {u : W} (h : flatJetValue hp T hT j u = 0) :
    jetSlotTrace hp T hT j u = 0 := by
  have ez : jetBoundBoundaryLp (0 : BoundaryLp n ℂ p) = 0 := map_zero (jetReindex n p)
  simp [jetSlotTrace, h, ez]

lemma reindex_eq {v : BoundaryLp n ℂ p} {f : Lp ℂ p (volume : Measure (Space n))}
    (h : (fun z => v z) =ᵐ[volume] fun z => f (jetHorizontal (point n z 0))) :
    jetBoundBoundaryLp v = f := by
  apply Lp.ext
  have he : (fun x => jetReindex n p v x) =ᵐ[volume] v ∘ jetCoordinates n :=
    Lp.coeFn_compMeasurePreserving v (jetCoordinates_volume n)
  change (fun x => jetReindex n p v x) =ᵐ[volume] ⇑f
  filter_upwards [he, (jetCoordinates_volume n).quasiMeasurePreserving.ae h] with x hx hy
  rw [hx, Function.comp_apply, hy, ← jetCoordinates_symm, MeasurableEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem isolated (hn : 1 ≤ n) (r : InhomogeneousResolution n) (j : Fin m) :
    ∃ D : Submodule ℂ (JetSlot n p), (D : Set _) = jetSlotSet r p j ∧
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      (∀ u : W, jetSlotTrace hp T hT j u ∈ D ∧
        jetSlotNorm r j (jetSlotTrace hp T hT j u) ≤ A * ‖u‖) ∧
    ∃ F : D → W, (1 < p → IsLinearMap ℂ F) ∧
      ∀ g : D, ‖F g‖ ≤ C * jetSlotNorm r j g.val ∧
        jetSlotTrace hp T hT j (F g) = g.val ∧
        ∀ i, i ≠ j → jetSlotTrace hp T hT i (F g) = 0 := by
  rcases jetSmoothness_cases hp j with ⟨ep,ej,ez⟩ | hs
  · subst p
    cases m with
    | zero => exact Fin.elim0 j
    | succ k =>
      have ej' : j = Fin.last k := Fin.ext (Nat.succ.inj ej)
      subst j
      change jetSmoothnessValue 1 (Fin.last k) = 0 at ez
      let D := LinearMap.ker (LinearMap.fst ℂ (Tempered.Distribution n) (BoundaryLp n ℂ 1))
      obtain ⟨C,hC,lift⟩ := lastJetLift n k hn
      choose f hf using lift ℂ T hT
      let E := T.comp (normalDerivativeCLM (Fin.last k))
      refine ⟨D, ?_, ‖E‖, C, E.opNorm_nonneg, hC, ?_, fun g => f g.val.2,
        fun h => False.elim (lt_irrefl _ h), ?_⟩
      · rw [jetSlotSet, ite_eq_left ez]; rfl
      · intro u
        simp only [jetSlotTrace, jetSlotNorm, ite_eq_left ez]
        exact ⟨rfl, E.le_opNorm u⟩
      · intro g
        obtain ⟨hb,he,ho⟩ := hf g.val.2
        simp only [jetSlotNorm, jetSlotTrace, ite_eq_left ez, he]
        refine ⟨hb, Prod.ext (show g.val.1 = 0 from g.property).symm rfl, ?_⟩
        intro i hi
        apply off hp T hT
        exact ho i (by have := Fin.val_ne_of_ne hi; simp at this; omega)
  · change 0 < jetSmoothnessValue p j at hs
    obtain ⟨A,ha,hb⟩ := positiveBound hp T hT hn r j hs
    obtain ⟨_,_,_,_,B,hB,L,C,hC,hL⟩ := positiveJetLift hn r p hp j hs
    let D : Submodule ℂ (JetSlot n p) :=
      B.comap (LinearMap.fst ℂ _ _) ⊓ LinearMap.ker (LinearMap.snd ℂ _ _)
    let pr : D →ₗ[ℂ] B :=
      { toFun := fun g => ⟨g.val.1,g.property.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨D, ?_, A, C, ha, hC, ?_, L.comp pr, fun _ =>
      ⟨map_add _, map_smul _⟩, ?_⟩
    · rw [jetSlotSet, ite_eq_right hs.ne', ← hB]; rfl
    · intro u
      simp only [jetSlotTrace, jetSlotNorm, ite_eq_right hs.ne']
      refine ⟨⟨?_,rfl⟩,(hb u).2⟩
      change Tempered.regularLp (jetBoundBoundaryLp (flatJetValue hp T hT j u)) ∈ (B : Set (Tempered.Distribution n))
      rw [hB]
      exact (hb u).1
    · intro g
      obtain ⟨hl,_,ht⟩ := hL (pr g)
      obtain ⟨⟨f,hf,he⟩,ho⟩ := ht T hT
      refine ⟨?_, ?_, fun i hi => off hp T hT (ho i hi)⟩
      · rw [jetSlotNorm, ite_eq_right hs.ne']; exact hl
      · simp only [jetSlotTrace, ite_eq_right hs.ne', LinearMap.comp_apply, reindex_eq he, hf]
        exact Prod.ext rfl (show g.val.2 = 0 from g.property.2).symm

lemma slot_nonneg (r : InhomogeneousResolution n) (j : Fin m) (g : JetSlot n p) :
    0 ≤ jetSlotNorm r j g := by
  unfold jetSlotNorm
  split
  · exact norm_nonneg _
  · exact ENNReal.toReal_nonneg

end Simultaneous
open Simultaneous

set_option maxHeartbeats 1000000 in
theorem simultaneousJets : Expected.simultaneousJets := by
  intro n m hn _hm r p inst hp T hT
  choose D hD using fun j : Fin m => isolated hp T hT hn r j
  choose A C hAC using fun j => (hD j).2
  choose F hF using fun j => (hAC j).2.2.2
  let B := Submodule.pi Set.univ D
  let pr (j : Fin m) : B →ₗ[ℂ] D j :=
    { toFun := fun g => ⟨g.val j, g.property j (Set.mem_univ j)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let J := (LinearMap.pi (slotMap hp T hT (m := m))).codRestrict B
    (fun u j _ => ((hAC j).2.2.1 u).1)
  let K := (∑ j, A j) + ∑ j, C j
  have ha : 0 ≤ ∑ j, A j := Finset.sum_nonneg fun j _ => (hAC j).1
  have hc : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hAC j).2.1
  let L := fun g : B => ∑ j, F j (pr j g)
  refine ⟨B, ?_, J, fun _ _ => rfl, K, add_nonneg ha hc, ?_, L, ?_, ?_⟩
  · intro g
    change (∀ j ∈ Set.univ, g j ∈ D j) ↔ _
    simp only [Set.mem_univ, forall_const]
    exact forall_congr' fun j => Set.ext_iff.mp (hD j).1 (g j)
  · intro u
    refine (Finset.sum_le_sum (s := Finset.univ) (g := fun j => A j * ‖u‖)
      (fun j _ => ((hAC j).2.2.1 u).2)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (norm_nonneg _)
  · intro g
    constructor
    · apply Subtype.ext
      funext i
      change slotMap hp T hT i (∑ j, F j (pr j g)) = g.val i
      rw [map_sum, Finset.sum_eq_single i]
      · exact ((hF i).2 (pr i g)).2.1
      · intro j _ h
        exact ((hF j).2 (pr j g)).2.2 i h.symm
      · simp
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => (((hF j).2 (pr j g)).1).trans ?_
      have hjc : C j ≤ ∑ i, C i :=
        Finset.single_le_sum (f := C) (fun i _ => (hAC i).2.1) hj
      exact mul_le_mul_of_nonneg_right (hjc.trans (le_add_of_nonneg_left ha))
        (slot_nonneg r j (g.val j))
  · intro h
    constructor
    · intro x y
      unfold L
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => ((hF j).1 h).map_add (pr j x) (pr j y)
    · intro c x
      unfold L
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => ((hF j).1 h).map_smul c (pr j x)

end JointAnalysis.AN11
