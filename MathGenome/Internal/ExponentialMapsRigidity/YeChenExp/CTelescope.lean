import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTelescope
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTransport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
import Batteries.Tactic.OpenPrivate

open Function Set MeasureTheory
open scoped BigOperators ENNReal

namespace YeChenExp

open private lagPoint_step from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle

private def accumulatedSets (F : ℂ → ℂ) (U E : ℕ → Set ℂ) (a : ℕ) : ℕ → Set ℂ
  | 0 => E 0
  | j + 1 => if a ≤ j then E (j + 1) ∪ (U (j + 1) ∩ F ⁻¹' accumulatedSets F U E a j)
      else E (j + 1)

theorem greenWeightedArea_sum_le :
    Specs.YeChenExp.CTelescope.greenWeightedArea_sum_le_type := by
  intro p hp hp₂
  obtain ⟨C, hC, htransport⟩ := greenWeightedArea_punctured_le p hp hp₂
  refine ⟨C, hC, ?_⟩
  intro c Γ x q m a b hΓ hadm hab hbq E hE hdisj
  let U := lagPiece c Γ x q m
  let y := lagPoint c x q
  let σ (i : ℕ) := greenWeightedArea (U i) (y i) p
  let loss (i : ℕ) := min ((lagHeight c Γ x q m i).toReal ^ p) 1
  have hloss (i : ℕ) : 0 ≤ loss i :=
    le_min (Real.rpow_nonneg ENNReal.toReal_nonneg _) zero_le_one
  have hcont : Continuous (f c) := continuous_const.mul Complex.continuous_exp
  have hdom (i : ℕ) (hi : i ≤ q) :
      IsOpen (U i) ∧ IsSimplyConnected (U i) ∧ U i ≠ univ := by
    obtain ⟨h, hs, hpr⟩ := puzzlePiece_domain hΓ (hadm i hi)
    exact ⟨h.2.1, hs, hpr⟩
  have hymem (i : ℕ) (hi : i ≤ q) : y i ∈ U i :=
    mem_connectedComponentIn (hadm i hi)
  have hstep (j : ℕ) (hj : j < q) (B : Set ℂ)
      (hB : MeasurableSet B) (hBU : B ⊆ U j) :
      σ j B ≤ σ (j + 1) (U (j + 1) ∩ f c ⁻¹' B) + ENNReal.ofReal (C * loss j) := by
    have hy : f c (y (j + 1)) = y j := lagPoint_step c x hj
    have hs := puzzlePiece_step (n := m + j) (z := y (j + 1)) hΓ
      (by simpa only [Nat.add_assoc] using hadm (j + 1) (by omega))
    dsimp only at hs
    rw [show Specs.YeChenExp.Exp.f c (y (j + 1)) = y j from hy] at hs
    obtain ⟨hUo, hUs, hUp⟩ := hdom j hj.le
    have hjq : j + 1 ≤ q := hj
    have hpre : σ (j + 1) (f c ⁻¹' B) = σ (j + 1) (U (j + 1) ∩ f c ⁻¹' B) := by
      simp only [σ, greenWeightedArea_apply _ _ _ _ (hdom (j + 1) hjq).1]
      have heq : f c ⁻¹' B ∩ (U (j + 1) \ {y (j + 1)}) =
          (U (j + 1) ∩ f c ⁻¹' B) ∩ (U (j + 1) \ {y (j + 1)}) := by
        ext z
        exact ⟨fun hz => ⟨⟨hz.2.1, hz.1⟩, hz.2⟩, fun hz => ⟨hz.1.2, hz.2⟩⟩
      rw [heq]
    by_cases h0 : 0 ∈ U j
    · obtain ⟨_, hVs, hcover⟩ := hs.2 h0
      have h := htransport hUo hUs hUp h0 hVs hcover (hymem (j + 1) hjq) B hB hBU
      change greenWeightedArea (U j) (f c (y (j + 1))) p B ≤
        σ (j + 1) (f c ⁻¹' B) + ENNReal.ofReal
          (C * min ((green (U j) 0 (f c (y (j + 1)))).toReal ^ p) 1) at h
      rw [hy, hpre] at h
      exact h
    · obtain ⟨g, hg⟩ := hs.1 h0
      obtain ⟨hVo, hVs, hVp⟩ := hdom (j + 1) hjq
      have hmap := greenWeightedArea_map (F := f c) p hVo hVs hVp hUo hUs hUp
        (hymem (j + 1) hjq) ⟨g, hg⟩
      have h := congrArg (fun μ : Measure ℂ => μ B) hmap
      change Measure.map (f c) (σ (j + 1)) B = greenWeightedArea (U j) (f c (y (j + 1))) p B at h
      rw [Measure.map_apply hcont.measurable hB, hy, hpre] at h
      change _ = σ j B at h
      rw [← h]
      exact le_self_add ..
  let A := accumulatedSets (f c) U E a
  have hA_base : A a = E a := by
    cases a with
    | zero => rfl
    | succ a => simp [A, accumulatedSets]
  have hA_succ (j : ℕ) (hj : a ≤ j) :
      A (j + 1) = E (j + 1) ∪ (U (j + 1) ∩ f c ⁻¹' A j) := by
    simp [A, accumulatedSets, hj]
  -- Each point of the accumulated set hits one of the prescribed sets at an earlier lag.
  have hinvariant (j : ℕ) (haj : a ≤ j) (hjb : j ≤ b) :
      MeasurableSet (A j) ∧ A j ⊆ U j ∧
      (∀ z ∈ A j, ∃ i ∈ Finset.Icc a j, (f c)^[j - i] z ∈ E i) ∧
      (∑ i ∈ Finset.Icc a j, σ i (E i)) ≤
        σ j (A j) + ENNReal.ofReal (C * ∑ i ∈ Finset.Ico a j, loss i) := by
    revert hjb
    refine Nat.le_induction ?_ ?_ j haj
    · intro hab'
      obtain ⟨hEa, hEaU⟩ := hE a (Finset.mem_Icc.mpr ⟨le_rfl, hab'⟩)
      rw [hA_base]
      refine ⟨hEa, hEaU, ?_, ?_⟩
      · intro z hz
        exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simpa using hz⟩
      · simp
    · intro j haj ih hjb
      obtain ⟨hAj, hAjU, hhit, hsum⟩ := ih (by omega)
      have hjs : j + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, hjb⟩
      obtain ⟨hEjs, hEjsU⟩ := hE _ hjs
      let P := U (j + 1) ∩ f c ⁻¹' A j
      have hP : MeasurableSet P :=
        (hdom (j + 1) (hjb.trans hbq)).1.measurableSet.inter (hAj.preimage hcont.measurable)
      have hhitP {z : ℂ} (hz : z ∈ P) :
          ∃ i ∈ Finset.Icc a j, (f c)^[j + 1 - i] z ∈ E i := by
        obtain ⟨i, hi, hzi⟩ := hhit (f c z) hz.2
        have hij := (Finset.mem_Icc.mp hi).2
        exact ⟨i, hi, by rwa [show j + 1 - i = j - i + 1 by omega, iterate_succ_apply]⟩
      have hsep : Disjoint (E (j + 1)) P := by
        refine Set.disjoint_left.mpr ?_
        intro z hzE hzP
        obtain ⟨i, hi, hzi⟩ := hhitP hzP
        obtain ⟨hai, hij⟩ := Finset.mem_Icc.mp hi
        exact Set.disjoint_left.mp
          (hdisj i (Finset.mem_Icc.mpr ⟨hai, by omega⟩) (j + 1) hjs (by omega))
          (mem_image_of_mem _ hzE) hzi
      rw [hA_succ j haj]
      change MeasurableSet (E (j + 1) ∪ P) ∧ E (j + 1) ∪ P ⊆ U (j + 1) ∧
        (∀ z ∈ E (j + 1) ∪ P, ∃ i ∈ Finset.Icc a (j + 1), (f c)^[j + 1 - i] z ∈ E i) ∧ _
      refine ⟨hEjs.union hP, union_subset hEjsU inter_subset_left, ?_, ?_⟩
      · rintro z (hz | hz)
        · exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using hz⟩
        · obtain ⟨i, hi, hzi⟩ := hhitP hz
          obtain ⟨hai, hij⟩ := Finset.mem_Icc.mp hi
          exact ⟨i, Finset.mem_Icc.mpr ⟨hai, by omega⟩, hzi⟩
      · have hIcc : insert (j + 1) (Finset.Icc a j) = Finset.Icc a (j + 1) :=
          Finset.insert_Icc_right_eq_Icc_succ (haj.trans (Order.le_succ j))
        have hnot : j + 1 ∉ Finset.Icc a j := by simp
        have hIco : Finset.Ico a (j + 1) = insert j (Finset.Ico a j) :=
          (Finset.insert_Ico_right_eq_Ico_succ haj).symm
        have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Ico a j, loss i :=
          Finset.sum_nonneg fun i _ => hloss i
        have hle : σ j (A j) ≤ σ (j + 1) P + ENNReal.ofReal (C * loss j) :=
          hstep j (by omega) (A j) hAj hAjU
        rw [← hIcc, Finset.sum_insert hnot, hIco, Finset.sum_insert Finset.right_notMem_Ico,
          mul_add, ENNReal.ofReal_add (mul_nonneg hC.le (hloss j)) (mul_nonneg hC.le hsum_nonneg),
          measure_union hsep hP]
        exact add_le_add_right (hsum.trans (add_le_add_left hle _)) _
          |>.trans_eq (by ac_rfl)
  obtain ⟨_, hAbU, _, hsum⟩ := hinvariant b hab le_rfl
  obtain ⟨hUo, hUs, hUp⟩ := hdom b hbq
  have hmass : σ b (A b) ≤ greenWeightedMass p :=
    (measure_mono hAbU).trans_eq (greenWeightedArea_mass p hUo hUs hUp (hymem b hbq))
  exact hsum.trans (add_le_add_left hmass _)

end YeChenExp
