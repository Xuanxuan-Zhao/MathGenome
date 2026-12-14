import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvHeavyTightenedModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.InvHeavyTightenedModel

noncomputable section

universe u v

open InvSizeSpec
open GridsInducedCoordinates (orderedBasisOfSurjective mem_tail_iff)
open private basis_equivFun_symm_single entryHeight_mono entryHeight_sum_mul
  inverseBound_mono budget_mono_depth
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
open private budget_dim_mono quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem budgetDimension {d e M n : ℕ} (h : d ≤ e) (hM : 1 ≤ M) :
    GridsSpec.budget d M n ≤ GridsSpec.budget e M n := by
  exact Nat.cast_le.mp (budget_dim_mono (C := n) h hM)

private theorem tailCut {r : ℕ} (S : Set (Fin r))
    (hS : ∀ ⦃i j⦄, i ∈ S → i ≤ j → j ∈ S) :
    ∃ l ≤ r, S = {i | l ≤ i.val} := by
  classical
  by_cases h : ∃ n : ℕ, ∃ i ∈ S, i.val = n
  · obtain ⟨i, hi, hn⟩ := Nat.find_spec h
    refine ⟨Nat.find h, by omega, ?_⟩
    ext j
    exact ⟨fun hj => Nat.find_min' h ⟨j, hj, rfl⟩, fun hj =>
      hS hi (show i.val ≤ j.val from hn.trans_le hj)⟩
  · refine ⟨r, le_rfl, ?_⟩
    ext j
    exact ⟨fun hj => (h ⟨j.val, j, hj, rfl⟩).elim,
      fun hj => (Nat.not_le_of_lt j.isLt hj).elim⟩

/-- Select a basis from the concatenated spanning lists of the Lie layers,
preserving their tails. A bracket with the whole algebra moves beyond the
block of the second entry, which also controls tails inside a block. -/
private theorem flagBasis {P : NilpotentLieGroup.{u,v}} {k d M : ℕ}
    (F : FilteredLieGroup P k) (a : Module.Basis (Fin d) ℝ P.Algebra)
    (hM : 1 ≤ M)
    (hLayers : ∀ n ≤ k, ∃ (m : ℕ) (B : Matrix (Fin d) (Fin m) ℚ),
      (∀ i j, RationalOpsSpec.height (B i j) ≤ M) ∧
      LinearIndependent ℝ (fun j i => (B i j : ℝ)) ∧
      ∀ z, z ∈ F.lieLayer n ↔ a.equivFun z ∈
        Submodule.span ℝ (Set.range (fun j i => (B i j : ℝ)))) :
    ∃ b : Module.Basis (Fin d) ℝ P.Algebra, GridsSpec.IsAdaptedFlag F b ∧
      ∀ i j, RationalEntryHeightAtMost (a.repr (b i) j) M := by
  classical
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration P k F
  choose m B hB hind hspan using fun n : Fin (k + 1) => hLayers n.val (by omega)
  have hm (n) : m n ≤ d := by
    simpa [Module.finrank_pi] using (hind n).fintype_card_le_finrank
  let u (n : Fin (k + 1)) (j : Fin d) : P.Algebra :=
    if h : j.val < m n then a.equivFun.symm (fun i => (B n i ⟨j.val, h⟩ : ℝ)) else 0
  have hu (n : Fin (k + 1)) :
      Submodule.span ℝ (Set.range (u n)) = (L.layer n.val).toSubmodule := by
    have heq : (L.layer n.val).toSubmodule =
        (Submodule.span ℝ (Set.range (fun j i => (B n i j : ℝ)))).map
          a.equivFun.symm.toLinearMap := by
      ext z
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · intro hz
        exact ⟨a.equivFun z, (hspan n z).mp ((hL n.val).1 ▸ hz),
          a.equivFun.symm_apply_apply z⟩
      · rintro ⟨x, hx, rfl⟩
        change a.equivFun.symm x ∈ (L.layer n.val : Set P.Algebra)
        rw [(hL n.val).1]
        apply (hspan n _).mpr
        simpa only [LinearEquiv.apply_symm_apply] using hx
    rw [heq, Submodule.map_span]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val < m n
      · simp only [u, dite_eq_left hj]
        exact Submodule.subset_span ⟨_, ⟨⟨j.val, hj⟩, rfl⟩, rfl⟩
      · simp [u, hj]
    · apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      apply Submodule.subset_span
      exact ⟨⟨j.val, j.isLt.trans_le (hm n)⟩, by simp [u, j.isLt]⟩
  have hdiv (i : Fin ((k + 1) * d)) : 0 < d := by
    by_contra! hd
    have hi := i.isLt
    simp [show d = 0 by omega] at hi
  let e (i : Fin ((k + 1) * d)) : Fin (k + 1) :=
    ⟨i.val / d, (Nat.div_lt_iff_lt_mul (hdiv i)).mpr i.isLt⟩
  let v (i : Fin ((k + 1) * d)) : P.Algebra :=
    u (e i) ⟨i.val % d, Nat.mod_lt _ (hdiv i)⟩
  have hvt (n : ℕ) :
      Submodule.span ℝ (v '' {i | n * d ≤ i.val}) = (L.layer n).toSubmodule := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      have hn : n ≤ (e i).val := (Nat.le_div_iff_mul_le (hdiv i)).mpr hi
      apply L.decreasing hn
      change v i ∈ (L.layer (e i).val).toSubmodule
      rw [← hu]
      exact Submodule.subset_span ⟨_, rfl⟩
    · by_cases hn : n ≤ k
      · let ni : Fin (k + 1) := ⟨n, by omega⟩
        change (L.layer ni.val).toSubmodule ≤ _
        rw [← hu]
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        let i : Fin ((k + 1) * d) := ⟨n * d + j.val, by
          calc
            _ < n * d + d := Nat.add_lt_add_left j.isLt _
            _ = (n + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ (k + 1) * d := Nat.mul_le_mul_right d (by omega)⟩
        have hei : e i = ni := by
          apply Fin.ext
          change (n * d + j.val) / d = n
          rw [Nat.mul_comm n d, Nat.mul_add_div (hdiv i), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        refine Submodule.subset_span ⟨i, by change n * d ≤ n * d + j.val; omega, ?_⟩
        simp only [v, hei]
        congr 1
        apply Fin.ext
        change (n * d + j.val) % d = j.val
        rw [Nat.mul_comm n d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      · simp [L.trivial n (by omega)]
  have hv : Submodule.span ℝ (Set.range v) = ⊤ := by
    simpa [L.layer_zero, Set.image_univ] using hvt 0
  obtain ⟨r, p, b, _, hb, ht⟩ := orderedBasisOfSurjective v hv
  have hr : r = d := by
    simpa using (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis a)
  subst r
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · intro j x y hy
    by_cases hj : j < d
    · let t : Fin d := ⟨j, hj⟩
      let n := (e (p t)).val
      have hcut : {i : Fin d | (p t).val ≤ (p i).val} = {i | j ≤ i.val} := by
        ext i
        exact p.le_iff_le
      have hyL : y ∈ (L.layer n).toSubmodule := by
        rw [basisTail, ← hcut, ht] at hy
        rw [← hvt]
        have hn : n * d ≤ (p t).val :=
          (Nat.le_div_iff_mul_le (hdiv (p t))).mp le_rfl
        exact Submodule.span_mono (Set.image_mono (fun i hi => hn.trans hi)) hy
      have hbr : ⁅x, y⁆ ∈ (L.layer (n + 1)).toSubmodule := by
        change ⁅x, y⁆ ∈ L.layer (n + 1)
        simpa only [Nat.add_comm 1 n] using
          L.bracket_mem 1 n (by rw [L.layer_one]; trivial) hyL
      rw [← hvt, ← ht] at hbr
      apply Submodule.span_mono _ hbr
      apply Set.image_mono
      intro i hi
      change j + 1 ≤ i.val
      have hpi : (p t).val < (p i).val :=
        lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (hdiv (p t))).mp (Nat.lt_succ_self n)) hi
      have : t < i := p.lt_iff_lt.mp hpi
      exact this
    · have hy0 : y = 0 := by
        apply b.repr.injective
        ext i
        rw [(mem_tail_iff b j y).mp hy i (by omega)]
        simp
      simp [hy0]
  · intro n
    obtain ⟨l, hl, heq⟩ := tailCut {i : Fin d | n * d ≤ (p i).val}
      (by
        intro i j hi hij
        exact (show n * d ≤ (p i).val from hi).trans (p.monotone hij))
    refine ⟨l, hl, ?_⟩
    rw [← (hL n).1]
    change ((L.layer n).toSubmodule : Set P.Algebra) = _
    rw [← hvt, ← ht, heq, basisTail]
  · intro i j
    rw [hb]
    change RationalEntryHeightAtMost (a.repr (u (e (p i)) _) j) M
    unfold u
    split
    · rename_i h
      refine ⟨B (e (p i)) j ⟨(p i).val % d, h⟩, ?_, ?_⟩
      · exact (congrFun (a.equivFun.apply_symm_apply
          (fun l => (B (e (p i)) l ⟨(p i).val % d, h⟩ : ℝ))) j).symm
      · exact_mod_cast hB (e (p i)) j ⟨(p i).val % d, h⟩
    · exact ⟨0, by simp, by simpa [rationalHeight] using (show (1 : ℝ) ≤ M by exact_mod_cast hM)⟩

/-- Coordinate heights bound the operator on the real coordinate spaces. -/
private theorem coordNorm {P : NilpotentLieGroup.{u,v}} {d M : ℕ}
    (a b : Module.Basis (Fin d) ℝ P.Algebra)
    (h : ∀ i j, RationalEntryHeightAtMost (a.repr (b i) j) M) (x : Fin d → ℝ) :
    ‖a.equivFun (b.equivFun.symm x)‖ ≤ (d : ℝ) * M * ‖x‖ := by
  classical
  choose q hq hheight using h
  let T : Matrix (Fin d) (Fin d) ℚ := fun j i => q i j
  have hT : RationalOpsSpec.MatrixBounded M T := fun j i => by exact_mod_cast hheight i j
  have heq : (T.map ((↑) : ℚ → ℝ)).mulVec x = a.equivFun (b.equivFun.symm x) := by
    ext j
    change (∑ i, (q i j : ℝ) * x i) = a.repr (b.equivFun.symm x) j
    simp_rw [hq, ← show ∀ i, b.repr (b.equivFun.symm x) i = x i from
      fun i => congrFun (b.equivFun.apply_symm_apply x) i]
    exact a.sum_repr_mul_repr b _ j
  simpa only [heq, Fintype.card_fin] using RationalOps.realSize T M hT x

set_option maxHeartbeats 600000 in
/-- The refiltered nilmanifold uses the original lattice, with an adapted
integral basis and a controlled metric comparison on the actual cosets. -/
theorem refiltration : InvHeavyTightenedModelSpec.refiltrationStatement.{u,v} := by
  intro s k C
  obtain ⟨Ca, ambient⟩ := Grids.ambientGrids.{u,v} s k
  obtain ⟨Cb, reduce⟩ := Grids.adaptedBasisFromGrids.{u,v} s k
  obtain ⟨Cm, compare⟩ := ChainMetric.lieMapComparison.{u,v} s s k k
  let depth₀ := max Ca 1
  let depth₁ := depth₀ + 11 + 1
  let depth₂ := depth₁ + Cb + 1
  let depth₃ := depth₂ + 1 + 1
  let depth₄ := depth₃ + 1 + Cm + 1
  obtain ⟨D, hD⟩ := Grids.budget.2.2 depth₄ (C + 1) C
  refine ⟨D, ?_⟩
  intro A hA P d Y E F hs hd hE hLayers
  let a := E.basis
  let M := ⌊Q A C⌋₊
  let H (n : ℕ) := GridsSpec.budget (d + d) M n
  have hM : 1 ≤ M := by
    apply Nat.le_floor
    simpa only [Nat.cast_one, Q] using Real.one_le_exp (by unfold power; positivity)
  have hMle : (M : ℝ) ≤ Q A C := Nat.floor_le (Real.exp_pos _).le
  have hH (n) : 1 ≤ H n := hM.trans (GridsInducedCoordinates.inputHeight_le_budget hM)
  have hAbsorb (n t : ℕ) : GridsSpec.budget d (H n) t ≤ H (n + t + 1) :=
    (budgetDimension (by omega : d ≤ d + d) (hH n)).trans
      (GridsInducedCoordinates.iteratedBudget_comp hM)
  have hGrow (n) : RationalOpsSpec.BoundsAt d (H n) (H (n + 1)) :=
    (RationalOps.iteratedGrowth (d + d) M n d hM (by omega)).1
  have hBase (n) : M ≤ H n := GridsInducedCoordinates.inputHeight_le_budget hM
  have hMono {n t} (h : n ≤ t) : H n ≤ H t := budget_mono_depth hM h
  have ha : ChartSpec.RationalBasis a M := by
    intro i j l
    obtain ⟨q, hq, hqB⟩ := hE i j l
    exact ⟨q, hq, by exact_mod_cast Nat.le_floor hqB⟩
  obtain ⟨b, hbFlag, hab⟩ := flagBasis F a hM (by
    intro n hn
    obtain ⟨W, ⟨m, B, _, _, hB, hLI, hW⟩, hmem⟩ := hLayers n hn
    exact ⟨m, B, fun i j => Nat.le_floor (hB i j), hLI, fun z => by rw [hW]; exact hmem z⟩)
  have hab₀ (i j) : RationalEntryHeightAtMost (a.repr (b i) j) (H depth₀) :=
    entryHeight_mono (hBase _) (hab i j)
  have hba₀ (i j) : RationalEntryHeightAtMost (b.repr (a i) j) (H depth₀) :=
    entryHeight_mono ((inverseBound_mono (hBase 0)).trans
      ((hGrow 0).2.2.2.2.1.trans (hMono (Nat.le_max_right Ca 1))))
      (GridsInducedCoordinates.boundedInverseBasis a b hM hab i j)
  have hbRat := Chart.transport P P d d (H depth₀) a b LinearMap.id LinearMap.id
    (hH _) (fun i j l => entryHeight_mono (hBase _) (ha i j l)) hab₀ hba₀ (fun _ _ => rfl)
  obtain ⟨inner, outer, hi, ho, hGrid, _⟩ := ambient P d M Y E hs hM ha
  have hGridBound : GridsSpec.budget d M Ca ≤ H depth₀ :=
    (budgetDimension (by omega : d ≤ d + d) hM).trans (hMono (Nat.le_max_left Ca 1))
  let L := b.equivFun.symm.trans a.equivFun
  obtain ⟨q, r, hq, hr, hGrid'⟩ := GridsInducedCoordinates.logarithmicGrids_comap
    a b Y.lattice (MonoidHom.id P.G) L.toLinearMap L.symm.toLinearMap L.left_inv (hH _)
    le_rfl (hi.trans hGridBound) (ho.trans hGridBound)
    (fun i j => by
      change RationalEntryHeightAtMost (a.repr (b.equivFun.symm (Pi.single j 1)) i) _
      rw [basis_equivFun_symm_single]
      exact hab₀ j i)
    (fun i j => by
      change RationalEntryHeightAtMost (b.repr (a.equivFun.symm (Pi.single j 1)) i) _
      rw [basis_equivFun_symm_single]
      exact hba₀ j i)
    (fun x => by
      change P.exp (b.equivFun.symm x) = P.exp (a.equivFun.symm (a.equivFun (b.equivFun.symm x)))
      rw [LinearEquiv.symm_apply_apply])
    hGrid
  have hGridSame : GridsSpec.HasLogarithmicGrids b Y.lattice r q := by simpa using hGrid'
  have hSmallGrid : GridsSpec.budget d (H depth₀) 1 ≤ H depth₁ :=
    (hAbsorb depth₀ 1).trans (hMono (by dsimp [depth₁]; omega))
  obtain ⟨Y', E', hΓ, hF, _, hChange, hE'⟩ :=
    reduce P d (H depth₁) F Y.lattice b hs (hH _)
      (fun i j l => entryHeight_mono (hAbsorb depth₀ 11) (hbRat i j l))
      hbFlag q r (hq.trans hSmallGrid) (hr.trans hSmallGrid) hGridSame
  let c := E'.basis
  have hOut : GridsSpec.budget d (H depth₁) Cb ≤ H depth₂ := hAbsorb depth₁ Cb
  have hc : ChartSpec.RationalBasis c (H depth₂) :=
    fun i j l => entryHeight_mono hOut (hE' i j l)
  have hcb (i j) : RationalEntryHeightAtMost (c.repr (b i) j) (H depth₂) :=
    entryHeight_mono hOut (hChange.2 i j)
  have hbc (i j) : RationalEntryHeightAtMost (b.repr (c i) j) (H depth₂) :=
    entryHeight_mono hOut (hChange.1 i j)
  have h02 : H depth₀ ≤ H depth₂ := hMono (by dsimp [depth₂, depth₁]; omega)
  have h23 : H depth₂ ≤ H depth₃ := hMono (by dsimp [depth₃]; omega)
  have hSum : RationalOpsSpec.sumBound d (H depth₂ * H depth₂) ≤ H depth₃ :=
    (hGrow depth₂).2.2.1.trans (hMono (by dsimp [depth₃]; omega))
  have hac (i j) : RationalEntryHeightAtMost (a.repr (c i) j) (H depth₃) := by
    rw [← a.sum_repr_mul_repr b (c i) j]
    exact entryHeight_mono hSum (entryHeight_sum_mul (hH depth₂) _ _
      (fun l => entryHeight_mono h02 (hab₀ l j)) (hbc i))
  have hca (i j) : RationalEntryHeightAtMost (c.repr (a i) j) (H depth₃) := by
    rw [← c.sum_repr_mul_repr b (a i) j]
    exact entryHeight_mono hSum (entryHeight_sum_mul (hH depth₂) _ _
      (fun l => hcb l j) (fun l => entryHeight_mono h02 (hba₀ i l)))
  -- One further budget increment controls the sup-norm operator bound.
  have hNormBound : d * H depth₃ ≤ H (depth₃ + 1) := by
    have hprod : d * H depth₃ ≤ RationalOpsSpec.sumBound d (H depth₃ * H depth₃) := by
      by_cases hd : d = 0
      · simp [hd]
      · apply Nat.mul_le_mul (le_max_right 1 d)
        calc
          H depth₃ ≤ H depth₃ * H depth₃ := by
            simpa using Nat.mul_le_mul_left (H depth₃) (hH depth₃)
          _ ≤ (H depth₃ * H depth₃) ^ d := by
            simpa only [pow_one] using Nat.pow_le_pow_right (Nat.mul_pos (hH _) (hH _))
              (show 1 ≤ d by omega)
    exact hprod.trans (hGrow depth₃).2.2.1
  let Lc := (c.equivFun.symm.trans a.equivFun).toLinearMap
  let K := H (depth₃ + 1)
  have hNK (x : Fin d → ℝ) : ‖Lc x‖ ≤ (K : ℝ) * ‖x‖ := by
    apply (coordNorm a c hac x).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNormBound) (norm_nonneg _)
  let J := Lc.mkContinuous (K : ℝ) hNK
  have h3K : H depth₃ ≤ K := hMono (Nat.le_succ _)
  have hK : 1 ≤ K := hH _
  obtain ⟨_, hdist⟩ := compare P P d d K Y' Y E' E hs hs hK
    (fun i j l => entryHeight_mono (h23.trans h3K) (hc i j l))
    (fun i j l => entryHeight_mono ((hBase _).trans h3K) (ha i j l))
    (MonoidHom.id P.G) J (J.opNorm_le_bound (by positivity) hNK)
    (fun g => by
      change a.equivFun (P.log g) = a.equivFun (c.equivFun.symm (c.equivFun (P.log g)))
      rw [LinearEquiv.symm_apply_apply])
    (by rw [hΓ]; exact le_rfl)
  have hdA : ((d + d : ℕ) : ℝ) ≤ A ^ (C + 1) := by
    have hd' : (d : ℝ) ≤ A ^ C := hd
    rw [Nat.cast_add, ← two_mul, pow_succ]
    exact mul_le_mul_of_nonneg_left hd' (by norm_num) |>.trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hA (by positivity))
  have hBudget : (H depth₄ : ℝ) ≤ Q A D := hD A (d + d) M hA hM hdA hMle
  have hOut3 : (H depth₃ : ℝ) ≤ Q A D :=
    (Nat.cast_le.mpr (hMono (by dsimp [depth₄]; omega))).trans hBudget
  have widen {z : ℝ} (hz : RationalEntryHeightAtMost z (H depth₃)) :
      RationalEntryHeightAtMost z (Q A D) := by
    obtain ⟨r, hr, hh⟩ := hz
    exact ⟨r, hr, hh.trans hOut3⟩
  refine ⟨Y', E', hΓ, hF, fun i j l => widen (entryHeight_mono h23 (hc i j l)),
    fun i j => widen (hac i j), fun i j => widen (hca i j), ?_⟩
  intro x y
  apply (hdist x y).trans
  apply mul_le_mul_of_nonneg_right _ (quotientDistance_nonneg E' _ _)
  have hh : GridsSpec.budget (d + d) K Cm ≤ H depth₄ :=
    GridsInducedCoordinates.iteratedBudget_comp hM
  change (GridsSpec.budget (d + d) K Cm : ℝ) ≤ Q A D
  exact (Nat.cast_le.mpr hh).trans hBudget

end

end LocalUniformity.InvHeavyTightenedModel
