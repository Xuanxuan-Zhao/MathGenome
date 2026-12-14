import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpInvariant
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter
open scoped ContDiff Manifold

namespace LocalUniformity.SpInvariant

universe w u v

noncomputable section

set_option linter.checkUnivs false in
abbrev rootData := SpInvariantSpec.RootData

abbrev isRootScale := @SpInvariantSpec.IsRootScale
abbrev window := @SpInvariantSpec.window
abbrev controlled := @SpInvariantSpec.Controlled
abbrev boundedLogPolynomial := @SpInvariantSpec.BoundedLogPolynomial
abbrev boundedRootValue := @SpInvariantSpec.BoundedRootValue
abbrev dilation := @SpInvariantSpec.dilation
abbrev descentData := @SpInvariantSpec.DescentData
abbrev intersectionLattice := @SpInvariantSpec.intersectionLattice
abbrev controlledIntersection := @SpInvariantSpec.ControlledIntersection
abbrev isDescentState := @SpInvariantSpec.IsDescentState
abbrev initialData := @SpInvariantSpec.initialData
abbrev selectedData := @SpInvariantSpec.selectedData

variable {ι : Type w} {l : Filter ι} {R : rootData.{w,u,v} ι}

private theorem ambientSubgroupHeight {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d) :
    B.subgroupHeightAtMost ⊤ 1 := by
  refine ⟨⟨?_, ?_⟩, ⊤, d, B.basis.map Submodule.topEquiv.symm, ?_, ?_⟩
  · simpa only [X.layer_zero] using X.connected 0
  · have h := X.rational 0
    rw [X.layer_zero] at h
    exact h
  · ext x
    simp
  · intro j m
    change RationalEntryHeightAtMost (B.basis.repr (B.basis j) m) 1
    by_cases h : j = m
    · subst m
      exact ⟨1, by simp, by norm_num [rationalHeight]⟩
    · exact ⟨0, by simp [Module.Basis.repr_self, h], by norm_num [rationalHeight]⟩

open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private theorem rationalHeight_mono {x M M' : ℝ}
    (h : RationalEntryHeightAtMost x M) (hM : M ≤ M') :
    RationalEntryHeightAtMost x M' := by
  obtain ⟨a, ha, hheight⟩ := h
  exact ⟨a, ha, hheight.trans hM⟩

theorem intersectionGeometry : SpInvariantSpec.intersectionGeometryStatement.{w,u,v} := by
  intro ι l R H hR hH
  obtain ⟨b₁, hB⟩ := hR.2.2
  obtain ⟨b₂, hHeight⟩ := hH
  obtain ⟨C, hGrids⟩ := Grids.subgroupGrids.{u,v} R.filtrationDegree R.filtrationDegree
  obtain ⟨A, hBudget⟩ := Grids.budget.2.1 R.dimension C
  let b := max b₁ b₂
  have hLog : ∀ᶠ i in l, 2 ≤ Real.log (R.scale i) :=
    (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop 2
  refine ⟨(b + 2) * A, ?_⟩
  filter_upwards [hB, hHeight, hLog] with i hB hH hLog
  let Q := Real.log (R.scale i)
  let M := ⌈Q ^ b⌉₊
  have hQ : 1 ≤ Q := (by norm_num : (1 : ℝ) ≤ 2).trans hLog
  have hQM : Q ^ b ≤ (M : ℝ) := Nat.le_ceil _
  have hPow : 1 ≤ Q ^ b := one_le_pow₀ hQ
  have hM : 1 ≤ M := by
    exact_mod_cast hPow.trans hQM
  have hB' : ChartSpec.RationalBasis (R.basis i).basis M := fun j k m =>
    rationalHeight_mono (hB j k m)
      ((pow_le_pow_right₀ hQ (le_max_left b₁ b₂)).trans hQM)
  have hMbudget : 2 * (M : ℝ) ≤ Q ^ (b + 2) := by
    have hCeil := (Nat.ceil_lt_add_one (show 0 ≤ Q ^ b by positivity)).le
    have hSquare : (4 : ℝ) ≤ Q ^ 2 := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ Q ^ 2 := pow_le_pow_left₀ (by norm_num) hLog 2
    calc
      2 * (M : ℝ) ≤ 4 * Q ^ b := by linarith
      _ ≤ Q ^ b * Q ^ 2 := by
        rw [mul_comm 4]
        exact mul_le_mul_of_nonneg_left hSquare (by positivity)
      _ = Q ^ (b + 2) := (pow_add ..).symm
  have hBudget' : (GridsSpec.budget R.dimension M C : ℝ) ≤ Q ^ ((b + 2) * A) := by
    have hcast : (GridsSpec.budget R.dimension M C : ℝ) ≤ (2 * (M : ℝ)) ^ A := by
      exact_mod_cast hBudget M hM
    rw [pow_mul]
    exact hcast.trans (pow_le_pow_left₀ (by positivity) hMbudget _)
  have hBudgetLower : M ≤ GridsSpec.budget R.dimension M C := by
    change M ≤ ((R.dimension + 2) * M) ^ ((R.dimension + 2) ^ (3 * C))
    calc
      M ≤ (R.dimension + 2) * M := by
        simpa using Nat.mul_le_mul_right M (show 1 ≤ R.dimension + 2 by omega)
      _ ≤ _ := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0 < (R.dimension + 2) * M)
          (Nat.one_le_pow (3 * C) (R.dimension + 2) (by omega))
  obtain ⟨hRat, V, e, a, hV, ha⟩ := hH
  have hClosed : IsClosed (H i : Set (R.group i).G) := by
    have hpre : (H i : Set (R.group i).G) = (R.group i).log ⁻¹' (V : Set (R.group i).Algebra) := by
      ext x
      rw [Set.mem_preimage, hV, Set.mem_preimage, (Bch.diffeomorphism (R.group i)).2.1 x]
    rw [hpre]
    exact V.closed_of_finiteDimensional.preimage
      (Bch.diffeomorphism (R.group i)).2.2.2.continuous
  obtain ⟨S, hS, hExp⟩ := Bch.subgroup (R.group i) (H i) hClosed hRat.1
  have hVS : V = S.toSubmodule := SetLike.coe_injective (hV.trans hS.symm)
  subst V
  have ha' (j : Fin e) (m : Fin R.dimension) :
      RationalEntryHeightAtMost ((R.basis i).basis.repr (a j : (R.group i).Algebra) m) M :=
    rationalHeight_mono (ha j m)
      ((pow_le_pow_right₀ hQ (le_max_right b₁ b₂)).trans hQM)
  obtain ⟨L, _⟩ := Bch.logarithmFiltration (R.group i) R.filtrationDegree
    (R.model i).toFilteredLieGroup
  obtain ⟨U, hU, _, _, _, P, Y, f, E, a', hf, hfs, _, he, hΛ, _, hChange, hControl⟩ :=
    hGrids (R.group i) R.dimension M (R.model i) (R.basis i) S e a
      (lowerCentral_eq_bot L) hM hB' ha'
  have hUH : U = H i := SetLike.coe_injective (hU.trans hExp)
  subst U
  refine ⟨_, S, e, a, hBudget', hExp.symm, ?_, P, Y, f, E, a',
    hf, hfs, he, hΛ, hChange, hControl⟩
  intro j m
  exact rationalHeight_mono (ha' j m) (by exact_mod_cast hBudgetLower)

theorem «initialize» : SpInvariantSpec.initializationStatement.{w,u,v} := by
  intro ι l R E η hR hPoly hValue hE hidentity
  obtain ⟨_, hscale⟩ := hR.2.1
  have hHeight : ∃ b : ℕ, ∀ᶠ i in l,
      (R.basis i).subgroupHeightAtMost ((initialData R E η).subgroup i) (Real.log (R.scale i) ^ b) :=
    ⟨0, Filter.Eventually.of_forall fun i => by
      simpa [initialData, SpInvariantSpec.initialData] using ambientSubgroupHeight (R.basis i)⟩
  refine ⟨hR, ⟨hHeight, intersectionGeometry l R _ hR hHeight⟩,
    hPoly, hValue, ?_, hE, ⟨1, zero_lt_one, ?_⟩, ?_⟩
  · intro C hC j
    exact ⟨0, Filter.Eventually.of_forall fun i a => Fin.elim0 a⟩
  · filter_upwards [hscale] with i hi
    obtain ⟨_, _, _, _, hr, _⟩ := hi.1
    simpa [SpInvariantSpec.initialData] using (zero_le_one.trans hr)
  · filter_upwards [hidentity] with i hi
    refine ⟨Or.inl rfl, fun _ h => h, ?_, ?_⟩
    · intro t
      simp [SpInvariantSpec.initialData]
    · intro e he
      simpa [SpInvariantSpec.initialData, SpInvariantSpec.intersectionLattice] using hi e he

private theorem logCoords_inv {G : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ G.Algebra) (g : G.G) (m : Fin d) :
    ChartSpec.logCoords b g⁻¹ m = -ChartSpec.logCoords b g m := by
  have hp : G.exp (-G.log g) = g⁻¹ := by
    simpa [NilpotentLieGroup.realPower] using Bch.integerPower G g (-1)
  have hlog := (Bch.diffeomorphism G).1 (-G.log g)
  simp only [ChartSpec.logCoords, ← hp, hlog, map_neg, Finsupp.neg_apply]

private theorem iteratedDeriv_dilate (j : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    iteratedDeriv j (fun t => f (a * t)) = fun t => a ^ j * iteratedDeriv j f (a * t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    funext t
    rw [iteratedDeriv_succ, ih, deriv_const_mul_field, deriv_comp_mul_left,
      iteratedDeriv_succ, pow_succ, smul_eq_mul, mul_assoc]

private theorem eventually_radius_le (hR : isRootScale l R) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ i in l, B * R.radius i ≤ R.scale i := by
  obtain ⟨M, hM⟩ := hR.2.1
  have hratio := (Real.isLittleO_log_id_atTop.comp_tendsto hR.1).bound
    (show 0 < (1 + B * |M|)⁻¹ by positivity)
  filter_upwards [hM, hratio] with i hi hlog
  rcases hi.1 with ⟨hM₁, hN, _, _, _, hr, _⟩
  have hlog' : Real.log (R.scale i) ≤ (1 + B * M)⁻¹ * R.scale i := by
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (Real.log_pos hN).le,
      abs_of_nonneg (zero_le_one.trans hN.le), abs_of_nonneg (zero_le_one.trans hM₁)] using hlog
  have hBM : 0 ≤ B * M := mul_nonneg hB (zero_le_one.trans hM₁)
  calc
    B * R.radius i ≤ B * (M * Real.log (R.scale i)) := mul_le_mul_of_nonneg_left hr hB
    _ = B * M * Real.log (R.scale i) := by ring
    _ ≤ (1 + B * M) * Real.log (R.scale i) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos hN).le
    _ ≤ R.scale i := by
      simpa [← mul_assoc, (by positivity : 1 + B * M ≠ 0)] using
        mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 1 + B * M by positivity)

private theorem normalized_dilation {D : ℕ} {M N r c ε U : ℝ} {n : ℕ}
    {z : Fin n → ℝ} {e : SpGapsSpec.Record n}
    (hN : 1 < N) (h : SpGapsSpec.IsSelectionScale D M N r c ε U) :
    U * SpGapsSpec.normalizedGap N z c ε U e = ε * (SpGapsSpec.gap N z e - c) := by
  have hU : 0 < U := lt_of_lt_of_le
    (div_pos (Real.rpow_pos_of_pos (Real.log_pos hN) _) (by norm_num)) h.2.2.1
  unfold SpGapsSpec.normalizedGap
  field_simp

private theorem dilation_bounds (hR : isRootScale l R)
    {A : descentData R} {D : ℕ} {ε U : ι → ℝ}
    {F : (i : ι) → Finset (SpGapsSpec.Record (R.vertices i))} {B : ℝ}
    (hscale : ∀ᶠ i in l,
      SpGapsSpec.IsSelectionScale D B (R.scale i) (R.radius i) (A.center i) (ε i) (U i) ∧
      F i ⊆ A.retained i ∧
      ∀ e ∈ F i, SpGapsSpec.normalizedGap (R.scale i) (R.positions i)
        (A.center i) (ε i) (U i) e ∈ Set.Icc (1 : ℝ) 2)
    {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∀ e ∈ F i,
      |dilation R i (A.center i) (ε i) e| ≤ 3 ∧
      ∀ t ∈ window R i C, |dilation R i (A.center i) (ε i) e * t - t| ≤ K * R.radius i := by
  obtain ⟨M, hM⟩ := hR.2.1
  let b := max 1 B
  have hb : 1 ≤ b := le_max_left ..
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  refine ⟨4 * b * (|M| + 1), by positivity, ?_⟩
  filter_upwards [hM, hscale, eventually_radius_le hR (2 * b) (by positivity),
    eventually_radius_le hR C hC.le] with i hi hs hrb hrC
  rcases hi with ⟨⟨hM₁, hN, _, _, hr, _⟩, hy₁, hy₂⟩
  have hN₀ : 0 < R.scale i := zero_lt_one.trans hN
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  have hy₀ : 0 ≤ R.root i := (div_nonneg hN₀.le hM₀.le).trans hy₁
  have hr₀ : 0 ≤ R.radius i := zero_le_one.trans hr
  intro e he
  let σ := SpGapsSpec.normalizedGap (R.scale i) (R.positions i) (A.center i) (ε i) (U i) e
  have hσ : σ ∈ Set.Icc (1 : ℝ) 2 := hs.2.2 e he
  have hU : 0 ≤ U i := (div_pos (Real.rpow_pos_of_pos (Real.log_pos hN) _) (by norm_num)).le.trans
    hs.1.2.2.1
  have hUb : U i ≤ b * R.radius i :=
    hs.1.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr₀)
  let x := U i * σ / R.scale i
  have hx : |x| ≤ 2 * b * R.radius i / R.scale i := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hU (zero_le_one.trans hσ.1)) hN₀.le)]
    apply div_le_div_of_nonneg_right _ hN₀.le
    calc
      U i * σ ≤ U i * 2 := mul_le_mul_of_nonneg_left hσ.2 hU
      _ ≤ b * R.radius i * 2 := mul_le_mul_of_nonneg_right hUb (by norm_num)
      _ = 2 * b * R.radius i := by ring
  have hx₁ : |x| ≤ 1 := hx.trans ((div_le_one hN₀).mpr hrb)
  have hxExp := Real.abs_exp_sub_one_le hx₁
  have hα : dilation R i (A.center i) (ε i) e = Real.exp x := by
    unfold dilation SpInvariantSpec.dilation x σ
    rw [normalized_dilation hN hs.1]
  rw [hα]
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    linarith [(abs_le.mp hxExp).2]
  · intro t ht
    have ht' : |t - R.root i| ≤ C * R.radius i := ht
    have htSize : |t| ≤ (|M| + 1) * R.scale i := by
      calc
        |t| = |t - R.root i + R.root i| := by ring_nf
        _ ≤ |t - R.root i| + |R.root i| := abs_add_le _ _
        _ ≤ R.scale i + M * R.scale i := add_le_add (ht'.trans hrC)
          (by rwa [abs_of_nonneg hy₀])
        _ = (|M| + 1) * R.scale i := by rw [abs_of_nonneg hM₀.le]; ring
    calc
      |Real.exp x * t - t| = |Real.exp x - 1| * |t| := by rw [← abs_mul]; ring_nf
      _ ≤ (2 * (2 * b * R.radius i / R.scale i)) * ((|M| + 1) * R.scale i) :=
        mul_le_mul (hxExp.trans (mul_le_mul_of_nonneg_left hx (by norm_num)))
          htSize (abs_nonneg t) (by positivity)
      _ = 4 * b * (|M| + 1) * R.radius i := by field_simp; ring

private theorem reverse_identity {G : Type*} [Group G] {a b : ℝ}
    {g E : ℝ → G} {γ : G} (hab : a * b = 1)
    (h : ∀ t, g (a * t) = E t * g t * γ) (t : ℝ) :
    g (b * t) = (E (b * t))⁻¹ * g t * γ⁻¹ := by
  have ht := h (b * t)
  rw [← mul_assoc a, hab, one_mul] at ht
  rw [ht]
  group

theorem select : SpInvariantSpec.selectionStatement.{w,u,v} := by
  intro ι l R A D ε U F hA hselect
  rcases hA with ⟨hR, hheight, hPoly, hValue, hFactors, hErrors, hcenter, hA⟩
  obtain ⟨B, hselect⟩ := hselect
  refine ⟨⟨hR, hheight, hPoly, hValue, hFactors, ?_, hcenter, ?_⟩, ?_, ?_⟩
  · intro C hC j
    obtain ⟨K, hK, hb⟩ := dilation_bounds hR hselect hC
    obtain ⟨b, hb'⟩ := hErrors (C + K) (by positivity) j
    have hlog : ∀ᶠ i in l, 3 ≤ Real.log (R.scale i) :=
      (Real.tendsto_log_atTop.comp hR.1).eventually_ge_atTop 3
    refine ⟨j + b, ?_⟩
    filter_upwards [hb, hb', hselect, hlog] with i hi hOld hs hS
    intro e t ht m
    have he := hs.2.1 e.property
    let f := fun s => ChartSpec.logCoords (R.basis i).basis (A.error i e s) m
    let a := dilation R i (A.center i) (ε i) e
    have ht' : |t - R.root i| ≤ C * R.radius i := ht
    obtain ⟨ha, hmove⟩ := hi e e.property
    have hr : 0 ≤ R.radius i :=
      nonneg_of_mul_nonneg_right (ht'.trans' (abs_nonneg _)) hC
    have hS₁ : 1 ≤ Real.log (R.scale i) := (by norm_num : (1 : ℝ) ≤ 3).trans hS
    change
      let q := fun s => ChartSpec.logCoords (R.basis i).basis ((selectedData A ε F).error i e s) m
      ContDiffAt ℝ j q t ∧ |iteratedDeriv j q t| ≤ Real.log (R.scale i) ^ (j + b)
    by_cases hsign : ε i = A.sign i
    · have hwin : t ∈ window R i (C + K) := by
        change |t - R.root i| ≤ (C + K) * R.radius i
        rw [add_mul]
        linarith [mul_nonneg hK.le hr]
      have hf := hOld ⟨e, he⟩ t hwin m
      simp only [selectedData, SpInvariantSpec.selectedData, hsign, ite_true]
      exact ⟨hf.1, hf.2.trans (by
        rw [pow_add]
        have hpow : 1 ≤ Real.log (R.scale i) ^ j := one_le_pow₀ hS₁
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow
          (pow_nonneg (zero_le_one.trans hS₁) b))⟩
    · have hwin : a * t ∈ window R i (C + K) := by
        change |a * t - R.root i| ≤ (C + K) * R.radius i
        calc
          |a * t - R.root i| = |(a * t - t) + (t - R.root i)| := by ring_nf
          _ ≤ |a * t - t| + |t - R.root i| := abs_add_le _ _
          _ ≤ K * R.radius i + C * R.radius i := add_le_add (hmove t ht) ht'
          _ = (C + K) * R.radius i := by ring
      have hf : ContDiffAt ℝ j f (a * t) ∧
          |iteratedDeriv j f (a * t)| ≤ Real.log (R.scale i) ^ b :=
        hOld ⟨e, he⟩ (a * t) hwin m
      simp only [selectedData, SpInvariantSpec.selectedData, hsign, ite_false, logCoords_inv]
      change ContDiffAt ℝ j (fun s => -f (a * s)) t ∧
        |iteratedDeriv j (fun s => -f (a * s)) t| ≤ Real.log (R.scale i) ^ (j + b)
      refine ⟨(hf.1.comp t (contDiffAt_const.mul contDiffAt_id)).neg, ?_⟩
      rw [iteratedDeriv_fun_neg, abs_neg, iteratedDeriv_dilate, abs_mul, abs_pow, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha.trans hS) _)
        hf.2 (abs_nonneg _) (by positivity)
  · filter_upwards [hA, hselect] with i hi hs
    rcases hi with ⟨hsgn, hsub, hg, hE⟩
    refine ⟨hs.1.2.1, hs.2.1.trans hsub, hg, ?_⟩
    intro e he
    obtain ⟨hγ, hE⟩ := hE e (hs.2.1 he)
    by_cases hsign : ε i = A.sign i
    · simpa [selectedData, SpInvariantSpec.selectedData, SpInvariantSpec.intersectionLattice,
        hsign] using And.intro hγ hE
    · have hopen : ε i = -A.sign i := by
        rcases hs.1.2.1 with h₁ | h₁ <;> rcases hsgn with h₂ | h₂ <;>
          simp_all
      have hprod : dilation R i (A.center i) (A.sign i) e *
          dilation R i (A.center i) (ε i) e = 1 := by
        unfold dilation SpInvariantSpec.dilation
        rw [← Real.exp_add, hopen, neg_mul, neg_div, add_neg_cancel, Real.exp_zero]
      have hl := (intersectionLattice A i).inv_mem hγ
      refine ⟨by simpa [selectedData, SpInvariantSpec.selectedData, SpInvariantSpec.intersectionLattice,
        hsign] using hl, ?_⟩
      intro t
      have hIdent := reverse_identity hprod (fun s => (hE s).2) t
      simpa [selectedData, SpInvariantSpec.selectedData, hsign] using
        And.intro ((A.subgroup i).inv_mem (hE (dilation R i (A.center i) (ε i) e * t)).1) hIdent
  · obtain ⟨M, hM⟩ := hR.2.1
    filter_upwards [hselect, hM] with i hs hi
    intro e he
    unfold SpInvariantSpec.dilation
    rw [normalized_dilation hi.1.2.1 hs.1]
  · intro C hC
    obtain ⟨K, hK, hbound⟩ := dilation_bounds hR hselect hC
    exact ⟨K, hK, hbound.mono (fun _ hi e he => (hi e he).2)⟩

end

end LocalUniformity.SpInvariant
