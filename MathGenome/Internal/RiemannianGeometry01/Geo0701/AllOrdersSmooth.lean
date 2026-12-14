import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.AllOrdersSmooth
import MathGenome.Internal.RiemannianGeometry01.Geo0701.InteriorSupEstimate
import MathGenome.Internal.FourierSobolev.P102.U4.MeyersSerrin
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal

namespace Geo0701

open P102.U4

open private norm_iterated_le_partial_sum from MathGenome.Internal.RiemannianGeometry01.Geo0701.InteriorSupEstimate

private theorem partialWord_sub_on {n : ℕ} {U : Opens (Space n)}
    {f g : Space n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (l : List (Fin n)) :
    EqOn (partialWord (f - g) l) (partialWord f l - partialWord g l) U := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    have dif (v : Space n → ℝ) (hv : ContDiffOn ℝ ∞ v U) :
        DifferentiableAt ℝ (partialWord v l) x :=
      ((partialWord_contDiffOn U (hv.of_le (by simp : ((1 + l.length : ℕ) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω)))
          l 1 le_rfl).differentiableOn (by simp) x hx).differentiableAt
          (U.isOpen.mem_nhds hx)
    have he := ih.eventuallyEq_of_mem (U.isOpen.mem_nhds hx)
    change fderiv ℝ (partialWord (f - g) l) x (coordinateVector n i) =
      fderiv ℝ (partialWord f l) x (coordinateVector n i) -
        fderiv ℝ (partialWord g l) x (coordinateVector n i)
    rw [he.fderiv_eq, fderiv_sub (dif f hf) (dif g hg), sub_apply]

private theorem derivative_sub_ae {n m : ℕ} {U : Opens (Space n)}
    {f g : Space n → ℝ} {v w : Sobolev ℝ U m 2}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hv : RepresentsSobolevOn f v) (hw : RepresentsSobolevOn g w)
    (β : SobolevIndex n m) :
    (sobolevDerivative v β - sobolevDerivative w β : DomainLp ℝ U 2) =ᵐ[
      volume.restrict (U : Set (Space n))] multiPartial (f - g) β.val := by
  filter_upwards [Lp.coeFn_sub (sobolevDerivative v β) (sobolevDerivative w β),
    hv β, hw β, ae_restrict_mem U.isOpen.measurableSet] with x hsub hxv hxw hx
  rw [hsub]
  change sobolevDerivative v β x - sobolevDerivative w β x =
    multiPartial (f - g) β.val x
  rw [hxv, hxw]
  exact (partialWord_sub_on hf hg (β.val.sort (· ≤ ·)) hx).symm

private theorem exists_uniform_limit {E F : Type*} [UniformSpace F]
    [CompleteSpace F] {f : ℕ → E → F} {s : Set E}
    (hf : UniformCauchySeqOn f atTop s) : ∃ g, TendstoUniformlyOn f g atTop s := by
  classical
  have h (x : E) (hx : x ∈ s) : ∃ y, Tendsto (fun j => f j x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hf.cauchySeq hx)
  choose g hg using h
  refine ⟨fun x => if hx : x ∈ s then g x hx else f 0 x, ?_⟩
  apply hf.tendstoUniformlyOn_of_tendsto
  intro x hx
  simpa [hx] using hg x hx

private theorem smooth_of_uniform_iterated_limits {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {f : ℕ → E → ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U) {m : ℕ}
    {g : ∀ k : ℕ, E → E [×k]→L[ℝ] ℝ}
    (hg : ∀ k ≤ m, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j)) (g k) atTop U) :
    ∃ v : E → ℝ, ContDiffOn ℝ (m : ℕ∞) v U ∧ TendstoUniformlyOn f v atTop U := by
  let z : (E [×0]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] ℝ := (continuousMultilinearCurryFin0 ℝ E ℝ)
  let v := z ∘ g 0
  have hzero (w : E → ℝ) (x : E) : z (iteratedFDeriv ℝ 0 w x) = w x := by
    simp [z, iteratedFDeriv_zero_apply]
  have hv : TendstoUniformlyOn f v atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hg 0 (Nat.zero_le m)) ε hε]
      with j hj x hx
    simpa only [v, Function.comp_apply, ← hzero (f j) x, z.isometry.dist_eq] using hj x hx
  have hd (k : ℕ) (hk : k < m) (x : E) (hx : x ∈ U) :
      HasFDerivAt (g k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ (g (k + 1) x)) x := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ
    have hL : TendstoUniformlyOn (fun j y => L (iteratedFDeriv ℝ (k + 1) (f j) y))
        (fun y => L (g (k + 1) y)) atTop U :=
      L.toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn
        (hg (k + 1) (by omega))
    refine hasFDerivAt_of_tendstoUniformlyOn hU hL (f := fun j => iteratedFDeriv ℝ k (f j))
      (fun j y hy => ?_) (fun y hy => (hg k hk.le).tendsto_at hy) hx
    rw [← Function.comp_apply (f := L), ← fderiv_iteratedFDeriv]
    have hj : ContDiffAt ℝ (↑(k + 1 : ℕ) : ℕ∞ω) (f j) y :=
      (contDiffOn_infty.mp (hf j) (k + 1)).contDiffAt (hU.mem_nhds hy)
    exact (hj.differentiableAt_iteratedFDeriv (Nat.cast_lt.2 (Nat.lt_succ_self k))).hasFDerivAt
  have hid (k : ℕ) (hk : k ≤ m) : EqOn (iteratedFDeriv ℝ k v) (g k) U := by
    induction k with
    | zero =>
      intro x hx
      apply z.injective
      exact hzero v x
    | succ k ih =>
      intro x hx
      have he := (ih (by omega)).eventuallyEq_of_mem (hU.mem_nhds hx)
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq,
        (hd k (by omega) x hx).fderiv, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨v, (contDiffOn_nat_iff_continuousOn_differentiableOn hU.uniqueDiffOn).2 ⟨?_, ?_⟩, hv⟩
  · intro k hk
    have hcont (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ k (f j)) U := by
      apply ((hf j).continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).congr
      exact fun x hx => iteratedFDerivWithin_of_isOpen k hU hx |>.symm
    exact ((hg k hk).continuousOn (Filter.Eventually.of_forall hcont).frequently).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen k hU hx).trans (hid k hk hx))
  · intro k hk x hx
    have he : EqOn (iteratedFDerivWithin ℝ k v U) (g k) U :=
      fun y hy => (iteratedFDerivWithin_of_isOpen k hU hy).trans (hid k hk.le hy)
    exact ((hd k hk x hx).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (hU.mem_nhds hx))).differentiableAt.differentiableWithinAt

/-- Compactly nested balls permit approximation through any prescribed finite order. -/
private theorem finiteOrderRepresentative {n : ℕ} (hn : 1 ≤ n)
    {a b : Space n} {R r : ℝ} (hr : 0 < r) (hsub : closure (ball b r) ⊆ ball a R)
    {u : Space n → ℝ} (m : ℕ)
    (w : P201Specs.H ℝ ⟨ball a R, isOpen_ball⟩ (m + n))
    (hw : (P201Specs.hUnderlying ⟨ball a R, isOpen_ball⟩ (m + n) w : Space n → ℝ)
      =ᵐ[volume.restrict (ball a R)] u) :
    ∃ v : Space n → ℝ, ContDiffOn ℝ (m : ℕ∞) v (ball b r) ∧
      v =ᵐ[volume.restrict (ball b r)] u := by
  classical
  let U : Opens (Space n) := ⟨ball a R, isOpen_ball⟩
  let V := ball b r
  let w' := P201Specs.hToW ℝ U (m + n) w
  have hVU : V ⊆ (U : Set (Space n)) := subset_closure.trans hsub
  obtain ⟨C, hC, hbound⟩ := interiorSupEstimate n hn m a b R r hr hsub
  obtain ⟨f, v, hfv, hv, _⟩ :=
    meyersSerrin_smoothDensity U (m + n) 2 (by norm_num) w'
  have hbound' (i j : ℕ) (α : SobolevIndex n m) (x : Space n) (hx : x ∈ V) :
      ‖multiPartial (f i - f j) α.val x‖ ≤ C * dist (v i) (v j) := by
    have hae (β : SobolevIndex n (m + n)) :=
      derivative_sub_ae (hfv i).1 (hfv j).1 (hfv i).2 (hfv j).2 β
    have hLp (β : SobolevIndex n (m + n)) :
        MemLp (multiPartial (f i - f j) β.val) 2 (volume.restrict (ball a R)) :=
      (Lp.memLp (sobolevDerivative (v i) β - sobolevDerivative (v j) β)).ae_eq (hae β)
    calc
      _ ≤ C * ∑ β : SobolevIndex n (m + n),
          (eLpNorm (multiPartial (f i - f j) β.val) 2
            (volume.restrict (ball a R))).toReal :=
        hbound (f i - f j) ((hfv i).1.sub (hfv j).1) hLp α x hx
      _ = C * dist (v i) (v j) := by
        rw [dist_eq_norm, sobolev_norm U (m + n) 2]
        congr 1
        apply Finset.sum_congr rfl
        intro β _
        change (eLpNorm (multiPartial (f i - f j) β.val) 2
          (volume.restrict (ball a R))).toReal =
          ‖sobolevDerivative (v i) β - sobolevDerivative (v j) β‖
        rw [Lp.norm_def, eLpNorm_congr_ae (hae β)]
        rfl
  have hcu (k : ℕ) (hk : k ≤ m) :
      UniformCauchySeqOn (fun j => iteratedFDeriv ℝ k (f j)) atTop V := by
    let D : ℝ := (n : ℝ) ^ k * Fintype.card (SobolevIndex n m) * C
    have hD : 0 ≤ D := by dsimp [D]; positivity
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hv.cauchySeq) (ε / (D + 1))
      (div_pos hε (by positivity))
    refine ⟨N, fun i hi j hj x hx => ?_⟩
    have hxf := isOpen_ball.mem_nhds (hVU hx)
    have hdiff : iteratedFDeriv ℝ k (f i - f j) x =
        iteratedFDeriv ℝ k (f i) x - iteratedFDeriv ℝ k (f j) x :=
      iteratedFDeriv_sub_apply (((hfv i).1.contDiffAt hxf).of_le (by simp))
        (((hfv j).1.contDiffAt hxf).of_le (by simp))
    calc
      dist (iteratedFDeriv ℝ k (f i) x) (iteratedFDeriv ℝ k (f j) x) =
          ‖iteratedFDeriv ℝ k (f i - f j) x‖ := by rw [dist_eq_norm, hdiff]
      _ ≤ (n : ℝ) ^ k * ∑ α : SobolevIndex n m, ‖multiPartial (f i - f j) α.val x‖ :=
        norm_iterated_le_partial_sum hk U.isOpen ((hfv i).1.sub (hfv j).1) (hVU hx)
      _ ≤ (n : ℝ) ^ k * ∑ _α : SobolevIndex n m, C * dist (v i) (v j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hbound' i j α x hx)
          (by positivity)
      _ = D * dist (v i) (v j) := by simp [D, mul_assoc]
      _ ≤ (D + 1) * dist (v i) (v j) := by gcongr; linarith
      _ < ε := (lt_div_iff₀' (by positivity : 0 < D + 1)).mp (hN i hi j hj)
  have hg (k : ℕ) (hk : k ≤ m) := exists_uniform_limit (hcu k hk)
  choose g hg using hg
  let G (k : ℕ) : Space n → (Space n) [×k]→L[ℝ] ℝ :=
    if hk : k ≤ m then g k hk else 0
  obtain ⟨v₀, hv₀, hf₀⟩ := smooth_of_uniform_iterated_limits isOpen_ball
    (fun j => (hfv j).1.mono hVU) (g := G) (fun k hk => by dsimp only [G]; rw [dite_eq_left hk]; exact hg k hk)
  let L := sobolevUnderlyingCLM (𝕜 := ℝ) U (m + n) 2
  have hL : Tendsto (fun j => L (v j)) atTop (𝓝 (L w')) :=
    (L.continuous.tendsto _).comp hv
  obtain ⟨s, hs, hsae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hrep (j : ℕ) : (L (v j) : Space n → ℝ) =ᵐ[volume.restrict (ball a R)] f j := by
    change (sobolevDerivative (v j) (zeroSobolevIndex n (m + n)) : Space n → ℝ)
      =ᵐ[volume.restrict (U : Set (Space n))] f j
    simpa only [zeroSobolevIndex, multiPartial, Multiset.sort_zero, partialWord] using
      (hfv j).2 (zeroSobolevIndex n (m + n))
  have hw₀ : (L w' : Space n → ℝ) =ᵐ[volume.restrict (ball a R)] u := hw
  refine ⟨v₀, hv₀, ?_⟩
  have hlim := ae_restrict_of_ae_restrict_of_subset hVU hsae
  have hrep' := ae_restrict_of_ae_restrict_of_subset hVU (ae_all_iff.mpr hrep)
  have hwu := ae_restrict_of_ae_restrict_of_subset hVU hw₀
  filter_upwards [hlim, hrep', hwu, ae_restrict_mem (μ := volume) isOpen_ball.measurableSet]
    with x hxlim hxrep hxw hx
  have ht : Tendsto (fun j => f (s j) x) atTop (𝓝 (v₀ x)) :=
    (hf₀.tendsto_at hx).comp hs.tendsto_atTop
  have ht' : Tendsto (fun j => f (s j) x) atTop (𝓝 (u x)) := by
    rw [← hxw]
    simpa only [hxrep] using hxlim
  exact tendsto_nhds_unique ht ht'

private theorem smoothRepresentativeOnSmallerBall {n : ℕ} (hn : 1 ≤ n)
    {a : Space n} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {u : Space n → ℝ} (hu : Specs.LocallyAllSobolevOrders (ball a R) u) :
    ∃ v : Space n → ℝ, ContDiffOn ℝ ∞ v (ball a r) ∧
      v =ᵐ[volume.restrict (ball a r)] u := by
  let R' := (r + R) / 2
  have hr' : r < R' := by dsimp [R']; linarith
  have hR' : R' < R := by dsimp [R']; linarith
  have nested {s t : ℝ} (hst : s < t) : closure (ball a s) ⊆ ball a t :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans (closedBall_subset_ball hst)
  have finite (m : ℕ) : ∃ v : Space n → ℝ, ContDiffOn ℝ (m : ℕ∞) v (ball a r) ∧
      v =ᵐ[volume.restrict (ball a r)] u := by
    obtain ⟨w, hw⟩ := hu a R' (hr.trans hr') (nested hR') (m + n)
    exact finiteOrderRepresentative hn hr (nested hr') m w hw
  obtain ⟨v, hv, hvae⟩ := finite 0
  refine ⟨v, contDiffOn_infty.mpr fun m => ?_, hvae⟩
  obtain ⟨g, hg, hgae⟩ := finite m
  exact hg.congr (Measure.eqOn_open_of_ae_eq (μ := volume) (hvae.trans hgae.symm) isOpen_ball
    hv.continuousOn hg.continuousOn)

theorem allOrdersSmooth : Specs.AllOrdersSmooth := by
  classical
  intro n hn a R u hu
  let I := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < R}
  let B (i : I) := ball a (i.val : ℝ)
  have hsub (i : I) : B i ⊆ ball a R := ball_subset_ball i.property.2.le
  have hcover (x : Space n) (hx : x ∈ ball a R) : ∃ i : I, x ∈ B i := by
    obtain ⟨q, hq, hqR⟩ := exists_rat_btwn (show dist x a < R from hx)
    exact ⟨⟨q, dist_nonneg.trans_lt hq, hqR⟩, hq⟩
  have hlocal (i : I) := smoothRepresentativeOnSmallerBall hn i.property.1 i.property.2 hu
  choose f hf hfae using hlocal
  let v (x : Space n) := if hx : x ∈ ball a R then f (hcover x hx).choose x else 0
  have hagree (i j : I) : EqOn (f i) (f j) (B i ∩ B j) := by
    have hi : f i =ᵐ[volume.restrict (B i ∩ B j)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hfae i)
    have hj : f j =ᵐ[volume.restrict (B i ∩ B j)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hfae j)
    exact Measure.eqOn_open_of_ae_eq (hi.trans hj.symm) (isOpen_ball.inter isOpen_ball)
      ((hf i).continuousOn.mono inter_subset_left)
      ((hf j).continuousOn.mono inter_subset_right)
  have heq (i : I) : EqOn v (f i) (B i) := by
    intro x hx
    have hxR := hsub i hx
    dsimp only [v]
    rw [dite_eq_left hxR]
    exact hagree _ i ⟨(hcover x hxR).choose_spec, hx⟩
  have hvc : ContDiffOn ℝ ∞ v (ball a R) := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    exact (((hf i).congr (heq i)).contDiffAt (isOpen_ball.mem_nhds hi)).contDiffWithinAt
  have hUnion : (⋃ i, B i) = ball a R :=
    Subset.antisymm (iUnion_subset hsub) (fun x hx => mem_iUnion.mpr (hcover x hx))
  have hvae : v =ᵐ[volume.restrict (ball a R)] u := by
    rw [← hUnion, ae_eq_restrict_iUnion_iff]
    exact fun i => ((heq i).aeEq_restrict isOpen_ball.measurableSet).trans (hfae i)
  exact ⟨v, hvc, hvae,
    fun w hw hwae => Measure.eqOn_open_of_ae_eq (μ := volume) (hwae.trans hvae.symm)
      isOpen_ball hw.continuousOn hvc.continuousOn,
    fun hc => Measure.eqOn_open_of_ae_eq (μ := volume) hvae.symm isOpen_ball hc hvc.continuousOn⟩

end Geo0701
