import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_PRODUCTS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RecursiveProduct

noncomputable section
open TopologicalSpace Filter MeasureTheory Finset
open scoped Topology ENNReal
namespace FourVolumes.AN05.D04
open Recursive CoefficientMass StrongCone
variable {n p : ℕ} {Ω V : Opens (Cn n)} {T S M : Current Ω} {u : Cn n → ℝ}
variable {K L : Set (Cn n)} {τ σ : Measure (Cn n)}

lemma supNonneg : 0 ≤ compactSup K u := by
  apply Real.sSup_nonneg
  rintro _ ⟨z,_,rfl⟩
  exact abs_nonneg _

lemma supBound (hk : IsCompact K) (hs : K ⊆ Ω) (hu : BoundedPSH Ω u) {z} (hz : z ∈ K) :
    |u z| ≤ compactSup K u := by
  obtain ⟨C,hC⟩ := hu.2 K hk hs
  apply le_csSup _ (Set.mem_image_of_mem (fun w => |u w|) hz)
  exact ⟨C,by rintro _ ⟨w,hw,rfl⟩; exact hC w hw⟩

def extend (h : V ≤ Ω) (χ : SmoothTest V ℝ) : SmoothTest Ω ℝ :=
  ⟨χ,χ.contDiff,χ.hasCompactSupport,χ.tsupport_subset.trans h⟩

lemma lower (hσ : IsTraceMeasure p S σ) (hl : MeasurableSet L)
    (hf : σ L < ∞) (χ : SmoothTest Ω ℝ) (hb : ∀ z, 0 ≤ χ z)
    (he : ∀ z ∈ L, χ z = 1) :
    σ.real L ≤ ‖traceAction p S (liftReal χ)‖ := by
  rw [hσ.2]
  apply le_trans _ (Complex.re_le_norm _)
  have hi := testIntegrable hσ.1 (liftReal χ)
  change _ ≤ RCLike.re (∫ z, liftReal χ z ∂σ)
  rw [← integral_re hi, ← integral_indicator_one hl]
  apply integral_mono _ hi.re
  · intro z
    change L.indicator 1 z ≤ χ z
    by_cases hz : z ∈ L
    · simp [hz,he z hz]
    · simpa [hz] using hb z
  · exact (integrable_indicator_iff hl).mpr (integrableOn_const hf.ne)

lemma base (ht : IsTraceMeasure p T τ) (hs : IsTraceMeasure p T σ)
    (hl : MeasurableSet L) (hk : IsCompact K) (ho : K ⊆ Ω) (e : closure L ⊆ interior K) :
    σ.real L ≤ τ.real K := by
  let V : Opens (Cn n) := ⟨interior K,isOpen_interior⟩
  have sub : closure L ⊆ K := e.trans interior_subset
  obtain ⟨χ,hb,he⟩ := PositiveMeasure.cutoff (U := V)
    (hk.of_isClosed_subset isClosed_closure sub) e
  have hv : V ≤ Ω := Set.Subset.trans interior_subset ho
  refine (lower hs hl (lt_of_le_of_lt (measure_mono (Set.Subset.trans subset_closure sub))
    (hs.1.2 K hk ho).1) (extend hv χ) (fun z => (hb z).1)
      (fun z hz => he z (subset_closure hz))).trans ?_
  rw [ht.2]
  have hz : ∀ z, z ∉ K → liftReal (extend hv χ) z = 0 := by
    intro z h
    have eq : χ z = 0 := by
      by_contra hn
      exact h (interior_subset (χ.tsupport_subset (subset_tsupport χ hn)))
    change (χ z : ℂ) = 0
    rw [eq,Complex.ofReal_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const
    (f := fun z => liftReal (extend hv χ) z) (C := 1) (ht.1.2 K hk ho).1
    (fun z _ => by
      change ‖(χ z : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb z).1]
      exact (hb z).2)

lemma potentialEval (hT : PositiveCurrent p T) (hu : BoundedPSH Ω u)
    (hm : PotentialProduct u T M)
    {ν : Word n (n-p) → Measure (Cn n)} (hν : ∀ a, RadonOn Ω (ν a))
    (hw : ∀ a, ∀ f : SmoothTest Ω ℂ, action T f (prodForm a) = ∫ z, f z ∂ν a)
    (φ : TestForm Ω) :
    M φ = expansion p ν (fun I J z => ↑(u z) * φ I J z) := by
  obtain ⟨g,hg,-⟩ := approx (compactSupport φ) (supportSub φ) hu
  obtain ⟨B,hB⟩ := hg.2.1
  apply tendsto_nhds_unique (hm.2 φ g hg)
  simp_rw [expansionTest hT hw, expansion]
  refine tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
    tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul ?_
  refine tendsto_integral_of_dominated_convergence (fun z => B * ‖φ I J z‖)
    (fun k => (scaleTest _ (hg.1 k) φ I J).continuous.aestronglyMeasurable)
    ((testIntegrable (hν a) (φ I J)).norm.const_mul _) ?_ ?_
  · intro k
    apply Eventually.of_forall
    intro z
    rw [scale_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hz : z ∈ testSupport φ
    · exact mul_le_mul_of_nonneg_right (hB k z hz) (norm_nonneg _)
    simp [outside hz I J]
  apply Eventually.of_forall
  intro z
  simp_rw [scale_apply]
  by_cases hz : z ∈ testSupport φ
  · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hg.2.2 z hz)).mul
      tendsto_const_nhds
  simp [outside hz I J]

lemma wordBound (hn : 1 ≤ n) {ν : Word n (n-p) → Measure (Cn n)}
    (hf : sumTrace ν L < ∞) (a : Word n (n-p)) :
    (ν a).real L ≤ scale n (n-p) * (sumTrace ν).real L := by
  have h : ν a L ≤ ENNReal.ofReal (scale n (n-p)) * sumTrace ν L := by
    rw [sumTraceApply hn]
    exact single_le_sum (f := fun b => ν b L) (fun _ _ => bot_le) (mem_univ a)
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (scalePos hn _).le]
    using ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf).ne h

lemma testBound (hn : 1 ≤ n) (p : ℕ) (hk : IsCompact K) (ho : K ⊆ Ω)
    (φ : TestForm V) (hs : testSupport φ ⊆ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T M : Current Ω} {u : Cn n → ℝ},
      PositiveCurrent p T → BoundedPSH Ω u → PotentialProduct u T M →
      ∀ ψ : TestForm Ω, (∀ z, testAt ψ z = testAt φ z) →
        ∃ μ, IsTraceMeasure p T μ ∧ ‖M ψ‖ ≤ C * compactSup K u * μ.real (testSupport φ) := by
  choose B hB using fun I J => hk.exists_bound_of_continuousOn (φ I J).continuous.continuousOn
  let c := fun (I J : Idx n) (a : Word n (n-p)) =>
    ‖weight (n-p) I J a‖ * |B I J| * scale n (n-p)
  let A := ∑ I, ∑ J, ∑ a, c I J a
  refine ⟨|A| + 1, by positivity, ?_⟩
  intro T M u ht hu hm ψ he
  choose ν hν hw using wordMeasure ht
  have tr := traceOfWords hn ν hν hw
  let H := testSupport φ
  have hc := compactSupport φ
  have hf := (tr.1.2 H hc (hs.trans ho)).1
  refine ⟨_,tr,?_⟩
  rw [potentialEval ht hu hm hν hw]
  have hp : 0 ≤ compactSup K u := supNonneg
  apply le_trans (b := A * compactSup K u * (sumTrace ν).real H)
  · unfold A expansion
    simp only [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun I _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun J _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)))
    have eq (z) : ψ I J z = φ I J z := congrFun (congrFun (he z) I) J
    have hz : ∀ z, z ∉ H → (u z : ℂ) * ψ I J z = 0 := by
      intro z hz
      rw [eq, outside hz I J, mul_zero]
    rw [norm_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    have bound := norm_setIntegral_le_of_norm_le_const
      (f := fun z => (u z : ℂ) * ψ I J z) (C := compactSup K u * |B I J|)
      ((hν a).2 H hc (hs.trans ho)).1 (by
        intro z hz
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,eq]
        exact mul_le_mul (supBound hk ho hu (hs hz))
          ((hB I J z (hs hz)).trans (le_abs_self _)) (norm_nonneg _) hp)
    apply mul_le_mul_of_nonneg_left bound (norm_nonneg _) |>.trans
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (wordBound hn hf a) (by positivity :
        0 ≤ compactSup K u * |B I J|)) (norm_nonneg _))
    unfold c
    exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)) hp) measureReal_nonneg

theorem mass : Expected.recursiveMass := by
  intro n hn Ω p q pq L K hl hk ho e
  have sub : closure L ⊆ K := e.trans interior_subset
  induction q generalizing L with
  | zero =>
    refine ⟨1,one_pos,fun _ => rfl,?_⟩
    intro T S ht hc us len hu hr τ σ hτ hσ
    have emp := List.eq_nil_of_length_eq_zero len
    subst us
    rw [RecursiveProduct] at hr
    subst S
    simpa using base hτ hσ hl hk ho e
  | succ q ih =>
    let V : Opens (Cn n) := ⟨interior K,isOpen_interior⟩
    have hv : V ≤ Ω := Set.Subset.trans interior_subset ho
    obtain ⟨χ,hb,he⟩ := PositiveMeasure.cutoff (U := V)
      (hk.of_isClosed_subset isClosed_closure sub) e
    let α := wedgePower (beta n) (n-(p+q+1))
    let φ := dd (constantTest α (liftReal χ))
    let ψ := dd (constantTest α (liftReal (extend hv χ)))
    have eq : ∀ z, testAt ψ z = testAt φ z := ddNatural (fun _ => rfl)
    have hH : testSupport φ ⊆ interior K := supportSub φ
    have hHK := hH.trans interior_subset
    obtain ⟨C,hC,bound⟩ := testBound hn (p+q) hk ho φ hHK
    obtain ⟨D,hD,_,recBound⟩ := ih (by omega) (testSupport φ) (compactSupport φ).measurableSet
      (by rw [(compactSupport φ).isClosed.closure_eq]; exact hH)
      (by rw [(compactSupport φ).isClosed.closure_eq]; exact hHK)
    refine ⟨C * D,mul_pos hC hD,by omega,?_⟩
    intro T S ht hc us len hu hr τ σ hτ hσ
    cases us with
    | nil => simp at len
    | cons u us =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      have hu' : ∀ v ∈ us, BoundedPSH Ω v := fun v hv => hu v (List.mem_cons_of_mem _ hv)
      rw [RecursiveProduct] at hr
      obtain ⟨R,M,hR,hm,hs⟩ := hr
      have pos := ((recursiveExists hn ht hc us (by omega) hu').2 R hR).1
      rw [len] at pos
      obtain ⟨μ,hμ,b⟩ := bound pos (hu u List.mem_cons_self) hm ψ eq
      have d := recBound ht hc us len hu' hR τ μ hτ hμ
      have low := lower hσ hl (lt_of_le_of_lt (measure_mono (Set.Subset.trans subset_closure sub))
        (hσ.1.2 K hk ho).1) (extend hv χ) (fun z => (hb z).1)
          (fun z hz => he z (subset_closure hz))
      unfold traceAction at low
      rw [hs] at low
      refine low.trans (b.trans ((mul_le_mul_of_nonneg_left d
        (mul_nonneg hC.le supNonneg)).trans ?_))
      rw [List.map_cons,List.prod_cons]
      exact le_of_eq (by ring)

theorem products : Expected.products :=
  ⟨recursiveExists,recursiveSmooth,recursiveLocal,recursiveCommute,
    by intro n hn Ω p T ht; exact existsTrace hn ht,mass⟩

end FourVolumes.AN05.D04
