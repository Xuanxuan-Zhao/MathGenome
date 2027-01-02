import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MorsePotential
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MorseVolume
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MorseLift
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory Set
open scoped InnerProductSpace ENat Manifold
noncomputable section
namespace IndexGeometry.GEO12.Morse
open Dirichlet Hypersurface
variable {H L I : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {J : H →L[ℝ] L} {c : ℝ} {u : I → H} {ev : I → ℝ}

/-- Expand in the shifted form norm. Modes of negative energy contribute zero
when the corresponding L² coefficients vanish. -/
theorem nonneg_off [CompleteSpace H] (h : Modes J c u ev) (x : H)
    (hx : ∀ i, ev i < 0 → inner ℝ (J (u i)) (J x) = 0) : 0 ≤ q J c x x := by
  let v := fun i => ‖u i‖⁻¹ • u i
  have hu (i : I) : u i ≠ 0 := by
    intro he
    apply h.1.ne_zero i
    simp [he]
  have ho : Orthonormal ℝ v := by
    constructor
    · intro i
      simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu i))]
    · intro i j hij
      simp [v, real_inner_smul_left, inner_smul_right, h.2.2.2.1 i j hij]
  have hd : ⊤ ≤ (Submodule.span ℝ (range v)).topologicalClosure := by
    rw [← h.2.2.1]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hz := (Submodule.span ℝ (range v)).smul_mem ‖u i‖
      (Submodule.subset_span (mem_range_self i))
    change u i ∈ Submodule.span ℝ (range v)
    simpa only [v, smul_inv_smul₀ (norm_ne_zero_iff.mpr (hu i))] using hz
  let b := HilbertBasis.mk ho hd
  let T : H →L[ℝ] ℝ := innerSL ℝ x - c • (innerSL ℝ (J x)).comp J
  have hs := (b.hasSum_repr x).mapL T
  change 0 ≤ T x
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro i
  rw [map_smul, smul_eq_mul, HilbertBasis.repr_apply_apply]
  have hb : b i = v i := congrFun (HilbertBasis.coe_mk ho hd) i
  rw [hb]
  change 0 ≤ inner ℝ (v i) x * (inner ℝ x (v i) - c * inner ℝ (J x) (J (v i)))
  rw [real_inner_comm (v i) x, real_inner_comm (J (v i)) (J x)]
  simp only [v, map_smul, real_inner_smul_left]
  have he := (h.2.2.2.2.1 i).2 x
  unfold q at he
  by_cases hn : ev i < 0
  · rw [hx i hn] at he ⊢
    simp at he
    simp [he]
  · have hp := (h.2.2.2.2.1 i).1
    have he' : inner ℝ (u i) x = (ev i + c) * inner ℝ (J (u i)) (J x) := by
      rw [add_mul]; linarith
    rw [he']
    have h₁ : 0 ≤ ev i + c := by linarith
    have h₂ := le_of_not_gt hn
    convert mul_nonneg (mul_nonneg h₁ h₂)
      (sq_nonneg (‖u i‖⁻¹ * inner ℝ (J (u i)) (J x))) using 1
    ring

theorem finiteNeg (h : Modes J c u ev) : {i | ev i < 0}.Finite :=
  (h.2.2.2.2.2 0).subset fun i hi => show ev i ≤ 0 from (show ev i < 0 from hi).le

/-- In a nonempty expansion the spectral infimum is a bottom eigenvalue.
It suffices to minimize on the finite sublevel set of any one mode. -/
theorem bottom_mode (h : Modes J c u ev) [Nonempty I] :
    ∃ i : I, (⨅ j, (ev j : EReal)) = ev i := by
  obtain ⟨k⟩ := ‹Nonempty I›
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image {j | ev j ≤ ev k} ev
    (h.2.2.2.2.2 (ev k)) ⟨k, show ev k ≤ ev k from le_rfl⟩
  refine ⟨i, le_antisymm (iInf_le _ i) (le_iInf fun j => EReal.coe_le_coe ?_)⟩
  rcases le_total (ev j) (ev k) with hj | hj
  · exact hmin j hj
  · exact le_trans (show ev i ≤ ev k from hi) hj

theorem gram_sum {m : ℕ} (v : Fin m → H) (a : Fin m → ℝ) :
    q J c (∑ i, a i • v i) (∑ i, a i • v i) =
    ∑ i, ∑ j, a i * a j * q J c (v i) (v j) := by
  simp only [q, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    inner_smul_right, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (v i) (v j), real_inner_comm (J (v i)) (J (v j))]
  ring

def Neg {m : ℕ} (J : H →L[ℝ] L) (c : ℝ) (v : Fin m → H) : Prop :=
  ∀ a : Fin m → ℝ, a ≠ 0 → (∑ i, ∑ j, a i * a j * q J c (v i) (v j)) < 0

/-- Projection to the negative spectral coordinates is injective on a negative frame. -/
theorem bound [CompleteSpace H] (h : Modes J c u ev) {m : ℕ} (v : Fin m → H)
    (hv : Neg J c v) : m ≤ Nat.card {i // ev i < 0} := by
  classical
  let _ : Fintype {i // ev i < 0} := (finiteNeg h).fintype
  let T : (Fin m → ℝ) →ₗ[ℝ] ({i // ev i < 0} → ℝ) :=
    { toFun := fun a i => inner ℝ (J (u i)) (J (∑ j, a j • v j))
      map_add' := by
        intros
        ext
        simp [add_smul, Finset.sum_add_distrib, inner_add_right]
      map_smul' := by
        intros
        ext
        simp [mul_smul, ← Finset.smul_sum, inner_smul_right] }
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    by_contra hn
    have hp := nonneg_off h (∑ j, a j • v j) (fun i hi => congrFun ha ⟨i, hi⟩)
    rw [gram_sum] at hp
    exact (hv a hn).not_ge hp
  simpa [Module.finrank_pi, Nat.card_eq_fintype_card] using
    LinearMap.finrank_le_finrank_of_injective hi

theorem attain (h : Modes J c u ev) :
    ∃ v : Fin (Nat.card {i // ev i < 0}) → H, Neg J c v := by
  classical
  let _ : Fintype {i // ev i < 0} := (finiteNeg h).fintype
  let e := (Finite.equivFin {i // ev i < 0}).symm
  refine ⟨fun i => u (e i), ?_⟩
  intro a ha
  have hd (i j) (hij : j ≠ i) : q J c (u (e i)) (u (e j)) = 0 := by
    rw [(h.2.2.2.2.1 _).2]
    have hn : (e i).val ≠ (e j).val := fun he => hij (e.injective (Subtype.ext he)).symm
    erw [h.1.2 hn, mul_zero]
  have he (i) : q J c (u (e i)) (u (e i)) = ev (e i) := by
    erw [(h.2.2.2.2.1 _).2, real_inner_self_eq_norm_sq, h.1.norm_eq_one, one_pow, mul_one]
  have row (i) : (∑ j, a i * a j * q J c (u (e i)) (u (e j))) =
      a i * a i * ev (e i) := by
    rw [Finset.sum_eq_single i, he]
    · intro j _ hj
      rw [hd _ j hj, mul_zero]
    · simp
  simp_rw [row]
  apply Finset.sum_neg'
  · intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (e i).property.le
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg (mul_self_pos.mpr hi) (e i).property⟩

open Filter Topology

/-- Strict negativity persists in a neighborhood of the frame, uniformly on
the compact unit sphere of coefficients. -/
theorem approximate {D : Type} {f : D → H} (hf : DenseRange f) {m : ℕ}
    (v : Fin m → H) (hv : Neg J c v) : ∃ w : Fin m → D, Neg J c (f ∘ w) := by
  let F := fun p : (Fin m → H) × (Fin m → ℝ) =>
    ∑ i, ∑ j, p.2 i * p.2 j * q J c (p.1 i) (p.1 j)
  have hc : Continuous F := by
    unfold F q
    fun_prop
  have hs : ({v} : Set (Fin m → H)) ×ˢ Metric.sphere (0 : Fin m → ℝ) 1 ⊆
      {p | F p < 0} := by
    rintro ⟨x,a⟩ ⟨hx, ha⟩
    change x = v at hx
    subst x
    exact hv a (by rintro rfl; simp at ha)
  obtain ⟨U,W,ho,_,hu,hw,huw⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt hc continuous_const) hs
  have seq (i : Fin m) : ∃ s : ℕ → D, Tendsto (fun n => f (s n)) atTop (𝓝 (v i)) := by
    obtain ⟨t, ht, ht'⟩ := mem_closure_iff_seq_limit.mp (hf (v i))
    choose s hs using ht
    exact ⟨s, by simp_rw [hs]; exact ht'⟩
  choose s hseq using seq
  have ht : Tendsto (fun n i => f (s i n)) atTop (𝓝 v) :=
    tendsto_pi_nhds.mpr hseq
  obtain ⟨n, hn⟩ := (ht.eventually (ho.mem_nhds (hu (mem_singleton v)))).exists
  refine ⟨fun i => s i n, ?_⟩
  intro a ha
  have hp := norm_pos_iff.mpr ha
  have hb : ‖a‖⁻¹ • a ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hp.ne']
  have hz : F (fun i => f (s i n), ‖a‖⁻¹ • a) < 0 := huw ⟨hn, hw hb⟩
  have hn' := mul_neg_of_pos_of_neg (sq_pos_of_pos hp) hz
  convert hn' using 1
  simp only [F, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  field_simp


variable {S N : Manifold} [CompactSpace S] {g : RiemannianMetric N}
  {A : Hypersurface S N g} {P : Geometry.ChartPartition S}

theorem count [CompleteSpace H] (h : Modes J c u ev) (he : Identifies A P J c)
    (f : Test S → H) (hf : DenseRange f)
    (hq : ∀ v w, A.smoothQ P v w = q J c (f v) (f w)) :
    (A.stable P ↔ 0 ≤ ⨅ i, (ev i : EReal)) ∧
    (A.stable P ↔ ∀ v, 0 ≤ A.smoothQ P v v) ∧
    {i | ev i < 0}.Finite ∧
    let n := Nat.card {i // ev i < 0}
    A.morseIndex P = (n : ℕ∞) ∧
    (∃ v : Fin n → A.FormDomain P, A.negativeFrame P v) ∧
    SmoothFrame A P n ∧ ∀ m, SmoothFrame A P m → m ≤ n := by
  obtain ⟨e, he⟩ := he
  have stable : A.stable P ↔ ∀ x, 0 ≤ q J c x x := by
    simp only [Hypersurface.stable, he, e.surjective.forall]
  let n := Nat.card {i // ev i < 0}
  obtain ⟨v, hv⟩ := attain h
  have hm : ∃ w : Fin n → A.FormDomain P, A.negativeFrame P w := by
    refine ⟨e.symm ∘ v, ?_⟩
    simpa only [Neg, negativeFrame, he, Function.comp_apply, Equiv.apply_symm_apply] using
      (show Neg J c v from hv)
  refine ⟨stable.trans ?_, stable.trans ?_, finiteNeg h, ?_, hm, ?_, ?_⟩
  · constructor
    · intro hp
      cases isEmpty_or_nonempty I with
      | inl hI => exact le_iInf fun i => isEmptyElim i
      | inr hI =>
        obtain ⟨i, hi⟩ := bottom_mode h
        rw [hi, EReal.coe_nonneg]
        have hn := hp (u i)
        erw [(h.2.2.2.2.1 i).2, real_inner_self_eq_norm_sq, h.1.norm_eq_one i,
          one_pow, mul_one] at hn
        exact hn
    · intro hp x
      refine nonneg_off h x fun i hi => False.elim (hi.not_ge ?_)
      exact EReal.coe_nonneg.mp (hp.trans (iInf_le _ i))
  · simp_rw [hq]
    refine ⟨fun hp x => hp (f x), fun hp x => hf.induction_on x ?_ hp⟩
    exact isClosed_le continuous_const (by unfold q; fun_prop)
  · apply le_antisymm
    · refine iSup_le fun m => iSup_le fun ⟨w,hw⟩ => ENat.natCast_le_natCast.mpr ?_
      exact bound h (e ∘ w) (by simpa only [Neg, negativeFrame, he, Function.comp_apply] using hw)
    · exact le_iSup_of_le n (le_iSup_of_le hm le_rfl)
  · obtain ⟨w, hw⟩ := approximate hf v hv
    exact ⟨w, by simpa only [Neg, Function.comp_apply, hq] using hw⟩
  · rintro m ⟨w,hw⟩
    exact bound h (f ∘ w) (by simpa only [Neg, Function.comp_apply, hq] using hw)

/-- Send each H¹ Cauchy sequence to the limit of its lifts. The norm comparison
identifies precisely the equivalence relation used by the hypersurface quotient. -/
theorem identify [CompleteSpace H] (f : Test S → H) (hf : DenseRange f)
    (hq : ∀ v w, A.smoothQ P v w = q J c (f v) (f w))
    (C : ℝ) (hc : 0 < C)
    (hd : ∀ v w, A.h1DistSq P v w ≤ dist (f v) (f w) ^ 2 ∧
      dist (f v) (f w) ^ 2 ≤ C * A.h1DistSq P v w) :
    Identifies A P J c := by
  have conv (v : A.Approximation P) : ∃ x, Tendsto (fun i => f (v.val i)) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := v.property (ε^2 / C) (by positivity)
    refine ⟨n, fun i hi j hj => ?_⟩
    have hlt := (lt_div_iff₀' hc).mp (hn i hi j hj)
    nlinarith [(hd (v.val i) (v.val j)).2]
  choose lim hlim using conv
  have eq (v w : A.Approximation P) : A.sameLimit P v w ↔ lim v = lim w := by
    have ht := ((hlim v).dist (hlim w)).pow 2
    constructor
    · intro h
      unfold sameLimit at h
      have hh := le_of_tendsto_of_tendsto' ht (h.const_mul C)
        (fun i => (hd (v.val i) (w.val i)).2)
      rw [mul_zero] at hh
      exact dist_eq_zero.mp (by nlinarith)
    · intro h
      rw [h, dist_self, zero_pow (by decide : 2 ≠ 0)] at ht
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      · intro i
        exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans
          (hd (v.val i) (w.val i)).2) hc
      · exact fun i => (hd (v.val i) (w.val i)).1
  let E : A.FormDomain P → H := Quot.lift lim (fun v w => (eq v w).mp)
  have hi : Function.Injective E := by
    intro v w
    induction v using Quot.inductionOn with
    | _ x =>
      induction w using Quot.inductionOn with
      | _ y => exact fun h => Quot.sound ((eq x y).mpr h)
  have hs : Function.Surjective E := by
    intro x
    obtain ⟨t, ht, ht'⟩ := mem_closure_iff_seq_limit.mp (hf x)
    choose s h using ht
    have hv : Tendsto (fun i => f (s i)) atTop (𝓝 x) := by simp_rw [h]; exact ht'
    have ha : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, A.h1DistSq P (s i) (s j) < ε := by
      intro ε hε
      obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq _ (Real.sqrt_pos.mpr hε)
      refine ⟨m, fun i hi j hj => (hd _ _).1.trans_lt ?_⟩
      have hl := hm i hi j hj
      nlinarith [Real.sq_sqrt hε.le, dist_nonneg (x := f (s i)) (y := f (s j))]
    exact ⟨Quot.mk _ ⟨s, ha⟩, tendsto_nhds_unique (hlim ⟨s, ha⟩) hv⟩
  refine ⟨Equiv.ofBijective E ⟨hi, hs⟩, fun x y => ?_⟩
  have he (z : A.FormDomain P) : lim (Quot.out z) = E z :=
    congrArg E (Quot.out_eq z)
  change A.formQ P x y = q J c (E x) (E y)
  rw [← he x, ← he y]
  unfold formQ
  simp_rw [hq]
  apply Tendsto.limUnder_eq
  have hcont : Continuous (fun p : H × H => q J c p.1 p.2) := by unfold q; fun_prop
  exact (hcont.tendsto _).comp ((hlim (Quot.out x)).prodMk_nhds (hlim (Quot.out y)))

theorem assemble (spec : spectrumType) (pot : PotentialInput) (vol : VolumeInput)
    (lift : LiftInput) : resultType := by
  intro S N _ g A hm P
  obtain ⟨d, hd, ν, hν⟩ := vol S N g A P
  have hp := pot S N g A hm
  have hc : Continuous (fun x => -A.potential x) :=
    continuousOn_univ.mp hp.continuousOn
  obtain ⟨b,hb⟩ := (isCompact_range hc.abs).bddAbove
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  have hu (x : S) : |-A.potential x| ≤ B :=
    le_trans (hb (mem_range_self x)) (le_max_left _ _)
  let c := B + 2
  have hshift : B + 1 < c := by unfold c; linarith
  obtain ⟨H, h₁, h₂, h₃, J, hr, I, hI, u, ev, modes⟩ :=
    spec S A.induced d hd ν _ hp B hB hu c hshift
  obtain ⟨f, hf, hq, C, hC, hdist⟩ :=
    lift S N g A P d hd ν hν hp B hB hu c hshift H J hr
  have he := identify (A := A) (P := P) (J := J) (c := c) f hf hq C hC hdist
  have h : Modes J c u ev := modes
  exact ⟨d, hd, ν, c, H, h₁, h₂, h₃, J, hr, he, I, hI, u, ev, h, count h he f hf hq⟩

/-- GEO-12 C04.03. Stability and finite Morse index for the weak realization
of minus the Jacobi operator, with zero boundary values when there is a boundary. -/
theorem stabilityAndIndex : resultType :=
  assemble Dirichlet.spectrum potentialInput volumeInput liftInput

end IndexGeometry.GEO12.Morse
