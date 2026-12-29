import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.NormalSymbol
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Maximal
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ComplexConjugate ContDiff Topology
namespace FourVolumes.AN05.NormalSymbol
open FormCalculus

variable {n : ℕ}

theorem energy_ne_zero {ξ : Cn n} (h : ξ ≠ 0) :
    (∑ j, conj (ξ j) * ξ j) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  change ξ i ≠ 0 at hi
  have hp : 0 < ∑ j, ‖ξ j‖ ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) _⟩
  simp only [Complex.conj_mul']
  exact_mod_cast hp.ne'

theorem injection : Expected.injection := by
  intro n ξ h
  have inv : Function.LeftInverse (inverseSymbol ξ) (symbol ξ) := by
    intro a
    simp only [inverseSymbol, symbol, neg_neg, anticommutator ξ a, inv_smul_smul₀ (energy_ne_zero h)]
  exact ⟨inv, inv.injective⟩

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
  {U : Set (Flat n)}

lemma smoothComp {a : Flat n → F →L[ℂ] H} {b : Flat n → E →L[ℂ] F}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun x => (a x).comp (b x)) U := by
  have h : ContDiff ℂ ∞ (fun p : (F →L[ℂ] H) × (E →L[ℂ] F) => p.1.comp p.2) :=
    isBoundedBilinearMap_comp.contDiff
  exact (h.restrict_scalars ℝ).comp₂_contDiffOn ha hb

lemma applyL2 {D : Flat n → F →L[ℂ] H} {w : Flat n → F}
    (ho : IsOpen U) (hc : IsCompact (closure U)) (hd : ContinuousOn D (closure U))
    (hw : MemLp w 2 (volume.restrict U)) :
    MemLp (fun x => D x (w x)) 2 (volume.restrict U) := by
  obtain ⟨c,hc'⟩ := hc.exists_bound_of_continuousOn hd
  refine hw.of_le_mul (c := c) ?_ ?_
  · have h : Continuous (fun p : (F →L[ℂ] H) × F => p.1 p.2) := by fun_prop
    exact h.comp_aestronglyMeasurable (((hd.mono subset_closure).aestronglyMeasurable
      ho.measurableSet).prodMk hw.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    exact (D x).le_of_opNorm_le (hc' x (subset_closure hx)) _

def residual (L : System n E F) (v : Flat n → E) (w : Flat n → F)
    (ψ : Flat n → F →L[ℂ] ℂ) (x : Flat n) :=
  ψ x (w x - L.C x (v x)) +
    fderiv ℝ (fun y => (ψ y).comp (L.A y)) x (0,1) (v x) +
    ∑ i, fderiv ℝ (fun y => (ψ y).comp (L.B i y)) x (Pi.single i 1,0) (v x)

lemma weakPost {L : System n E F} {v : Flat n → E} {w : Flat n → F}
    {D : Flat n → F →L[ℂ] H} {M : System n E H}
    (ho : IsOpen U) (hd : ContDiffOn ℝ ∞ D U) (hw : L.Weak U v w)
    (ha : ∀ x ∈ U, M.A x = (D x).comp (L.A x))
    (hb : ∀ i x, M.B i x = (D x).comp (L.B i x))
    (hc : ∀ x, M.C x = (D x).comp (L.C x)) :
    M.Weak U v (fun x => D x (w x)) := by
  intro ψ hs hk ht
  let τ := fun x => (ψ x).comp (D x)
  have sub : tsupport τ ⊆ tsupport ψ := by
    apply closure_mono
    intro x hx he
    exact hx (by simp [τ, he])
  have hτ : HasCompactSupport τ := IsCompact.of_isClosed_subset hk (isClosed_tsupport _) sub
  obtain ⟨hi,hz⟩ := hw τ (smoothComp hs hd) hτ (sub.trans ht)
  have he : residual M v (fun x => D x (w x)) ψ =ᵐ[volume.restrict U] residual L v w τ := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have eq : (fun y => (ψ y).comp (M.A y)) =ᶠ[𝓝 x] fun y => (τ y).comp (L.A y) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      rw [ha y hy]
      rfl
    unfold residual
    rw [eq.fderiv_eq, hc]
    simp only [hb, ContinuousLinearMap.comp_apply, ← map_sub, τ, ContinuousLinearMap.comp_assoc]
  exact ⟨hi.congr he.symm, (integral_congr_ae he).trans hz⟩

lemma weakReassemble {L M N : System n E F} {v : Flat n → E} {w u : Flat n → F}
    (ho : IsOpen U) (hw : M.Weak U v w) (hu : N.Weak U v u)
    (ha : M.A = L.A) (hz : N.A = 0)
    (hb : ∀ i x, L.B i x = M.B i x + N.B i x)
    (hc : ∀ x, L.C x = M.C x + N.C x)
    (hm : ∀ i, ContDiffOn ℝ ∞ (M.B i) U) (hn : ∀ i, ContDiffOn ℝ ∞ (N.B i) U) :
    L.Weak U v (w + u) := by
  intro ψ hs hk ht
  obtain ⟨iw,zw⟩ := hw ψ hs hk ht
  obtain ⟨iu,zu⟩ := hu ψ hs hk ht
  change IntegrableOn (residual M v w ψ) U at iw
  change IntegrableOn (residual N v u ψ) U at iu
  have he : residual L v (w + u) ψ =ᵐ[volume.restrict U]
      residual M v w ψ + residual N v u ψ := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have deriv (i : Tang n) :
        fderiv ℝ (fun y => (ψ y).comp (L.B i y)) x =
          fderiv ℝ (fun y => (ψ y).comp (M.B i y)) x +
          fderiv ℝ (fun y => (ψ y).comp (N.B i y)) x := by
      simp only [hb, ContinuousLinearMap.comp_add]
      exact fderiv_fun_add
        (((smoothComp hs (hm i)).differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx))
        (((smoothComp hs (hn i)).differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx))
    simp only [Pi.add_apply, residual, ha, hz, Pi.zero_apply, ContinuousLinearMap.comp_zero,
      fderiv_fun_const, zero_apply, deriv, add_apply,
      Finset.sum_add_distrib, hc, map_sub, map_add]
    abel
  refine ⟨(iw.add iu).congr he.symm, (integral_congr_ae he).trans ?_⟩
  exact (integral_add iw iu).trans ((congrArg₂ (· + ·) zw zu).trans (add_zero _))

theorem split_of_leftInverse (L : System n E F) (D : Flat n → F →L[ℂ] E)
    (ho : IsOpen U) (hk : IsCompact (closure U))
    (ha : ContDiffOn ℝ ∞ L.A (closure U)) (hd : ContDiffOn ℝ ∞ D (closure U))
    (hb : ∀ i, ContDiffOn ℝ ∞ (L.B i) U)
    (hinv : ∀ x ∈ U, Function.LeftInverse (D x) (L.A x)) : Split L D U := by
  let P := complement L D
  have hp : ContDiffOn ℝ ∞ P (closure U) := contDiffOn_const.sub (smoothComp ha hd)
  have a := ha.mono (subset_closure (s := U))
  have d := hd.mono (subset_closure (s := U))
  have p := hp.mono (subset_closure (s := U))
  intro v _
  constructor
  · rintro ⟨w, hw, hw'⟩
    refine ⟨⟨_, applyL2 ho hk hd.continuousOn hw, weakPost ho d hw' ?_ (by intros; rfl)
      (by intros; rfl)⟩, ⟨_, applyL2 ho hk hp.continuousOn hw, weakPost ho p hw' ?_
        (by intros; rfl) (by intros; rfl)⟩⟩
    · intro x hx
      exact ContinuousLinearMap.ext (fun y => (hinv x hx y).symm)
    · intro x hx
      apply ContinuousLinearMap.ext
      intro y
      change 0 = L.A x y - L.A x (D x (L.A x y))
      rw [hinv x hx y, sub_self]
  · rintro ⟨⟨w, hw, hw'⟩, ⟨u, hu, hu'⟩⟩
    let M : System n E F := ⟨L.A, fun i x => (L.A x).comp ((D x).comp (L.B i x)),
      fun x => (L.A x).comp ((D x).comp (L.C x))⟩
    have hm : M.Weak U v (fun x => L.A x (w x)) :=
      weakPost ho a hw' (by intros; rfl) (by intros; rfl) (by intros; rfl)
    refine ⟨_, (applyL2 ho hk ha.continuousOn hw).add hu,
      weakReassemble ho hm hu' rfl rfl ?_ ?_ ?_ ?_⟩
    · intro i x
      ext y
      change L.B i x y = L.A x (D x (L.B i x y)) + (L.B i x y - L.A x (D x (L.B i x y)))
      abel
    · intro x
      ext y
      change L.C x y = L.A x (D x (L.C x y)) + (L.C x y - L.A x (D x (L.C x y)))
      abel
    · exact fun i => smoothComp a (smoothComp d (hb i))
    · exact fun i => smoothComp p (hb i)

section Localization
open FourVolumes.AN05.Maximal
variable {Ω : Opens (Cn n)} {φ : Cn n → ℝ} {χ : Cn n → ℂ} {q : ℕ}
local notation "K" => closure (Ω : Set (Cn n))
local notation "W" => weightedMeasure Ω φ

def BoundedOnD (Ω : Opens (Cn n)) (χ : Cn n → ℂ) :=
  ∃ c : ℝ, ∀ x ∈ Ω, ‖χ x‖ ≤ c

lemma lineBound (hk : IsCompact K) (hs : ContDiffOn ℝ ∞ χ K) (v : Cn n) :
    BoundedOnD Ω (lineF v χ) := by
  let P := fun S : Set (Cn n) => ∃ c : ℝ, ∀ x ∈ S, x ∈ Ω → ‖lineF v χ x‖ ≤ c
  suffices h : P K from ⟨h.choose, fun x hx => h.choose_spec x (subset_closure hx) hx⟩
  refine hk.induction_on (p := P) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨c,hc⟩
    exact ⟨c,fun x hx => hc x (h hx)⟩
  · rintro s t ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨max a b,fun x hx ho => hx.elim (fun h => le_max_of_le_left (ha x h ho))
      (fun h => le_max_of_le_right (hb x h ho))⟩
  intro x hx
  obtain ⟨u,hu,_,g,hg,hc⟩ := (contDiffOn_succ_iff_hasFDerivWithinAt
    (n := 0) (by simp)).mp (hs.of_le (by simp)) x hx
  rw [Set.insert_eq_of_mem hx] at hu
  obtain ⟨s,hso,hxs,hs'⟩ := mem_nhdsWithin.mp hu
  have hxu := hs' ⟨hxs,hx⟩
  have ct : ContinuousWithinAt (fun y => ‖g y v‖) u x :=
    ((hc.continuousOn x hxu).clm_apply continuousWithinAt_const).norm
  have ht := ct.eventually (gt_mem_nhds (lt_add_one ‖g x v‖))
  refine ⟨s ∩ {y | ‖g y v‖ < ‖g x v‖ + 1},
    inter_mem (mem_nhdsWithin_of_mem_nhds (hso.mem_nhds hxs))
      ((nhdsWithin_le_of_mem hu) ht), ‖g x v‖ + 1, ?_⟩
  · intro y hy hyΩ
    have hyu : u ∈ 𝓝 y := mem_of_superset
      (inter_mem (hso.mem_nhds hy.1) (Ω.isOpen.mem_nhds hyΩ))
      (fun z hz => hs' ⟨hz.1,subset_closure hz.2⟩)
    unfold lineF
    rw [(((hg y (mem_of_mem_nhds hyu)).hasFDerivAt hyu).hasLineDerivAt v).lineDeriv]
    exact le_of_lt hy.2

lemma multiplier (hφ : ContinuousOn φ Ω) (hs : ContinuousOn χ Ω)
    (hb : BoundedOnD Ω χ) (q : ℕ) :
    ∃ M : WeightedL2 Ω φ q →L[ℂ] WeightedL2 Ω φ q,
      ∀ v, ∀ᵐ x ∂W, M v x = χ x • v x := by
  obtain ⟨c,hc⟩ := hb
  have hm : AEStronglyMeasurable χ W :=
    (hs.aestronglyMeasurable (μ := lebesgueVolume n) Ω.isOpen.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hbound : ∀ᵐ x ∂W, ‖χ x‖ ≤ c := (aeW hφ).mpr (by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx using hc x hx)
  have hp (v : WeightedL2 Ω φ q) : MemLp (fun x => χ x • v x) 2 W := by
    apply (Lp.memLp v).of_le_mul (c := c) (hm.smul (Lp.aestronglyMeasurable v))
    filter_upwards [hbound] with x hx
    change ‖χ x • v x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let m := fun v => (hp v).toLp _
  have he (v) : ∀ᵐ x ∂W, m v x = χ x • v x := (hp v).coeFn_toLp
  let A : WeightedL2 Ω φ q →ₗ[ℂ] WeightedL2 Ω φ q := {
    toFun := m
    map_add' := by
      intro v u
      apply Lp.ext
      filter_upwards [he (v+u),he v,he u,Lp.coeFn_add v u,Lp.coeFn_add (m v) (m u)]
        with x a b d e f
      simp only [a,f,e,Pi.add_apply,b,d,smul_add]
    map_smul' := by
      intro r v
      apply Lp.ext
      filter_upwards [he (r • v),he v,Lp.coeFn_smul r v,Lp.coeFn_smul r (m v)]
        with x a b d e
      simp only [RingHom.id_apply,a,e,d,Pi.smul_apply,b,smul_comm r] }
  refine ⟨A.mkContinuous c ?_, he⟩
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hbound,he v] with x hx hv
  change ‖m v x‖ ≤ _
  rw [hv,norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

attribute [local irreducible] weightedMeasure ae
open private repAdd repSmul from MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Weighted

def emb (hφ : ContinuousOn φ Ω) (q : ℕ) :
    WeightedL2 Ω φ q →ₗ[ℂ] DistributionForm Ω where
  toFun := embed (Ω := Ω) hφ
  map_add' u v := (uniqueRep hφ _ (repAdd (rep hφ u) (rep hφ v))).symm
  map_smul' c u := (uniqueRep hφ _ (repSmul c (rep hφ u))).symm

lemma embed_add (hφ : ContinuousOn φ Ω) (v w : WeightedL2 Ω φ q) :
    embed (q := q) hφ (v+w) = embed (q := q) hφ v + embed (q := q) hφ w :=
  (emb hφ q).map_add v w

lemma embed_sum (hφ : ContinuousOn φ Ω) (v : Fin n → WeightedL2 Ω φ q) :
    embed (q := q) hφ (∑ j, v j) = ∑ j, embed (q := q) hφ (v j) :=
  map_sum (emb hφ q) v _

lemma emb_mul (hφ : ContinuousOn φ Ω) (hs : ContDiffOn ℝ ∞ χ Ω)
    {v w : WeightedL2 Ω φ q} (he : ∀ᵐ x ∂W, w x = χ x • v x)
    (I J : Finset (Fin n)) :
    embed (q := q) hφ w I J = dualAction Ω χ (embed (q := q) hφ v I J) := by
  ext t
  change embed (Ω := Ω) hφ w I J t = embed (Ω := Ω) hφ v I J (mult Ω χ t)
  rw [evalEmbed,evalEmbed]
  apply integral_congr_ae
  filter_upwards [(aeW hφ).mp he] with x hx
  rw [hx,map_smul,mult_apply hs,smul_eq_mul]
  ring

def raiseForm (q : ℕ) (j : Fin n) : AntiFiber n q →L[ℂ] AntiFiber n (q+1) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : AntiIndex n (q+1) => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun J =>
      if j ∈ J.val then rankSign j J.val • antiCoord q ∅ (J.val.erase j) else 0)

lemma raise_apply (j : Fin n) (I J : Finset (Fin n)) (v : AntiFiber n q) :
    antiCoord (q+1) I J (raiseForm q j v) =
      if j ∈ J then ((-1 : ℂ)^I.card * rankSign j J) • antiCoord q I (J.erase j) v else 0 := by
  by_cases h : I = ∅ ∧ J.card = q+1
  · obtain ⟨rfl,h⟩ := h
    rw [antiCoord, dite_eq_left ⟨rfl,h⟩]
    change (if j ∈ J then rankSign j J • antiCoord q ∅ (J.erase j) else 0) v = _
    split <;> simp
  rw [antiCoord,dite_eq_right h,zero_apply]
  split
  · next hj =>
    have he : ¬(I = ∅ ∧ (J.erase j).card = q) := by
      rw [Finset.card_erase_of_mem hj]
      have := Finset.card_pos.mpr ⟨j,hj⟩
      exact fun e => h ⟨e.1, by omega⟩
    simp [antiCoord,he]
  · rfl

lemma emb_raise (hφ : ContinuousOn φ Ω) (v : WeightedL2 Ω φ q) (j : Fin n) :
    embed (q := q+1) hφ ((raiseForm q j).compLpL 2 W v) =
      leftWedge (dzBar j) (embed (q := q) hφ v) := by
  funext I J
  rw [createBar]
  ext t
  change embed (Ω := Ω) hφ ((raiseForm q j).compLp v) I J t = _
  rw [evalEmbed]
  refine (integral_congr_ae (g := fun x => t x * antiCoord (q+1) I J (raiseForm q j (v x))) ?_).trans ?_
  · filter_upwards [(aeW hφ).mp ((raiseForm q j).coeFn_compLp v)] with x hx
    rw [hx]
  simp only [raise_apply]
  split
  · simp only [smul_apply, smul_eq_mul]
    change _ = _ * embed (Ω := Ω) hφ v I (J.erase j) t
    rw [evalEmbed,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  · simp

def barSlope (χ : Cn n → ℂ) (j : Fin n) :=
  (2 : ℂ)⁻¹ • (partialX j χ + Complex.I • partialY j χ)

lemma slopeData (hk : IsCompact K) (hs : ContDiffOn ℝ ∞ χ K) (j : Fin n) :
    ContDiffOn ℝ ∞ (barSlope χ j) Ω ∧ BoundedOnD Ω (barSlope χ j) := by
  have h : ContDiffOn ℝ ∞ χ Ω := hs.mono subset_closure
  constructor
  · exact contDiffOn_const.smul ((line_smooth h (Pi.single j 1)).add
      (contDiffOn_const.smul (line_smooth h (Pi.single j Complex.I))))
  obtain ⟨a,ha⟩ := lineBound hk hs (Pi.single j 1)
  obtain ⟨b,hb⟩ := lineBound hk hs (Pi.single j Complex.I)
  refine ⟨‖(2 : ℂ)⁻¹‖ * (a + ‖Complex.I‖ * b),fun x hx => ?_⟩
  simp only [barSlope, Pi.smul_apply, Pi.add_apply,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add (ha x hx) ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)

lemma dzRule (hs : ContDiffOn ℝ ∞ χ Ω) (j : Fin n) (T : ScalarDistribution Ω ℂ) :
    distZBar j (dualAction Ω χ T) =
      dualAction Ω (barSlope χ j) T + dualAction Ω χ (distZBar j T) :=
  wirtinger_rule (dualAction Ω) weakLine weak_line_rule hs Complex.I j T

lemma graphProduct (hφ : ContinuousOn φ Ω) (hk : IsCompact K)
    (hs : ContDiffOn ℝ ∞ χ K) (q : ℕ)
    (N : WeightedL2 Ω φ (q+1) →L[ℂ] WeightedL2 Ω φ (q+1))
    (hn : ∀ v, ∀ᵐ x ∂W, N v x = χ x • v x) :
    ∃ (M : WeightedL2 Ω φ q →L[ℂ] WeightedL2 Ω φ q)
      (B : WeightedL2 Ω φ q →L[ℂ] WeightedL2 Ω φ (q+1)),
      (∀ v, ∀ᵐ x ∂W, M v x = χ x • v x) ∧ ∀ v : (maximalDelBar Ω φ q).domain,
        (M v, B v + N (maximalDelBar Ω φ q v)) ∈ (maximalDelBar Ω φ q).graph := by
  have h : ContDiffOn ℝ ∞ χ Ω := hs.mono subset_closure
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨M,hm⟩ := multiplier (Ω := Ω) hφ h.continuousOn
    ⟨c,fun x hx => hc x (subset_closure hx)⟩ q
  choose R hr using fun j => multiplier (Ω := Ω) hφ
    (slopeData hk hs j).1.continuousOn (slopeData hk hs j).2 q
  let B := ∑ j, ((raiseForm q j).compLpL 2 W).comp (R j)
  refine ⟨M,B,hm,?_⟩
  intro v
  let w := maximalDelBar Ω φ q v
  have hw : (v.val,w) ∈ (maximalDelBar Ω φ q).graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨v,rfl,rfl⟩
  rw [graphEq hφ, graphIff hφ] at hw ⊢
  change embed (q := q+1) hφ w = distDelBar (embed (q := q) hφ v) at hw
  change embed (q := q+1) hφ (B v + N w) = distDelBar (embed (q := q) hφ (M v))
  rw [embed_add]
  funext I J
  simp only [B, sum_apply, ContinuousLinearMap.comp_apply, embed_sum, map_sum,
    Pi.add_apply, Finset.sum_apply, emb_raise, emb_mul hφ h (hn w), hw, distDelBar,
    formDerivative, createBar, emb_mul hφ h (hm v), dzRule h]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rw [emb_mul hφ (slopeData hk hs j).1 (hr j v.val),map_smul,smul_add]
  · simp

lemma getMult (hφ : ContinuousOn φ Ω) (hk : IsCompact K)
    (hs : ContDiffOn ℝ ∞ χ K) (q : ℕ) :
    ∃ M : WeightedL2 Ω φ q →L[ℂ] WeightedL2 Ω φ q,
      ∀ v, ∀ᵐ x ∂W, M v x = χ x • v x := by
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn hs.continuousOn
  exact multiplier hφ (hs.continuousOn.mono subset_closure)
    ⟨c,fun x hx => hc x (subset_closure hx)⟩ q

theorem localization : Expected.localization := by
  intro n q Ω φ _ hΩ hφ χ hs v
  have h : ContinuousOn φ Ω := hφ.1.mono subset_closure
  have hk := hΩ.2.1.isCompact_closure
  obtain ⟨N,hn⟩ := getMult h hk hs (q+2)
  obtain ⟨M,B,hm,hg⟩ := graphProduct h hk hs (q+1) N hn
  refine ⟨M v, hm v, ?_, ?_⟩
  · intro hv
    obtain ⟨y,hy,_⟩ := (LinearPMap.mem_graph_iff _).mp (hg ⟨v,hv⟩)
    change y.val = M v at hy
    rw [← hy]
    exact y.property
  intro hv
  have hs' : ContDiffOn ℝ ∞ (fun x => conj (χ x)) (closure (Ω : Set (Cn n))) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hs
  obtain ⟨P,hp⟩ := getMult h hk hs' (q+1)
  obtain ⟨Q,R,_,hr⟩ := graphProduct h hk hs' q P hp
  let T := maximalDelBar Ω φ q
  have hd : Dense (T.domain : Set (WeightedL2 Ω φ q)) := (maximalProperties Ω φ h q).2.1
  apply T.mem_adjoint_domain_of_exists
  refine ⟨Q.adjoint (T.adjoint ⟨v,hv⟩) - R.adjoint v, ?_⟩
  intro x
  obtain ⟨y,hy,ht⟩ := (LinearPMap.mem_graph_iff _).mp (hr x)
  change y.val = Q x at hy
  change T y = R x + P (T x) at ht
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ← hy, LinearPMap.adjoint_isFormalAdjoint hd,
    ht, inner_add_right, add_sub_cancel_left]
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm v,hp (T x)] with z hz hpz
  change inner ℂ (v z) (P (T x) z) = inner ℂ (M v z) (T x z)
  rw [hz,hpz,inner_smul_left,inner_smul_right]
end Localization
open Module
lemma completeNormal (b : Cn n →L[ℝ] ℝ) (hb : b ≠ 0) :
    ∃ e : Cn n ≃L[ℝ] Flat n, ∀ z, (e z).2 = b z := by
  let f := b.toLinearMap
  have hf : f ≠ 0 := fun h => hb (ContinuousLinearMap.ext fun z => DFunLike.congr_fun h z)
  have dim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hf),
    finrank_top,finrank_self] at dim
  have dn : finrank ℝ (Cn n) = n*2 := by
    simp [Cn,finrank_pi_fintype, Complex.finrank_real_complex]
  have ds : finrank ℝ (FaceSpace n) = n*2-1 := by simp [FaceSpace]
  let a := LinearEquiv.ofFinrankEq (R := ℝ) (LinearMap.ker f) (FaceSpace n) (by omega)
  obtain ⟨g,hg⟩ := a.toLinearMap.exists_extend
  have hi : Function.Injective (g.prod f) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have h₁ : g z = 0 := congrArg Prod.fst hz
    have h₂ : f z = 0 := congrArg Prod.snd hz
    let y : LinearMap.ker f := ⟨z,h₂⟩
    have hy : a y = 0 := (DFunLike.congr_fun hg y).symm.trans h₁
    exact congrArg Subtype.val (a.map_eq_zero_iff.mp hy)
  have he : finrank ℝ (Cn n) = finrank ℝ (FaceSpace n × ℝ) := by
    rw [finrank_prod,finrank_self]
    omega
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (g.prod f) hi he).toContinuousLinearEquiv,fun _ => rfl⟩

lemma flatten {G : Set (Cn n)} {r : Cn n → ℝ} {p : Cn n}
    (hr : DefinesBoundaryAt ∞ G r p) :
    ∃ h : OpenPartialHomeomorph (Cn n) (Flat n),
      h p = 0 ∧ p ∈ h.source ∧ ContDiffOn ℝ ∞ h h.source ∧
      ContDiffOn ℝ ∞ h.symm h.target ∧
      (∀ z ∈ h.source, z ∈ G ↔ (h z).2 < 0) ∧
      (∀ z, (h z).2 = r z) ∧ ∀ z ∈ h.source, fderiv ℝ r z ≠ 0 := by
  obtain ⟨h0,hn,U,ho,hp,hs,he⟩ := hr
  obtain ⟨e,ee⟩ := completeNormal _ hn
  let a := (ContinuousLinearMap.fst ℝ (FaceSpace n) ℝ).comp e.toContinuousLinearMap
  let f := fun z => (a z - a p,r z)
  have hf : ContDiffOn ℝ ∞ f U := (a.contDiff.contDiffOn.sub contDiffOn_const).prodMk hs
  have hc := (hf p hp).contDiffAt (ho.mem_nhds hp)
  have hd : HasFDerivAt f (e : Cn n →L[ℝ] Flat n) p := by
    have eq : (e : Cn n →L[ℝ] Flat n) = a.prod (fderiv ℝ r p) :=
      ContinuousLinearMap.ext fun z => Prod.ext rfl (ee z)
    rw [eq]
    exact (a.hasFDerivAt.sub_const _).prodMk
      (((hs p hp).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  let g := hc.toOpenPartialHomeomorph f hd (by simp)
  let V := U ∩ {x | (fderiv ℝ f x).IsInvertible} ∩ {x | fderiv ℝ r x ≠ 0}
  have hv : V ∈ 𝓝 p := by
    refine inter_mem (inter_mem (ho.mem_nhds hp) ?_) ?_
    · exact (hc.continuousAt_fderiv (by simp)).preimage_mem_nhds
        (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds ⟨e,hd.fderiv.symm⟩)
    · exact (((hs p hp).contDiffAt (ho.mem_nhds hp)).continuousAt_fderiv (by simp)).eventually_ne hn
  let h := g.restr V
  have sub (x) (hx : x ∈ h.source) : x ∈ V := interior_subset hx.2
  have sm (x) (hx : x ∈ h.source) : ContDiffAt ℝ ∞ h x :=
    (hf x (sub x hx).1.1).contDiffAt (ho.mem_nhds (sub x hx).1.1)
  refine ⟨h,Prod.ext (sub_self (a p)) h0,
    ⟨hc.mem_toOpenPartialHomeomorph_source hd (by simp),mem_interior_iff_mem_nhds.mpr hv⟩,
    fun x hx => (sm x hx).contDiffWithinAt,?_,fun x hx => he x (sub x hx).1.1,
    fun _ => rfl,fun x hx => (sub x hx).2⟩
  intro y hy
  have hx := h.map_target hy
  obtain ⟨l,hl⟩ := (sub _ hx).1.2
  have hd' : HasFDerivAt h (l : Cn n →L[ℝ] Flat n) (h.symm y) := by
    rw [hl]
    exact ((sm _ hx).differentiableAt (by simp)).hasFDerivAt
  exact (h.contDiffAt_symm hy hd' (sm _ hx)).contDiffWithinAt

lemma conormal_ne_zero {r : Cn n → ℝ} {z : Cn n} (hn : fderiv ℝ r z ≠ 0) :
    conormal r z ≠ 0 := by
  have hr : DifferentiableAt ℝ r z := by
    by_contra h
    exact hn (fderiv_zero_of_not_differentiableAt h)
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt
  intro he
  have h (j : Fin n) : fderiv ℝ r z (Pi.single j 1) = 0 ∧
      fderiv ℝ r z (Pi.single j Complex.I) = 0 := by
    have hj := congrFun he j
    change (lineDeriv ℝ (Complex.ofRealCLM ∘ r) z (Pi.single j 1) +
      Complex.I * lineDeriv ℝ (Complex.ofRealCLM ∘ r) z (Pi.single j Complex.I)) / 2 = 0 at hj
    rw [(hd.hasLineDerivAt _).lineDeriv,(hd.hasLineDerivAt _).lineDeriv,
      div_eq_zero_iff] at hj
    have eq := hj.resolve_right (by norm_num)
    exact ⟨by simpa using congrArg Complex.re eq, by simpa using congrArg Complex.im eq⟩
  apply hn
  apply ContinuousLinearMap.ext
  intro v
  have eq : v = ∑ j, ((v j).re • (Pi.single j 1 : Cn n) +
      (v j).im • (Pi.single j Complex.I : Cn n)) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,Complex.real_smul,Finset.sum_add_distrib]
  rw [eq,map_sum]
  simp [map_add,map_smul,fun j => (h j).1,fun j => (h j).2]
def unitNormal (u : Cn n) : Cn n := (euclideanLength u)⁻¹ • u

lemma length_sq (u : Cn n) : (euclideanLength u)^2 = ∑ j, ‖u j‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma length_pos {u : Cn n} (hu : u ≠ 0) : 0 < euclideanLength u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) _⟩)

def UnitVec (u : Cn n) : Prop := ∑ j, conj (u j) * u j = 1

lemma normalized {u : Cn n} (hu : u ≠ 0) : UnitVec (unitNormal u) := by
  have he : ∑ j, conj (u j) * u j = (euclideanLength u : ℂ)^2 := by
    simp only [Complex.conj_mul', ← Complex.ofReal_pow,← Complex.ofReal_sum,length_sq]
  have hn : (euclideanLength u : ℂ) ≠ 0 := by exact_mod_cast (length_pos hu).ne'
  simp only [UnitVec,unitNormal,Pi.smul_apply,Complex.real_smul,map_mul,
    Complex.conj_ofReal,Complex.ofReal_inv,map_inv₀]
  simp_rw [mul_mul_mul_comm (euclideanLength u : ℂ)⁻¹ _ (euclideanLength u : ℂ)⁻¹]
  rw [← Finset.mul_sum,he]
  field_simp

def delta (i j : Fin n) : ℂ := if i = j then 1 else 0

def house (k : Fin n) (u : Cn n) (i j : Fin n) : ℂ :=
  let w := fun a => delta k a - u a
  delta i j - (conj (w i) / conj (w k)) * w j

lemma house_first {k : Fin n} {u : Cn n} (h : u k ≠ 1) : house k u k = u := by
  funext j
  have he : delta k k - u k ≠ 0 := sub_ne_zero.mpr (by simpa [delta] using Ne.symm h)
  simp only [house,div_self ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr he),one_mul,sub_sub_cancel]

lemma wall_norm (k : Fin n) {u : Cn n} (hu : UnitVec u) :
    let w := fun a => delta k a - u a
    ∑ a, conj (w a) * w a = w k + conj (w k) := by
  simp only [delta,map_sub,apply_ite (conj : ℂ → ℂ),map_one,map_zero,
    sub_mul,mul_sub,Finset.sum_sub_distrib]
  simp only [ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,show ∑ j, conj (u j) * u j = 1 from hu]
  ring

lemma house_on {k : Fin n} {u : Cn n} (h : u k ≠ 1) (hu : UnitVec u) (i j : Fin n) :
    ∑ a, conj (house k u i a) * house k u j a = delta i j := by
  let w := fun a => delta k a - u a
  have he : w k ≠ 0 := sub_ne_zero.mpr (by simpa [delta] using Ne.symm h)
  have hc : conj (w k) ≠ 0 := by simpa using he
  have hs : ∑ a, conj (w a) * w a = w k + conj (w k) := wall_norm k hu
  let b := fun a => conj (w a) / conj (w k)
  have hex (a) : conj (house k u i a) * house k u j a =
      delta i a * delta j a - b j * (delta i a * w a) -
      conj (b i) * (delta j a * conj (w a)) +
      (conj (b i) * b j) * (conj (w a) * w a) := by
    change conj (delta i a - b i * w a) * (delta j a - b j * w a) = _
    have d : conj (delta i a) = delta i a := by simp [delta]
    rw [map_sub,map_mul,d]
    ring
  simp_rw [hex]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,hs]
  have dd (i : Fin n) (f : Fin n → ℂ) : ∑ a, delta i a * f a = f i := by
    simp [delta,ite_mul]
  rw [dd i (delta j),dd i w,dd j (fun a => conj (w a)),show delta j i = delta i j by simp [delta,eq_comm]]
  simp only [b,map_div₀,starRingEnd_self_apply]
  field_simp
  ring

variable {V : Set (Flat n)} {u : Flat n → Cn n}
lemma smoothUnit (hs : ContDiffOn ℝ ∞ u V) (hn : ∀ x ∈ V, u x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => unitNormal (u x)) V := by
  have hh : ContDiffOn ℝ ∞ (fun x => euclideanLength (u x)) V := by
    apply ContDiffOn.sqrt
    · apply ContDiffOn.sum
      intro j _
      simp_rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      have hr := Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hs j)
      have hi := Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hs j)
      exact (hr.mul hr).add (hi.mul hi)
    · intro x hx
      rw [← length_sq]
      exact pow_ne_zero _ (length_pos (hn x hx)).ne'
  exact (hh.inv (fun x hx => (length_pos (hn x hx)).ne')).smul hs

lemma smoothHouse (k : Fin n) (hs : ContDiffOn ℝ ∞ u V) (hn : ∀ x ∈ V, u x k ≠ 1) :
    ContDiffOn ℝ ∞ (fun x => house k (u x)) V := by
  have hw (i) : ContDiffOn ℝ ∞ (fun x => delta k i - u x i) V :=
    contDiffOn_const.sub (contDiffOn_pi.mp hs i)
  have hc (i) : ContDiffOn ℝ ∞ (fun x => conj (delta k i - u x i)) V :=
    Complex.conjCLE.contDiff.comp_contDiffOn (hw i)
  have nz : ∀ x ∈ V, conj (delta k k - u x k) ≠ 0 := by
    intro x hx
    apply (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr
    simpa [delta,sub_ne_zero] using Ne.symm (hn x hx)
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [house,div_eq_mul_inv]
  exact contDiffOn_const.sub (((hc i).mul ((hc k).inv nz)).mul (hw j))

def FrameNear (u : Flat n → Cn n) (k : Fin n) (V : Set (Flat n)) (p : Flat n) : Prop :=
  ∃ (S : Set (Flat n)) (e : Flat n → Fin n → Cn n),
    IsOpen S ∧ p ∈ S ∧ S ⊆ V ∧ ContDiffOn ℝ ∞ e S ∧
    ∀ x ∈ S, e x k = u x ∧ ∀ i j, ∑ a, conj (e x i a) * e x j a = delta i j

lemma frameAway (k : Fin n) (ho : IsOpen V) (hs : ContDiffOn ℝ ∞ u V)
    (hn : ∀ x ∈ V, UnitVec (u x)) {p : Flat n} (hp : p ∈ V)
    (he : u p k ≠ 1) : FrameNear u k V p := by
  let S := V ∩ {x | u x k ≠ 1}
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (ho.mem_nhds hx.1)
      (((contDiffOn_pi.mp hs k).continuousOn.continuousAt (ho.mem_nhds hx.1)).eventually_ne hx.2)
  refine ⟨S,fun x => house k (u x),op,⟨hp,he⟩,Set.inter_subset_left,
    smoothHouse k (hs.mono Set.inter_subset_left) (fun x hx => hx.2),?_⟩
  intro x hx
  exact ⟨house_first hx.2,house_on hx.2 (hn x hx.1)⟩

lemma frameNear (k : Fin n) (ho : IsOpen V) (hs : ContDiffOn ℝ ∞ u V)
    (hn : ∀ x ∈ V, u x ≠ 0) {p : Flat n} (hp : p ∈ V) :
    FrameNear (fun x => unitNormal (u x)) k V p := by
  have hc := smoothUnit hs hn
  by_cases he : unitNormal (u p) k ≠ 1
  · exact frameAway k ho hc (fun x hx => normalized (hn x hx)) hp he
  have hu (x) (hx : x ∈ V) : UnitVec (-unitNormal (u x)) := by
    simpa [UnitVec] using normalized (hn x hx)
  have hne : (-unitNormal (u p)) k ≠ 1 := by norm_num [not_ne_iff.mp he]
  obtain ⟨S,e,op,hm,sub,s,eq⟩ := frameAway k ho hc.neg hu hp hne
  refine ⟨S,-e,op,hm,sub,s.neg,fun x hx => ?_⟩
  obtain ⟨h1,h2⟩ := eq x hx
  exact ⟨by simpa using congrArg Neg.neg h1,by simpa using h2⟩

lemma smoothConormal {G : Set (Cn n)} {r : Cn n → ℝ} (ho : IsOpen G)
    (hs : ContDiffOn ℝ ∞ r G) : ContDiffOn ℝ ∞ (conormal r) G := by
  have h : ContDiffOn ℝ ∞ (fun x => (r x : ℂ)) G :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  apply contDiffOn_pi.mpr
  intro i
  have a := line_smooth (U := ⟨G,ho⟩) h (Pi.single i 1)
  have b := line_smooth (U := ⟨G,ho⟩) h (Pi.single i Complex.I)
  simp only [conormal,partialZBar,div_eq_mul_inv]
  exact (a.add (contDiffOn_const.mul b)).mul contDiffOn_const

theorem adaptedChart {G : Set (Cn n)} {p : Cn n}
    (hG : SmoothBoundedDomain G) (hp : p ∈ frontier G) :
    ∃ (h : OpenPartialHomeomorph (Cn n) (Flat n)) (e : Flat n → Fin n → Cn n)
      (k : Fin n), h p = 0 ∧ p ∈ h.source ∧ ContDiffOn ℝ ∞ h h.source ∧
      ContDiffOn ℝ ∞ h.symm h.target ∧
      (∀ z ∈ h.source, z ∈ G ↔ (h z).2 < 0) ∧ ContDiffOn ℝ ∞ e h.target ∧
      ∀ x ∈ h.target,
        let ξ := conormal (fun z => (h z).2) (h.symm x)
        ξ ≠ 0 ∧ e x k = (euclideanLength ξ)⁻¹ • ξ ∧
          ∀ i j, ∑ a, conj (e x i a) * e x j a = if i = j then 1 else 0 := by
  obtain ⟨r,hr⟩ := hG.2.2.2 p hp
  obtain ⟨g,h0,hm,hs,hi,he,ht,hn⟩ := flatten hr
  let t := fun z => (g z).2
  have et : t = r := funext ht
  have st : ContDiffOn ℝ ∞ t g.source := hs.snd
  let ξ := fun x => conormal t (g.symm x)
  have sc : ContDiffOn ℝ ∞ ξ g.target :=
    (smoothConormal g.open_source st).comp hi g.mapsTo_symm
  have nz (x) (hx : x ∈ g.target) : ξ x ≠ 0 := by
    apply conormal_ne_zero
    rw [et]
    exact hn _ (g.map_target hx)
  obtain ⟨k,_⟩ := Function.ne_iff.mp (nz (g p) (g.map_source hm))
  obtain ⟨S,e,op,hp',_,hs',eq⟩ := frameNear k g.open_target sc nz (g.map_source hm)
  let h := (g.symm.restr S).symm
  have sub : h.source ⊆ g.source := fun _ hx => hx.1
  have sub' : h.target ⊆ S := fun _ hx => interior_subset hx.2
  refine ⟨h,e,k,h0,⟨hm,op.interior_eq.symm ▸ hp'⟩,hs.mono sub,
    hi.mono (fun _ hx => hx.1),fun z hz => he z (sub hz),hs'.mono sub',?_⟩
  intro x hx
  exact ⟨nz x hx.1,eq x (sub' hx)⟩

section NormComparison
open scoped ENNReal NNReal

section Compare
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup Z]
    {μ ν : Measure X}

def Dominated (μ ν : Measure X) : Prop := ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ ≤ c • ν

lemma normBound (h : Dominated μ ν) (Z : Type) [NormedAddCommGroup Z] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : X → Z, eLpNorm f 2 μ ≤ c * eLpNorm f 2 ν := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨_, ENNReal.rpow_ne_top_of_nonneg (ENNReal.toReal_nonneg (a := 1 / 2)) ha,
    fun _ => eLpNorm_le_of_measure_le_smul h⟩

lemma pullBound {ρ : Measure Y} {g : X → Y} (hg : AEMeasurable g μ)
    (h : Dominated (μ.map g) ρ) (Z : Type) [NormedAddCommGroup Z] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : Y → Z, eLpNorm (f ∘ g) 2 μ ≤ c * eLpNorm f 2 ρ := by
  obtain ⟨c,hc,b⟩ := normBound h Z
  refine ⟨c,hc,fun f => le_trans ?_ (b f)⟩
  by_cases hf : AEStronglyMeasurable f (μ.map g)
  · exact (eLpNorm_map_measure hf hg).symm.le
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top
end Compare

section Volume
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma compactLip {g : X → Y} {S U : Set X} (ho : IsOpen S) (hs : ContDiffOn ℝ ∞ g S)
    (hk : IsCompact U) (hu : U ⊆ S) : ∃ c, LipschitzOnWith c g U := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x hx
  obtain ⟨c,t,ht,h⟩ :=
    ((hs.of_le (m := 1) (by simp) x (hu hx)).contDiffAt (ho.mem_nhds (hu hx))).exists_lipschitzOnWith
  exact ⟨c,t,mem_nhdsWithin_of_mem_nhds ht,h⟩

lemma chartMapBound (μ : Measure X) (ν : Measure Y) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (dim : finrank ℝ X = finrank ℝ Y)
    (g : OpenPartialHomeomorph X Y) {U : Set X} (ho : IsOpen U) (hu : U ⊆ g.source)
    {c : ℝ≥0} (hl : LipschitzOnWith c g.symm (g '' U)) :
    Dominated ((μ.restrict U).map g) (ν.restrict (g '' U)) := by
  let a := Measure.hausdorffMeasure (finrank ℝ X) (X := X)
  let b := Measure.hausdorffMeasure (finrank ℝ Y) (X := Y)
  let t := Measure.addHaarScalarFactor μ a
  let s := Measure.addHaarScalarFactor b ν
  refine ⟨(t : ℝ≥0∞) * ((c : ℝ≥0∞) ^ (finrank ℝ Y : ℝ) * s),by finiteness,?_⟩
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply_of_aemeasurable ((g.continuousOn.mono hu).aemeasurable ho.measurableSet) hA,
    Measure.restrict_apply' ho.measurableSet,
    Measure.smul_apply,Measure.restrict_apply hA]
  have sub : g ⁻¹' A ∩ U ⊆ g.symm '' (A ∩ g '' U) :=
    fun x hx => ⟨g x,⟨hx.1,⟨x,hx.2,rfl⟩⟩,g.left_inv (hu hx.2)⟩
  have h := (hl.mono (Set.inter_subset_right (s := A))).hausdorffMeasure_image_le
    (d := (finrank ℝ Y : ℝ)) (by positivity)
  have eq1 : μ = t • a := Measure.isAddLeftInvariant_eq_smul μ a
  have eq2 : b = s • ν := Measure.isAddLeftInvariant_eq_smul b ν
  refine (measure_mono sub).trans ?_
  rw [eq1,Measure.smul_apply]
  change (t : ℝ≥0∞) * a _ ≤ (t : ℝ≥0∞) * (_ * (s : ℝ≥0∞)) * _
  rw [mul_assoc (t : ℝ≥0∞),mul_assoc _ (s : ℝ≥0∞)]
  apply mul_le_mul_right
  have h' : a (g.symm '' (A ∩ g '' U)) ≤ (c : ℝ≥0∞) ^ (finrank ℝ Y : ℝ) * b (A ∩ g '' U) := by
    unfold a
    rw [dim]
    exact h
  rw [eq2,Measure.smul_apply] at h'
  exact h'
end Volume

lemma weightBounds {G : Set (Cn n)} {φ : Cn n → ℝ}
    (hg : IsOpen G) (hc : IsCompact (closure G)) (hs : ContinuousOn φ (closure G)) :
    Dominated (weightedMeasure G φ) (volume.restrict G) ∧
    Dominated (volume.restrict G) (weightedMeasure G φ) := by
  obtain ⟨c,hc'⟩ := hc.exists_bound_of_continuousOn hs
  let a := ENNReal.ofReal (Real.exp c)
  let b := ENNReal.ofReal (Real.exp (-c))
  have eq : a*b = 1 := by
    simp only [a,b,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,
      Real.exp_zero,ENNReal.ofReal_one]
  have bb : b • (volume.restrict G) ≤ weightedMeasure G φ := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      ((le_abs_self _).trans (hc' x (subset_closure hx)))))
  refine ⟨⟨a,ENNReal.ofReal_ne_top,?_⟩,⟨a,ENNReal.ofReal_ne_top,?_⟩⟩
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hg.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      ((neg_le_abs _).trans (hc' x (subset_closure hx))))
  · calc
      _ = a • b • (volume.restrict G) := by rw [smul_smul,eq,one_smul]
      _ ≤ _ := smul_le_smul_left a bb

lemma comparableChart {U : Set (Flat n)} {φ : Cn n → ℝ} (g : OpenPartialHomeomorph (Flat n) (Cn n))
    (ho : IsOpen U) (hk : IsCompact (closure U)) (ht : closure U ⊆ g.source)
    (hs : ContDiffOn ℝ ∞ g g.source) (hi : ContDiffOn ℝ ∞ g.symm g.target)
    (hφ : ContinuousOn φ (closure (g '' U))) (hn : 0 < n)
    (Z : Type) [NormedAddCommGroup Z] : Comparable U (g '' U) φ g Z := by
  let A := g '' U
  have hu := subset_closure.trans ht
  have ha : IsOpen A := g.isOpen_image_of_subset_source ho hu
  have he : g.symm '' A = U := by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      rwa [g.left_inv (hu hz)]
    · exact fun hx => ⟨g x,⟨x,hx,rfl⟩,g.left_inv (hu hx)⟩
  have kc := hk.image_of_continuousOn (g.continuousOn.mono ht)
  have sub : closure A ⊆ g '' closure U :=
    closure_minimal (Set.image_mono subset_closure) kc.isClosed
  have ka := kc.of_isClosed_subset isClosed_closure sub
  have ta : closure A ⊆ g.target := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := sub hx
    exact g.map_source (ht hz)
  have dim : finrank ℝ (Flat n) = finrank ℝ (Cn n) := by
    simp [Flat, FaceSpace,Cn,finrank_prod,finrank_pi_fintype]
    omega
  obtain ⟨_,hg⟩ := compactLip g.open_source hs hk ht
  obtain ⟨_,hh⟩ := compactLip g.open_target hi ka ta
  have : (volume : Measure (Flat n)).IsAddHaarMeasure := by
    change ((volume : Measure (FaceSpace n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have h1 := chartMapBound volume volume dim g ho hu (hh.mono subset_closure)
  have h2 := chartMapBound volume volume dim.symm g.symm ha (subset_closure.trans ta)
    (by rw [he]; exact hg.mono subset_closure)
  rw [he] at h2
  obtain ⟨wa,wb⟩ := weightBounds ha ka hφ
  obtain ⟨a,atop,ab⟩ := normBound wa Z
  obtain ⟨b,btop,bb⟩ := normBound wb Z
  obtain ⟨c,ctop,cb⟩ := pullBound ((g.continuousOn.mono hu).aemeasurable ho.measurableSet) h1 Z
  obtain ⟨d,dtop,db⟩ := pullBound ((g.symm.continuousOn.mono
    (subset_closure.trans ta)).aemeasurable ha.measurableSet) h2 Z
  let C := max (a*d) (c*b) + 1
  have hC : C ≠ ⊤ := by unfold C; finiteness
  have hp : 0 < C := by unfold C; positivity
  refine ⟨C.toReal, ENNReal.toReal_pos hp.ne' hC,fun f => ?_⟩
  rw [ENNReal.ofReal_toReal hC]
  have p : eLpNorm f 2 (weightedMeasure A φ) ≤ C * eLpNorm (f ∘ g) 2 (volume.restrict U) := by
    have eq : f =ᵐ[volume.restrict A] (f ∘ g) ∘ g.symm := by
      filter_upwards [ae_restrict_mem ha.measurableSet] with x hx
      simp only [Function.comp_apply,g.right_inv (ta (subset_closure hx))]
    refine (ab f).trans ?_
    rw [eLpNorm_congr_ae eq]
    refine (mul_le_mul_right (db (f ∘ g)) a).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (le_trans (le_max_left _ _) le_self_add) _
  have r : eLpNorm (f ∘ g) 2 (volume.restrict U) ≤ C * eLpNorm f 2 (weightedMeasure A φ) := by
    refine (cb f).trans ((mul_le_mul_right (bb f) c).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_left (le_trans (le_max_right _ _) le_self_add) _
  exact ⟨memLp_iff.trans (Iff.trans ⟨fun h => r.trans_lt (ENNReal.mul_lt_top hC.lt_top h),
    fun h => p.trans_lt (ENNReal.mul_lt_top hC.lt_top h)⟩ memLp_iff.symm),p,r⟩

end NormComparison
section Inversion
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F]

open ContinuousLinearMap
lemma smoothAdjoint : ContDiff ℝ ∞ (fun a : E →L[ℂ] F => adjoint a) := by
  let f : (E →L[ℂ] F) →L[ℝ] (F →L[ℂ] E) :=
    { toFun := adjoint
      map_add' := fun x y => map_add adjoint x y
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply,← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal]
      cont := adjoint.continuous }
  exact f.contDiff

lemma gramInvertible (a : E →L[ℂ] F) (ha : Function.Injective a) :
    ((adjoint a).comp a).IsInvertible := by
  let f := ((adjoint a).comp a).toLinearMap
  have hi : Function.Injective f := (adjoint_comp_self_injective_iff a).mpr ha
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq f hi rfl).toContinuousLinearEquiv,rfl⟩

lemma smoothInverse {U : Set (Flat n)} (a : Flat n → E →L[ℂ] F)
    (hs : ContDiffOn ℝ ∞ a U) (hi : ∀ x ∈ U, Function.Injective (a x)) :
    ∃ b : Flat n → F →L[ℂ] E, ContDiffOn ℝ ∞ b U ∧
      ∀ x ∈ U, Function.LeftInverse (b x) (a x) := by
  let m := fun x => (adjoint (a x)).comp (a x)
  have ht := smoothAdjoint.comp_contDiffOn hs
  have hm : ContDiffOn ℝ ∞ m U := smoothComp ht hs
  have inv (x) (hx : x ∈ U) : (m x).IsInvertible := gramInvertible _ (hi x hx)
  have hz : ContDiffOn ℝ ∞ (fun x => (m x).inverse) U := by
    intro x hx
    exact ((inv x hx).contDiffAt_map_inverse.restrict_scalars ℝ).comp_contDiffWithinAt x (hm x hx)
  exact ⟨_,smoothComp hz ht,fun x hx y => (inv x hx).inverse_apply_self y⟩
end Inversion

lemma normalInverse {q : ℕ} {U : Set (Flat n)}
    (a : Flat n → AntiFiber n q →L[ℂ] Output n)
    (hs : ContDiffOn ℝ ∞ a U) (hi : ∀ x ∈ U, Function.Injective (a x)) :
    ∃ b : Flat n → Output n →L[ℂ] AntiFiber n q, ContDiffOn ℝ ∞ b U ∧
      ∀ x ∈ U, Function.LeftInverse (b x) (a x) := by
  let H := EuclideanSpace ℂ (Fin (Module.finrank ℂ (Output n)))
  let e : Output n ≃L[ℂ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  have h := smoothComp (contDiffOn_const (c := e.toContinuousLinearMap)) hs
  obtain ⟨b,hb,he⟩ := smoothInverse _ h (fun x hx => e.injective.comp (hi x hx))
  exact ⟨_,smoothComp hb (contDiffOn_const (c := e.toContinuousLinearMap)),he⟩

def FrameKernel : Prop :=
  ∀ {n q : ℕ} (e : Fin n → Cn n) (k : Fin n) (ξ : Cn n),
    ξ ≠ 0 → e k = unitNormal ξ →
    (∀ i j, ∑ a, conj (e i a) * e j a = delta i j) →
    ∀ v : AntiFiber n (q+1),
    (dualInterior ξ (expand (inFrame e v)) = 0 ↔
      ∀ J : AntiIndex n (q+1), k ∈ J.val → v J = 0)

lemma frameInjective (hk : FrameKernel) {q : ℕ} (e : Fin n → Cn n)
    (ho : ∀ i j, ∑ a, conj (e i a) * e j a = delta i j) :
    Function.Injective (fun v : AntiFiber n (q+1) => expand (inFrame e v)) := by
  intro v w hv
  have eq : inFrame e v = inFrame e w := by
    ext J
    have he := congrFun (congrFun hv ∅) J.val
    simp only [expand, antiCoord,J.property,and_self,dite_true] at he
    exact he
  have zero : inFrame e (v-w) = 0 := by
    ext J
    have h := congrArg (fun x : AntiFiber n (q+1) => x J) eq
    simp only [inFrame,WithLp.ofLp_toLp] at h
    simp [inFrame,mul_sub,Finset.sum_sub_distrib,h]
  ext J
  obtain ⟨k,hk'⟩ := Finset.card_pos.mp (show 0 < J.val.card by rw [J.property]; omega)
  have h1 : UnitVec (e k) := by simpa [UnitVec,delta] using ho k k
  have ne : e k ≠ 0 := by
    intro h
    simp [UnitVec,h] at h1
  have len : euclideanLength (e k) = 1 := by
    have he : ((euclideanLength (e k) : ℂ) ^ 2) = 1 := by
      simpa only [UnitVec,Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        ← length_sq] using h1
    have : (euclideanLength (e k)) ^ 2 = 1 := by exact_mod_cast he
    nlinarith [length_pos ne]
  have hn : e k = unitNormal (e k) := by simp [unitNormal,len]
  apply sub_eq_zero.mp
  have hzero : expand (inFrame e (v-w)) = 0 := by
    rw [zero]
    funext I L
    exact map_zero _
  exact (hk e k (e k) ne hn ho (v-w)).mp
    (by rw [hzero]; simp [dualInterior,signedZBar,funext_iff,Finset.sum_apply]) J hk'

def ChartTransport : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (φ : Cn n → ℝ), q+1 ≤ n →
    SmoothBoundedDomain (Ω : Set (Cn n)) → UpToClosure 2 Ω φ →
    ∀ (h : OpenPartialHomeomorph (Cn n) (Flat n)) (e : Flat n → Fin n → Cn n),
    ContDiffOn ℝ ∞ h h.source → ContDiffOn ℝ ∞ h.symm h.target →
    (∀ z ∈ h.source, z ∈ Ω ↔ (h z).2 < 0) → ContDiffOn ℝ ∞ e h.target →
    (∀ x ∈ h.target, ∀ i j, ∑ a, conj (e x i a) * e x j a = delta i j) →
    ∃ L : System n (AntiFiber n (q+1)) (Output n),
      ContDiffOn ℝ ∞ L.A h.target ∧ (∀ i, ContDiffOn ℝ ∞ (L.B i) h.target) ∧
      (∀ x ∈ h.target, ∀ v, L.A x v =
        symbol (conormal (fun z => (h z).2) (h.symm x)) (expand (inFrame (e x) v))) ∧
      ∀ V : Set (Flat n), IsOpen V → IsCompact (closure V) → closure V ⊆ h.target →
        let U := V ∩ {x | x.2 < 0}
        let W := h.symm '' U
        ContinuousOn L.C (closure U) ∧ ContDiffOn ℝ 1 L.C U ∧
        ∀ (v : Flat n → AntiFiber n (q+1)) (w : Cn n → Output n),
          MemLp v 2 (volume.restrict U) → MemLp w 2 (weightedMeasure W φ) →
          (Interior W φ (fun z => inFrame (e (h z)) (v (h z))) w ↔ L.Weak U v (w ∘ h.symm))

theorem assembleCharts (hf : FrameKernel) (ht : ChartTransport) : Expected.charts := by
  intro n q Ω φ hq hΩ hφ p hp
  obtain ⟨h,e,k,h0,hm,hs,hi,he,es,ho⟩ := adaptedChart hΩ hp
  obtain ⟨L,hA,hB,hsym,hl⟩ := ht Ω φ hq hΩ hφ h e hs hi he es (fun x hx => (ho x hx).2.2)
  have inj (x) (hx : x ∈ h.target) : Function.Injective (L.A x) := by
    intro v w eq
    rw [hsym x hx v,hsym x hx w] at eq
    exact frameInjective hf (e x) (ho x hx).2.2 ((injection _ (ho x hx).1).2 eq)
  obtain ⟨D,hD,hd⟩ := normalInverse _ hA inj
  refine ⟨h,e,k,L,D,h0,hm,hs,hi,he,es,hA,hB,hD,contDiffOn_const.sub (smoothComp hA hD),
    ?_,?_⟩
  · intro x hx
    obtain ⟨ne,eq,orth⟩ := ho x hx
    exact ⟨ne,eq,orth,fun v => ⟨hf _ k _ ne eq orth v,hsym x hx v,hd x hx v⟩,inj x hx⟩
  intro V op hc sub
  let U := V ∩ {x | x.2 < 0}
  have ou : IsOpen U := op.inter (isOpen_lt continuous_snd continuous_const)
  have cu : closure U ⊆ closure V := closure_mono Set.inter_subset_left
  have su := cu.trans sub
  have ku := hc.of_isClosed_subset isClosed_closure cu
  have iu : h.symm '' U ⊆ (Ω : Set (Cn n)) := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' := su (subset_closure hx)
    apply (he _ (h.map_target hx')).mpr
    rw [h.right_inv hx']
    exact hx.2
  have cmp := comparableChart h.symm ou ku su hi hs
    (hφ.1.mono (closure_mono iu)) (show 0 < n by omega)
  obtain ⟨c1,c2,tr⟩ := hl V op hc sub
  exact ⟨c1,c2,split_of_leftInverse L D ou ku (hA.mono su) (hD.mono su)
    (fun i => (hB i).mono (subset_closure.trans su)) (fun x hx => hd x (su (subset_closure hx))),
    cmp _,cmp _,tr⟩
variable {q : ℕ}
def ord (J : AntiIndex n q) := J.val.orderEmbOfFin J.property
def minor (e : Fin n → Cn n) (K J : AntiIndex n q) : ℂ :=
  (Matrix.of fun i j => e (ord K i) (ord J j)).det
def omitAt (K : AntiIndex n (q+1)) (i : Fin (q+1)) : AntiIndex n q :=
  ⟨K.val.erase (ord K i),by unfold ord; rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _),K.property]; rfl⟩
lemma ord_omit (K : AntiIndex n (q+1)) (i : Fin (q+1)) (j : Fin q) :
    ord (omitAt K i) j = ord K (i.succAbove j) := by
  have h : (fun j => ord K (i.succAbove j)) = ord (omitAt K i) := by
    apply Finset.orderEmbOfFin_unique
    · intro a
      exact Finset.mem_erase.mpr ⟨(ord K).injective.ne (Fin.succAbove_ne _ _),
        Finset.orderEmbOfFin_mem _ _ _⟩
    · exact (ord K).strictMono.comp (Fin.strictMono_succAbove _)
  exact (congrFun h j).symm


lemma ord_mem (J : AntiIndex n q) (i) : ord J i ∈ J.val := Finset.orderEmbOfFin_mem _ _ _
lemma ord_ex (J : AntiIndex n q) {j} (h : j ∈ J.val) : ∃ i, ord J i = j :=
  show j ∈ Set.range (ord J) from by rw [ord,Finset.range_orderEmbOfFin]; exact h

lemma rank_ord (J : AntiIndex n q) (i) : rankSign (ord J i) J.val = (-1 : ℂ)^i.val := by
  unfold rankSign
  congr 1
  symm
  rw [← Fin.card_Iio]
  apply Finset.card_bij (fun j _ => ord J j)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨ord_mem _ _,(ord J).strictMono (Finset.mem_Iio.mp ha)⟩
  · exact fun _ _ _ _  h => (ord J).injective h
  · intro b hb
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    obtain ⟨j,rfl⟩ := ord_ex J h1
    exact ⟨j,Finset.mem_Iio.mpr ((ord J).lt_iff_lt.mp h2),rfl⟩

def ins (J : AntiIndex n q) (j : Fin n) (hj : j ∉ J.val) : AntiIndex n (q+1) :=
  ⟨insert j J.val,by rw [Finset.card_insert_of_notMem hj,J.property]⟩

def dropCoeff (v : AntiIndex n (q+1) → ℂ) (j : Fin n) (J : AntiIndex n q) :=
  if h : j ∈ J.val then 0 else rankSign j J.val * v (ins J j h)

lemma omit_ins (J : AntiIndex n q) (j) (h : j ∉ J.val) (i)
    (hi : ord (ins J j h) i = j) : omitAt (ins J j h) i = J := by
  apply Subtype.ext
  change (insert j J.val).erase (ord (ins J j h) i) = _
  rw [hi,Finset.erase_insert h]

lemma sign_ins (J : AntiIndex n q) (j) (h : j ∉ J.val) (i)
    (hi : ord (ins J j h) i = j) : rankSign j J.val = (-1 : ℂ)^i.val := by
  have hh := rank_ord (ins J j h) i
  rw [hi] at hh
  simpa [rankSign,ins,Finset.filter_insert] using hh

lemma laplace (e : Fin n → Cn n) (K : AntiIndex n (q+1)) (j : Fin n) (J : AntiIndex n q) :
    dropCoeff (minor e K) j J =
      ∑ i, (-1 : ℂ)^i.val * e (ord K i) j * minor e (omitAt K i) J := by
  unfold dropCoeff
  split
  · next hj =>
    obtain ⟨l,hl⟩ := ord_ex J hj
    let A := Matrix.of fun (i a : Fin (q+1)) => e (ord K i) (Fin.cons (α := fun _ => Fin n) j (ord J) a)
    have h : A.det = 0 := by
      apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero l)
      intro i
      simp [A,hl]
    rw [← h, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [A,minor,Matrix.submatrix,ord_omit]
  · next hj =>
    obtain ⟨l,hl⟩ := ord_ex (ins J j hj) (Finset.mem_insert_self j J.val)
    rw [sign_ins J j hj l hl,minor,Matrix.det_succ_column _ l,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he (b : Fin q) : ord (ins J j hj) (l.succAbove b) = ord J b := by
      rw [← ord_omit,omit_ins J j hj l hl]
    have hm : ((Matrix.of fun a b => e (ord K a) (ord (ins J j hj) b)).submatrix
        i.succAbove l.succAbove).det = minor e (omitAt K i) J := by
      simp [minor,Matrix.submatrix,ord_omit,he]
    rw [hm,Matrix.of_apply,hl,pow_add]
    have hs : ((-1 : ℂ)^l.val)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    linear_combination ( (-1 : ℂ)^i.val * e (ord K i) j * minor e (omitAt K i) J ) * hs

def total (e : Fin n → Cn n) (v : AntiIndex n q → ℂ) (J : AntiIndex n q) :=
  ∑ K, minor e K J * v K

lemma drop_total (e : Fin n → Cn n) (v : AntiIndex n (q+1) → ℂ) (j : Fin n)
    (J : AntiIndex n q) : dropCoeff (total e v) j J =
      ∑ K, dropCoeff (minor e K) j J * v K := by
  unfold dropCoeff total
  split <;> simp [Finset.mul_sum,mul_assoc]

lemma minor_contract (e : Fin n → Cn n) (k : Fin n)
    (ho : ∀ i j, ∑ a, conj (e i a) * e j a = delta i j)
    (K : AntiIndex n (q+1)) (J : AntiIndex n q) :
    ∑ j, conj (e k j) * dropCoeff (minor e K) j J =
      ∑ i, (-1 : ℂ)^i.val * delta k (ord K i) * minor e (omitAt K i) J := by
  simp_rw [laplace,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ho,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma contract_ins (e : Fin n → Cn n) (k : Fin n)
    (ho : ∀ i j, ∑ a, conj (e i a) * e j a = delta i j)
    (I J : AntiIndex n q) (h : k ∉ I.val) :
    ∑ j, conj (e k j) * dropCoeff (minor e (ins I k h)) j J =
      rankSign k I.val * minor e I J := by
  obtain ⟨i,hi⟩ := ord_ex (ins I k h) (Finset.mem_insert_self k I.val)
  rw [minor_contract e k ho, Finset.sum_eq_single i]
  · rw [omit_ins I k h i hi,hi,sign_ins I k h i hi]
    simp [delta]
  · intro j _ hj
    have ne : k ≠ ord (ins I k h) j := fun h1 => hj ((ord _).injective (h1.symm.trans hi.symm))
    simp [delta,ne]
  · simp

lemma contract_total (e : Fin n → Cn n) (k : Fin n)
    (ho : ∀ i j, ∑ a, conj (e i a) * e j a = delta i j)
    (v : AntiIndex n (q+1) → ℂ) (J : AntiIndex n q) :
    ∑ j, conj (e k j) * dropCoeff (total e v) j J = total e (dropCoeff v k) J := by
  simp_rw [drop_total,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  unfold total
  rw [← Finset.sum_filter_of_ne (p := fun K : AntiIndex n (q+1) => k ∈ K.val),
    ← Finset.sum_filter_of_ne (p := fun I : AntiIndex n q => k ∉ I.val)]
  · symm
    apply Finset.sum_bij (fun I h => ins I k (Finset.mem_filter.mp h).2)
    · intro I _
      simp [ins]
    · intro I hI L hL eq
      have h₁ := (Finset.mem_filter.mp hI).2
      have h₂ := (Finset.mem_filter.mp hL).2
      apply Subtype.ext
      simpa [ins,Finset.erase_insert h₁,Finset.erase_insert h₂] using
        congrArg (fun K : AntiIndex n (q+1) => K.val.erase k) eq
    · intro K hK
      have hk := (Finset.mem_filter.mp hK).2
      let I : AntiIndex n q := ⟨K.val.erase k, by rw [Finset.card_erase_of_mem hk,K.property];rfl⟩
      exact ⟨I,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.notMem_erase _ _⟩,
        Subtype.ext (Finset.insert_erase hk)⟩
    · intro I hI
      rw [contract_ins e k ho,dropCoeff,dite_eq_right (Finset.mem_filter.mp hI).2]
      ring
  · intro I _ h hi
    simp [dropCoeff,hi] at h
  · intro K _ h
    by_contra hk
    have z (i) : k ≠ ord K i := fun he => hk (he ▸ ord_mem K i)
    simp [minor_contract e k ho, delta,z] at h

lemma drop_eq_zero (v : AntiIndex n (q+1) → ℂ) (k : Fin n) :
    dropCoeff v k = 0 ↔ ∀ K, k ∈ K.val → v K = 0 := by
  constructor
  · intro h K hk
    let I : AntiIndex n q := ⟨K.val.erase k, by rw [Finset.card_erase_of_mem hk,K.property];rfl⟩
    have hi : k ∉ I.val := Finset.notMem_erase _ _
    have eq : ins I k hi = K := Subtype.ext (Finset.insert_erase hk)
    have hh := congrFun h I
    rw [dropCoeff,dite_eq_right hi,eq] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by simp [rankSign])
  · intro h
    funext J
    unfold dropCoeff
    split
    · rfl
    · next hj => rw [h _ (Finset.mem_insert_self k J.val),mul_zero]; rfl

lemma total_zero (e : Fin n → Cn n) (ho : ∀ i j, ∑ a, conj (e i a) * e j a = delta i j)
    (v : AntiIndex n q → ℂ) (h : ∀ J, total e v J = 0) : v = 0 := by
  induction q with
  | zero =>
    funext J
    have hf := h J
    unfold total at hf
    rw [Finset.sum_eq_single J] at hf
    · simpa [minor] using hf
    · intro K _ ne
      exact (ne (Subtype.ext ((Finset.card_eq_zero.mp K.property).trans
        (Finset.card_eq_zero.mp J.property).symm))).elim
    · simp
  | succ q ih =>
    funext K
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < K.val.card by rw [K.property];omega)
    apply (drop_eq_zero v k).mp _ K hk
    apply ih
    intro J
    rw [← contract_total e k ho]
    simp [dropCoeff,h]

lemma dual_coord (e : Fin n → Cn n) (k : Fin n)
    (ho : ∀ i j, ∑ a, conj (e i a) * e j a = delta i j)
    (v : AntiFiber n (q+1)) (J : AntiIndex n q) :
    dualInterior (e k) (expand (inFrame e v)) ∅ J.val =
      total e (dropCoeff v k) J := by
  rw [← contract_total e k ho]
  simp only [dualInterior,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [destroyBar,dropCoeff]
  split
  · rfl
  · next hj =>
    simp only [Finset.card_empty,pow_zero,one_mul,smul_eq_mul,expand,antiCoord,
      Finset.card_insert_of_notMem hj,J.property,and_self,dite_true]
    rfl

lemma dual_support (ξ : Cn n) (v : AntiFiber n (q+1)) (I J : Finset (Fin n))
    (h : ¬(I = ∅ ∧ J.card = q)) : dualInterior ξ (expand v) I J = 0 := by
  simp only [dualInterior,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [destroyBar]
  split
  · simp
  · next hj =>
    have hh : ¬(I = ∅ ∧ (insert j J).card = q+1) := by
      rw [Finset.card_insert_of_notMem hj]
      simpa using h
    simp [expand,antiCoord,hh]

theorem frameKernel : FrameKernel := by
  intro n q e k ξ hn he ho v
  have eq : dualInterior (e k) (expand (inFrame e v)) =
      ((euclideanLength ξ : ℂ)⁻¹) • dualInterior ξ (expand (inFrame e v)) := by
    unfold dualInterior
    rw [he,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [unitNormal,Complex.real_smul,mul_smul]
  have nz : (euclideanLength ξ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (length_pos hn).ne')
  rw [← smul_eq_zero_iff_right nz, ← eq, ← drop_eq_zero]
  constructor
  · intro h
    apply total_zero e ho
    intro J
    rw [← dual_coord e k ho v J,h]
    rfl
  · intro h
    funext I J
    by_cases hd : I = ∅ ∧ J.card = q
    · obtain ⟨rfl,hj⟩ := hd
      rw [dual_coord e k ho v ⟨J,hj⟩,h]
      simp [total]
    exact dual_support _ _ _ _ hd
lemma prodSmooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : Type} [NormedField R] [NormedAlgebra ℝ R]
    {ι : Type} {s : Set X} (t : Finset ι) (f : ι → X → R)
    (h : ∀ i, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun x => ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (contDiffOn_const (c := (1 : R)) (s := s) (𝕜 := ℝ) (n := ∞))
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

lemma detSmooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {s : Set X} {f : X → X →L[ℝ] X} (h : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x => (f x).det) s := by
  let b := Module.finBasis ℝ X
  change ContDiffOn ℝ ∞ (fun x => LinearMap.det (f x).toLinearMap) s
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply',LinearMap.toMatrix_apply]
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  apply prodSmooth
  intro i
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp_contDiffOn
    (h.clm_apply (contDiffOn_const (c := b i)))

lemma detNe {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {s : Set X} {f r : X → X} (ho : IsOpen s)
    (hf : DifferentiableOn ℝ f s) (hr : ∀ x ∈ s, DifferentiableAt ℝ r (f x))
    (he : Set.LeftInvOn r f s) (x) (hx : x ∈ s) : (fderiv ℝ f x).det ≠ 0 := by
  have eq : r ∘ f =ᶠ[𝓝 x] id := mem_of_superset (ho.mem_nhds hx) fun y hy => he hy
  have h := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hr _ hx) (hf.differentiableAt (ho.mem_nhds hx)), fderiv_id] at h
  have ht := congrArg (fun a : X →L[ℝ] X => LinearMap.det a.toLinearMap) h
  change LinearMap.det ((fderiv ℝ r (f x)).toLinearMap.comp (fderiv ℝ f x).toLinearMap) =
    LinearMap.det (LinearMap.id : X →ₗ[ℝ] X) at ht
  rw [LinearMap.det_comp, LinearMap.det_id] at ht
  exact right_ne_zero_of_mul_eq_one ht

lemma chartDensity (g : OpenPartialHomeomorph (Flat n) (Cn n)) (hn : 0 < n)
    (hs : ContDiffOn ℝ ∞ g g.source) (hi : ContDiffOn ℝ ∞ g.symm g.target) :
    ∃ ρ : Flat n → ℝ, ContDiffOn ℝ ∞ ρ g.source ∧ (∀ x ∈ g.source, 0 < ρ x) ∧
      ∀ U : Set (Flat n), IsOpen U → U ⊆ g.source → ∀ a : Cn n → Output n,
        (∫ z in g '' U, a z) = ∫ x in U, ρ x • a (g x) := by
  have : (volume : Measure (Flat n)).IsAddHaarMeasure := by
    change ((volume : Measure (FaceSpace n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  let l : Cn n ≃L[ℝ] Flat n := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Flat,FaceSpace,Cn,finrank_prod,finrank_pi_fintype]
    omega)
  let μ := (volume : Measure (Cn n)).map l
  have : μ.IsAddHaarMeasure := l.isAddHaarMeasure_map volume
  let c := Measure.addHaarScalarFactor μ volume
  have hc : 0 < (c : ℝ) := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  let f := l ∘ g
  have hf : ContDiffOn ℝ ∞ f g.source := l.contDiff.comp_contDiffOn hs
  have hdf := hf.differentiableOn (by simp)
  have hne (x) (hx : x ∈ g.source) : (fderiv ℝ f x).det ≠ 0 := by
    apply detNe (r := g.symm ∘ l.symm) g.open_source hdf _ _ x hx
    · intro y hy
      apply DifferentiableAt.comp
      · rw [show l.symm (f y) = g y from l.symm_apply_apply _]
        exact (hi.differentiableOn (by simp)).differentiableAt (g.open_target.mem_nhds (g.map_source hy))
      · exact l.symm.differentiableAt
    · intro y hy
      simp only [Function.comp_apply,f,l.symm_apply_apply,g.left_inv hy]
  have hd := detSmooth (hf.fderiv_of_isOpen g.open_source (m := ∞) (by simp))
  have ha : ContDiffOn ℝ ∞ (fun x => |(fderiv ℝ f x).det|) g.source := by
    simpa only [Real.sqrt_sq_eq_abs] using (hd.pow 2).sqrt (fun x hx => pow_ne_zero 2 (hne x hx))
  refine ⟨fun x => (c : ℝ) * |(fderiv ℝ f x).det|, contDiffOn_const.mul ha,
    fun x hx => mul_pos hc (abs_pos.mpr (hne x hx)),?_⟩
  intro U ho hu a
  have he : l ⁻¹' (f '' U) = g '' U := by
    rw [show f = l ∘ g from rfl,Set.image_comp,l.injective.preimage_image]
  have hmap := l.toHomeomorph.toMeasurableEquiv.measurableEmbedding.setIntegral_map
    (μ := volume) (a ∘ l.symm) (f '' U)
  change (∫ x in f '' U, (a ∘ l.symm) x ∂μ) = ∫ x in l ⁻¹' (f '' U), a (l.symm (l x)) at hmap
  simp only [he,l.symm_apply_apply] at hmap
  rw [← hmap,integral_image_eq_integral_abs_det_fderiv_smul μ ho.measurableSet
    (f' := fderiv ℝ f) (fun x hx =>
      (hdf.differentiableAt (g.open_source.mem_nhds (hu hx))).hasFDerivAt.hasFDerivWithinAt)
    (l.injective.injOn.comp (g.injOn.mono hu) (Set.mapsTo_univ _ _))]
  rw [show μ = c • volume from Measure.isAddLeftInvariant_eq_smul μ volume,
    Measure.restrict_smul,integral_smul_nnreal_measure,NNReal.smul_def,← integral_smul]
  simp only [Function.comp_apply,f,l.symm_apply_apply,mul_smul]
variable {q : ℕ}
def contractMap (j : Fin n) : Forms n →L[ℂ] Output n :=
  (interiorLinear j).toContinuousLinearMap.prod 0

def createMap (j : Fin n) : Forms n →L[ℂ] Output n :=
  (0 : Forms n →L[ℂ] Forms n).prod (wedgeLinear (dzBar j)).toContinuousLinearMap

def princ (ξ : Cn n) : Forms n →L[ℂ] Output n :=
  ∑ j, ((-conj (ξ j)) • contractMap j + ξ j • createMap j)

lemma princ_apply (ξ : Cn n) (a : Forms n) : princ ξ a = symbol ξ a := by
  have hw : leftWedge (barCovector ξ) a = ∑ j, ξ j • leftWedge (dzBar j) a := by
    change wedgeLinear (∑ j, ξ j • dzBar j) a = _
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
    rfl
  rw [symbol,hw]
  apply Prod.ext
  · simp [princ,contractMap,createMap,dualInterior,Prod.fst_sum,← Finset.sum_neg_distrib]
    rfl
  · simp [princ,contractMap,createMap,Prod.snd_sum]
    rfl

def coeffMap (q : ℕ) (J K : AntiIndex n q) : AntiFiber n q →L[ℂ] Forms n :=
  (EuclideanSpace.proj K).smulRight (basisForm ∅ J.val)
def frameMap (q : ℕ) (e : Fin n → Cn n) : AntiFiber n q →L[ℂ] Forms n :=
  ∑ J : AntiIndex n q, ∑ K : AntiIndex n q, minor e K J • coeffMap q J K

lemma frame_apply (e : Fin n → Cn n) (v : AntiFiber n q) :
    frameMap q e v = expand (inFrame e v) := by
  funext I J
  simp only [frameMap,sum_apply, Finset.sum_apply,smul_apply,Pi.smul_apply,
    coeffMap,ContinuousLinearMap.smulRight_apply,basisForm,expand,antiCoord]
  split
  · next h =>
    obtain ⟨rfl,h⟩ := h
    rw [Finset.sum_eq_single (⟨J,h⟩ : AntiIndex n q)]
    · simp [inFrame,minor,ord]
    · intro K _ hK
      have ne : J ≠ K.val := fun he => hK (Subtype.ext he.symm)
      simp [ne]
    · simp
  · next h =>
    rw [zero_apply]
    apply Finset.sum_eq_zero
    intro K _
    have hh : ¬(I = ∅ ∧ J = K.val) := fun he => h ⟨he.1,he.2.symm ▸ K.property⟩
    simp [hh]

lemma frameSmooth {U : Set (Flat n)} {e : Flat n → Fin n → Cn n}
    (q : ℕ) (he : ContDiffOn ℝ ∞ e U) : ContDiffOn ℝ ∞ (fun x => frameMap q (e x)) U := by
  apply ContDiffOn.sum
  intro J _
  apply ContDiffOn.sum
  intro K _
  suffices h : ContDiffOn ℝ ∞ (fun x => minor (e x) K J) U from h.smul contDiffOn_const
  simp only [minor,Matrix.det_apply',Matrix.of_apply]
  apply ContDiffOn.sum
  intro σ _
  refine ContDiffOn.mul (f := fun _ => _) contDiffOn_const ?_
  apply prodSmooth
  intro i
  exact contDiffOn_pi.mp (contDiffOn_pi.mp he _) _

lemma princSmooth {U : Set (Flat n)} {ξ : Flat n → Cn n} (hs : ContDiffOn ℝ ∞ ξ U) :
    ContDiffOn ℝ ∞ (fun x => princ (ξ x)) U := by
  apply ContDiffOn.sum
  intro j _
  have h := contDiffOn_pi.mp hs j
  exact ((Complex.conjCLE.contDiff.comp_contDiffOn h).neg.smul contDiffOn_const).add
    (h.smul contDiffOn_const)

def weightMap (q : ℕ) (e : Fin n → Cn n) (b : Cn n) : AntiFiber n q →L[ℂ] Output n :=
  (∑ j, b j • contractMap j).comp (frameMap q e)

lemma weightRegular {Ω : Opens (Cn n)} {φ : Cn n → ℝ} (hφ : UpToClosure 2 Ω φ) :
    ∃ b : Cn n → Cn n, ContinuousOn b (closure (Ω : Set (Cn n))) ∧ ContDiffOn ℝ 1 b Ω ∧
      ∀ x ∈ Ω, ∀ j, b x j = partialZ j (fun x => (φ x : ℂ)) x := by
  obtain ⟨D,hd,de⟩ := hφ.2.2 1 (by norm_num)
  let f := fun (v : Cn n) x => (D x (fun _ => v) : ℂ)
  have hf (v) : ContinuousOn (f v) (closure (Ω : Set (Cn n))) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Cn n) ℝ (fun _ => v)).continuous.comp_continuousOn hd
  have eq (v) : Set.EqOn (f v) (fun x => (fderiv ℝ φ x v : ℂ)) Ω := by
    intro x hx
    simp [f,de hx]
  have hs (v) : ContDiffOn ℝ 1 (f v) Ω :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hφ.2.1.fderiv_of_isOpen Ω.isOpen (m := 1) (by norm_num)).clm_apply
        (contDiffOn_const (c := v)))).congr (eq v)
  refine ⟨fun x j => (f (Pi.single j 1) x - Complex.I * f (Pi.single j Complex.I) x) / 2,
    continuousOn_pi.mpr (fun j => ((hf _).sub (continuousOn_const.mul (hf _))).div_const _),
    contDiffOn_pi.mpr (fun j => ?_),?_⟩
  · simp only [div_eq_mul_inv]
    exact ((hs _).sub (contDiffOn_const.mul (hs _))).mul contDiffOn_const
  · intro x hx j
    have d := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hφ.2.1.differentiableOn (by norm_num)).differentiableAt (Ω.isOpen.mem_nhds hx)).hasFDerivAt
    dsimp only
    rw [eq _ hx,eq _ hx]
    unfold partialZ partialX partialY
    exact congrArg₂ (fun a b : ℂ => (a - Complex.I*b)/2)
      (d.hasLineDerivAt _).lineDeriv.symm (d.hasLineDerivAt _).lineDeriv.symm


abbrev Axis (n : ℕ) := Option (Tang n)
def dir : Axis n → Flat n
  | none => (0,1)
  | some i => (Pi.single i 1,0)

def coord (i : Axis n) (x : Flat n) : ℝ :=
  match i with
  | none => x.2
  | some j => x.1 j

def principalField (q : ℕ) (h : OpenPartialHomeomorph (Cn n) (Flat n))
    (e : Flat n → Fin n → Cn n) (i : Axis n) (x : Flat n) :=
  (princ (conormal (coord i ∘ h) (h.symm x))).comp (frameMap q (e x))

lemma principalSmooth (q : ℕ) (h : OpenPartialHomeomorph (Cn n) (Flat n))
    {e : Flat n → Fin n → Cn n} (hs : ContDiffOn ℝ ∞ h h.source)
    (hi : ContDiffOn ℝ ∞ h.symm h.target) (he : ContDiffOn ℝ ∞ e h.target)
    (i : Axis n) : ContDiffOn ℝ ∞ (principalField q h e i) h.target := by
  have hc : ContDiffOn ℝ ∞ (coord i ∘ h) h.source := by
    cases i with
    | none => exact hs.snd
    | some j => exact contDiffOn_pi.mp hs.fst j
  exact smoothComp (princSmooth ((smoothConormal h.open_source hc).comp hi h.mapsTo_symm))
    (frameSmooth q he)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def correction (P : Axis n → Flat n → E →L[ℂ] F) (ρ : Flat n → ℝ) (x : Flat n) :=
  ∑ i, (fderiv ℝ (P i) x (dir i) + (fderiv ℝ ρ x (dir i) / ρ x) • P i x)

def inChart (P : Axis n → Flat n → E →L[ℂ] F) (ρ : Flat n → ℝ)
    (R : Flat n → E →L[ℂ] F) : System n E F :=
  ⟨P none,fun i => P (some i),R + correction P ρ⟩

lemma correctionSmooth {U : Set (Flat n)} (ho : IsOpen U)
    {P : Axis n → Flat n → E →L[ℂ] F} {ρ : Flat n → ℝ}
    (hs : ∀ i, ContDiffOn ℝ ∞ (P i) U) (hd : ContDiffOn ℝ ∞ ρ U) (hp : ∀ x ∈ U, 0 < ρ x) :
    ContDiffOn ℝ ∞ (correction P ρ) U := by
  apply ContDiffOn.sum
  intro i _
  have hd' := (hd.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := dir i))
  have h := ((hs i).fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := dir i))
  exact h.add ((hd'.div hd (fun x hx => (hp x hx).ne')).smul (hs i))

section ScalarTests
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {P : Axis n → Flat n → E →L[ℂ] F} {ρ : Flat n → ℝ}
  {R : Flat n → E →L[ℂ] F} {U : Set (Flat n)}
  {v : Flat n → E} {w : Flat n → F}
def scalarOp (P : Axis n → Flat n → E →L[ℂ] F) (ρ : Flat n → ℝ)
    (R : Flat n → E →L[ℂ] F) (θ : Flat n → ℂ) (x : Flat n) :=
  θ x • R x - ∑ i, (fderiv ℝ θ x (dir i) - (fderiv ℝ ρ x (dir i) / ρ x) • θ x) • P i x

def scalarResidual (P : Axis n → Flat n → E →L[ℂ] F) (ρ : Flat n → ℝ)
    (R : Flat n → E →L[ℂ] F) (v : Flat n → E) (w : Flat n → F) (θ : Flat n → ℂ)
    (x : Flat n) := θ x • w x - scalarOp P ρ R θ x (v x)

lemma res_eq (ψ : Flat n → F →L[ℂ] ℂ) (x : Flat n) :
    residual (inChart P ρ R) v w ψ x =
      ψ x (w x - (inChart P ρ R).C x (v x)) +
      ∑ i, fderiv ℝ (fun y => (ψ y).comp (P i y)) x (dir i) (v x) := by
  rw [Fintype.sum_option,← add_assoc]
  rfl

lemma test_deriv {θ : Flat n → ℂ} {a : Flat n → E →L[ℂ] F} {x : Flat n}
    (ht : DifferentiableAt ℝ θ x) (ha : DifferentiableAt ℝ a x)
    (l : F →L[ℂ] ℂ) (d : Flat n) (b : E) :
    fderiv ℝ (fun y => (θ y • l).comp (a y)) x d b =
      θ x * l (fderiv ℝ a x d b) + fderiv ℝ θ x d * l (a x b) := by
  let T := ((ContinuousLinearMap.compL ℂ E F ℂ) l).restrictScalars ℝ
  have h : (fun y => (θ y • l).comp (a y)) = fun y => θ y • (T ∘ a) y := rfl
  rw [h, fderiv_fun_smul ht (T.differentiableAt.comp x ha),
    (T.hasFDerivAt.comp x ha.hasFDerivAt).fderiv]
  rfl

lemma scalar_eq {θ : Flat n → ℂ} {x : Flat n}
    (ht : DifferentiableAt ℝ θ x) (ha : ∀ i, DifferentiableAt ℝ (P i) x)
    (l : F →L[ℂ] ℂ) :
    residual (inChart P ρ R) v w (fun y => θ y • l) x =
      l (scalarResidual P ρ R v w θ x) := by
  rw [res_eq]
  have hsm (r : ℝ) (y : F) : l (r • y) = r • l y := (l.restrictScalars ℝ).map_smul r y
  simp only [test_deriv ht (ha _),scalarResidual,scalarOp,inChart,Pi.add_apply,correction,
    smul_apply,add_apply,sub_apply,sum_apply,map_sub,map_smul,hsm,map_add,map_sum,
    smul_eq_mul,Complex.real_smul,Finset.sum_add_distrib,sub_mul,
    Finset.sum_sub_distrib]
  simp only [mul_assoc, mul_left_comm (θ x)]
  ring

def NiceTest {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (U : Set X) (f : X → Y) :=
  ContDiffOn ℝ ∞ f U ∧ HasCompactSupport f ∧ tsupport f ⊆ U

lemma niceApply {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Flat n → Y} (hf : NiceTest U f)
    (g : Y →L[ℝ] Z) : NiceTest U (fun x => g (f x)) := by
  have sub : tsupport (fun x => g (f x)) ⊆ tsupport f := by
    apply closure_mono
    exact fun x hx h => hx (by simp [h])
  exact ⟨g.contDiff.comp_contDiffOn hf.1,IsCompact.of_isClosed_subset hf.2.1
    (isClosed_tsupport _) sub,sub.trans hf.2.2⟩

lemma resSum {ι : Type} [Fintype ι] (ψ : ι → Flat n → F →L[ℂ] ℂ)
    (hs : ∀ j, ContDiffOn ℝ ∞ (ψ j) U) (hp : ∀ i, ContDiffOn ℝ ∞ (P i) U)
    (ho : IsOpen U) {x : Flat n} (hx : x ∈ U) :
    residual (inChart P ρ R) v w (fun y => ∑ j, ψ j y) x =
      ∑ j, residual (inChart P ρ R) v w (ψ j) x := by
  have eq (i : Axis n) : (fun y => (∑ j, ψ j y).comp (P i y)) =
      fun y => ∑ j, (ψ j y).comp (P i y) := by
    funext y
    ext a
    simp
  have he (i : Axis n) : fderiv ℝ (fun y => ∑ j, (ψ j y).comp (P i y)) x =
      ∑ j, fderiv ℝ (fun y => (ψ j y).comp (P i y)) x := by
    apply fderiv_fun_sum
    intro j _
    exact ((smoothComp (hs j) (hp i)).differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx)
  simp only [res_eq,eq,he,sum_apply,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Axis n)))]

variable [FiniteDimensional ℂ F]

lemma weak_iff_scalar (ho : IsOpen U) (hp : ∀ i, ContDiffOn ℝ ∞ (P i) U)
    (hint : ∀ θ : Flat n → ℂ, NiceTest U θ → IntegrableOn (scalarResidual P ρ R v w θ) U) :
    (inChart P ρ R).Weak U v w ↔
      ∀ θ : Flat n → ℂ, NiceTest U θ → (∫ x in U, scalarResidual P ρ R v w θ x) = 0 := by
  let b := Module.finBasis ℂ F
  let l := fun i => (b.coord i).toContinuousLinearMap
  have he (θ : Flat n → ℂ) (ht : NiceTest U θ) (i) :
      residual (inChart P ρ R) v w (fun x => θ x • l i) =ᵐ[volume.restrict U]
        fun x => l i (scalarResidual P ρ R v w θ x) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact scalar_eq ((ht.1.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx))
      (fun j => ((hp j).differentiableOn (by simp)).differentiableAt (ho.mem_nhds hx)) _
  constructor
  · intro hw θ ht
    apply b.repr.injective
    ext i
    have ht' : NiceTest U (fun x => θ x • l i) :=
      niceApply ht (((ContinuousLinearMap.id ℂ ℂ).smulRight (l i)).restrictScalars ℝ)
    have hz := (hw _ ht'.1 ht'.2.1 ht'.2.2).2
    change l i _ = l i 0
    rw [map_zero,← (l i).integral_comp_comm (hint θ ht), ← integral_congr_ae (he θ ht i)]
    exact hz
  · intro hw ψ hψ hk ht
    let θ := fun i x => ψ x (b i)
    have ht' (i) : NiceTest U (θ i) :=
      niceApply (f := ψ) ⟨hψ,hk,ht⟩ ((ContinuousLinearMap.apply ℂ ℂ (b i)).restrictScalars ℝ)
    let τ := fun i x => θ i x • l i
    have hs (i) : ContDiffOn ℝ ∞ (τ i) U := (ht' i).1.smul contDiffOn_const
    have eq : ψ = fun x => ∑ i, τ i x := by
      funext x
      apply ContinuousLinearMap.ext
      intro a
      calc
        ψ x a = ψ x (∑ i, b.repr a i • b i) := by rw [b.sum_repr]
        _ = _ := by
          rw [map_sum,sum_apply]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul]
          exact mul_comm _ _
    let g := fun i x => l i (scalarResidual P ρ R v w (θ i) x)
    have hg (i) : IntegrableOn (g i) U := (l i).integrable_comp (hint _ (ht' i))
    have hsum : residual (inChart P ρ R) v w ψ =ᵐ[volume.restrict U] fun x => ∑ i, g i x := by
      rw [eq]
      filter_upwards [ae_restrict_mem ho.measurableSet, ae_all_iff.mpr
        (fun i => he _ (ht' i) i)] with x hx h
      exact (resSum τ hs hp ho hx).trans (Finset.sum_congr rfl fun i _ => h i)
    refine ⟨(integrable_finsetSum _ (fun i _ => hg i)).congr hsum.symm,
      (integral_congr_ae hsum).trans ?_⟩
    rw [integral_finsetSum _ (fun i _ => hg i)]
    apply Finset.sum_eq_zero
    intro i _
    exact ((l i).integral_comp_comm (hint _ (ht' i))).trans (by rw [hw _ (ht' i),map_zero])
section Tests
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y]

lemma NiceTest.global {S : Set X} {θ : X → ℂ} (h : NiceTest S θ) (ho : IsOpen S) :
    ContDiff ℝ ∞ θ := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ S
  · exact (h.1 x hx).contDiffAt (ho.mem_nhds hx)
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@h.2.2 x) hx))

lemma liftTest {S : Set X} {T : Set Y} (g : OpenPartialHomeomorph X Y)
    (hs : S ⊆ g.source) (ht : T = g '' S) (hg : ContDiffOn ℝ ∞ g S)
    {ψ : Y → ℂ} (hψ : NiceTest T ψ)
    {d : X → ℝ} (hd : ContDiffOn ℝ ∞ d S) :
    ∃ θ : X → ℂ, NiceTest S θ ∧ ∀ x ∈ S, θ x = d x • ψ (g x) := by
  classical
  subst T
  let θ := S.indicator (fun x => d x • ψ (g x))
  have eq (x) (hx : x ∈ S) : θ x = d x • ψ (g x) := Set.indicator_of_mem hx _
  have km : tsupport ψ ⊆ g.target := hψ.2.2.trans (Set.image_subset_iff.mpr fun x hx => g.map_source (hs hx))
  have kc := IsCompact.image_of_continuousOn hψ.2.1 (g.symm.continuousOn.mono km)
  have sub : tsupport θ ⊆ g.symm '' tsupport ψ := by
    apply closure_minimal _ kc.isClosed
    intro x hx
    have h : x ∈ S := by
      by_contra he
      exact hx (Set.indicator_of_notMem he _)
    refine ⟨g x,subset_tsupport _ ?_,g.left_inv (hs h)⟩
    intro he
    exact hx (by simp [eq x h,he])
  refine ⟨θ,⟨(hd.smul (hψ.1.comp hg (Set.mapsTo_image _ _))).congr
    (fun x hx => eq x hx),kc.of_isClosed_subset (isClosed_tsupport _) sub,
    sub.trans ?_⟩,eq⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hψ.2.2 hy
  rwa [g.left_inv (hs hx)]
end Tests

omit [FiniteDimensional ℂ F] in
lemma scalarContinuous (ho : IsOpen U) {θ : Flat n → ℂ} (ht : NiceTest U θ)
    (hp : ∀ i, ContDiffOn ℝ ∞ (P i) (closure U))
    (hd : ContDiffOn ℝ ∞ ρ (closure U)) (hn : ∀ x ∈ closure U, 0 < ρ x)
    (hr : ContinuousOn R (closure U))
    (hd' : ContinuousOn (fderiv ℝ ρ) (closure U)) :
    ContinuousOn (scalarOp P ρ R θ) (closure U) := by
  have hs := ht.global ho
  have hc (i : Axis n) : ContinuousOn (fun x => fderiv ℝ θ x (dir i) -
      (fderiv ℝ ρ x (dir i) / ρ x) • θ x) (closure U) :=
    ((hs.continuous_fderiv (by simp)).continuousOn.clm_apply continuousOn_const).sub
      (((hd'.clm_apply continuousOn_const).div hd.continuousOn (fun x hx => (hn x hx).ne')).smul
        hs.continuous.continuousOn)
  exact (hs.continuous.continuousOn.smul hr).sub
    (continuousOn_finsetSum _ (fun i _ => (hc i).smul (hp i).continuousOn))


lemma weak_balance {S : Set (Flat n)} (os : IsOpen S) (ho : IsOpen U)
    (hk : IsCompact (closure U)) (hu : closure U ⊆ S)
    (hp : ∀ i, ContDiffOn ℝ ∞ (P i) S)
    (hd : ContDiffOn ℝ ∞ ρ S) (hn : ∀ x ∈ S, 0 < ρ x)
    (hr : ContinuousOn R (closure U))
    (hv : MemLp v 2 (volume.restrict U)) (hw : MemLp w 2 (volume.restrict U)) :
    (inChart P ρ R).Weak U v w ↔ ∀ θ : Flat n → ℂ, NiceTest U θ →
      (∫ x in U, θ x • w x) = ∫ x in U, scalarOp P ρ R θ x (v x) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  have a (θ : Flat n → ℂ) (ht : NiceTest U θ) :
      IntegrableOn (fun x => θ x • w x) U := by
    have hd1 : ContinuousOn (fun x => θ x • ContinuousLinearMap.id ℂ F) (closure U) :=
      (ht.global ho).continuous.continuousOn.smul continuousOn_const
    exact (applyL2 ho hk hd1 hw).integrable (by norm_num)
  have b (θ : Flat n → ℂ) (ht : NiceTest U θ) :
      IntegrableOn (fun x => scalarOp P ρ R θ x (v x)) U := by
    have hc := scalarContinuous ho ht (fun i => (hp i).mono hu) (hd.mono hu)
      (fun x hx => hn x (hu hx)) hr
      ((hd.fderiv_of_isOpen os (m := ∞) (by simp)).continuousOn.mono hu)
    exact (applyL2 ho hk hc hv).integrable (by norm_num)
  rw [weak_iff_scalar ho (fun i => (hp i).mono (subset_closure.trans hu))
    (fun θ ht => (a θ ht).sub (b θ ht))]
  refine forall_congr' fun θ => forall_congr' fun ht => ?_
  unfold scalarResidual
  rw [integral_sub (a θ ht) (b θ ht), sub_eq_zero]
end ScalarTests
variable {h : OpenPartialHomeomorph (Cn n) (Flat n)} {ψ : Cn n → ℂ}
lemma decomposeDir (u : Flat n) : u = ∑ i : Axis n, coord i u • dir i := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · funext j
    simp [dir,coord,Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
  · simp [dir,coord,Prod.snd_sum]

lemma coordSmooth (i : Axis n) : ContDiff ℝ ∞ (coord i) := by
  cases i with
  | none => exact contDiff_snd
  | some j => exact (contDiff_apply ℝ (fun _ => ℝ) j).comp contDiff_fst

lemma coordDeriv (i : Axis n) (x y : Flat n) : fderiv ℝ (coord i) x y = coord i y := by
  let a : Flat n →L[ℝ] ℝ :=
    { toFun := coord i
      map_add' := by cases i <;> intros <;> rfl
      map_smul' := by cases i <;> intros <;> rfl
      cont := (coordSmooth i).continuous }
  exact DFunLike.congr_fun (a.hasFDerivAt (x := x)).fderiv y

lemma flatChain (hs : ContDiffOn ℝ ∞ h h.source) (hi : ContDiffOn ℝ ∞ h.symm h.target)
    (hp : ContDiff ℝ ∞ ψ) {x : Flat n} (hx : x ∈ h.target) (d : Cn n) :
    lineDeriv ℝ ψ (h.symm x) d =
      ∑ i : Axis n, fderiv ℝ (ψ ∘ h.symm) x (dir i) *
        (fderiv ℝ (coord i ∘ h) (h.symm x) d : ℂ) := by
  have dh := (hs.differentiableOn (by simp)).differentiableAt (h.open_source.mem_nhds (h.map_target hx))
  have dg := (hi.differentiableOn (by simp)).differentiableAt (h.open_target.mem_nhds hx)
  have du := (hp.differentiable (by simp) _).comp x dg
  have he : ψ =ᶠ[𝓝 (h.symm x)] (ψ ∘ h.symm) ∘ h := by
    filter_upwards [h.open_source.mem_nhds (h.map_target hx)] with z hz
    simp [h.left_inv hz]
  rw [(hp.differentiable (by simp) _).lineDeriv_eq_fderiv,he.fderiv_eq,
    fderiv_comp _ (by rw [h.right_inv hx]; exact du) dh,h.right_inv hx,
    ContinuousLinearMap.comp_apply,decomposeDir (fderiv ℝ h (h.symm x) d),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_comp _ ((coordSmooth i).differentiable (by simp) _) dh,
    ContinuousLinearMap.comp_apply,coordDeriv,map_smul,Complex.real_smul,mul_comm]

lemma realLine {r : Cn n → ℝ} {z : Cn n} (hr : DifferentiableAt ℝ r z) (d : Cn n) :
    lineDeriv ℝ (fun z => (r z : ℂ)) z d = (fderiv ℝ r z d : ℂ) :=
  ((Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt).hasLineDerivAt d).lineDeriv

def chartXi (h : OpenPartialHomeomorph (Cn n) (Flat n)) (i : Axis n) (x : Flat n) :=
  conormal (coord i ∘ h) (h.symm x)

lemma chainZ (hs : ContDiffOn ℝ ∞ h h.source) (hi : ContDiffOn ℝ ∞ h.symm h.target)
    (hp : ContDiff ℝ ∞ ψ) {x : Flat n} (hx : x ∈ h.target) (j : Fin n) :
    partialZ j ψ (h.symm x) =
      ∑ i, fderiv ℝ (ψ ∘ h.symm) x (dir i) * conj (chartXi h i x j) ∧
    partialZBar j ψ (h.symm x) =
      ∑ i, fderiv ℝ (ψ ∘ h.symm) x (dir i) * chartXi h i x j := by
  have h2 : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1 + 1 by norm_num,map_add,map_one]
  have hd (i : Axis n) := ((coordSmooth i).differentiable (by simp) _).comp (h.symm x)
    ((hs.differentiableOn (by simp)).differentiableAt (h.open_source.mem_nhds (h.map_target hx)))
  constructor <;>
    simp only [partialZ,partialZBar,partialX,partialY,flatChain hs hi hp hx,
      Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.sum_div] <;>
    refine Finset.sum_congr rfl fun i _ => ?_ <;>
    simp only [chartXi,conormal,partialZBar,partialX,partialY,realLine (hd i)] <;> (try simp [h2]) <;> ring

def interiorTerm (ψ : Cn n → ℂ) (φ : Cn n → ℝ) (z : Cn n) (u : Forms n) : Output n :=
  ((∑ j, (partialZ j ψ z + ψ z * partialZ j (fun x => (φ x : ℂ)) z) • signedZBar j u),
   -(∑ j, partialZBar j ψ z • leftWedge (dzBar j) u))

lemma principalSum (ξ : Axis n → Cn n) (d : Axis n → ℂ)
    (b : Cn n) (a : Forms n) (t : ℂ) :
    t • ((∑ j, b j • contractMap j) a) - ∑ i, d i • princ (ξ i) a =
    ((∑ j, ((∑ i, d i * conj (ξ i j)) + t * b j) • signedZBar j a),
      -(∑ j, (∑ i, d i * ξ i j) • leftWedge (dzBar j) a)) := by
  have eq (i) : princ (ξ i) a =
      (∑ j, -conj (ξ i j) • signedZBar j a, ∑ j, ξ i j • leftWedge (dzBar j) a) := by
    apply Prod.ext
    · simp [princ,Prod.fst_sum,contractMap,createMap]
      rfl
    · simp [princ,Prod.snd_sum,contractMap,createMap]
      rfl
  have eb : (∑ j, b j • contractMap j) a = (∑ j, b j • signedZBar j a,0) := by
    apply Prod.ext
    · simp [contractMap,Prod.fst_sum]
      rfl
    · simp [contractMap,Prod.snd_sum]
  rw [eb]
  simp only [eq,neg_smul,Finset.sum_neg_distrib,Prod.smul_mk,smul_zero,
    smul_neg,Finset.smul_sum,← mul_smul,add_smul,Finset.sum_smul]
  apply Prod.ext
  · simp only [Prod.fst_sub,Prod.fst_sum,Finset.sum_neg_distrib,sub_neg_eq_add,
      Finset.sum_add_distrib]
    rw [add_comm,Finset.sum_comm]
  · simp only [Prod.snd_sub,Prod.snd_sum,zero_sub]
    rw [Finset.sum_comm]

lemma chartTerm {q : ℕ} (hs : ContDiffOn ℝ ∞ h h.source) (hi : ContDiffOn ℝ ∞ h.symm h.target)
    (hp : ContDiff ℝ ∞ ψ) {x : Flat n} (hx : x ∈ h.target)
    (e : Flat n → Fin n → Cn n) (v : AntiFiber n q)
    (φ : Cn n → ℝ) (b : Cn n) (hb : ∀ j, b j = partialZ j (fun y => (φ y : ℂ)) (h.symm x)) :
    ψ (h.symm x) • weightMap q (e x) b v -
      ∑ i, fderiv ℝ (ψ ∘ h.symm) x (dir i) • principalField q h e i x v =
    interiorTerm ψ φ (h.symm x) (expand (inFrame (e x) v)) := by
  simp only [weightMap,principalField,ContinuousLinearMap.comp_apply,frame_apply]
  rw [principalSum (fun i => conormal (coord i ∘ h) (h.symm x)) (fun i => fderiv ℝ (ψ ∘ h.symm) x (dir i))]
  simp only [interiorTerm, hb, fun j => (chainZ hs hi hp hx j).1, fun j => (chainZ hs hi hp hx j).2,chartXi]

lemma correctedDeriv {θ τ : Flat n → ℂ} {ρ : Flat n → ℝ} {x : Flat n}
    (hd : DifferentiableAt ℝ ρ x) (ht : DifferentiableAt ℝ τ x)
    (hp : 0 < ρ x) (he : θ =ᶠ[𝓝 x] (fun y => ρ y • τ y)) (d : Flat n) :
    fderiv ℝ θ x d - (fderiv ℝ ρ x d / ρ x) • θ x = ρ x • fderiv ℝ τ x d := by
  rw [he.fderiv_eq,fderiv_fun_smul hd ht,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    he.eq_of_nhds,smul_smul,div_mul_cancel₀ _ hp.ne',add_sub_cancel_right]

variable {q : ℕ} {e : Flat n → Fin n → Cn n} {φ : Cn n → ℝ}
    {b : Cn n → Cn n} {ρ : Flat n → ℝ} {U : Set (Flat n)}

def localWeight (q : ℕ) (h : OpenPartialHomeomorph (Cn n) (Flat n))
    (e : Flat n → Fin n → Cn n) (b : Cn n → Cn n) (x : Flat n) :=
  weightMap q (e x) (b (h.symm x))

lemma scalarTerm (hs : ContDiffOn ℝ ∞ h h.source) (hi : ContDiffOn ℝ ∞ h.symm h.target)
    (hp : ContDiff ℝ ∞ ψ) {x : Flat n} (hx : x ∈ h.target)
    (hd : ContDiffOn ℝ ∞ ρ h.target) (hn : 0 < ρ x)
    (hb : ∀ j, b (h.symm x) j = partialZ j (fun y => (φ y : ℂ)) (h.symm x))
    {θ : Flat n → ℂ} (he : θ =ᶠ[𝓝 x] fun y => ρ y • ψ (h.symm y)) (v : AntiFiber n q) :
    scalarOp (principalField q h e) ρ (localWeight q h e b) θ x v =
      ρ x • interiorTerm ψ φ (h.symm x) (expand (inFrame (e x) v)) := by
  have dt := (hp.comp_contDiffOn hi).differentiableOn (by simp)
  have eq := correctedDeriv (τ := ψ ∘ h.symm)
    ((hd.differentiableOn (by simp)).differentiableAt (h.open_target.mem_nhds hx))
    (dt.differentiableAt (h.open_target.mem_nhds hx)) hn he
  rw [← chartTerm hs hi hp hx _ _ _ _ hb]
  simp only [scalarOp,localWeight,sub_apply,smul_apply,sum_apply,eq]
  simp only [he.eq_of_nhds,
    smul_sub,Finset.smul_sum,smul_assoc]

def densityOn (h : OpenPartialHomeomorph (Cn n) (Flat n)) (ρ : Flat n → ℝ)
    (U : Set (Flat n)) : Prop :=
  ∀ a : Cn n → Output n, (∫ z in h.symm '' U, a z) = ∫ x in U, ρ x • a (h.symm x)

def originalBalance (h : OpenPartialHomeomorph (Cn n) (Flat n)) (e : Flat n → Fin n → Cn n)
    (φ : Cn n → ℝ) (U : Set (Flat n)) (v : Flat n → AntiFiber n q)
    (w : Cn n → Output n) (ψ : Cn n → ℂ) :=
  (∫ z in h.symm '' U, ψ z • w z) =
    ∫ z in h.symm '' U, interiorTerm ψ φ z (expand (inFrame (e (h z)) (v (h z))))

def pulledBalance (h : OpenPartialHomeomorph (Cn n) (Flat n)) (e : Flat n → Fin n → Cn n)
    (ρ : Flat n → ℝ) (b : Cn n → Cn n) (U : Set (Flat n)) (v : Flat n → AntiFiber n q)
    (w : Cn n → Output n) (θ : Flat n → ℂ) :=
  (∫ x in U, θ x • (w ∘ h.symm) x) =
    ∫ x in U, scalarOp (principalField q h e) ρ (localWeight q h e b) θ x (v x)

lemma balance_iff (hs : ContDiffOn ℝ ∞ h h.source) (hi : ContDiffOn ℝ ∞ h.symm h.target)
    (hd : ContDiffOn ℝ ∞ ρ h.target) (hn : ∀ x ∈ h.target, 0 < ρ x)
    (ho : IsOpen U) (hu : U ⊆ h.target) (hdens : densityOn h ρ U)
    (hb : ∀ z ∈ h.symm '' U, ∀ j, b z j = partialZ j (fun y => (φ y : ℂ)) z)
    (hp : ContDiff ℝ ∞ ψ) {θ : Flat n → ℂ} (he : ∀ x ∈ U, θ x = ρ x • ψ (h.symm x))
    (v : Flat n → AntiFiber n q) (w : Cn n → Output n) :
    originalBalance h e φ U v w ψ ↔ pulledBalance h e ρ b U v w θ := by
  unfold originalBalance pulledBalance
  rw [hdens,hdens]
  apply iff_of_eq
  apply congrArg₂ Eq
  · apply setIntegral_congr_fun ho.measurableSet
    intro x hx
    dsimp only
    rw [he x hx,smul_assoc]
    rfl
  · apply setIntegral_congr_fun ho.measurableSet
    intro x hx
    simp only [h.right_inv (hu hx)]
    exact (scalarTerm hs hi hp (hu hx) hd (hn x (hu hx)) (hb _ ⟨x,hx,rfl⟩)
      (θ := θ) (mem_of_superset (ho.mem_nhds hx) fun y hy => he y hy) _).symm

lemma interior_iff_balance (hs : ContDiffOn ℝ ∞ h h.source) (hi : ContDiffOn ℝ ∞ h.symm h.target)
    (hd : ContDiffOn ℝ ∞ ρ h.target) (hn : ∀ x ∈ h.target, 0 < ρ x)
    (ho : IsOpen U) (hu : U ⊆ h.target) (hdens : densityOn h ρ U)
    (hb : ∀ z ∈ h.symm '' U, ∀ j, b z j = partialZ j (fun y => (φ y : ℂ)) z)
    (v : Flat n → AntiFiber n (q+1)) (w : Cn n → Output n) :
    Interior (h.symm '' U) φ (fun z => inFrame (e (h z)) (v (h z))) w ↔
      ∀ θ : Flat n → ℂ, NiceTest U θ → pulledBalance h e ρ b U v w θ := by
  let S := h.symm '' U
  have sub : S ⊆ h.source := Set.image_subset_iff.mpr fun x hx => h.map_target (hu hx)
  have os : IsOpen S := h.symm.isOpen_image_of_subset_source ho hu
  have eq : U = h '' S := by
    ext x
    constructor
    · exact fun hx => ⟨h.symm x,⟨x,hx,rfl⟩,h.right_inv (hu hx)⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      rwa [h.right_inv (hu hz)]
  constructor
  · intro hw θ ht
    have hr : ContDiffOn ℝ ∞ (fun z => (ρ (h z))⁻¹) S :=
      (hd.comp (hs.mono sub) (fun x hx => h.map_source (sub hx))).inv
        (fun x hx => (hn _ (h.map_source (sub hx))).ne')
    obtain ⟨ψ,hp,he⟩ := liftTest h sub eq (hs.mono sub) ht hr
    have he' (x) (hx : x ∈ U) : θ x = ρ x • ψ (h.symm x) := by
      rw [he _ ⟨x,hx,rfl⟩,h.right_inv (hu hx),smul_inv_smul₀ (hn x (hu hx)).ne']
    exact (balance_iff hs hi hd hn ho hu hdens hb (hp.global os) he' v w).mp
      (hw ψ (hp.global os) hp.2.1 hp.2.2)
  · intro hw ψ hp hk ht
    obtain ⟨θ,hθ,he⟩ := liftTest h.symm hu rfl (hi.mono hu)
      (ψ := ψ) ⟨hp.contDiffOn,hk,ht⟩ (hd.mono hu)
    exact (balance_iff hs hi hd hn ho hu hdens hb hp he v w).mpr (hw θ hθ)

lemma weightOnChart (q : ℕ) (hi : ContDiffOn ℝ ∞ h.symm h.target)
    (he : ContDiffOn ℝ ∞ e h.target)
    {Ω : Opens (Cn n)} (hb : ContinuousOn b (closure (Ω : Set (Cn n)))) (hd : ContDiffOn ℝ 1 b Ω)
    (hu : closure U ⊆ h.target) (hm : h.symm '' U ⊆ Ω) :
    ContinuousOn (localWeight q h e b) (closure U) ∧ ContDiffOn ℝ 1 (localWeight q h e b) U := by
  have maps : Set.MapsTo h.symm (closure U) (closure (Ω : Set (Cn n))) := by
    have sub : Set.MapsTo h.symm U (Ω : Set (Cn n)) := Set.image_subset_iff.mp hm
    exact sub.closure_of_continuousOn (hi.continuousOn.mono hu)
  let a := fun x => ∑ j, b (h.symm x) j • contractMap j
  have ca : ContinuousOn a (closure U) := by
    apply continuousOn_finsetSum
    intro j _
    exact (continuousOn_pi.mp (hb.comp (hi.continuousOn.mono hu) maps) j).smul continuousOn_const
  have da : ContDiffOn ℝ 1 a U := by
    apply ContDiffOn.sum
    intro j _
    have h1 := hd.comp ((hi.mono (subset_closure.trans hu)).of_le (by simp))
      (Set.image_subset_iff.mp hm)
    exact (contDiffOn_pi.mp h1 j).smul contDiffOn_const
  have hf := frameSmooth q he
  have hc : ContDiff ℂ 1 (fun p : (Forms n →L[ℂ] Output n) × (AntiFiber n q →L[ℂ] Forms n) =>
      p.1.comp p.2) := isBoundedBilinearMap_comp.contDiff
  exact ⟨hc.continuous.comp_continuousOn (ca.prodMk (hf.continuousOn.mono hu)),
    (hc.restrict_scalars ℝ).comp₂_contDiffOn da
      ((hf.mono (subset_closure.trans hu)).of_le (by simp))⟩

theorem chartTransport : ChartTransport := by
  intro n q Ω φ hq _ hφ h e hs hi he es _
  have hn : 0 < n := by omega
  obtain ⟨ρ,hd,hpos,hint⟩ := chartDensity h.symm hn hi hs
  obtain ⟨b,hc,hb,heq⟩ := weightRegular hφ
  let P := principalField (q+1) h e
  let R := localWeight (q+1) h e b
  have hp : ∀ i, ContDiffOn ℝ ∞ (P i) h.target := principalSmooth _ h hs hi es
  refine ⟨inChart P ρ R,hp none,fun i => hp (some i),?_,?_⟩
  · intro x _ v
    change (princ (conormal (coord none ∘ h) (h.symm x))) (frameMap (q+1) (e x) v) = _
    rw [princ_apply,frame_apply]
    rfl
  intro V op hk ht
  let U := V ∩ {x | x.2 < 0}
  have ou : IsOpen U := op.inter (isOpen_lt continuous_snd continuous_const)
  have cu : closure U ⊆ closure V := closure_mono Set.inter_subset_left
  have ku := hk.of_isClosed_subset isClosed_closure cu
  have su := cu.trans ht
  have hu : U ⊆ h.target := subset_closure.trans su
  have iu : h.symm '' U ⊆ (Ω : Set (Cn n)) := by
    rintro _ ⟨x,hx,rfl⟩
    apply (he _ (h.map_target (hu hx))).mpr
    rw [h.right_inv (hu hx)]
    exact hx.2
  obtain ⟨cr,dr⟩ := weightOnChart (q+1) hi es hc hb su iu
  have co := correctionSmooth h.open_target hp hd hpos
  refine ⟨cr.add (co.continuousOn.mono su),dr.add ((co.mono hu).of_le (by simp)),?_⟩
  intro v w hv hw
  obtain ⟨_,_,cmp⟩ := comparableChart h.symm ou ku su hi hs
    (hφ.1.mono (closure_mono iu)) hn (Output n)
  have hw' := (cmp w).1.mp hw
  exact (interior_iff_balance hs hi hd hpos ou hu (hint U ou hu)
    (fun z hz => heq z (iu hz)) v w).trans
    (weak_balance h.open_target ou ku su hp hd hpos cr hv hw').symm

theorem charts : Expected.charts := assembleCharts frameKernel chartTransport

end FourVolumes.AN05.NormalSymbol
