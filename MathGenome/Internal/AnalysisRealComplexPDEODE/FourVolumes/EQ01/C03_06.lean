import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HeatMax
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ01.C03_06
open Spec

variable {a b T κ : ℝ} {w p q : Field}

private def Heat (a b T κ : ℝ) (w p q : Field) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
    HasDerivAt (fun s => w s x) (κ * q t x) t ∧
    HasDerivAt (w t) (p t x) x ∧ HasDerivAt (p t) (q t x) x

private abbrev E := EuclideanSpace ℝ (Fin 1)
private abbrev L : E →L[ℝ] ℝ := EuclideanSpace.proj 0
private def e : E ≃ₜ ℝ where
  toFun := L
  invFun r := r • P201Specs.coordinate 1 0
  left_inv x := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp [L, EuclideanSpace.coe_proj, P201Specs.coordinate, P102.U4.coordinateVector]
  right_inv r := by
    simp [L, EuclideanSpace.coe_proj, P201Specs.coordinate, P102.U4.coordinateVector]
  continuous_toFun := L.continuous
  continuous_invFun := continuous_id.smul continuous_const

private lemma coord {g : ℝ → ℝ} {x : E} {r : ℝ} (h : HasDerivAt g r (L x)) :
    fderiv ℝ (g ∘ L) x (P201Specs.coordinate 1 0) = r := by
  rw [(h.comp_hasFDerivAt x L.hasFDerivAt).fderiv]
  simp [L, EuclideanSpace.coe_proj, P201Specs.coordinate, P102.U4.coordinateVector]

private lemma upper (hab : a < b) (hk : 0 < κ)
    (hc : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Icc a b))
    (h : Heat a b T κ w p q) {M : ℝ}
    (h0 : ∀ x ∈ Icc a b, w 0 x ≤ M)
    (hl : ∀ t ∈ Icc 0 T, w t a ≤ M ∧ w t b ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Icc a b) : w t x ≤ M := by
  let Ω : P201.Domain 1 := ⟨e ⁻¹' Ioo a b, isOpen_Ioo.preimage e.continuous⟩
  have cl : closure (Ω : Set E) = e ⁻¹' Icc a b := by
    rw [← closure_Ioo hab.ne, e.preimage_closure]; rfl
  have hb : Bornology.IsBounded (Ω : Set E) := by
    apply Bornology.IsBounded.subset _ (subset_closure (s := (Ω : Set E)))
    rw [cl]
    exact (e.isCompact_preimage.mpr isCompact_Icc).isBounded
  have he : L (e.symm x) = x := e.apply_symm_apply _
  rw [← he]
  refine HeatMax.maximumPrinciple Ω T κ M (fun s => w s ∘ L) hb hk ?_ ?_ ?_ ?_ t ht
    (e.symm x) (by rw [cl]; exact show L (e.symm x) ∈ Icc a b by rwa [he])
  · rw [cl]
    exact hc.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)).continuousOn
      (fun _ hy => ⟨hy.1,hy.2⟩)
  · intro s hs y hy
    obtain ⟨dt,dx,dxx⟩ := h s hs (L y) hy
    let g := fun z => fderiv ℝ (w s ∘ L) z (P201Specs.coordinate 1 0)
    have eg : g =ᶠ[𝓝 y] p s ∘ L := by
      filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
      exact coord (h s hs (L z) hz).2.1
    have dg := (dxx.comp_hasFDerivAt y L.hasFDerivAt).congr_of_eventuallyEq eg
    refine ⟨dt.differentiableAt, (dx.comp_hasFDerivAt y L.hasFDerivAt).differentiableAt, ?_, ?_⟩
    · intro i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simpa only [P102.U4.multiPartial, Multiset.sort_singleton, P102.U4.partialWord] using
        dg.differentiableAt
    · change deriv (fun r => w r (L y)) s ≤ κ * ∑ i : Fin 1,
        P102.U4.multiPartial (w s ∘ L) {i,i} y
      rw [dt.deriv, Finset.univ_unique, Finset.sum_singleton]
      have es : Multiset.sort ({0,0} : Multiset (Fin 1)) (· ≤ ·) = [0,0] := by
        change Multiset.sort (0 ::ₘ ({0} : Multiset (Fin 1))) (· ≤ ·) = _
        rw [Multiset.sort_cons, Multiset.sort_singleton]
        simp
      change _ ≤ κ * P102.U4.multiPartial (w s ∘ L) {0,0} y
      rw [P102.U4.multiPartial, es]
      change _ ≤ κ * fderiv ℝ g y (P201Specs.coordinate 1 0)
      rw [eg.fderiv_eq, coord dxx]
  · rw [cl]
    exact fun y hy => h0 _ hy
  · intro s hs y hy
    change y ∈ frontier (e ⁻¹' Ioo a b) at hy
    rw [← e.preimage_frontier, frontier_Ioo hab] at hy
    change L y = a ∨ L y = b at hy
    change w s (L y) ≤ M
    rcases hy with ha|hb'
    · rw [ha]; exact (hl s hs).1
    · rw [hb']; exact (hl s hs).2

private lemma slice {c d t : ℝ}
    (hc : ContinuousOn (Function.uncurry w) (Icc c d ×ˢ Icc a b))
    (ht : t ∈ Icc c d) : ContinuousOn (w t) (Icc a b) :=
  hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)

private lemma intOpen {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn g (Ioo a b) :=
  hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma energy (hab : a < b) (hk : 0 < κ)
    (hc : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Icc a b))
    (h : Heat a b T κ w p q)
    (hl : ∀ t ∈ Icc 0 T, w t a = 0 ∧ w t b = 0)
    (ext : Extends a b T w) :
    AntitoneOn (fun t => ∫ x in Ioo a b, w t x ^ 2) (Icc 0 T) := by
  let F : Field := fun t x => w t x ^ 2
  have cf : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc a b) := hc.pow 2
  have ae : ∀ᵐ x ∂volume.restrict (Ioo a b), x ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have ci : ContinuousOn (fun t => ∫ x in Ioo a b, F t x) (Icc 0 T) := by
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cf
    apply continuousOn_of_dominated (bound := fun _ => B)
    · exact fun t ht => (intOpen (slice cf ht)).aestronglyMeasurable
    · exact fun t ht => ae.mono fun x hx => hB (t,x) ⟨ht,Ioo_subset_Icc_self hx⟩
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · exact ae.mono fun x hx => cf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht,Ioo_subset_Icc_self hx⟩)
  have step (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ r ≤ (0 : ℝ), HasDerivAt (fun s => ∫ x in Ioo a b, F s x) r t := by
    obtain ⟨c,hc0,hct⟩ := exists_between ht.1
    obtain ⟨d,htd,hdT⟩ := exists_between ht.2
    obtain ⟨P,Q,cP,cQ,hPQ⟩ := ext c d hc0 (hct.trans htd) hdT
    have sub : Icc c d ⊆ Ioo 0 T := fun _ hs => ⟨hc0.trans_le hs.1, hs.2.trans_lt hdT⟩
    have mem : t ∈ Icc c d := ⟨hct.le,htd.le⟩
    have wt := slice hc (Ioo_subset_Icc_self ht)
    have pt := slice cP mem
    have qt := slice cQ mem
    let G : Field := fun s x => 2 * w s x * (κ * Q s x)
    have cg : ContinuousOn (Function.uncurry G) (Icc c d ×ˢ Icc a b) :=
      (continuousOn_const.mul (hc.mono (prod_mono (sub.trans Ioo_subset_Icc_self) Subset.rfl))).mul
        (continuousOn_const.mul cQ)
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cg
    have der : HasDerivAt (fun s => ∫ x in Ioo a b, F s x) (∫ x in Ioo a b, G t x) t := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
        (bound := fun _ => B) (μ := volume.restrict (Ioo a b)) (Icc_mem_nhds hct htd)
        ?_ (intOpen (slice cf (Ioo_subset_Icc_self ht)))
        (intOpen (slice cg mem)).aestronglyMeasurable ?_ (integrableOn_const (by simp [Real.volume_Ioo])) ?_).2
      · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact (intOpen (slice cf (Ioo_subset_Icc_self hs))).aestronglyMeasurable
      · exact ae.mono fun x hx s hs => hB (s,x) ⟨hs,Ioo_subset_Icc_self hx⟩
      · filter_upwards [ae] with x hx
        intro s hs
        have eq : Q s x = q s x := by
          rw [(hPQ s hs x hx).2]
          apply HasDerivAt.deriv
          exact (h s (sub hs) x hx).2.2.congr_of_eventuallyEq
            ((isOpen_Ioo.eventually_mem hx).mono fun y hy => (h s (sub hs) y hy).2.1.deriv)
        simpa [F,G,eq] using! (h s (sub hs) x hx).1.pow 2
    refine ⟨_,?_,der⟩
    let H := fun x => 2 * κ * (P t x * P t x + w t x * Q t x)
    have ch : ContinuousOn H (Icc a b) :=
      continuousOn_const.mul ((pt.mul pt).add (wt.mul qt))
    have dh (x : ℝ) (hx : x ∈ Ioo a b) :
        HasDerivAt (fun y => 2 * κ * (w t y * P t y)) (H x) x := by
      have dx : HasDerivAt (w t) (P t x) x := by
        rw [(hPQ t mem x hx).1]
        exact (h t ht x hx).2.1.differentiableAt.hasDerivAt
      have dp : HasDerivAt (P t) (Q t x) x := by
        rw [(hPQ t mem x hx).2]
        apply HasDerivAt.congr_of_eventuallyEq _ ((isOpen_Ioo.eventually_mem hx).mono
          fun y hy => (hPQ t mem y hy).1)
        apply DifferentiableAt.hasDerivAt
        exact (h t ht x hx).2.2.differentiableAt.congr_of_eventuallyEq
          ((isOpen_Ioo.eventually_mem hx).mono fun y hy => (h t ht y hy).2.1.deriv)
      exact (dx.mul dp).const_mul _
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (continuousOn_const.mul (wt.mul pt)) dh
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab.le]; exact ch))
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at ft
    simp only [Pi.mul_apply,
      (hl t (Ioo_subset_Icc_self ht)).1, (hl t (Ioo_subset_Icc_self ht)).2] at ft
    apply le_trans (integral_mono (intOpen (slice cg mem)) (intOpen ch) ?_)
    · simpa using ft.le
    · intro x
      dsimp [G,H]
      nlinarith [mul_nonneg hk.le (sq_nonneg (P t x))]
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ci
  · rw [interior_Icc]
    exact fun t ht => (step t ht).choose_spec.2.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨r,hr,dr⟩ := step t ht
    rw [dr.deriv]
    exact hr

theorem contractions : Spec.contractions := by
  intro a b T κ f u v hab hk hu hv hb w hc
  let p : Field := fun t => deriv (u t) - deriv (v t)
  let q : Field := fun t => deriv (deriv (u t)) - deriv (deriv (v t))
  have h : Heat a b T κ w p q := by
    intro t ht x hx
    obtain ⟨ut,ux,uxx,ue⟩ := hu t ht x hx
    obtain ⟨vt,vx,vxx,ve⟩ := hv t ht x hx
    refine ⟨?_,ux.hasDerivAt.sub vx.hasDerivAt,uxx.hasDerivAt.sub vxx.hasDerivAt⟩
    have eq : κ * q t x = deriv (fun s => u s x) t - deriv (fun s => v s x) t := by
      dsimp [q]
      linarith
    rw [eq]
    exact ut.hasDerivAt.sub vt.hasDerivAt
  have hl : ∀ t ∈ Icc 0 T, w t a = 0 ∧ w t b = 0 := fun t ht =>
    ⟨sub_eq_zero.mpr (hb t ht).1,sub_eq_zero.mpr (hb t ht).2⟩
  constructor
  · intro t ht
    have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
    have h0 (x : ℝ) (hx : x ∈ Icc a b) : |w 0 x| ≤ supNorm a b (w 0) := by
      have bd : BddAbove (Set.range (fun y : Icc a b => |w 0 y|)) := by
        obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (slice hc ht0)
        exact ⟨B,by rintro _ ⟨y,rfl⟩; exact (Real.norm_eq_abs _).ge.trans (hB y y.property)⟩
      exact le_ciSup bd (⟨x,hx⟩ : Icc a b)
    have nn := (abs_nonneg _).trans (h0 a (left_mem_Icc.mpr hab.le))
    have hn : Heat a b T κ (-w) (-p) (-q) := by
      intro s hs y hy
      obtain ⟨dt,dx,dxx⟩ := h s hs y hy
      refine ⟨?_,dx.neg,dxx.neg⟩
      change HasDerivAt _ (κ * -q s y) s
      rw [mul_neg]
      exact dt.neg
    letI : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hab.le⟩⟩
    apply ciSup_le
    intro x
    apply abs_le.mpr
    constructor
    · apply neg_le.mp
      exact upper hab hk (w := -w) hc.neg hn
        (fun y hy => (neg_le_abs _).trans (h0 y hy))
        (fun s hs => by simp [Pi.neg_apply,(hl s hs).1,(hl s hs).2,nn]) t ht x x.property
    · exact upper hab hk hc h (fun y hy => (le_abs_self _).trans (h0 y hy))
        (fun s hs => by simp [(hl s hs).1,(hl s hs).2,nn]) t ht x x.property
  · intro ext t ht
    exact Real.sqrt_le_sqrt (energy hab hk hc h hl ext ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1)

end FourVolumes.EQ01.C03_06
