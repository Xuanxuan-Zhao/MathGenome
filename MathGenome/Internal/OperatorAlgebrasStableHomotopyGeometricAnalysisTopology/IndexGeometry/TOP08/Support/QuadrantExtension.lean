import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.QuadrantExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open scoped Topology ContDiff
open Set Filter
open IndexGeometry.GEO12.Support.AtlasComparison.Seeley (coeff coeff_next coeff_summable total)
namespace IndexGeometry.TOP08.Whitney
namespace Corner
abbrev E := ℝ × ℝ
abbrev Op := E →L[ℝ] E
abbrev right (s : Set ℝ) := Ici (0:ℝ) ×ˢ s
abbrev left (s : Set ℝ) := Iic (0:ℝ) ×ˢ s
abbrev strip (s : Set ℝ) := (univ : Set ℝ) ×ˢ s

structure Good (s : Set ℝ) : Prop where
  closed : IsClosed s
  conv : Convex ℝ s
  thick : (interior s).Nonempty

variable {s : Set ℝ} (h : Good s)
include h in
lemma uniqueRight : UniqueDiffOn ℝ (right s) := by
  apply uniqueDiffOn_convex ((convex_Ici (0:ℝ)).prod h.conv)
  rw [interior_prod_eq, interior_Ici]
  exact nonempty_Ioi.prod h.thick

include h in
lemma uniqueStrip : UniqueDiffOn ℝ (strip s) := by
  apply uniqueDiffOn_convex ((convex_univ : Convex ℝ (univ : Set ℝ)).prod h.conv)
  rw [interior_prod_eq, interior_univ]
  exact univ_nonempty.prod h.thick

include h in
lemma thickLeft : closure (interior (left s)) = left s := by
  have hi : (interior (left s)).Nonempty := by
    rw [interior_prod_eq, interior_Iic]
    exact nonempty_Iio.prod h.thick
  exact (((convex_Iic (0:ℝ)).prod h.conv).closure_interior_eq_closure_of_nonempty_interior
    hi).trans (isClosed_Iic.prod h.closed).closure_eq

lemma cover (s : Set ℝ) : right s ∪ left s = strip s := by
  rw [← union_prod, Ici_union_Iic]

def N : Op := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
def T : Op := ContinuousLinearMap.id ℝ E - N
def R (j : ℕ) : Op := T + (-(8:ℝ)^j) • N

lemma reflect_apply (j : ℕ) (x : E) : R j x = (-(8:ℝ)^j * x.1, x.2) := by
  ext <;> simp [R,T,N]

lemma into (j : ℕ) : MapsTo (R j) (left s) (right s) := by
  intro x hx
  rw [reflect_apply]
  exact ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (show (0:ℝ) ≤ 8^j by positivity)) hx.1, hx.2⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F}

structure Data (s : Set ℝ) (f : E → F) : Prop where
  good : Good s
  compact : HasCompactSupport f
  smooth : ContDiffOn ℝ ∞ f (right s)

def partialMap (s : Set ℝ) (f : E → F) (P : Op) (x : E) :=
  (fderivWithin ℝ f (right s) x).comp P

omit [FiniteDimensional ℝ F] in
lemma Data.partialMap_data (d : Data s f) (P : Op) : Data s (partialMap s f P) := by
  have hu := uniqueRight d.good
  refine ⟨d.good, ?_, ((contDiffOn_infty_iff_fderivWithin hu).mp d.smooth).2.clm_comp
    contDiffOn_const⟩
  apply HasCompactSupport.of_support_subset_isCompact d.compact
  intro x hx
  by_contra ht
  have hz : fderivWithin ℝ f (right s) x = 0 := by
    by_cases hx' : x ∈ right s
    · exact (HasFDerivWithinAt.of_notMem_tsupport ℝ ht).fderivWithin (hu x hx')
    · exact fderivWithin_zero_of_notMem_closure
        (by rwa [(isClosed_Ici.prod d.good.closed).closure_eq])
  exact hx (by simp [partialMap, hz])

def sum (k : ℕ) (f : E → F) (x : E) := ∑' j, coeff k j • f (R j x)
def ext (k : ℕ) (f : E → F) (x : E) := if 0 ≤ x.1 then f x else sum k f x

omit [FiniteDimensional ℝ F] in
lemma onRight (s : Set ℝ) (k : ℕ) (f : E → F) : EqOn (ext k f) f (right s) :=
  fun _ hx => ite_eq_left hx.1

omit [FiniteDimensional ℝ F] in
lemma onLeft (s : Set ℝ) (k : ℕ) (f : E → F) : EqOn (ext k f) (sum k f) (left s) := by
  intro x hx
  unfold ext
  split
  · next he =>
      have hz := le_antisymm (show x.1 ≤ 0 from hx.1) he
      have hr (j : ℕ) : R j x = x := by ext <;> simp [reflect_apply, hz]
      simp only [sum, hr, (coeff_summable k).tsum_smul_const, total, one_smul]
  · rfl

omit [FiniteDimensional ℝ F] in
lemma Data.bound (d : Data s f) (k : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ j x, x ∈ left s → ‖coeff k j • f (R j x)‖ ≤ u j := by
  obtain ⟨C,hC⟩ := (d.compact.inter_right (isClosed_Ici.prod d.good.closed)).exists_bound_of_continuousOn
    (d.smooth.continuousOn.mono inter_subset_right)
  refine ⟨_, (coeff_summable k).norm.mul_right (max C 0), fun j x hx => ?_⟩
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases ht : R j x ∈ tsupport f
  · exact (hC _ ⟨ht, into j hx⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_right _ _

lemma Data.cont (d : Data s f) (k : ℕ) : ContinuousOn (ext k f) (strip s) := by
  obtain ⟨u,hu,hm⟩ := d.bound k
  have hc : ContinuousOn (sum k f) (left s) :=
    continuousOn_tsum (fun j => continuousOn_const.smul
      (d.smooth.continuousOn.comp (R j).continuous.continuousOn (into j))) hu hm
  rw [← cover]
  exact (d.smooth.continuousOn.congr (onRight s k f)).union_of_isClosed
    (hc.congr (onLeft s k f)) (isClosed_Ici.prod d.good.closed) (isClosed_Iic.prod d.good.closed)

def jet (s : Set ℝ) (k : ℕ) (f : E → F) (x : E) :=
  ext k (partialMap s f T) x + ext (k+1) (partialMap s f N) x

lemma Data.diffLeft (d : Data s f) (k : ℕ) {x : E} (hx : x ∈ interior (left s)) :
    HasFDerivAt (ext k f) (jet s k f x) x := by
  let a := fun j y => coeff k j • partialMap s f T (R j y)
  let b := fun j y => coeff (k+1) j • partialMap s f N (R j y)
  obtain ⟨u, hu, ha⟩ := (d.partialMap_data T).bound k
  obtain ⟨v, hv, hb⟩ := (d.partialMap_data N).bound (k+1)
  obtain ⟨w, hw, hf⟩ := d.bound k
  have hd : HasFDerivAt (sum k f) (∑' j, (a j x + b j x)) x := by
    apply hasFDerivAt_tsum_of_isPreconnected
      (f := fun j y => coeff k j • f (R j y)) (f' := fun j y => a j y + b j y)
      (hu.add hv) isOpen_interior ((convex_Iic (0:ℝ)).prod d.good.conv).interior.isPreconnected
      _ _ hx _ hx
    · intro j y hy
      have dy := (d.smooth.differentiableOn (by simp) _ (into j (interior_subset hy))).hasFDerivWithinAt
      have dc := (dy.comp y (R j).hasFDerivAt.hasFDerivWithinAt (into j)).hasFDerivAt
        (mem_interior_iff_mem_nhds.mp hy)
      have e : a j y + b j y =
          coeff k j • (fderivWithin ℝ f (right s) (R j y)).comp (R j) := by
        unfold a b partialMap
        rw [coeff_next, mul_smul, ← smul_add, ← ContinuousLinearMap.comp_smul,
          ← ContinuousLinearMap.comp_add]
        rfl
      rw [e]
      exact dc.const_smul _
    · intro j y hy
      exact (norm_add_le _ _).trans (add_le_add (ha j y (interior_subset hy))
        (hb j y (interior_subset hy)))
    · exact hw.of_norm_bounded (fun j => hf j x (interior_subset hx))
  have sa : Summable (fun j => a j x) := hu.of_norm_bounded (fun j => ha j x (interior_subset hx))
  have sb : Summable (fun j => b j x) := hv.of_norm_bounded (fun j => hb j x (interior_subset hx))
  rw [sa.tsum_add sb] at hd
  unfold jet
  rw [onLeft s _ _ (interior_subset hx), onLeft s _ _ (interior_subset hx)]
  apply hd.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy using onLeft s k f hy

lemma Data.diff (d : Data s f) (k : ℕ) (x : E) :
    HasFDerivWithinAt (ext k f) (jet s k f x) (strip s) x := by
  have hp : HasFDerivWithinAt (ext k f) (jet s k f x) (right s) x := by
    by_cases hx : x ∈ right s
    · have e : jet s k f x = fderivWithin ℝ f (right s) x := by
        unfold jet
        rw [onRight s _ _ hx, onRight s _ _ hx]
        unfold partialMap T
        rw [← ContinuousLinearMap.comp_add, sub_add_cancel]
        rfl
      rw [e]
      exact (d.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt.congr
        (onRight s k f) (onRight s k f hx)
    · exact HasFDerivWithinAt.of_notMem_closure
        (by rwa [(isClosed_Ici.prod d.good.closed).closure_eq])
  have hc : ContinuousOn (jet s k f) (strip s) :=
    ((d.partialMap_data T).cont k).add ((d.partialMap_data N).cont (k+1))
  have sub : left s ⊆ strip s := fun _ hy => ⟨mem_univ _,hy.2⟩
  have hn : HasFDerivWithinAt (ext k f) (jet s k f x) (left s) x := by
    by_cases hx : x ∈ left s
    · rw [← thickLeft d.good]
      apply hasFDerivWithinAt_closure_of_tendsto_fderiv
        (fun y hy => (d.diffLeft k hy).differentiableAt.differentiableWithinAt)
        ((convex_Iic (0:ℝ)).prod d.good.conv).interior isOpen_interior
      · intro y hy
        rw [thickLeft d.good] at hy
        exact (d.cont k y (sub hy)).mono (interior_subset.trans sub)
      · apply ((hc x (sub hx)).mono (interior_subset.trans sub)).tendsto.congr'
        filter_upwards [self_mem_nhdsWithin] with y hy using (d.diffLeft k hy).fderiv.symm
    · exact HasFDerivWithinAt.of_notMem_closure
        (by rwa [(isClosed_Iic.prod d.good.closed).closure_eq])
  rw [← cover]
  exact hp.union hn

lemma Data.finite (d : Data s f) (r k : ℕ) : ContDiffOn ℝ r (ext k f) (strip s) := by
  induction r generalizing F k with
  | zero => simpa using d.cont k
  | succ r ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueStrip d.good)]
    exact ⟨by simp, jet s k f, (ih (d.partialMap_data T) k).add
      (ih (d.partialMap_data N) (k+1)), fun x _ => d.diff k x⟩

/-- A cutoff makes every reflected derivative bounded even when the original
map is smooth only on a relative neighborhood. -/
lemma localExtension (hs : Good s) (x : E) (f : E → F)
    (hf : ∀ᶠ y in 𝓝[right s] x, ContDiffWithinAt ℝ ∞ f (right s) y) :
    ∃ g, ContDiffOn ℝ ∞ g (strip s) ∧ g =ᶠ[𝓝[right s] x] f := by
  obtain ⟨V,ho,hx,hV⟩ := mem_nhdsWithin.mp hf
  obtain ⟨b,hb,hk,hd,_,hone⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hx)
  let c := fun y => Real.smoothTransition (2 * b y)
  have hc : ContDiff ℝ ∞ c :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hd)
  let u := fun y => c y • f y
  have hu : tsupport u ⊆ tsupport b := by
    apply closure_mono
    intro y hy
    contrapose! hy
    simp [u,c,Function.mem_support] at hy ⊢
    simp [hy]
  have d : Data s u := by
    refine ⟨hs, hk.of_isClosed_subset (isClosed_tsupport _) hu, ?_⟩
    intro y hy
    by_cases ht : y ∈ tsupport b
    · have hf' : ContDiffWithinAt ℝ ∞ f (right s) y := hV ⟨hb ht,hy⟩
      exact hc.contDiffWithinAt.smul hf'
    · exact ((contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hu y) ht))).contDiffWithinAt
  refine ⟨ext 0 u, contDiffOn_infty.mpr (fun r => d.finite r 0), ?_⟩
  have hn : ∀ᶠ y in 𝓝 x, (1:ℝ) < 2 * b y :=
    (continuous_const.mul hd.continuous).continuousAt.eventually (lt_mem_nhds (by simp [hone]))
  filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with y hy hby
  exact (onRight s 0 u hy).trans (by simp [u,c,Real.smoothTransition.one_of_one_le hby.le])

lemma twice (x : E) (f : E → F)
    (hf : ∀ᶠ y in 𝓝[right (Ici 0)] x, ContDiffWithinAt ℝ ∞ f (right (Ici 0)) y) :
    ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝[right (Ici 0)] x] f := by
  have hi : Good (Ici 0) :=
    ⟨isClosed_Ici, convex_Ici _, by rw [interior_Ici]; exact nonempty_Ioi⟩
  have hu : Good univ :=
    ⟨isClosed_univ, convex_univ, by rw [interior_univ]; exact univ_nonempty⟩
  obtain ⟨g,hg,eg⟩ := localExtension hi x f hf
  have sw : ContDiff ℝ ∞ (Prod.swap : E → E) := contDiff_snd.prodMk contDiff_fst
  have hgs : ContDiffOn ℝ ∞ (g ∘ Prod.swap) (right univ) :=
    hg.comp sw.contDiffOn (fun _ hy => ⟨mem_univ _,hy.1⟩)
  obtain ⟨G,hG,eG⟩ := localExtension hu x.swap (g ∘ Prod.swap)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hgs y hy)
  have ht : Tendsto Prod.swap (𝓝[right (Ici 0)] x) (𝓝[right univ] x.swap) :=
    sw.continuous.continuousWithinAt.tendsto_nhdsWithin (fun _ hy => ⟨hy.2,mem_univ _⟩)
  have hGu : ContDiff ℝ ∞ G := contDiffOn_univ.mp (by simpa [strip] using hG)
  refine ⟨G ∘ Prod.swap, hGu.comp sw, ?_⟩
  filter_upwards [ht.eventually eG, eg] with y hy ey using hy.trans ey

end Corner

theorem quadrant_extension : Specs.IndexGeometry.TOP08.Whitney.quadrant_extension := by
  intro n x _ f hf
  obtain ⟨g,hg,eg⟩ := Corner.twice x f hf
  exact ⟨g, Eventually.of_forall (fun _ => hg.contDiffAt), eg⟩

end IndexGeometry.TOP08.Whitney
