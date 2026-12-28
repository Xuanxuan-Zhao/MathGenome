import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LocalIndex
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeLaws
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeUnique

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open D04 (E)
open Set MeasureTheory Metric
open scoped ContDiff Topology
open Specs.FourVolumeAnalysis.AN17.Brouwer (localRules)
open private separate from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.RegularCount
open private gap from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeLaws

variable {n : ℕ} {D : (E n → E n) → Set (E n) → E n → ℤ}
  {F : E n → E n} {U : Set (E n)} {y : E n}

private lemma sum_rules (h : localRules D) (hf : admissible F U y)
    {ι : Type} [Fintype ι] (B : ι → Set (E n))
    (ho : ∀ i, IsOpen (B i)) (hs : ∀ i, B i ⊆ U)
    (hp : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hc : ∀ x ∈ closure U, F x = y → ∃ i, x ∈ B i) :
    D F U y = ∑ i, D F (B i) y := by
  let e := (Fintype.equivFin ι).symm
  refine (h.2.2.1 F U y hf _ (B ∘ e) (fun i => ho _) (fun i => hs _)
    (fun i j hij => hp (e.injective.ne hij)) ?_).trans (Equiv.sum_comp e (fun i => D F (B i) y))
  intro x hx he
  obtain ⟨i,hi⟩ := hc x hx he
  exact ⟨e.symm i, by simpa using hi⟩

private lemma regular_unique (h : localRules D) (hf : admissible F U y)
    (hn : 1 ≤ n) (hu : U.Nonempty) {V : Set (E n)}
    (ho : IsOpen V) (hs : closure U ⊆ V) (hd : ContDiffOn ℝ ∞ F V)
    (hr : ∀ x ∈ U, F x = y → (fderiv ℝ F x).det ≠ 0) :
    D F U y = degree F U y := by
  classical
  obtain ⟨fin,count⟩ := degree_signed_count hf hn hu V ho hs hd
    (fun x hx he => (LinearMap.equivOfDetNeZero _ (hr x hx he)).bijective)
  let s := fin.toFinset
  obtain ⟨W,wo,wm,wd⟩ := separate s
  have mem (i : s) : (i : E n) ∈ U ∧ F i = y := fin.mem_toFinset.mp i.property
  have balls (i : s) : ∃ B : Set (E n), IsOpen B ∧ (i : E n) ∈ B ∧ B ⊆ U ∩ W i ∧
      (D F B y : ℝ) = Real.sign (fderiv ℝ F i).det := by
    have hv := ho.mem_nhds (hs (subset_closure (mem i).1))
    have ne := hr i (mem i).1 (mem i).2
    obtain ⟨δ,hδ,hb⟩ := localIndex hn D h F i y (fderiv ℝ F i) (mem i).2
      ⟨V,hv,hd.continuousOn⟩
      (((hd.of_le (by simp) : ContDiffOn ℝ 1 F V).contDiffAt hv).differentiableAt
        one_ne_zero).hasFDerivAt ne
    obtain ⟨r,rp,rs⟩ := Metric.mem_nhds_iff.mp
      ((hf.1.inter (wo i)).mem_nhds ⟨(mem i).1,wm i⟩)
    let t := min r (δ / 2)
    have ht : 0 < t := lt_min rp (half_pos hδ)
    refine ⟨ball i t,isOpen_ball,mem_ball_self ht,
      (ball_subset_ball (min_le_left _ _)).trans rs,?_⟩
    rw [(hb t ht ((min_le_right _ _).trans_lt (half_lt_self hδ))).2]
    change ((if 0 < (fderiv ℝ F i).det then 1 else -1 : ℤ) : ℝ) = _
    rcases ne.lt_or_gt with neg|pos
    · simp [Real.sign,neg,neg.not_gt]
    · simp [Real.sign,pos,pos.not_gt]
  choose B bo bm bs be using balls
  have hp : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hx' =>
      wd i i.property j j.property (Subtype.val_injective.ne hij) x (bs i hx).2 (bs j hx').2
  have hc : ∀ x ∈ closure U, F x = y → ∃ i, x ∈ B i := by
    intro x hx he
    have xu : x ∈ U := by
      by_contra hxu
      exact hf.2.2.2 ⟨x,by rw [hf.1.frontier_eq]; exact ⟨hx,hxu⟩,he⟩
    let i : s := ⟨x,fin.mem_toFinset.mpr ⟨xu,he⟩⟩
    exact ⟨i,bm i⟩
  apply Int.cast_injective (α := ℝ)
  rw [sum_rules h hf B bo (fun i => (bs i).trans inter_subset_left) hp hc,
    Int.cast_sum,count,← Finset.sum_coe_sort fin.toFinset]
  exact Finset.sum_congr rfl fun i _ => be i

private lemma along (h : localRules D) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (H : ℝ × E n → E n) (p : ℝ → E n)
    (hc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U)) (hp : Continuous p)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t,x) ≠ p t)
    (he : D (fun x => H (1,x)) U (p 1) = degree (fun x => H (1,x)) U (p 1)) :
    D (fun x => H (0,x)) U (p 0) = degree (fun x => H (0,x)) U (p 0) := by
  have e := h.2.1 U ho hb (fun t x => H (t,x)) (fun t => p t)
    (hc.comp (f := fun q : unitInterval × E n => ((q.1 : ℝ),q.2))
      (by fun_prop) (fun q hq => ⟨q.1.property,hq.2⟩))
    (hp.comp continuous_subtype_val) (fun t => ha t t.property)
  refine e.trans (he.trans (degree_homotopy H p ho hb hc hp.continuousOn ?_
    0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)).symm)
  rintro t ht ⟨x,hx,hx'⟩
  exact ha t ht x hx hx'

private lemma step_dist (a b : E n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (a + t • (b - a)) a ≤ dist b a := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,
    dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- The normalization, moving homotopy, finite additivity and empty-set
rules determine the degree on every admissible triple. -/
theorem degree_unique {n : ℕ} (D : (E n → E n) → Set (E n) → E n → ℤ)
    (h : localRules D) {F : E n → E n} {U : Set (E n)} {y : E n}
    (hf : admissible F U y) : D F U y = degree F U y := by
  rcases U.eq_empty_or_nonempty with rfl | hu
  · exact (h.2.2.2 F y).trans (degree_conventions.2.1 F y).symm
  by_cases hn : n = 0
  · subst n
    obtain ⟨a,ha⟩ := hu
    have hy : y ∈ U := (Subsingleton.elim a y) ▸ ha
    have e : F = id := funext fun x => Subsingleton.elim _ _
    rw [e,h.1 U y hf.1 hf.2.1 hy,degree_id hf.1 hf.2.1 hy]
  have hn' := Nat.one_le_iff_ne_zero.mpr hn
  have hk := hf.2.1.isCompact_closure
  obtain ⟨d,hd,hl⟩ := gap ((hk.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).image_of_continuousOn
      (hf.2.2.1.mono frontier_subset_closure)) hf.2.2.2
  obtain ⟨G,V,vo,vs,vg,η,hη,err⟩ :=
    smoothApproximation hk F hf.2.2.1 (half_pos hd)
  let C := G '' {x ∈ closure U | (fderiv ℝ G x).det = 0}
  have nullC : volume C = 0 :=
    regularValuesEqualDimensions hn' hk vo vs (vg.of_le (by simp))
  have ex : ¬ ball y (d / 2) ⊆ C := fun sub =>
    (volume.measure_pos_of_mem_nhds (ball_mem_nhds y (half_pos hd))).not_ge
      ((measure_mono sub).trans_eq nullC)
  obtain ⟨z,hz,out⟩ := Set.not_subset.mp ex
  let H := fun q : ℝ × E n => F q.2 + q.1 • (G q.2 - F q.2)
  let p := fun t : ℝ => y + t • (z - y)
  have hc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U) := by
    have m : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ closure U) (closure U) := fun _ hx => hx.2
    have cf := hf.2.2.1.comp continuous_snd.continuousOn m
    have cg := (vg.continuousOn.mono vs).comp continuous_snd.continuousOn m
    exact cf.add (continuous_fst.continuousOn.smul (cg.sub cf))
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H (t,x) ≠ p t := by
    intro t ht x hx he
    have a : dist (H (t,x)) (F x) < d / 2 :=
      (step_dist _ _ ht).trans_lt ((err x (frontier_subset_closure hx)).trans_lt hη)
    have b : dist y (p t) < d / 2 := by
      rw [dist_comm]
      exact (step_dist _ _ ht).trans_lt (mem_ball.mp hz)
    rw [he] at a
    exact (hl _ ⟨x,hx,rfl⟩).not_gt ((dist_triangle y (p t) (F x)).trans_lt
      ((add_lt_add b a).trans_eq (add_halves d)))
  have adm : admissible G U z := by
    refine ⟨hf.1,hf.2.1,vg.continuousOn.mono vs,?_⟩
    rintro ⟨x,hx,e⟩
    apply ha 1 (right_mem_Icc.mpr zero_le_one) x hx
    simp [H,p,e]
  have eq := regular_unique h adm hn' hu vo vs vg
    (fun x hx he hz' => out ⟨x,⟨subset_closure hx,hz'⟩,he⟩)
  have start := along h hf.1 hf.2.1 H p hc (by unfold p; fun_prop) ha
    (by simpa [H,p] using eq)
  simpa [H,p] using start

end FourVolumeAnalysis.AN17.Brouwer
