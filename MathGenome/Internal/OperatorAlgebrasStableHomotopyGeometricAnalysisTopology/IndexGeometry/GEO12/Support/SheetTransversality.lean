import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SheetTransversality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

noncomputable section
open Filter Metric Topology
open scoped ContDiff
namespace IndexGeometry.GEO12
open Geometry GraphPeak SheetTransversality

private lemma heights {u : Plane → ℝ} {δ r : ℝ} {C : ℕ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (ball 0 δ)) (h0 : u 0 = 0) (hd : fderiv ℝ u 0 = 0)
    (hb : ∀ z ∈ ball 0 δ, ‖fderiv ℝ u z‖ ≤ 1/10 ∧
      ∀ k : ℕ, ‖iteratedFDeriv ℝ k u z‖ ≤ C k)
    (hr : 0 < r) (hs : r ≤ δ) {z : Plane} (hz : z ∈ ball 0 r) :
    ‖(z,u z)‖ ≤ r ∧ ‖u z‖ ≤ |C 2| * r * r := by
  have sub : ball (0 : Plane) r ⊆ ball 0 δ := ball_subset_ball hs
  have diff : ∀ x ∈ ball 0 r, DifferentiableAt ℝ u x := fun x hx =>
    (hu.contDiffAt (isOpen_ball.mem_nhds (sub hx))).differentiableAt (by simp)
  have aux (D : ℝ) (h : ∀ x ∈ ball 0 r, ‖fderiv ℝ u x‖ ≤ D) :
      ‖u z‖ ≤ D * ‖z‖ := by
    simpa [h0] using (convex_ball (0 : Plane) r).norm_image_sub_le_of_norm_fderiv_le
      diff h (mem_ball_self hr) hz
  have zn := (mem_ball_zero_iff.mp hz).le
  constructor
  · rw [Prod.norm_def]
    exact max_le zn ((aux _ (fun x hx => (hb x (sub hx)).1)).trans (by linarith))
  refine (aux (|C 2| * r) ?_).trans (mul_le_mul_of_nonneg_left zn (by positivity))
  intro x hx
  have d : ContDiffOn ℝ ∞ (fderiv ℝ u) (ball 0 δ) :=
    (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mp hu |>.2
  have dd : ∀ a ∈ ball 0 r, DifferentiableAt ℝ (fderiv ℝ u) a := fun a ha =>
    (d.contDiffAt (isOpen_ball.mem_nhds (sub ha))).differentiableAt (by simp)
  have b : ∀ a ∈ ball 0 r, ‖fderiv ℝ (fderiv ℝ u) a‖ ≤ |C 2| := by
    intro a ha
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact ((hb a (sub ha)).2 2).trans (le_abs_self _)
  have h := (convex_ball (0 : Plane) r).norm_image_sub_le_of_norm_fderiv_le
    dd b (mem_ball_self hr) hx
  simp only [hd, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (abs_nonneg _))

private lemma noCross {r : ℝ} {f : Plane → ℝ} (hf : ContinuousOn f (ball 0 r))
    (ho : IsOpen (ball 0 r ∩ f ⁻¹' {0}))
    {a b : Plane} (ha : a ∈ ball 0 r) (hb : b ∈ ball 0 r)
    (hna : f a < 0) (hpb : 0 < f b) : False := by
  have hn := hf.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := (0 : ℝ)))
  have hp := (hf.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := (0 : ℝ)))).union ho
  have dis : Disjoint (ball 0 r ∩ f ⁻¹' Set.Iio 0)
      ((ball 0 r ∩ f ⁻¹' Set.Ioi 0) ∪ (ball 0 r ∩ f ⁻¹' {0})) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨_, hx⟩ (⟨_,hy⟩|⟨_,hy⟩)
    · exact lt_asymm (show f x < 0 from hx) hy
    · exact (show f x < 0 from hx).ne hy
  have cover : ball 0 r ⊆ (ball 0 r ∩ f ⁻¹' Set.Iio 0) ∪
      ((ball 0 r ∩ f ⁻¹' Set.Ioi 0) ∪ (ball 0 r ∩ f ⁻¹' {0})) := by
    intro x hx
    rcases lt_trichotomy (f x) 0 with h|h|h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr (Or.inr ⟨hx,h⟩)
    · exact Or.inr (Or.inl ⟨hx,h⟩)
  rcases (convex_ball (0 : Plane) r).isPreconnected.subset_or_subset hn hp dis cover with h|h
  · exact lt_asymm hpb (h hb).2
  · exact Set.disjoint_left.mp dis ⟨ha,hna⟩ (h ha)

private lemma diskBound {N : Manifold} {h : RiemannianMetric N}
    {e : OpenPartialHomeomorph Space N} {t : Sheet h} {y y' : Space}
    {A A' : Space ≃L[ℝ] Space} {δ δ' : ℝ} {C C' : ℕ → ℝ}
    (ha : DiskAt e t y A δ C) (hb : DiskAt e t y' A' δ' C')
    (B : Space →L[ℝ] Space) (d : Space)
    (eqn : ∀ x, d + B x = A.symm (y' + A' x - y))
    {M r : ℝ} (hm : 0 < M) (hr : 0 < r) (hr1 : r < 1)
    (hr' : r ≤ δ') (hs : (2+M)*r ≤ δ)
    (hn : ‖B‖ ≤ M) (hd : ‖d‖ ≤ r*r)
    {z : Plane} (hz : z ∈ ball 0 r) :
    |(B (z,0)).2| ≤ (1 + M * |C' 2| + |C 2| * (2+M)^2) * r * r := by
  obtain ⟨u,q,hu,hu0,hdu,bu,_,oq,fq⟩ := ha
  obtain ⟨v,p,hv,hv0,hdv,bv,cp,_,fp⟩ := hb
  let X := fun x : Plane => d + B (x,v x)
  let F := fun x : Plane => (X x).2 - u (X x).1
  have sub : ball (0 : Plane) r ⊆ ball 0 δ' := ball_subset_ball hr'
  have bound (x : Plane) (hx : x ∈ ball 0 r) : (X x).1 ∈ ball 0 ((2+M)*r) := by
    apply mem_ball_zero_iff.mpr
    calc
      _ ≤ ‖X x‖ := norm_fst_le _
      _ ≤ ‖d‖ + ‖B (x,v x)‖ := norm_add_le _ _
      _ ≤ r*r + M*r := add_le_add hd ((B.le_opNorm _).trans
        (mul_le_mul hn (heights hv hv0 hdv bv hr hr' hx).1 (norm_nonneg _) hm.le))
      _ < _ := by nlinarith
  have inside (x : Plane) (hx : x ∈ ball 0 r) : (X x).1 ∈ ball 0 δ :=
    ball_subset_ball hs (bound x hx)
  have cx : ContinuousOn X (ball 0 r) :=
    continuousOn_const.add (B.continuous.comp_continuousOn
      (continuousOn_id.prodMk (hv.continuousOn.mono sub)))
  have cf : ContinuousOn F (ball 0 r) :=
    cx.snd.sub (hu.continuousOn.comp cx.fst (fun x hx => inside x hx))
  have op : IsOpen (ball 0 r ∩ F ⁻¹' {0}) := by
    suffices ball 0 r ∩ F ⁻¹' {0} = ball 0 r ∩ p ⁻¹' (q '' ball 0 δ) by
      rw [this]
      exact (cp.mono sub).isOpen_inter_preimage isOpen_ball oq
    ext x
    apply and_congr_right
    intro hx
    have ex : y + A (X x) = y' + A' (x,v x) := by
      dsimp only [X]
      rw [eqn, A.apply_symm_apply, add_sub_cancel]
    change F x = 0 ↔ p x ∈ q '' ball 0 δ
    constructor
    · intro hf
      refine ⟨(X x).1, inside x hx, t.embedded.2.injective ?_⟩
      have he : (X x).2 = u (X x).1 := sub_eq_zero.mp hf
      rw [(fq _ (inside x hx)).2, (fp _ (sub hx)).2, ← he, Prod.mk.eta, ex]
    · rintro ⟨a,ha,he⟩
      have eq := e.injOn (fq _ ha).1 (fp _ (sub hx)).1
        (by rw [← (fq _ ha).2, ← (fp _ (sub hx)).2, he])
      have hX : X x = (a,u a) := A.injective (add_left_cancel (ex.trans eq.symm))
      simp [F,hX]
  let E := (1 + M * |C' 2| + |C 2| * (2+M)^2) * r * r
  have err (x : Plane) (hx : x ∈ ball 0 r) : |F x - (B (x,0)).2| ≤ E := by
    have hu' := (heights hu hu0 hdu bu (by positivity) hs (bound x hx)).2
    have hv' := (heights hv hv0 hdv bv hr hr' hx).2
    have hpair : ‖((0 : Plane),v x)‖ ≤ |C' 2| * r * r := by simpa using hv'
    have hB := (norm_snd_le (B (0,v x))).trans ((B.le_opNorm _).trans
      (mul_le_mul hn hpair (norm_nonneg _) hm.le))
    have he : F x - (B (x,0)).2 = d.2 + (B (0,v x)).2 - u (X x).1 := by
      unfold F
      have hx' : (X x).2 = d.2 + ((B (x,0)).2 + (B (0,v x)).2) := by
        have hvx : (x,v x) = ((x,0) : Space) + (0,v x) := by simp [Prod.mk_add_mk]
        dsimp only [X]
        rw [hvx, map_add, Prod.snd_add, Prod.snd_add]
      rw [hx']
      ring
    rw [he, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖d.2 + (B (0,v x)).2‖ + ‖u (X x).1‖ := norm_sub_le _ _
      _ ≤ r*r + M * (|C' 2| * r * r) + |C 2| * ((2+M)*r) * ((2+M)*r) :=
        add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_snd_le _).trans hd) hB)) hu'
      _ = E := by unfold E; ring
  have hz' : -z ∈ ball (0 : Plane) r := by simpa [mem_ball_zero_iff] using hz
  have hp := abs_le.mp (err z hz)
  have hq := abs_le.mp (err (-z) hz')
  rw [show (-z,(0:ℝ)) = -((z,0) : Space) by simp, map_neg, Prod.snd_neg] at hq
  change |(B (z,0)).2| ≤ E
  apply abs_le.mpr
  constructor
  · by_contra! h
    exact noCross cf op hz hz' (by linarith only [hp.2,h]) (by linarith only [hq.1,h])
  · by_contra! h
    exact noCross cf op hz' hz (by linarith only [hq.2,h]) (by linarith only [hp.1,h])

private abbrev EndSpace := Space →L[ℝ] Space

private lemma applyLimit {f : ℕ → EndSpace} {g : ℕ → Space} {a : EndSpace} {b : Space}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun n => f n (g n)) atTop (𝓝 (a b)) := by
  have h : Continuous (fun x : EndSpace × Space => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (h.tendsto (a,b)).comp (hf.prodMk_nhds hg)

theorem Support.sheetTransversality : transversality := by
  intro N h e t y y' A A' L L' δ δ' C C' hδ hδ' hy hy' _ hi hj _ ha hb w
  let B := fun n => (A n).symm.toContinuousLinearMap.comp (A' n).toContinuousLinearMap
  let T := L.symm.toContinuousLinearMap.comp L'.toContinuousLinearMap
  let d := fun n => (A n).symm (y' n - y n)
  have hB : Tendsto B atTop (𝓝 T) := by
    have hc : Continuous (fun x : EndSpace × EndSpace => x.1.comp x.2) :=
      continuous_fst.clm_comp continuous_snd
    exact (hc.tendsto (L.symm.toContinuousLinearMap,L'.toContinuousLinearMap)).comp
      (hi.prodMk_nhds hj)
  have hd : Tendsto d atTop (𝓝 0) := by
    have hh := applyLimit hi (hy'.sub hy)
    rw [sub_zero, map_zero] at hh
    exact hh
  let M := ‖T‖ + 1
  have hm : 0 < M := by unfold M; positivity
  let K := 1 + M * |C' 2| + |C 2| * (2+M)^2
  let W := ‖w‖ + 1
  have hw : 0 < W := by unfold W; positivity
  change (T (w,0)).2 = 0
  by_contra hne
  have ht : Tendsto (fun n => |(B n (w,0)).2|) atTop (𝓝 |(T (w,0)).2|) :=
    (applyLimit hB (tendsto_const_nhds (x := ((w,0) : Space)))).snd_nhds.abs
  have small (a b : ℝ) (hb : 0 < b) : ∀ᶠ s : ℝ in 𝓝[>] 0, a*s < b := by
    have hh : Tendsto (fun s : ℝ => a*s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := a)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    exact hh.eventually (gt_mem_nhds hb)
  obtain ⟨s,⟨hs,h1⟩,h2,h3,h4⟩ := ((eventually_mem_nhdsWithin.and
    (small W 1 one_pos)).and ((small W δ' hδ').and
      ((small ((2+M)*W) δ hδ).and (small (K*W*W) _ (abs_pos.mpr hne))))).exists
  have spos : 0 < s := hs
  have hr : 0 < W*s := mul_pos hw spos
  have he : ∀ᶠ n in atTop, ‖d n‖ < W*s*(W*s) :=
    hd.eventually (ball_mem_nhds 0 (mul_pos hr hr)) |>.mono fun n hn => mem_ball_zero_iff.mp hn
  have hm' : ∀ᶠ n in atTop, ‖B n‖ < M :=
    hB.norm.eventually (gt_mem_nhds (show ‖T‖ < M by unfold M; linarith))
  obtain ⟨n,han,hbn,hbnorm,hdn,htn⟩ :=
    (ha.and (hb.and (hm'.and (he.and (ht.eventually (lt_mem_nhds h4)))))).exists
  have eqn (x : Space) : d n + B n x = (A n).symm (y' n + A' n x - y n) := by
    change (A n).symm (y' n - y n) + (A n).symm (A' n x) = _
    rw [← map_add, sub_add_eq_add_sub]
  have hz : s • w ∈ ball (0 : Plane) (W*s) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos spos]
    unfold W
    nlinarith
  rw [mul_assoc] at h3
  have hh := diskBound han hbn (B n) (d n) eqn hm hr h1 h2.le h3.le hbnorm.le hdn.le hz
  rw [show (s • w,(0:ℝ)) = s • ((w,0) : Space) by simp, map_smul] at hh
  change |s * (B n (w,0)).2| ≤ K * (W*s) * (W*s) at hh
  rw [abs_mul, abs_of_pos spos] at hh
  change s * |(B n (w,0)).2| ≤ K * (W*s) * (W*s) at hh
  change K*W*W*s < |(B n (w,0)).2| at htn
  have contra := mul_lt_mul_of_pos_left htn spos
  rw [show s * (K*W*W*s) = K * (W*s) * (W*s) by ring] at contra
  exact (not_lt.mpr hh) contra

end IndexGeometry.GEO12
