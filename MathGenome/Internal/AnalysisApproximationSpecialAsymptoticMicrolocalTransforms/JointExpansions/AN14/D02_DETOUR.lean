import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_DETOUR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.DetourSelection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SemicircleEnvelope
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains

open Filter Metric Set Topology AN14
namespace JointExpansions.AN14
noncomputable section
namespace Detour
open private moveCenter from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains
open private localDisks from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SemicircleEnvelope

private lemma transport {x y : ℂ} {f g : ℂ → ℂ} {s d : Set ℂ}
    (hs : Convex ℝ s) (hd : Convex ℝ d)
    (hf : MeromorphicOn f s) (hg : MeromorphicOn g d)
    (xs : x ∈ s) (xd : x ∈ d) (ys : y ∈ s) (yd : y ∈ d)
    (e : f =ᶠ[𝓝[≠] x] g) : f =ᶠ[𝓝[≠] y] g := by
  let p : ℝ → ℂ := AffineMap.lineMap x y
  have aux (u : Set ℂ) (a : Convex ℝ u) (b : x ∈ u) (c : y ∈ u)
      (k : ℂ → ℂ) (m : MeromorphicOn k u) : MerChain (Icc 0 1) p (fun _ => k) :=
    ⟨AffineMap.lineMap_continuous.continuousOn, fun t ht =>
      ⟨m _ (a.mapsTo_lineMap b c ht), Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩
  have h := merIdentity isPreconnected_Icc (aux s hs xs ys f hf) (aux d hd xd yd g hg)
    (left_mem_Icc.mpr zero_le_one) (by simpa [p] using e) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [p] using h

variable {γ δ : ℝ → ℂ} {Y : ℝ → ℂ → ℂ} {κ : ℂ} {L s r b t : ℝ}
  {ι : Type} {c ρ : ι → ℝ} {g : ι → ℂ → ℂ}

private lemma baseEq (hi : Isometry γ) (hy : MerChain (Ico 0 L) γ Y)
    {a R : ℝ} {f : ℂ → ℂ} (ha : a ∈ Ico 0 L)
    (he : Y a =ᶠ[𝓝[≠] (γ a)] f) (hf : AnalyticOnNhd ℂ f (closedBall (γ a) R))
    (ht : t ∈ Ico 0 L) (hm : γ t ∈ closedBall (γ a) R) :
    Y t =ᶠ[𝓝[≠] (γ t)] f := by
  rw [mem_closedBall,hi.dist_eq,Real.dist_eq,abs_le] at hm
  let S := Ico 0 L ∩ Icc (a-R) (a+R)
  have hc : MerChain S γ (fun _ => f) := by
    refine ⟨hi.continuous.continuousOn, fun v hv => ⟨(hf _ ?_).meromorphicAt,
      Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩
    rw [mem_closedBall,hi.dist_eq,Real.dist_eq,abs_le]
    constructor <;> linarith [hv.2.1,hv.2.2]
  exact merIdentity ((convex_Ico (𝕜 := ℝ) 0 L).inter (convex_Icc _ _)).isPreconnected
    (restrictChain hy inter_subset_left) hc (c := a) ⟨ha,by constructor <;> linarith⟩ he
    t ⟨ht,by constructor <;> linarith⟩

private lemma patch (hi : Isometry γ) (hy : MerChain (Ico 0 L) γ Y)
    (hb : b ∈ Ioo 0 L) (hd : ContinuousOn δ (Icc b L)) (db : δ b = γ b)
    (de : δ L = γ L) (hr : 0 < r)
    (hc : Tendsto c cofinite (𝓝 L)) (hu : ∀ i, c i + ρ i ≤ L)
    (ha : ∀ i, c i ∈ Ico 0 L) (disk : ∀ i, Disk γ Y κ r (c i) (ρ i))
    (proj : ∀ t i, δ t ∈ sphere (γ (c i)) (ρ i) → γ t ∈ closedBall (γ (c i)) (ρ i))
    (cover : ∀ t ∈ Ico b L, (δ t = γ t ∧ ∀ v, sphericalValue (Y t) (γ t) = some v →
      r/4 ≤ ‖v - κ‖) ∨ ∃ i, δ t ∈ sphere (γ (c i)) (ρ i)) :
    ∃ F, MerChain (Ico b L) δ F ∧ F b =ᶠ[𝓝[≠] (γ b)] Y b ∧
      (∀ t ∈ Ico b L, ∀ v, sphericalValue (F t) (δ t) = some v → r/4 ≤ ‖v - κ‖) ∧
      ∀ R : ℝ, 0 < R → ∀ f : ℂ → ℂ, MeromorphicOn f (ball (γ L) R) →
        (∀ᶠ t in 𝓝[<] L, f =ᶠ[𝓝[≠] (δ t)] F t) →
        ∀ᶠ t in 𝓝[<] L, f =ᶠ[𝓝[≠] (γ t)] Y t := by
  classical
  unfold Disk at disk
  choose g hg using disk
  let D := fun i => closedBall (γ (c i)) (ρ i)
  let P := fun t i => δ t ∈ sphere (γ (c i)) (ρ i)
  have mg (i) : MeromorphicOn (g i) (D i) := fun x hx => ((hg i).2.1 x hx).meromorphicAt
  have sub : Ico b L ⊆ Ico 0 L := fun _ ht => ⟨hb.1.le.trans ht.1,ht.2⟩
  have eq (t) (ht : t ∈ Ico b L) (i) (hp : P t i) : Y t =ᶠ[𝓝[≠] (γ t)] g i :=
    baseEq hi hy (ha i) (hg i).1 (hg i).2.1 (sub ht) (proj t i hp)
  let F := fun t => if h : ∃ i, P t i then g h.choose else Y t
  have casesF (t) (ht : t ∈ Ico b L) :
      (δ t = γ t ∧ F t = Y t) ∨ ∃ i, P t i ∧ F t = g i := by
    by_cases h : ∃ i, P t i
    · exact .inr ⟨_,h.choose_spec,dif_pos h⟩
    · exact .inl ⟨((cover t ht).resolve_right h).1,dif_neg h⟩
  have flat (t) (ht : t ∈ Ico b L) (e : δ t = γ t) : F t =ᶠ[𝓝[≠] (γ t)] Y t := by
    rcases casesF t ht with h|⟨i,hp,hf⟩
    · exact h.2.eventuallyEq
    rw [hf]
    exact (eq t ht i hp).symm
  have arc (t) (ht : t ∈ Ico b L) (i) (hp : P t i) : F t =ᶠ[𝓝[≠] (δ t)] g i := by
    rcases casesF t ht with ⟨e,h⟩|⟨j,hj,hf⟩
    · rw [e,h]
      exact eq t ht i hp
    rw [hf]
    exact transport (convex_closedBall _ _) (convex_closedBall _ _) (mg j) (mg i)
      (proj t j hj) (proj t i hp) (sphere_subset_closedBall hj) (sphere_subset_closedBall hp)
      ((eq t ht j hj).symm.trans (eq t ht i hp))
  refine ⟨F,⟨hd.mono Ico_subset_Icc_self,?_⟩,flat b (left_mem_Ico.mpr hb.2) db,?_,?_⟩
  · intro t ht
    constructor
    · rcases casesF t ht with ⟨e,h⟩|⟨i,hp,hf⟩
      · rw [e,h]
        exact (hy.2 t (sub ht)).1
      rw [hf]
      exact mg i _ (sphere_subset_closedBall hp)
    have td := hd.mono Ico_subset_Icc_self t ht
    have line : ∀ᶠ u in 𝓝[Ico b L] t, δ u = γ u → F t =ᶠ[𝓝[≠] (δ u)] F u := by
      by_cases e : δ t = γ t
      · have a := td.eventually (moveCenter (P := fun z => F t z = Y t z) (by rw [e]; exact flat t ht e))
        filter_upwards [a,((hy.2 t (sub ht)).2.filter_mono (nhdsWithin_mono t sub)),
          self_mem_nhdsWithin] with u hu hv hu' eu
        rw [eu] at hu ⊢
        exact EventuallyEq.trans hu (hv.trans (flat u hu' eu).symm)
      · filter_upwards [(td.sub hi.continuous.continuousWithinAt).eventually_ne (sub_ne_zero.mpr e)]
          with u hu h using (hu (sub_eq_zero.mpr h)).elim
    obtain ⟨J,hJ,hout⟩ := localDisks hu hc (show (t+L)/2 < L by linarith [ht.2])
    have arcs : ∀ᶠ u in 𝓝[Ico b L] t, ∀ i ∈ J, P u i → F t =ᶠ[𝓝[≠] (δ u)] g i := by
      apply hJ.eventually_all.mpr
      intro i _
      by_cases hp : P t i
      · filter_upwards [td.eventually (moveCenter (P := fun z => F t z = g i z) (arc t ht i hp))]
          with u h _ using h
      · filter_upwards [td.eventually (isClosed_sphere.isOpen_compl.eventually_mem hp)]
          with u h h' using (h h').elim
    filter_upwards [line,arcs,self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show t < (t+L)/2 by linarith [ht.2]))] with u hl hA hu' hlt
    rcases casesF u hu' with h|⟨i,hp,hf⟩
    · exact hl h.1
    rw [hf]
    apply hA i _ hp
    by_contra hn
    have m := proj u i hp
    rw [mem_closedBall,hi.dist_eq,Real.dist_eq,abs_le] at m
    change u < (t+L)/2 at hlt
    linarith [hout i hn]
  · intro t ht v hv
    rcases cover t ht with ⟨e,h⟩|⟨i,hp⟩
    · rw [e,sphericalCongr (flat t ht e)] at hv
      exact h v hv
    have a := (hg i).2.1 _ (sphere_subset_closedBall hp)
    rw [sphericalCongr (arc t ht i hp), (sphericalFinite a.meromorphicAt).mpr
      a.continuousAt.continuousWithinAt] at hv
    cases Option.some.inj hv
    linarith [(hg i).2.2.2.2 _ hp]
  · intro R hR f hf he
    have td : Tendsto δ (𝓝[<] L) (𝓝 (γ L)) := by
      rw [← de]
      exact (hd L (right_mem_Icc.mpr hb.2.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT hb.2) Ico_subset_Icc_self))
    filter_upwards [he,Ico_mem_nhdsLT hb.2,td (ball_mem_nhds _ hR),
      (hi.continuous.continuousWithinAt (x := L) (s := Iio L)) (ball_mem_nhds _ hR)]
      with t h ht hδ hγ
    rcases casesF t ht with ⟨e,hf'⟩|⟨i,hp,hf'⟩
    · rwa [e,hf'] at h
    rw [hf'] at h
    exact (transport (convex_ball _ _) (convex_closedBall _ _) hf (mg i) hδ
      (sphere_subset_closedBall hp) hγ (proj t i hp) h).trans (eq t ht i hp).symm

private lemma startPoint (hs : 0 < s) (hsl : s < L)
    (hc : Tendsto c cofinite (𝓝 L)) (hu : ∀ i, c i + ρ i ≤ L)
    (hl : ∀ i, 0 < c i - ρ i) :
    ∃ b ∈ Ioo 0 L, b ≤ s ∧ (∀ i, b ≤ c i - ρ i) ∧ (b = s ∨ ∃ i, b = c i - ρ i) := by
  obtain ⟨J,hJ,hout⟩ := localDisks hu hc hsl
  obtain ⟨b,hb⟩ := ((hJ.image (fun i => c i - ρ i)).insert s).isCompact.exists_isLeast
    (insert_nonempty _ _)
  have bs : b ≤ s := hb.2 (mem_insert _ _)
  have e : b = s ∨ ∃ i, b = c i - ρ i := by
    rcases hb.1 with h|⟨i,_,h⟩
    · exact .inl h
    exact .inr ⟨i,h.symm⟩
  refine ⟨b,⟨?_,bs.trans_lt hsl⟩,bs,?_,e⟩
  · rcases e with rfl|⟨i,rfl⟩
    · exact hs
    exact hl i
  intro i
  by_cases h : i ∈ J
  · exact hb.2 (mem_insert_of_mem _ (mem_image_of_mem _ h))
  exact bs.trans (hout i h).le

private lemma graphDist (T : ℂ → ℂ) (hi : Isometry T) (x y u v : ℝ) :
    dist (T ⟨x,y⟩) (T ⟨u,v⟩) = Real.sqrt ((x-u)^2 + (y-v)^2) := by
  rw [hi.dist_eq,Complex.dist_eq,Complex.norm_def,Complex.normSq_apply]
  simp [sq]

private lemma onRim {T : ℂ → ℂ} (hi : Isometry T) {x y : ℝ}
    (hp : ∀ i, 0 < ρ i)
    (h : IsGreatest (insert 0 (range fun i => cap (c i) (ρ i) x)) y)
    (h' : y ≠ 0 ∨ ∃ i, |x - c i| ≤ ρ i) :
    ∃ i, T ⟨x,y⟩ ∈ sphere (T (c i)) (ρ i) := by
  have aux (i : ι) (e : y = cap (c i) (ρ i) x) (p : 0 ≤ ρ i ^ 2 - (x-c i)^2) :
      T ⟨x,y⟩ ∈ sphere (T (c i)) (ρ i) := by
    rw [mem_sphere]
    change dist (T ⟨x,y⟩) (T ⟨c i,0⟩) = _
    rw [graphDist T hi, sub_zero, e,cap,Real.sq_sqrt p,add_sub_cancel,Real.sqrt_sq (hp i).le]
  by_cases e : y = 0
  · obtain ⟨i,hi'⟩ := h'.resolve_left (not_not.mpr e)
    have m := h.2 (mem_insert_of_mem 0 (mem_range_self (f := fun i => cap (c i) (ρ i) x) i))
    refine ⟨i,aux i (le_antisymm (by rw [e]; exact Real.sqrt_nonneg _) m) ?_⟩
    rw [abs_le] at hi'
    nlinarith [mul_nonneg (sub_nonneg.mpr hi'.2) (show 0 ≤ ρ i + (x-c i) by linarith)]
  obtain ⟨i,he⟩ := (mem_insert_iff.mp h.1).resolve_left e
  refine ⟨i,aux i he.symm ?_⟩
  by_contra! hn
  exact e (he.symm.trans (Real.sqrt_eq_zero_of_nonpos hn.le))

end Detour
open Detour

theorem detour : Specs.JointExpansions.AN14.detourType := by
  intro A B C κ L T Y γ hL hi hy hA hB hC ode
  have iso : Isometry γ := hi.comp Complex.isometry_ofReal
  rcases detourSelection hL iso hy hA hB hC ode with ext|sel
  · exact .inl ext
  right
  obtain ⟨r,s,hr,_,c,ρ,H⟩ := sel 1 zero_lt_one
  let I := {n : ℕ // c n < L}
  let a : I → ℝ := fun i => c i.val
  let p : I → ℝ := fun i => ρ i.val
  have hs : 0 < s := by linarith [H.start.1]
  have ha (i : I) : s ≤ a i := (H.bounds i.val).1
  have ht (i : I) : a i ∈ Ico 0 L := ⟨hs.le.trans (ha i),i.property⟩
  have hp (i : I) : 0 < p i := (H.active i.val i.property).2.1
  have hl (i : I) : 0 < a i - p i := (H.active i.val i.property).2.2.1
  have hu (i : I) : a i + p i ≤ L := (H.active i.val i.property).2.2.2.1.le
  have disk (i : I) : Disk γ Y κ r (a i) (p i) := (H.active i.val i.property).2.2.2.2
  have hc : Tendsto a cofinite (𝓝 L) := by
    have lim := H.limit
    rw [← Nat.cofinite_eq_atTop] at lim
    exact lim.comp (Subtype.val_injective.tendsto_cofinite)
  obtain ⟨b,hb,bs,bl,be⟩ := startPoint hs H.start.2 hc hu hl
  obtain ⟨h,hm,hb0,hL0,ct,_,len⟩ := semicircleEnvelope b L a p hb.2.le hp bl hu
    (H.sum.subtype _) hc
  let δ := fun t => T ⟨t,h t⟩
  have hd : ContinuousOn δ (Icc b L) := by
    have e : δ = fun t : ℝ => T ((t : ℂ) + (h t : ℂ) * Complex.I) := by
      funext t
      apply congrArg T
      exact (Complex.re_add_im ⟨t,h t⟩).symm
    rw [e]
    exact hi.continuous.comp_continuousOn (Complex.continuous_ofReal.continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn ct).mul continuousOn_const))
  have flat (t) (e : h t = 0) : δ t = γ t := by
    unfold δ
    rw [e]
    rfl
  have proj (t) (i : I) (e : δ t ∈ sphere (γ (a i)) (p i)) :
      γ t ∈ closedBall (γ (a i)) (p i) := by
    rw [mem_sphere] at e
    change dist (T ⟨t,h t⟩) (T ⟨a i,0⟩) = p i at e
    rw [graphDist T hi] at e
    rw [mem_closedBall,iso.dist_eq,Real.dist_eq,← e,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have cover (t) (ht' : t ∈ Ico b L) : (δ t = γ t ∧ ∀ v,
      sphericalValue (Y t) (γ t) = some v → r/4 ≤ ‖v - κ‖) ∨
      ∃ i : I, δ t ∈ sphere (γ (a i)) (p i) := by
    by_cases e : h t ≠ 0 ∨ ∃ i : I, |t - a i| ≤ p i
    · exact .inr (onRim hi hp (hm t (Ico_subset_Icc_self ht')) e)
    push Not at e
    left
    refine ⟨flat t e.1,H.uncovered t ⟨?_,ht'.2⟩ ?_⟩
    · by_contra! hts
      rcases be with rfl|⟨i,he⟩
      · exact (not_lt.mpr ht'.1) hts
      have neg : t - a i ≤ 0 := sub_nonpos.mpr (hts.le.trans (ha i))
      have m := e.2 i
      rw [abs_of_nonpos neg] at m
      linarith [ht'.1]
    intro n hn
    let i : I := ⟨n,hn.1.trans_lt ht'.2⟩
    have m : ρ n < |t - c n| := e.2 i
    rw [abs_of_nonneg (sub_nonneg.mpr hn.1)] at m
    linarith [hn.2]
  obtain ⟨F,hF,fb,avoid,transfer⟩ := patch iso hy hb hd (flat b hb0) (flat L hL0)
    hr hc hu ht disk proj cover
  refine ⟨b,hb,δ,F,hd,flat b hb0,flat L hL0,⟨L-b + Real.pi * ∑' i, p i,?_⟩,
    hF,fb,⟨r/4,by positivity,avoid⟩,transfer⟩
  intro n x mx hx hxn
  simp only [δ,graphDist T hi]
  exact len n x mx hx hxn

end
end JointExpansions.AN14
