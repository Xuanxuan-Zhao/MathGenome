import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.AttractingUnstable
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_04
open Set Filter Metric
open scoped Topology Interval
noncomputable section
namespace FourVolumes.EQ02.Clock
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {ref : ℝ → E}

private lemma frozen (h : StabilityReference U f ref)
    (hl : LocalStateLipschitzOnTime (Ici 0) U f) :
    ∃ V : Set (ℝ × E), ∃ g : ℝ → E → E,
      IsOpen V ∧ ContinuousOn (Function.uncurry g) V ∧
      LocalStateLipschitzOnTime univ V g ∧
      (∀ t, (t,0) ∈ V ∧ g t 0 = 0) ∧
      (∀ t x, (t,x) ∈ ErrorDomain U ref ↔ 0 ≤ t ∧ (t,x) ∈ V) ∧
      ∀ t ≥ 0, g t = ErrorField f ref t := by
  let r := fun t : ℝ => max t 0
  have cr : Continuous r := continuous_id.max continuous_const
  have hr : ∀ t, r t ∈ Ici (0:ℝ) := fun t => le_max_right t 0
  have ct : Continuous (fun t => ref (r t)) :=
    h.2.2.2.2.1.comp_continuous cr hr
  let F := fun p : ℝ × E => (r p.1, ref (r p.1) + p.2)
  have cf : Continuous F := (cr.comp continuous_fst).prodMk
    ((ct.comp continuous_fst).add continuous_snd)
  let V := F ⁻¹' U
  have vo : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have ht : Tendsto F (𝓝 p) (𝓝[Ici 0 ×ˢ univ] (F p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cf.continuousAt, Eventually.of_forall fun q =>
        ⟨hr _, mem_univ _⟩⟩
    exact ht (h.1.2 _ hp)
  refine ⟨V, fun t => ErrorField f ref (r t), vo, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h.2.1.comp cf.continuousOn (fun _ hx => hx)).sub
      ((h.2.2.2.2.2.1.comp_continuous cr hr).comp continuous_fst).continuousOn
  · rintro ⟨⟨t,x⟩,p⟩ hx
    obtain ⟨_,A,hA,B,hB,D,hD,_,sub,L,hL,lip⟩ := hl (F (t,x),p) hx
    have ta : r ⁻¹' A ∈ 𝓝 t :=
      (show Tendsto r (𝓝 t) (𝓝[Ici 0] (r t)) from
        tendsto_nhdsWithin_iff.mpr ⟨cr.continuousAt, Eventually.of_forall hr⟩) hA
    obtain ⟨S,hS,W,hW,sw⟩ := mem_nhds_prod_iff.mp
      (show F ⁻¹' (A ×ˢ B) ∈ 𝓝 (t,x) from
        inter_mem (show Prod.fst ⁻¹' (r ⁻¹' A) ∈ 𝓝 (t,x) from continuous_fst.continuousAt.preimage_mem_nhds ta)
          (show (Prod.snd ∘ F) ⁻¹' B ∈ 𝓝 (t,x) from (continuous_snd.comp cf).continuousAt.preimage_mem_nhds hB))
    refine ⟨mem_univ _, S, mem_nhdsWithin_of_mem_nhds hS, W,hW,D,hD,
      subset_univ _, fun q hq => @sub (F q.1,q.2) ⟨sw hq.1,hq.2⟩, L,hL,?_⟩
    intro v hv y hy z hz q hq
    have h1 : F (v,y) ∈ A ×ˢ B := sw ⟨hv,hy⟩
    have h2 : F (v,z) ∈ A ×ˢ B := sw ⟨hv,hz⟩
    simpa only [F, ErrorField, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using
      lip _ h1.1 _ h1.2 _ h2.2 q hq
  · intro t
    simp [V,F,ErrorField,h.2.2.2.1 _ (hr t)]
  · intro t x
    by_cases ht : 0 ≤ t <;> simp [ErrorDomain,V,F,r,ht]
  · intro t ht
    simp [r,ht]

private lemma ambientBound {V : Set (ℝ × E)} {g : ℝ → E → E}
    (vo : IsOpen V) (cg : ContinuousOn (Function.uncurry g) V)
    (lg : LocalStateLipschitzOnTime univ V g)
    (hz : ∀ t, (t,0) ∈ V ∧ g t 0 = 0) (b : ℝ) (hb : 0 < b) :
    ∃ K d : ℝ, 0 < K ∧ 0 < d ∧ ∀ I z, MaximalClassicalSolution V g I z →
      ∀ t ∈ Icc 0 b, t ∈ I → ‖z t‖ < d →
        Icc 0 b ⊆ I ∧ ∀ v ∈ Icc 0 b, ‖z v‖ ≤ K * ‖z t‖ := by
  have sub : Icc 0 b ×ˢ ({0} : Set E) ⊆ V := by
    rintro ⟨v,x⟩ ⟨_,hx⟩
    change x = 0 at hx
    subst x
    exact (hz v).1
  obtain ⟨A,B,_,bo,ha,hB,ab⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton vo sub
  obtain ⟨ρ,hρ,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (bo.mem_nhds (hB (mem_singleton (0:E))))
  let D := {p : ℝ × E | p.1 ∈ Icc 0 b ∧ ‖p.2 - (0:E)‖ ≤ ρ}
  have de : D = Icc 0 b ×ˢ closedBall (0:E) ρ := by
    ext p
    simp [D,dist_eq_norm]
  have dv : D ⊆ V := de ▸ Set.Subset.trans (Set.prod_mono ha hball) ab
  have dc : IsCompact D := by
    rw [de]
    exact isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨L,hL,lip⟩ := C01_05.compactBound {p : (ℝ × E) × Unit | p.1 ∈ V}
    (fun t x _ => g t x) (vo.preimage continuous_fst)
    (cg.comp continuous_fst.continuousOn (fun _ h => h)) lg (D ×ˢ univ)
    (fun _ h => dv h.1) (dc.prod isCompact_univ)
  have zero : ClassicalSolution V g (Icc 0 b) (fun _ => 0) := by
    refine ⟨⟨ordConnected_Icc,0,left_mem_Icc.mpr hb.le,b,right_mem_Icc.mpr hb.le,hb.ne⟩,
      fun t _ => (hz t).1,continuousOn_const,?_,?_⟩
    · exact continuousOn_const.congr (fun t _ => (hz t).2)
    · intro t _
      rw [(hz t).2]
      exact (hasDerivAt_const t (0:E)).hasDerivWithinAt
  let K := Real.exp (L * (b-0))
  have hk : 0 < K := Real.exp_pos _
  refine ⟨K,ρ/2/K,hk,by positivity,?_⟩
  intro I z hm t ht hi hd
  have ne : D.Nonempty := ⟨(t,0),ht,by simp [hρ.le]⟩
  have bd : K * ‖z t‖ < ρ/2 := by rw [mul_comm]; exact (lt_div_iff₀ hk).mp hd
  have lp : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → ‖g v x - g v y‖ ≤ L * ‖x-y‖ :=
    fun v x y hx hy => lip v x y () ⟨hx,trivial⟩ ⟨hy,trivial⟩
  have H := tubePersistence (η := z t) vo cg cg zero hρ hL ht dv lp
  simp only [D,sub_zero] at ne
  simp only [sub_self,norm_zero,ne.image_const,csSup_singleton,mul_zero,add_zero,sub_zero] at H
  simp only [K,sub_zero] at bd ⊢
  exact (H bd).2 I z hm ⟨hi,rfl⟩

private lemma segment (h : StabilityReference U f ref)
    (hl : LocalStateLipschitzOnTime (Ici 0) U f) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ K d : ℝ, 0 < K ∧ 0 < d ∧ ∀ I z,
      MaximalClassicalSolution (ErrorDomain U ref) (ErrorField f ref) I z →
      t ∈ I → ‖z t‖ < d → uIcc s t ⊆ I ∧ ∀ v ∈ uIcc s t, ‖z v‖ ≤ K * ‖z t‖ := by
  obtain ⟨V,g,vo,cg,lg,hz,dom,eq⟩ := frozen h hl
  let b := max s t + 1
  have mb : max s t ≤ b := (lt_add_one _).le
  obtain ⟨K,d,hk,hd,bd⟩ := ambientBound vo cg lg hz b
    (lt_of_le_of_lt (hs.trans (le_max_left s t)) (lt_add_one _))
  refine ⟨K,d,hk,hd,?_⟩
  intro I z hm hi hz0
  have ti : I ⊆ Ici 0 := fun v hv => (hm.1.2.1 v hv).1
  have az : ClassicalSolution V g I z := by
    refine ⟨hm.1.1,fun v hv => ((dom _ _).mp (hm.1.2.1 v hv)).2,hm.1.2.2.1,?_,?_⟩
    · exact hm.1.2.2.2.1.congr fun v hv => by rw [eq v (ti hv)]
    · intro v hv
      rw [eq v (ti hv)]
      exact hm.1.2.2.2.2 v hv
  obtain ⟨J,y,my,⟨ij,ey⟩,_⟩ := az.exists_maximal_extension vo cg
  have incl : I ⊆ J ∩ Ici 0 := subset_inter ij ti
  have back : J ∩ Ici 0 ⊆ I := by
    apply hm.2 _ y _ ⟨incl,ey⟩
    refine ⟨⟨my.1.1.1.inter ordConnected_Ici,hm.1.1.2.mono incl⟩,
      fun v hv => (dom _ _).mpr ⟨hv.2,my.1.2.1 v hv.1⟩,
      my.1.2.2.1.mono inter_subset_left,?_,?_⟩
    · exact (my.1.2.2.2.1.mono inter_subset_left).congr fun v hv => by rw [← eq v hv.2]
    · intro v hv
      rw [← eq v hv.2]
      exact (my.1.2.2.2.2 v hv.1).mono inter_subset_left
  obtain ⟨cov,bound⟩ := bd J y my t ⟨ht,(le_max_right s t).trans mb⟩ (ij hi)
    (by rwa [ey hi])
  have small : uIcc s t ⊆ Icc 0 b := Icc_subset_Icc (le_min hs ht) mb
  have full : uIcc s t ⊆ I := fun v hv => back ⟨cov (small hv),(small hv).1⟩
  refine ⟨full,fun v hv => ?_⟩
  rw [← ey (full hv),← ey hi]
  exact bound v (small hv)

private lemma transferBound {s t v α K C x : ℝ} (ha : 0 < α) (hk : 0 < K)
    (hc : 0 < C) (hx : 0 ≤ x) :
    let B := K * max 1 C * Real.exp (α * |t-s|) * Real.exp (-α * (v-t)) * x
    (v ≤ s → K*x ≤ B) ∧ C * Real.exp (-α * (v-s)) * (K*x) ≤ B := by
  dsimp only
  have aux : s-t ≤ |t-s| := by simpa using (neg_le_abs (t-s))
  have he : -α * (v-s) ≤ α * |t-s| + -α * (v-t) := by
    nlinarith [mul_le_mul_of_nonneg_left aux ha.le]
  rw [mul_assoc (K * max 1 C), ← Real.exp_add]
  constructor
  · intro hv
    have hp : 1 ≤ Real.exp (α * |t-s| + -α * (v-t)) :=
      Real.one_le_exp_iff.mpr ((mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha.le)
        (sub_nonpos.mpr hv)).trans he)
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right hk.le (le_max_left 1 C)).trans
        (le_mul_of_one_le_right (by positivity) hp)) hx
  · calc
      _ = K * C * Real.exp (-α * (v-s)) * x := by ring
      _ ≤ _ := by
        gcongr
        · exact le_max_right _ _

theorem changeClock : Specs.FourVolumes.EQ02.changeClockType.{u} := by
  intro E _ _ _ U f ref h hl s t hs ht V g
  obtain ⟨K,d,hk,hd,seg⟩ := segment h hl s t hs ht
  have move : ∀ (r : ℝ) (P : (ℝ → E) → Prop), AllFutureBranches V g s r P →
      AllFutureBranches V g t (min d (r/K)) (fun z => P z ∧ K * ‖z t‖ < r ∧
        ∀ v ∈ uIcc s t, ‖z v‖ ≤ K * ‖z t‖) := by
    intro r P H I z hm hi hz
    obtain ⟨cov,bound⟩ := seg I z hm hi (lt_min_iff.mp hz).1
    have lt : K * ‖z t‖ < r := by
      rw [mul_comm]
      exact (lt_div_iff₀ hk).mp (lt_min_iff.mp hz).2
    obtain ⟨ex,p⟩ := H I z hm (cov left_mem_uIcc) ((bound s left_mem_uIcc).trans_lt lt)
    refine ⟨?_,p,lt,bound⟩
    intro v hv
    exact (le_total s v).elim (fun h => ex h) (fun h => cov (mem_uIcc_of_ge hv h))
  have decay : ∀ r C α : ℝ, 0 < r → 0 < C → 0 < α → ExponentialEstimateAt V g s r C α →
        ∃ δ : ℝ, 0 < δ ∧ ExponentialEstimateAt V g t δ
          (K * max 1 C * Real.exp (α * |t - s|)) α := by
    intro r C α hr hc ha H
    refine ⟨min d (r/K),lt_min hd (div_pos hr hk),?_⟩
    intro I z hm hi hz
    obtain ⟨ex,p,_,bound⟩ := move r _ H I z hm hi hz
    refine ⟨ex,?_⟩
    intro v hv
    have B := transferBound (s := s) (t := t) (v := v) ha hk hc (norm_nonneg (z t))
    rcases le_total v s with hvs | hsv
    · exact (bound v (mem_uIcc_of_ge hv hvs)).trans (B.1 hvs)
    · exact (p v hsv).trans ((mul_le_mul_of_nonneg_left
        (bound s left_mem_uIcc) (by positivity)).trans B.2)
  refine ⟨?_,?_,?_,K,hk,⟨d,hd,seg⟩,decay⟩
  · intro H
    refine ⟨ht,?_⟩
    intro ε he
    obtain ⟨r,hr,p⟩ := H.2 ε he
    refine ⟨min (min d (r/K)) (ε/K),lt_min (lt_min hd (div_pos hr hk)) (div_pos he hk),?_⟩
    intro I z hm hi hz
    obtain ⟨ex,q,_,bound⟩ := move r _ p I z hm hi (lt_min_iff.mp hz).1
    refine ⟨ex,?_⟩
    intro v hv
    rcases le_total v s with hvs | hsv
    · apply (bound v (mem_uIcc_of_ge hv hvs)).trans_lt
      rw [mul_comm]
      exact (lt_div_iff₀ hk).mp (lt_min_iff.mp hz).2
    · exact q v hsv
  · rintro ⟨_,r,hr,p⟩
    refine ⟨ht,min d (r/K),lt_min hd (div_pos hr hk),?_⟩
    intro I z hm hi hz
    obtain ⟨ex,q,_⟩ := move r _ p I z hm hi hz
    exact ⟨ex,q⟩
  · rintro ⟨_,r,C,α,hr,hc,ha,H⟩
    obtain ⟨δ,hδ,p⟩ := decay r C α hr hc ha H
    exact ⟨ht,δ,K * max 1 C * Real.exp (α * |t - s|),α,hδ,by positivity,ha,p⟩

end FourVolumes.EQ02.Clock
