import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MotionQuotients
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaPlane
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicDensity
import Mathlib.Analysis.Complex.LocallyUniformLimit

open D12Complex Filter Function Metric Set
open Specs.YeChenExp.MotionQuotients Specs.YeChenExp.MotionExtension
open scoped Topology

noncomputable section

namespace YeChenExp

private def chordRatio (b c d : ℂ) : ℝ := dist d b / dist c b

private theorem chordRatio_norm (b c d : ℂ) :
    chordRatio b c d = ‖(d - b) / (c - b)‖ := by
  simp only [chordRatio, Complex.norm_div, dist_eq_norm]

private theorem motion_chordRatio (h : ℂ → ℂ → ℂ) (t b c d : ℂ) :
    chordRatio (h t b) (h t c) (h t d) = ‖motionQuotient h b c d t‖ := by
  exact chordRatio_norm ..

private structure ChordControl (P K : Set ℂ) (h : ℂ → ℂ → ℂ) : Prop where
  small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, c ≠ b → chordRatio b c d < δ →
      ∀ t ∈ K, chordRatio (h t b) (h t c) (h t d) < ε
  bounded : ∀ M : ℝ, 0 < M → ∃ B : ℝ, 0 < B ∧
    ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, c ≠ b → chordRatio b c d ≤ M →
      ∀ t ∈ K, chordRatio (h t b) (h t c) (h t d) ≤ B

private theorem periodic_chordControl {a t₀ : ℂ} {r : ℝ} {h : ℂ → ℂ → ℂ}
    (hbase : t₀ ∈ ball a r) (hm : IsPeriodicMotion (ball a r) t₀ h)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ ball a r) :
    ChordControl (periodicLocus t₀) K h := by
  have smallTriple (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ b c d, DistinctPeriodicTriple t₀ b c d →
        chordRatio b c d < δ →
        ∀ t ∈ K, chordRatio (h t b) (h t c) (h t d) < ε := by
    by_contra! hn
    have witnesses (n : ℕ) := hn (1 / ((n : ℝ) + 1)) (by positivity)
    choose b c d htr hr t ht hlarge using witnesses
    have hzero : Tendsto (fun n => ‖(d n - b n) / (c n - b n)‖) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
      intro n
      rw [← chordRatio_norm]
      exact (hr n).le
    have hlim := motionQuotient_tendsto_zero a r t₀ h hbase hm b c d htr hzero
    have hlimK := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hlim K hKU hK
    obtain ⟨n, hn'⟩ := (Metric.tendstoUniformlyOn_iff.mp hlimK ε hε).exists
    have hnear := hn' (t n) (ht n)
    have hfar := hlarge n
    rw [motion_chordRatio] at hfar
    exact (not_lt_of_ge (hfar)) (by simpa [dist_comm] using hnear)
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ b ∈ periodicLocus t₀, ∀ c ∈ periodicLocus t₀, ∀ d ∈ periodicLocus t₀,
        c ≠ b → chordRatio b c d < δ →
        ∀ t ∈ K, chordRatio (h t b) (h t c) (h t d) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := smallTriple ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
    intro b hb c hc d hd hcb hratio t ht
    rcases eq_or_ne d b with rfl | hdb
    · simpa [chordRatio] using hε
    rcases eq_or_ne d c with rfl | hdc
    · simp [chordRatio, dist_ne_zero.mpr hcb, not_lt_of_ge (min_le_right δ 1)] at hratio
    exact hsmall b c d ⟨hb, hc, hd, hcb, hdb, hdc⟩
      (hratio.trans_le (min_le_left δ 1)) t ht
  refine ⟨hsmall, ?_⟩
  intro M hM
  obtain ⟨δ, hδ, hnear⟩ := hsmall 1 zero_lt_one
  obtain ⟨L, B, _, hbounds⟩ :=
    motionQuotient_bounds a r t₀ h hbase hm K hK hKU (min δ M) M
      (lt_min hδ hM) (min_le_right δ M)
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro b hb c hc d hd hcb hratio t ht
  by_cases hlt : chordRatio b c d < δ
  · exact (hnear b hb c hc d hd hcb hlt t ht).le.trans (le_max_left ..)
  rcases eq_or_ne d b with rfl | hdb
  · simp [chordRatio, zero_le_one.trans (le_max_left 1 B)]
  rcases eq_or_ne d c with rfl | hdc
  · simp [chordRatio, dist_ne_zero.mpr ((hm.2 t (hKU ht)).injOn.ne hc hb hcb)]
  have hbc := hbounds b c d ⟨hb, hc, hd, hcb, hdb, hdc⟩
    (by rw [← chordRatio_norm]; exact ⟨(min_le_left δ M).trans (le_of_not_gt hlt), hratio⟩) t ht
  rw [motion_chordRatio]
  exact hbc.2.trans (le_max_right ..)

private theorem dense_exists_ne {P : Set ℂ} (hP : Dense P) (x : ℂ) :
    ∃ p ∈ P, p ≠ x := by
  have hn : ({x} : Set ℂ)ᶜ.Nonempty := ⟨x + 1, by simp⟩
  obtain ⟨p, hp, hp'⟩ := hP.exists_mem_open isClosed_singleton.isOpen_compl hn
  exact ⟨p, hp, hp'⟩

/-- Near a fixed center, chords in the dense set have uniformly small image
lengths on each compact parameter set. -/
private theorem close_images {P K : Set ℂ} {h : ℂ → ℂ → ℂ}
    (hP : Dense P) (ctrl : ChordControl P K h)
    (hinj : ∀ t ∈ K, InjOn (h t) P)
    (href : ∀ p q : ℂ, p ∈ P → q ∈ P → ∃ A : ℝ, 0 < A ∧
      ∀ t ∈ K, dist (h t p) (h t q) ≤ A)
    (x : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ P ∩ ball x δ, ∀ d ∈ P ∩ ball x δ,
      ∀ t ∈ K, dist (h t d) (h t b) < ε := by
  obtain ⟨p, hp, hpx⟩ := dense_exists_ne hP x
  obtain ⟨q, hq, hqp⟩ := dense_exists_ne hP p
  let D := dist p x
  have hD : 0 < D := dist_pos.mpr hpx
  have hqp' : 0 < dist q p := dist_pos.mpr hqp
  obtain ⟨B, hB, hbound⟩ := ctrl.bounded ((1 + D) / dist q p) (by positivity)
  obtain ⟨A, hA, hA_bound⟩ := href q p hq hp
  obtain ⟨η, hη, hsmall⟩ := ctrl.small (ε / (B * A)) (by positivity)
  refine ⟨min 1 (min (D / 2) (η * D / 4)), by positivity, ?_⟩
  rintro b ⟨hb, hbx⟩ d ⟨hd, hdx⟩ t ht
  rw [mem_ball] at hbx hdx
  have hb1 := hbx.trans_le (min_le_left ..)
  have hbx' := hbx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbη := hbx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdη := hdx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpb : D / 2 < dist p b := by linarith [dist_triangle p b x]
  have hpbne : p ≠ b :=
    dist_pos.mp ((by positivity : 0 < D / 2).trans hpb)
  have hb_bound : chordRatio p q b ≤ (1 + D) / dist q p := by
    unfold chordRatio
    apply div_le_div_of_nonneg_right _ (le_of_lt hqp')
    linarith [dist_triangle b x p, dist_comm x p]
  have hden : 0 < dist (h t q) (h t p) := dist_pos.mpr ((hinj t ht).ne hq hp hqp)
  have himage := (div_le_iff₀ hden).mp (hbound p hp q hq b hb hqp hb_bound t ht)
  have himage' : dist (h t p) (h t b) ≤ B * A := by
    rw [dist_comm]
    exact himage.trans (mul_le_mul_of_nonneg_left (hA_bound t ht) hB.le)
  have hratio : chordRatio b p d < η := by
    unfold chordRatio
    apply (div_lt_iff₀ ((by positivity : 0 < D / 2).trans hpb)).2
    have htri := dist_triangle d x b
    rw [dist_comm x b] at htri
    have hmul := mul_lt_mul_of_pos_left hpb hη
    linarith
  have hlt := (div_lt_iff₀ (dist_pos.mpr ((hinj t ht).ne hp hb hpbne))).1
    (hsmall b hb p hp d hd hpbne hratio t ht)
  exact hlt.trans_le (by
    calc
      ε / (B * A) * dist (h t p) (h t b) ≤ ε / (B * A) * (B * A) :=
        mul_le_mul_of_nonneg_left himage' (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity))


private theorem chordRatio_swap (b c d : ℂ) :
    chordRatio b d c = (chordRatio b c d)⁻¹ := by
  simp only [chordRatio, inv_div]

private theorem inverse_chordControl {P Q K : Set ℂ} {h : ℂ → ℂ → ℂ} {t : ℂ}
    (ctrl : ChordControl P K h) (ht : t ∈ K) (hb : BijOn (h t) P Q) :
    ChordControl Q {t} (fun _ => invFunOn (h t) P) := by
  let g := invFunOn (h t) P
  have hg : MapsTo g Q P := hb.surjOn.mapsTo_invFunOn
  have hright : RightInvOn g (h t) Q := hb.surjOn.rightInvOn_invFunOn
  have hne x y (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y) : g x ≠ g y := by
    intro e
    exact hxy ((hright hx).symm.trans ((congrArg (h t) e).trans (hright hy)))
  have hpos (b c d : ℂ) (hcb : c ≠ b) (hdb : d ≠ b) : 0 < chordRatio b c d :=
    div_pos (dist_pos.mpr hdb) (dist_pos.mpr hcb)
  constructor
  · intro ε hε
    obtain ⟨B, hB, hbound⟩ := ctrl.bounded ε⁻¹ (inv_pos.mpr hε)
    refine ⟨B⁻¹, inv_pos.mpr hB, ?_⟩
    intro b hb' c hc d hd hcb hsmall _ _
    change chordRatio (g b) (g c) (g d) < ε
    by_contra! hlarge
    have hdb : d ≠ b := by
      rintro rfl
      simp [chordRatio, not_le_of_gt hε] at hlarge
    have hratio := inv_anti₀ hε hlarge
    rw [← chordRatio_swap] at hratio
    have hh := hbound (g b) (hg hb') (g d) (hg hd) (g c) (hg hc)
      (hne d b hd hb' hdb) hratio t ht
    rw [hright hb', hright hd, hright hc, chordRatio_swap] at hh
    exact (not_le_of_gt ((lt_inv_comm₀ (hpos b c d hcb hdb) hB).mp hsmall)) hh
  · intro M hM
    obtain ⟨δ, hδ, hsmall⟩ := ctrl.small M⁻¹ (inv_pos.mpr hM)
    refine ⟨δ⁻¹, inv_pos.mpr hδ, ?_⟩
    intro b hb' c hc d hd hcb hbound _ _
    change chordRatio (g b) (g c) (g d) ≤ δ⁻¹
    by_contra! hlarge
    have hdb : d ≠ b := by
      rintro rfl
      simp [chordRatio, not_lt_of_ge (inv_nonneg.mpr hδ.le)] at hlarge
    have hratio := inv_lt_of_inv_lt₀ hδ hlarge
    rw [← chordRatio_swap] at hratio
    have hh := hsmall (g b) (hg hb') (g d) (hg hd) (g c) (hg hc)
      (hne d b hd hb' hdb) hratio t ht
    rw [hright hb', hright hd, hright hc, chordRatio_swap] at hh
    exact (not_lt_of_ge (inv_anti₀ (hpos b c d hcb hdb) hbound)) hh

private theorem dense_extension {P : Set ℂ} {g : ℂ → ℂ} (hP : Dense P)
    (hloc : ∀ x (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ b ∈ P ∩ ball x δ, ∀ d ∈ P ∩ ball x δ, dist (g d) (g b) < ε) :
    Continuous (hP.extend fun z : P => g z) ∧ EqOn (hP.extend fun z : P => g z) g P := by
  let u : P → ℂ := fun z => g z
  have hlim (x : ℂ) : ∃ y, Tendsto u (comap ((↑) : P → ℂ) (𝓝 x)) (𝓝 y) := by
    apply CompleteSpace.complete
    have := hP.comap_val_nhds_neBot x
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hloc x ε hε
    let W : Set P := ((↑) : P → ℂ) ⁻¹' ball x δ
    refine ⟨u '' W, image_mem_map (preimage_mem_comap (ball_mem_nhds x hδ)), ?_⟩
    rintro _ ⟨b, hb, rfl⟩ _ ⟨d, hd', rfl⟩
    exact hd d ⟨d.property, hd'⟩ b ⟨b.property, hb⟩
  refine ⟨hP.continuous_extend hlim, ?_⟩
  intro x hx
  apply hP.extend_eq_at (x := ⟨x, hx⟩)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hloc x ε hε
  exact ⟨δ, hδ, fun y hy => hd x ⟨hx, mem_ball_self hδ⟩ y ⟨y.property, hy⟩⟩

private theorem periodic_mapsTo (c : ℂ) : MapsTo (f c) (periodicLocus c) (periodicLocus c) := by
  rintro z ⟨n, hn, he⟩
  refine ⟨n, hn, ?_⟩
  change (f c)^[n] (f c z) = f c z
  change (f c)^[n] z = z at he
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', he]


private theorem compact_reference_bound {a t₀ : ℂ} {r : ℝ} {h : ℂ → ℂ → ℂ}
    (hm : IsPeriodicMotion (ball a r) t₀ h)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ ball a r)
    (p q : ℂ) (hp : p ∈ periodicLocus t₀) (hq : q ∈ periodicLocus t₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ K, dist (h t p) (h t q) ≤ A := by
  have cp : ContinuousOn (fun t => h t p) K :=
    fun t ht => ((hm.1 p hp).2.2 t (hKU ht)).continuousAt.continuousWithinAt
  have cq : ContinuousOn (fun t => h t q) K :=
    fun t ht => ((hm.1 q hq).2.2 t (hKU ht)).continuousAt.continuousWithinAt
  have cdist : ContinuousOn (fun t => dist (h t p) (h t q)) K :=
    fun t ht => (cp t ht).dist (cq t ht)
  obtain ⟨A, hA⟩ := hK.bddAbove_image cdist
  exact ⟨max 1 A, zero_lt_one.trans_le (le_max_left ..),
    fun t ht => (hA (mem_image_of_mem _ ht)).trans (le_max_right ..)⟩

private theorem local_uniform_approximation {P U : Set ℂ} {h H : ℂ → ℂ → ℂ}
    (hP : Dense P) (hU : IsOpen U)
    (hcont : ∀ t ∈ U, Continuous (H t))
    (heq : ∀ t ∈ U, EqOn (H t) (h t) P)
    (hclose : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ x ε, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ P ∩ ball x δ, ∀ d ∈ P ∩ ball x δ,
        ∀ t ∈ K, dist (h t d) (h t b) < ε)
    {x : ℂ} {z : ℕ → ℂ} (hz : ∀ n, z n ∈ P) (hzlim : Tendsto z atTop (𝓝 x)) :
    TendstoLocallyUniformlyOn (fun n t => h t (z n)) (fun t => H t x) atTop U := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2
  intro K hKU hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := hclose K hK hKU x (ε / 2) (by positivity)
  filter_upwards [hzlim.eventually (ball_mem_nhds x hδ)] with n hn
  intro t ht
  have hclosed : IsClosed {y : ℂ | dist (H t y) (h t (z n)) ≤ ε / 2} :=
    isClosed_le ((hcont t (hKU ht)).dist continuous_const) continuous_const
  have hsub : P ∩ ball x δ ⊆ {y : ℂ | dist (H t y) (h t (z n)) ≤ ε / 2} := by
    rintro y hy
    change dist (H t y) (h t (z n)) ≤ ε / 2
    rw [heq t (hKU ht) hy.1]
    exact (hnear (z n) ⟨hz n, hn⟩ y hy t ht).le
  have hx := (isOpen_ball.closure_inter (s := P)) ⟨hP x, mem_ball_self hδ⟩
  exact (closure_minimal hsub hclosed hx).trans_lt (half_lt_self hε)

private theorem extend_circle_bound {P : Set ℂ} {g G : ℂ → ℂ} (hP : Dense P)
    (hg : InjOn g P) (hG : Continuous G) (heq : EqOn G g P)
    {B : ℝ}
    (hbound : ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, c ≠ b → chordRatio b c d ≤ 2 →
      chordRatio (g b) (g c) (g d) ≤ B) :
    ∀ (z : ℂ) (s : ℝ), 0 < s → ∀ u ∈ sphere z s, ∀ v ∈ sphere z s,
      dist (G u) (G z) ≤ B * dist (G v) (G z) := by
  let W : Set (ℂ × ℂ × ℂ) := {p | dist p.2.2 p.1 < 2 * dist p.2.1 p.1}
  let F : Set (ℂ × ℂ × ℂ) :=
    {p | dist (G p.2.2) (G p.1) ≤ B * dist (G p.2.1) (G p.1)}
  have hW : IsOpen W := isOpen_lt (continuous_snd.snd.dist continuous_fst)
    (continuous_const.mul (continuous_snd.fst.dist continuous_fst))
  have hF : IsClosed F := isClosed_le
    ((hG.comp continuous_snd.snd).dist (hG.comp continuous_fst))
    (continuous_const.mul ((hG.comp continuous_snd.fst).dist (hG.comp continuous_fst)))
  have hsub : (P ×ˢ (P ×ˢ P)) ∩ W ⊆ F := by
    rintro ⟨b, c, d⟩ ⟨⟨hb, hc, hd⟩, hw⟩
    change dist d b < 2 * dist c b at hw
    change dist (G d) (G b) ≤ B * dist (G c) (G b)
    have hcb : c ≠ b := by
      rintro rfl
      simp only [dist_self, mul_zero] at hw
      exact (not_lt_of_ge dist_nonneg) hw
    rw [heq hd, heq hb, heq hc]
    have hbcd := hbound b hb c hc d hd hcb ((div_le_iff₀ (dist_pos.mpr hcb)).2 hw.le)
    exact (div_le_iff₀ (dist_pos.mpr (hg.ne hc hb hcb))).mp hbcd
  intro z s hs u hu v hv
  have hp : (z, v, u) ∈ W := by
    change dist u z < 2 * dist v z
    rw [mem_sphere.mp hu, mem_sphere.mp hv]
    linarith
  exact closure_minimal hsub hF (hW.closure_inter ⟨(hP.prod (hP.prod hP)) _, hp⟩)

theorem extend_periodicMotion : extend_periodicMotion_type := by
  intro a r t₀ h
  dsimp only
  intro hbase hm hdense hconj
  let P := periodicLocus t₀
  have hP : Dense P := hdense t₀ hbase
  let H : ℂ → ℂ → ℂ := fun t => hP.extend fun z : P => h t z
  have hclose (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ball a r) :=
    close_images hP (periodic_chordControl hbase hm hK hKU)
      (fun t ht => (hm.2 t (hKU ht)).injOn) (compact_reference_bound hm hK hKU)
  have hslice (t : ℂ) (ht : t ∈ ball a r) : Continuous (H t) ∧ EqOn (H t) (h t) P := by
    apply dense_extension hP
    intro x ε hε
    obtain ⟨δ, hδ, hn⟩ := hclose {t} isCompact_singleton (singleton_subset_iff.2 ht) x ε hε
    exact ⟨δ, hδ, fun b hb d hd => hn b hb d hd t (mem_singleton t)⟩
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · apply (hslice t₀ hbase).1.ext_on hP continuous_id
    intro z hz
    exact ((hslice t₀ hbase).2 hz).trans (hm.1 z hz).1
  · intro x
    obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp (hP x)
    have hu := local_uniform_approximation hP isOpen_ball
      (fun t ht => (hslice t ht).1) (fun t ht => (hslice t ht).2) hclose hz hlim
    have hd := hu.differentiableOn (Eventually.of_forall fun n t ht =>
      ((hm.1 (z n) (hz n)).2.2 t ht).differentiableWithinAt) isOpen_ball
    exact ⟨isOpen_ball, fun t ht => (hd t ht).differentiableAt (isOpen_ball.mem_nhds ht)⟩
  · intro t ht
    obtain ⟨hc, heq⟩ := hslice t ht
    refine ⟨heq, fun g hg hge => hg.ext_on hP hc (hge.trans heq.symm), ?_, ?_⟩
    · let Q := periodicLocus t
      let g := invFunOn (h t) P
      have hQ : Dense Q := hdense t ht
      have hb := hm.2 t ht
      have hmaps : MapsTo g Q P := hb.surjOn.mapsTo_invFunOn
      have hinv : InvOn g (h t) P Q := hb.invOn_invFunOn
      have hginj : InjOn g Q := hinv.2.injOn
      have hinvCtrl := inverse_chordControl
        (periodic_chordControl hbase hm isCompact_singleton (singleton_subset_iff.2 ht))
        (mem_singleton t) hb
      let G := hQ.extend fun z : Q => g z
      have hG : Continuous G ∧ EqOn G g Q := by
        apply dense_extension hQ
        intro x ε hε
        obtain ⟨δ, hδ, hnear⟩ := close_images hQ hinvCtrl
          (fun _ _ => hginj)
          (fun p q _ _ => ⟨dist (g p) (g q) + 1, by positivity, fun _ _ => by linarith⟩)
          x ε hε
        exact ⟨δ, hδ, fun b hb d hd => hnear b hb d hd t (mem_singleton t)⟩
      have hleft : G ∘ H t = id := by
        apply (hG.1.comp hc).ext_on hP continuous_id
        intro z hz
        change G (H t z) = z
        rw [heq hz, hG.2 (hb.mapsTo hz)]
        exact hinv.1 hz
      have hright : H t ∘ G = id := by
        apply (hc.comp hG.1).ext_on hQ continuous_id
        intro z hz
        change H t (G z) = z
        rw [hG.2 hz, heq (hmaps hz)]
        exact hinv.2 hz
      let e : ℂ ≃ₜ ℂ :=
        { toFun := H t
          invFun := G
          left_inv := fun z => congrFun hleft z
          right_inv := fun z => congrFun hright z
          continuous_toFun := hc
          continuous_invFun := hG.1 }
      exact ⟨e, e.onePointCongr, fun _ => rfl, rfl, fun _ => rfl⟩
    · have hcf (c : ℂ) : Continuous (f c) := continuous_const.mul Complex.continuous_exp
      have he : H t ∘ f t₀ = f t ∘ H t := by
        apply (hc.comp (hcf t₀)).ext_on hP ((hcf t).comp hc)
        intro z hz
        change H t (f t₀ z) = f t (H t z)
        rw [heq (periodic_mapsTo t₀ hz), heq hz]
        exact hconj t ht z hz
      exact congrFun he
  · intro K hK hKU
    obtain ⟨B, _, hB⟩ := (periodic_chordControl hbase hm hK hKU).bounded 2 (by norm_num)
    refine ⟨max 1 B, le_max_left .., ?_⟩
    intro t ht
    obtain ⟨hc, heq⟩ := hslice t (hKU ht)
    exact extend_circle_bound hP (hm.2 t (hKU ht)).injOn hc heq
      (fun b hb c hc d hd hne hr => (hB b hb c hc d hd hne hr t ht).trans (le_max_right ..))

theorem exists_extended_periodicMotion : exists_extended_periodicMotion_type := by
  intro a r hr hclosure hrep t₀ ht₀
  obtain ⟨h, _, hhol, hbij, _, hconj, _⟩ := periodicMotion a r hr hclosure hrep t₀ ht₀
  have hm : IsPeriodicMotion (ball a r) t₀ h := ⟨hhol, hbij⟩
  have hdense (t : ℂ) (ht : t ∈ ball a r) : Dense (periodicLocus t) := by
    have ht' : t ≠ 0 := hclosure (subset_closure ht)
    have hJ := julia_eq_univ_of_all_periodic_repelling t ht' (hrep t ht)
    have hrp := repelling_periodic_dense ht'
    have hsub : {z | ∃ p : ℕ, Repelling t p z} ⊆ periodicLocus t := by
      rintro z ⟨n, hn⟩
      exact ⟨n, hn.1⟩
    intro z
    apply closure_mono hsub
    change z ∈ closure {z | ∃ p : ℕ, Specs.YeChenExp.Exp.Repelling t p z}
    rw [hrp]
    exact show z ∈ J t by rw [hJ]; trivial
  obtain ⟨H, hH⟩ := extend_periodicMotion a r t₀ h ht₀ hm hdense hconj
  exact ⟨h, H, hm, hH⟩

end YeChenExp
