import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L235
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.OpenMapping

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCommonContinuation
noncomputable section

open Filter Function MeasureTheory Set Metric Asymptotics Specs.YeChenExp
open scoped Asymptotics Topology BigOperators

namespace YeChenExp

open Base CPuzzleDef LCommonShift LEntries Limits
  LMarkedBranches Scales

private theorem relativeWidth_antitone (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ) :
    Antitone (CWidthDef.relativeWidth c Γ x q m) := by
  intro i j hij
  unfold Specs.YeChenExp.CWidthDef.relativeWidth
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have hb (k : ℕ) :
      0 ≤ CLossDef.B (CHeightDef.lagHeight c Γ x q m k).toReal ∧
      CLossDef.B (CHeightDef.lagHeight c Γ x q m k).toReal ≤ 1 := by
    let u := (CHeightDef.lagHeight c Γ x q m k).toReal
    have hu : 0 ≤ u := ENNReal.toReal_nonneg
    change 0 ≤ CLossDef.B u ∧ CLossDef.B u ≤ 1
    by_cases h : u = 0
    · simp [CLossDef.B, h]
    have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    have hs := Real.sinh_pos_iff.mpr hup
    simp only [CLossDef.B, ite_eq_right h]
    exact ⟨div_nonneg hu hs.le, (div_le_one hs).mpr (Real.self_le_sinh_iff.mpr hu)⟩
  exact Finset.prod_le_prod_of_subset_of_le_one₀
    (fun k hk => by
      simp only [Finset.mem_Ico] at hk ⊢
      exact ⟨hk.1, hk.2.trans_le hij⟩)
    (fun k _ => (hb k).1) (fun k _ _ => (hb k).2)

private theorem markedInverses_agree {w a : ℂ} {R S : ℝ} {f g h : ℂ → ℂ}
    (haR : a ∈ Base.disk w R) (haS : a ∈ Base.disk w S)
    (hg : Base.UnivalentOn (Base.disk w R) g) (hh : Base.UnivalentOn (Base.disk w S) h)
    (hmark : g a = h a)
    (hfg : EqOn (f ∘ g) id (Base.disk w R))
    (hfh : EqOn (f ∘ h) id (Base.disk w S)) :
    EqOn g h (Base.disk w R ∩ Base.disk w S) := by
  let B : Set ℂ := Base.disk w R ∩ Base.disk w S
  have ha : a ∈ B := ⟨haR, haS⟩
  have ho : IsOpen B := isOpen_ball.inter isOpen_ball
  have hconn : IsPreconnected B := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hgA : AnalyticOnNhd ℂ g B :=
    (show DifferentiableOn ℂ g B from
      fun z hz => (hg.1.2 z hz.1).differentiableWithinAt).analyticOnNhd ho
  have hhA : AnalyticOnNhd ℂ h B :=
    (show DifferentiableOn ℂ h B from
      fun z hz => (hh.1.2 z hz.2).differentiableWithinAt).analyticOnNhd ho
  apply hgA.eqOn_of_preconnected_of_eventuallyEq hhA hconn ha
  have hopen : 𝓝 (g a) ≤ map g (𝓝 a) := by
    refine ((hgA a ha).eventually_constant_or_nhds_le_map_nhds).resolve_left ?_
    intro heq
    have hs : ∀ᶠ z in 𝓝 a, z = a := by
      filter_upwards [heq, ho.mem_nhds ha] with z hz hzB
      exact hg.2 hzB.1 haR hz
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
    have hz : a + (ε / 2 : ℝ) ∈ Metric.ball a ε := by
      rw [mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (half_pos hε)]
      linarith
    have he : a + (ε / 2 : ℝ) = a := hsub hz
    have he' : ((ε / 2 : ℝ) : ℂ) = 0 := by simpa using he
    exact (half_pos hε).ne' (Complex.ofReal_eq_zero.mp he')
  have hmem : g '' B ∈ 𝓝 (g a) :=
    hopen (Filter.mem_map.2 (mem_of_superset (ho.mem_nhds ha) (fun z hz => mem_image_of_mem g hz)))
  have hnear : ∀ᶠ z in 𝓝 a, h z ∈ g '' B :=
    (hhA a ha).continuousAt.eventually_mem (hmark ▸ hmem)
  filter_upwards [hnear, ho.mem_nhds ha] with z hzg hz
  obtain ⟨u, hu, he⟩ := hzg
  have eq : u = z := (hfg hu.1).symm.trans ((congrArg f he).trans (hfh hz.2))
  simpa only [eq] using he

private theorem littleO_mem_disk {ι : Type} {F : Filter ι} {a : ι → ℂ} {w : ℂ}
    {e : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (he : ∀ᶠ p in F, 0 < e p)
    (ha : (fun p => a p - w) =o[F] e) :
    ∀ᶠ p in F, a p ∈ Base.disk w (ρ * e p) := by
  filter_upwards [ha.bound (half_pos hρ), he] with p hp hep
  change dist (a p) w < ρ * e p
  rw [dist_eq_norm]
  rw [Real.norm_eq_abs, abs_of_pos hep] at hp
  exact hp.trans_lt (mul_lt_mul_of_pos_right (by linarith) hep)

/-- Conditional derivation of Lemma 23.5 from continuation at the common width. -/
theorem commonInverseBranch_conditional (continuation : LCommonContinuation.commonContinuation_type) :
    L235.commonInverseBranch_type := by
  classical
  intro c Γ E μ U V r α ν hreg hΓ hr hE hα hν m w x hx T s
  dsimp only
  intro hT hs _ he hsrat
  let l := freeFilter U
  let F := jointFilter (freeFilter V) l
  let Q (p : ℕ × ℕ) := orbitFirstEntryTime c r α p.2 (x p.2)
  let Y (p : ℕ × ℕ) := _root_.«Specs».«YeChenExp».«LMarkedBranches».«rescaledLagPoint» c (x p.2) (r p.2) (Q p)
  let W (p : ℕ × ℕ) := CWidthDef.relativeWidth c Γ (x p.2) (Q p) m
  let e (p : ℕ × ℕ) := W p (T p)
  change Tendsto e F (𝓝 0) at he
  change Tendsto (fun p => s p.1 / e p) F (𝓝 0) at hsrat
  have liftInner {P : ℕ → Prop} (h : ∀ᶠ n in l, P n) : ∀ᶠ p in F, P p.2 :=
    show ∀ᶠ _ in freeFilter V, ∀ᶠ n in l, P n from Eventually.of_forall fun _ => h
  have hTlim : ∀ᶠ p in F, 1 ≤ T p ∧ T p ≤ Q p :=
    show ∀ᶠ h in freeFilter V, ∀ᶠ n in l, 1 ≤ T (h, n) ∧ T (h, n) ≤ Q (h, n) from
      Eventually.of_forall fun h => (hT h).2
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  let b₀ := min α (α * Real.exp (-1))
  have hb₀ : 0 < b₀ := lt_min hαpos (mul_pos hαpos (Real.exp_pos _))
  obtain ⟨δ, hδ, hrecords⟩ := firstEntryRecordBounds hΓ.1 hE hα 1 zero_lt_one
  have hLower : ∀ᶠ p in F, ∀ j ≤ Q p, b₀ * r p.2 ≤ ‖lagPoint c (x p.2) (Q p) j‖ := by
    filter_upwards [liftInner (hr.2.eventually_lt_const hδ)] with p hp
    obtain ⟨hprev, hlow, _⟩ := hrecords p.2 (hr.1 p.2) hp (x p.2) (hx.2.1 p.2)
    intro j hj
    by_cases hzero : j = 0
    · subst j
      have h := (min_le_right α _).trans hlow
      change b₀ ≤ ‖lagPoint c (x p.2) (Q p) 0 / (r p.2 : ℂ)‖ at h
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.1 p.2)] at h
      exact (le_div_iff₀ (hr.1 p.2)).mp h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hr.1 p.2).le).trans
        (hprev (Q p - j) (Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hzero))).le
  have hepos : ∀ᶠ p in F, 0 < e p := by
    let P := centralPiece c Γ m
    have hd := recurs_centralOrbitAvoids hΓ hreg.2 m
    have hz : (0 : ℂ) ∈ P := mem_connectedComponentIn hd
    have hopen : IsOpen P := (puzzlePiece_domain hΓ hd).1.2.1
    obtain ⟨t, ht, htP⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz)
    have hsmall : ∀ᶠ n in l, α * r n < t :=
      (tendsto_const_nhds.mul hr.2).eventually_lt_const (by simpa using ht)
    filter_upwards [liftInner hsmall, hTlim, hLower] with p hp ht' hl
    let y := lagPoint c (x p.2) (Q p) 0
    have hy : y ∈ P := by
      apply htP
      rw [mem_ball, dist_zero_right]
      exact ((firstEntryTime hE hr hα p.2 (x p.2) (hx.2.1 p.2)).2.1).trans_lt hp
    have hy₀ : y ≠ 0 := norm_pos_iff.mp ((mul_pos hb₀ (hr.1 p.2)).trans_le (hl 0 (Nat.zero_le _)))
    have hadm := (puzzleAdmissible_iff c Γ (x p.2) (Q p) m).2
      (connectedComponentIn_subset _ _ hy)
    have heq : lagPiece c Γ (x p.2) (Q p) m 0 = P := (connectedComponentIn_eq hy).symm
    have hactive : 0 ∈ CPuzzleDef.lagPiece c Γ (x p.2) (Q p) m 0 := by
      rw [show CPuzzleDef.lagPiece c Γ (x p.2) (Q p) m 0 = P from heq]
      exact hz
    exact (width_steps true c Γ (x p.2) (Q p) m hΓ hadm
      (fun _ => ⟨hactive, hy₀⟩)).1 (T p) ht'.1 ht'.2
  have hsSmall : (fun p : ℕ × ℕ => s p.1) =o[F] e :=
    isLittleO_of_tendsto' (hepos.mono fun _ hp hzero => (hp.ne' hzero).elim) hsrat
  have haSmall : (fun p => Y p 0 - w) =o[F] e := by
    refine (show (fun p => Y p 0 - w) =o[F] (fun p => s p.1) from ?_).trans hsSmall
    apply IsLittleO.of_bound
    intro d hd
    change ∀ᶠ h in freeFilter V, ∀ᶠ n in l, ‖Y (h, n) 0 - w‖ ≤ d * ‖s h‖
    refine Eventually.of_forall fun h => ?_
    have hnear := (Metric.tendsto_nhds.mp hx.2.2) (d * s h) (mul_pos hd (hs h))
    filter_upwards [hnear] with n hn
    rw [Real.norm_eq_abs, abs_of_pos (hs h), ← dist_eq_norm]
    exact hn.le
  -- Compare the first history with itself to choose the branch independently of later tests.
  obtain ⟨J₁, A₁, J₂, _, g₀, _, ρ, hρ, hcross₀, _, hcommon₀, _, _, _⟩ :=
    continuation (V := V) hreg hΓ hr hE hα hν m hx T hT he Q
      (fun p => x p.2) b₀ (fun p => hx.2.1 p.2) hb₀ haSmall hLower
  let γ (p : ℕ × ℕ) := g₀ p (T p)
  have hγ : ∀ᶠ p in F,
      let B := Base.disk w (ρ * e p)
      Y p 0 ∈ B ∧ Base.UnivalentOn B (γ p) ∧ γ p (Y p 0) = Y p (T p) ∧
      MapsTo (fun z => (r p.2 : ℂ) * γ p z) B
        (lagPiece c Γ (x p.2) (Q p) m (T p)) ∧
      EqOn (pairIterate c r p (T p) ∘ γ p) id B := by
    filter_upwards [hcross₀.1, hcommon₀] with p hc hp
    let k := min (J₁ p) (J₂ p)
    rcases hp with ⟨hpos, _, _, _, _, hmin, _, _⟩
    have hlt : W p k < e p := by
      rw [min_self] at hmin
      linarith
    have hTk : T p ≤ k := by
      by_contra! h
      exact hlt.not_ge (relativeWidth_antitone c Γ (x p.2) (Q p) m h.le)
    rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, ha, hz, hbranches⟩
    have hk : k ≤ J₁ p + A₁ p := (min_le_left _ _).trans (Nat.le_add_right ..)
    obtain ⟨hu, hm, hmap, hinv⟩ := hbranches (T p) (hTk.trans hk)
    exact ⟨ha, hu, hm, hmap, by
      simpa only [Nat.sub_zero, hz] using hinv 0 (Nat.zero_le _)⟩
  let Z (p : ℕ × ℕ) (q : ℕ) (x' : ℂ) := _root_.«Specs».«YeChenExp».«LMarkedBranches».«rescaledLagPoint» c x' (r p.2) q
  let Lower (p : ℕ × ℕ) (q : ℕ) (x' : ℂ) (b : ℝ) :=
    ∀ j ≤ q, b * r p.2 ≤ ‖lagPoint c x' q j‖
  let Matches (p : ℕ × ℕ) (q : ℕ) (x' : ℂ) :=
    T p ≤ q ∧ Z p q x' 0 ∈ Base.disk w (ρ * e p) ∧ Z p q x' (T p) = γ p (Z p q x' 0)
  have hsecond : ∀ (q : (ℕ × ℕ) → ℕ) (x' : (ℕ × ℕ) → ℂ) (b : ℝ),
      (∀ p, x' p ∈ E) → 0 < b →
      (fun p => Z p (q p) (x' p) 0 - w) =o[F] e →
      (∀ᶠ p in F, Lower p (q p) (x' p) b) →
      ∀ᶠ p in F, Matches p (q p) (x' p) := by
    intro q x' b hx' hb hclose hlower
    obtain ⟨I₁, D₁, I₂, D₂, g, g', σ, hσ, hcross, hcross', hcommon, _, _, hratio⟩ :=
      continuation (V := V) hreg hΓ hr hE hα hν m hx T hT he q x' b hx' hb hclose hlower
    have hratio' : ∀ᶠ p in F, (3 / 4 : ℝ) <
        CWidthDef.relativeWidth c Γ (x' p) (q p) m (min (I₁ p) (I₂ p)) / W p (min (I₁ p) (I₂ p)) :=
      hratio (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
    filter_upwards [hTlim, hγ, hcross.1, hcross'.1, hcommon, hratio',
      littleO_mem_disk hρ hepos hclose, littleO_mem_disk hσ hepos hclose] with
      p ht hg h₁ h₂ hc hrat haρ haσ
    let k := min (I₁ p) (I₂ p)
    have hk₁ : k ≤ I₁ p + D₁ p := (min_le_left _ _).trans (Nat.le_add_right ..)
    have hk₂ : k ≤ I₂ p + D₂ p := (min_le_right _ _).trans (Nat.le_add_right ..)
    rcases h₁ with ⟨_, _, hq₁, _, _, _, _, _, _, _, ha₁, hzero, hlag⟩
    rcases h₂ with ⟨_, _, hq₂, _, _, _, _, _, _, _, _, _, hlag'⟩
    rcases hc with ⟨hp, _, _, hw, _, hmin, hEq, _⟩
    have hwpos : 0 < W p k := (by linarith : 0 < e p / 4).trans_le hw
    have hwlt : W p k < e p := by
      rcases min_le_iff.mp hmin with hm | hm
      · linarith
      have hh := (lt_div_iff₀ hwpos).mp hrat
      linarith
    have hTk : T p ≤ k := by
      by_contra! h
      exact hwlt.not_ge (relativeWidth_antitone c Γ (x p.2) (Q p) m h.le)
    obtain ⟨hu, hmark, _, hinv⟩ := hlag (T p) (hTk.trans hk₁)
    have hinv' : EqOn (pairIterate c r p (T p) ∘ g p (T p)) id
        (Base.disk w (σ * e p)) := by
      simpa only [Nat.sub_zero, hzero] using hinv 0 (Nat.zero_le _)
    have hagree := markedInverses_agree hg.1 ha₁ hg.2.1 hu
      (hg.2.2.1.trans hmark.symm) hg.2.2.2.2 hinv'
    exact ⟨hTk.trans (hk₂.trans hq₂), haρ,
      ((hlag' (T p) (hTk.trans hk₂)).2.1).symm.trans
        (((hEq (T p) hTk haσ).symm).trans ((hagree ⟨haρ, haσ⟩).symm))⟩
  refine ⟨ρ, γ, hρ, hγ, hsecond, ?_⟩
  intro C b hb
  change ∀ᶠ p in F, ∀ q x', x' ∈ E → ‖Z p q x' 0 - w‖ ≤ C * s p.1 →
    Lower p q x' b → Matches p q x'
  by_contra hfail
  let Bad (p : ℕ × ℕ) (q : ℕ) (x' : ℂ) :=
    x' ∈ E ∧ ‖Z p q x' 0 - w‖ ≤ C * s p.1 ∧ Lower p q x' b ∧ ¬ Matches p q x'
  have hbad : ∀ᶠ p in F, ∃ q x', Bad p q x' := by
    have hf : ∃ᶠ p in (jointUltrafilter V.1 U.1).toFilter,
        ¬ ∀ q x', x' ∈ E → ‖Z p q x' 0 - w‖ ≤ C * s p.1 →
          Lower p q x' b → Matches p q x' := not_eventually.mp hfail
    exact hf.eventually.mono fun p hp => by
      push Not at hp
      exact hp
  have hpick : ∀ p, ∃ q x', x' ∈ E ∧ ((∃ q' x'', Bad p q' x'') → Bad p q x') := by
    intro p
    by_cases h : ∃ q' x'', Bad p q' x''
    · obtain ⟨q, x', hq⟩ := h
      exact ⟨q, x', hq.1, fun _ => hq⟩
    · exact ⟨Q p, x p.2, hx.2.1 _, fun hn => (h hn).elim⟩
  choose q x' hmem hpick using hpick
  have hbad' := hbad.mono fun p hp => hpick p hp
  have hclose : (fun p => Z p (q p) (x' p) 0 - w) =o[F] e := by
    apply IsLittleO.of_bound
    intro d hd
    have hsmall := (hsSmall.const_mul_left C).bound hd
    filter_upwards [hbad', hsmall] with p hp hsp
    exact hp.2.1.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hsp))
  have hconcl := hsecond q x' b hmem hb hclose (hbad'.mono fun _ hp => hp.2.2.1)
  have : NeBot F := (jointUltrafilter V.1 U.1).neBot
  obtain ⟨p, hp, hm⟩ := (hbad'.and hconcl).exists
  exact hp.2.2.2 hm

end YeChenExp

theorem _root_.«YeChenExp».«commonInverseBranch» : _root_.«Specs».«YeChenExp».«L235».«commonInverseBranch_type» :=
  @_root_.«YeChenExp».«commonInverseBranch_conditional» (@_root_.«YeChenExp».«commonContinuation»)
