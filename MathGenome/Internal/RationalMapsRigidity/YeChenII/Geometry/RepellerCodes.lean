import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.RepellerCodes
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Coverdefs

open Set Filter Function
open Metric (ediam)
open scoped Topology ENNReal NNReal MeasureTheory

noncomputable section
namespace YeChenII
namespace RepellerCodes

open DiskSpec RepellerCodesSpec
open D12Complex.Mobius
open RatdefsSpec (Rat ratIterate)

private theorem word_cons (g : Fin 2 → ℂ → ℂ) {n : ℕ}
    (i : Fin 2) (w : Fin n → Fin 2) :
    wordMap g (n + 1) (Fin.cons i w) = g i ∘ wordMap g n w := by
  simp [wordMap]

private theorem word_snoc (g : Fin 2 → ℂ → ℂ) {n : ℕ}
    (w : Fin n → Fin 2) (i : Fin 2) :
    wordMap g (n + 1) (Fin.snoc w i) = wordMap g n w ∘ g i := by
  induction n with
  | zero => simp [Fin.snoc_zero, wordMap]
  | succ n ih =>
    conv_lhs => rw [← Fin.cons_self_tail w, ← Fin.cons_snoc_eq_snoc_cons, word_cons]
    rw [ih]
    conv_rhs => rw [← Fin.cons_self_tail w, word_cons]
    rfl

private theorem word_mapsTo {g : Fin 2 → ℂ → ℂ} {D : Set ℂ}
    (hg : ∀ i, MapsTo (g i) D D) (n : ℕ) (w : Fin n → Fin 2) :
    MapsTo (wordMap g n w) D D := by
  induction n with
  | zero => exact mapsTo_id D
  | succ n ih => exact (hg (w 0)).comp (ih (Fin.tail w))

private theorem word_lipschitz {g : Fin 2 → ℂ → ℂ} {D : Set ℂ} {q : ℝ≥0}
    (hg : ∀ i, MapsTo (g i) D D) (hl : ∀ i, LipschitzOnWith q (g i) D)
    (n : ℕ) (w : Fin n → Fin 2) :
    LipschitzOnWith (q ^ n) (wordMap g n w) D := by
  induction n with
  | zero => simpa [wordMap] using (LipschitzWith.id : LipschitzWith 1 (id : ℂ → ℂ)).lipschitzOnWith (s := D)
  | succ n ih =>
    rw [pow_succ']
    exact (hl (w 0)).comp (ih (Fin.tail w)) (word_mapsTo hg n _)

private theorem word_univalent {g : Fin 2 → ℂ → ℂ} {U : Set ℂ}
    (hg : ∀ i, MapsTo (g i) U U) (hU : IsOpen U) (hu : ∀ i, UnivalentOn U (g i))
    (n : ℕ) (w : Fin n → Fin 2) :
    UnivalentOn U (wordMap g n w) := by
  induction n with
  | zero => exact ⟨⟨hU, fun _ _ => differentiableAt_id⟩, injOn_id U⟩
  | succ n ih =>
    let v := wordMap g n (Fin.tail w)
    have hv := ih (Fin.tail w)
    exact ⟨⟨hU, fun x hx => (hu (w 0)).1.2 (v x)
      (word_mapsTo hg n (Fin.tail w) hx) |>.comp x (hv.1.2 x hx)⟩,
      (hu (w 0)).2.comp hv.2 (word_mapsTo hg n _)⟩

private def depth (g : Fin 2 → ℂ → ℂ) (D : Set ℂ) (n : ℕ) : Set ℂ :=
  ⋃ w : Fin n → Fin 2, wordMap g n w '' D

private theorem depth_zero (g : Fin 2 → ℂ → ℂ) (D : Set ℂ) : depth g D 0 = D := by
  ext x
  simp only [depth, wordMap, image_id, mem_iUnion]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

private theorem depth_succ (g : Fin 2 → ℂ → ℂ) (D : Set ℂ) (n : ℕ) :
    depth g D (n + 1) = ⋃ i, g i '' depth g D n := by
  ext x
  simp only [depth, mem_iUnion, mem_image]
  constructor
  · rintro ⟨w, z, hz, rfl⟩
    exact ⟨w 0, _, ⟨Fin.tail w, z, hz, rfl⟩, rfl⟩
  · rintro ⟨i, _, ⟨w, z, hz, rfl⟩, rfl⟩
    exact ⟨Fin.cons i w, z, hz, by rw [word_cons]; rfl⟩

private theorem depth_antitone {g : Fin 2 → ℂ → ℂ} {D : Set ℂ}
    (hg : ∀ i, MapsTo (g i) D D) : Antitone (depth g D) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    rw [depth_succ, depth_zero]
    exact iUnion_subset fun i => (hg i).image_subset
  | succ n ih =>
    exact (depth_succ g D (n + 1)).le.trans
      ((iUnion_mono fun j => image_mono (f := g j) ih).trans (depth_succ g D n).ge)

private theorem coded_properties {g : Fin 2 → ℂ → ℂ} {D : Set ℂ} {q : ℝ≥0}
    (hc : IsCompact D) (hne : D.Nonempty) (hg : ∀ i, MapsTo (g i) D D)
    (hl : ∀ i, LipschitzOnWith q (g i) D)
    (hi : ∀ i, InjOn (g i) D)
    (hd : Disjoint (g 0 '' D) (g 1 '' D)) :
    let K := codedSet g D
    IsCompact K ∧ K.Nonempty ∧ K ⊆ D ∧ K = ⋃ i, g i '' K := by
  classical
  let K := codedSet g D
  have hs : ∀ n, IsCompact (depth g D n) := fun n =>
    isCompact_iUnion fun w => hc.image_of_continuousOn (word_lipschitz hg hl n w).continuousOn
  have ha := depth_antitone hg
  have hKD : K ⊆ D := depth_zero g D ▸ iInter_subset (depth g D) 0
  refine ⟨hc.of_isClosed_subset (isClosed_iInter fun n => (hs n).isClosed) hKD,
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (depth g D) (fun n => ha (Nat.le_succ n))
      (fun n => hne.image (wordMap g n fun _ => 0) |>.mono (subset_iUnion _ (fun _ => 0)))
      (hs 0) (fun n => (hs n).isClosed), hKD, ?_⟩
  ext x
  constructor
  · intro hx
    have hx1 : x ∈ ⋃ i, g i '' D := by
      rw [← depth_zero g D, ← depth_succ]
      exact mem_iInter.1 hx 1
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx1
    refine mem_iUnion.2 ⟨i, z, mem_iInter.2 fun n => ?_, rfl⟩
    have hn : g i z ∈ ⋃ j, g j '' depth g D n := depth_succ g D n ▸ mem_iInter.1 hx (n + 1)
    obtain ⟨j, y, hy, hej⟩ := mem_iUnion.1 hn
    have hyD : y ∈ D := depth_zero g D ▸ ha (Nat.zero_le n) hy
    have hij : j = i := by
      fin_cases j <;> fin_cases i
      · rfl
      · exact False.elim (Set.disjoint_left.1 hd ⟨y, hyD, rfl⟩ ⟨z, hz, hej.symm⟩)
      · exact False.elim (Set.disjoint_left.1 hd ⟨z, hz, rfl⟩ ⟨y, hyD, hej⟩)
      · rfl
    subst j
    exact hi i hyD hz hej ▸ hy
  · intro hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    refine mem_iInter.2 fun n => ?_
    change g i z ∈ depth g D n
    cases n with
    | zero => rw [depth_zero]; exact hg i (hKD hz)
    | succ n => rw [depth_succ]; exact mem_iUnion.2 ⟨i, z, mem_iInter.1 hz n, rfl⟩

private theorem contraction_of_deriv {a : ℂ} {R R' : ℝ} (hRR : R < R')
    {g : ℂ → ℂ} (hu : UnivalentOn (disk a R') g)
    (hder : ∀ z ∈ Metric.closedBall a R, ‖deriv g z‖ < 1 / 4) :
    LipschitzOnWith (1 / 4) g (Metric.closedBall a R) := by
  apply (convex_closedBall a R).lipschitzOnWith_of_nnnorm_deriv_le
  · exact fun z hz => hu.1.2 z (Metric.closedBall_subset_ball hRR hz)
  · intro z hz
    exact_mod_cast (hder z hz).le

private theorem itinerary {g : Fin 2 → ℂ → ℂ} {K : Set ℂ}
    (hs : K = ⋃ i, g i '' K) {x : ℂ} (hx : x ∈ K) :
    ∃ (w : ∀ n : ℕ, Fin n → Fin 2) (i : ℕ → Fin 2),
      (∀ n, x ∈ wordMap g n (w n) '' K) ∧
      (∀ n, w (n + 1) = Fin.snoc (w n) (i n)) := by
  have h (z : K) : ∃ (i : Fin 2) (y : K), g i y = (z : ℂ) := by
    have hz : (z : ℂ) ∈ ⋃ i, g i '' K := hs ▸ z.property
    obtain ⟨i, y, hy, he⟩ := mem_iUnion.1 hz
    exact ⟨i, ⟨y, hy⟩, he⟩
  choose head tail hstep using h
  let z (n : ℕ) : K := tail^[n] ⟨x, hx⟩
  let i (n : ℕ) := head (z n)
  let w : ∀ n : ℕ, Fin n → Fin 2 :=
    Nat.rec Fin.elim0 (fun n v => Fin.snoc v (i n))
  refine ⟨w, i, fun n => ⟨z n, (z n).property, ?_⟩, fun _ => rfl⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change wordMap g (n + 1) (Fin.snoc (w n) (i n)) (z (n + 1)) = x
    rw [word_snoc, comp_apply, show z (n+1) = tail (z n) from iterate_succ_apply' ..,
      hstep, ih]

private theorem cylinder_ratio {a : ℂ} {R : ℝ} (hR : 0 < R)
    {g : Fin 2 → ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ disk a R)
    (hchild : ∀ i, MapsTo (g i) K K)
    (hpair : ∀ i, (g i '' K).Nontrivial)
    (huniv : ∀ n w, UnivalentOn (disk a R) (wordMap g n w)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n (w : Fin n → Fin 2) i,
      Metric.diam (wordMap g n w '' K) ≤ A *
        Metric.diam (wordMap g n w '' (g i '' K)) := by
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  have hbR : dist b a < R := hsub hb
  let ρ := dist b a / R
  have hρ0 : 0 ≤ ρ := div_nonneg dist_nonneg hR.le
  have hρ1 : ρ < 1 := (div_lt_iff₀ hR).2 (by simpa using hbR)
  obtain ⟨C, hC, hdist⟩ := koebeTwoPoint ρ hρ0 hρ1
  have hC0 : 0 < C := by linarith
  have hball : K ⊆ Metric.closedBall a (ρ * R) := by
    intro x hx
    change dist x a ≤ ρ * R
    rw [div_mul_cancel₀ _ hR.ne']
    exact hmax hx
  have ha : a ∈ Metric.closedBall a (ρ * R) :=
    Metric.mem_closedBall_self (mul_nonneg hρ0 hR.le)
  choose p hp q hq hpq using hpair
  let δ := min (dist (p 0) (q 0)) (dist (p 1) (q 1))
  have hδ : 0 < δ := lt_min (dist_pos.mpr (hpq 0)) (dist_pos.mpr (hpq 1))
  have hδi (i : Fin 2) : δ ≤ dist (p i) (q i) := by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  let A := C ^ 4 * (2 * R) / δ
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro n w i
  let F := wordMap g n w
  have hF := huniv n w
  have hcF : ContinuousOn F K := fun z hz => (hF.1.2 z (hsub hz)).continuousAt.continuousWithinAt
  have hci : IsCompact (F '' (g i '' K)) := by
    have hgi : ContinuousOn (g i) K := by
      have h1 := huniv 1 (fun _ => i)
      exact fun z hz => (h1.1.2 z (hsub hz)).continuousAt.continuousWithinAt
    exact (hK.image_of_continuousOn hgi).image_of_continuousOn (hcF.mono (hchild i).image_subset)
  have hupper : Metric.diam (F '' K) ≤ C ^ 2 * ‖deriv F a‖ * (2 * R) := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩
    have hdy := (hdist F a R hR hF y (hball hy) a ha).2.1
    have hsec := (hdist F a R hR hF z (hball hz) y (hball hy)).2.2.2
    rw [← dist_eq_norm, ← dist_eq_norm] at hsec
    have hzy : dist z y ≤ 2 * R := by
      have hz' : dist z a < R := hsub hz
      have hy' : dist y a < R := hsub hy
      linarith [dist_triangle_right z y a]
    calc
      _ ≤ C * ‖deriv F y‖ * dist z y := hsec
      _ ≤ C * (C * ‖deriv F a‖) * (2 * R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdy hC0.le) hzy dist_nonneg (by positivity)
      _ = _ := by ring
  have hpK := (hchild i).image_subset (hp i)
  have hqK := (hchild i).image_subset (hq i)
  have hdq := (hdist F a R hR hF (q i) (hball hqK) a ha).1
  have hsec := (hdist F a R hR hF (p i) (hball hpK) (q i) (hball hqK)).2.2.1
  rw [← dist_eq_norm, ← dist_eq_norm] at hsec
  have hlo : ‖deriv F a‖ * δ / C ^ 2 ≤ Metric.diam (F '' (g i '' K)) := by
    calc
      _ = (‖deriv F a‖ / C) * δ / C := by ring
      _ ≤ ‖deriv F (q i)‖ * dist (p i) (q i) / C :=
        div_le_div_of_nonneg_right
          (mul_le_mul hdq (hδi i) hδ.le (norm_nonneg _)) hC0.le
      _ ≤ dist (F (p i)) (F (q i)) := hsec
      _ ≤ _ := Metric.dist_le_diam_of_mem hci.isBounded
        (mem_image_of_mem _ (hp i)) (mem_image_of_mem _ (hq i))
  refine hupper.trans ?_
  calc
    _ = A * (‖deriv F a‖ * δ / C ^ 2) := by dsimp [A]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by dsimp [A]; positivity)

private theorem uniformlyPerfect_plane {g : Fin 2 → ℂ → ℂ} {K D : Set ℂ}
    (hK : IsCompact K) (hn : K.Nontrivial) (hKD : K ⊆ D)
    (hD : Bornology.IsBounded D)
    (hs : K = ⋃ i, g i '' K) (hg : ∀ i, MapsTo (g i) D D)
    (hl : ∀ i, LipschitzOnWith (1 / 4) (g i) D)
    {A : ℝ} (hA : 0 < A)
    (hratio : ∀ n (w : Fin n → Fin 2) i,
      Metric.diam (wordMap g n w '' K) ≤ A *
        Metric.diam (wordMap g n w '' (g i '' K))) :
    ∃ θ r₀ : ℝ, 0 < θ ∧ 0 < r₀ ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ y ∈ K, θ * r ≤ dist x y ∧ dist x y ≤ r := by
  refine ⟨1 / (2 * A), Metric.diam K, by positivity, Metric.diam_pos hn hK.isBounded, ?_⟩
  intro x hx r hr hrl
  obtain ⟨w, i, hxw, hw⟩ := itinerary hs hx
  let S' (n : ℕ) := wordMap g n (w n) '' K
  have hKmap (n : ℕ) : MapsTo (wordMap g n (w n)) K K :=
    word_mapsTo (fun j z hz => hs ▸ mem_iUnion.2 ⟨j, mem_image_of_mem _ hz⟩) n _
  have hS (n : ℕ) : S' n ⊆ K := (hKmap n).image_subset
  have hdiam (n : ℕ) : Metric.diam (S' n) ≤ (1 / 4 : ℝ)^n * Metric.diam D := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩
    have hlip := (word_lipschitz hg hl n (w n)).dist_le_mul z (hKD hz) y (hKD hy)
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem hD (hKD hz) (hKD hy)) (by positivity))
  have ht : Tendsto (fun n => (1 / 4 : ℝ)^n * Metric.diam D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (Metric.diam D)
  have he : ∃ n, Metric.diam (S' n) ≤ r := by
    obtain ⟨n, hn'⟩ := (ht.eventually (gt_mem_nhds hr)).exists
    exact ⟨n, (hdiam n).trans hn'.le⟩
  generalize hn' : Nat.find he = k
  have hk := Nat.find_spec he
  rw [hn'] at hk
  cases k with
  | zero =>
    have : S' 0 = K := by simp [S', wordMap]
    rw [this] at hk
    exact False.elim (hrl.not_ge hk)
  | succ n =>
    have hp : r < Metric.diam (S' n) := lt_of_not_ge (Nat.find_min he (by omega))
    have hchild : S' (n+1) = wordMap g n (w n) '' (g (i n) '' K) := by
      simp only [S', hw, word_snoc, image_comp]
    have hlarge := hratio n (w n) (i n)
    rw [← hchild] at hlarge
    have hxk : x ∈ S' (n + 1) := hxw (n + 1)
    by_contra! hno
    have hb (y) (hy : y ∈ S' (n + 1)) : dist x y < 1 / (2 * A) * r :=
      lt_of_not_ge fun h => (hno y (hS _ hy) h).not_ge
        ((Metric.dist_le_diam_of_mem (hK.isBounded.subset (hS _)) hxk hy).trans hk)
    have hsmall : Metric.diam (S' (n + 1)) ≤ r / A := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro y hy z hz
      have hh₁ := hb y hy
      have hh₂ := hb z hz
      have hh₃ := dist_triangle_left y z x
      have hcancel : 1 / (2 * A) * r + 1 / (2 * A) * r = r / A := by ring
      linarith
    exact hp.not_ge (hlarge.trans (by
      calc
        _ ≤ A * (r / A) := mul_le_mul_of_nonneg_left hsmall hA.le
        _ = r := by field_simp))


private theorem chart_bounds (P : DiskSpec.S → DiskSpec.S) (hP : IsMobiusTransformation P)
    (a : ℂ) (R : ℝ) (hR : 0 < R) :
    let X := P ∘ DiskSpec.sphereFinite
    Continuous X ∧ Injective X ∧
      ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ z ∈ Metric.closedBall a R,
        ∀ w ∈ Metric.closedBall a R,
          l * dist z w ≤ DiskSpec.sphericalDist (X z) (X w) ∧
          DiskSpec.sphericalDist (X z) (X w) ≤ L * dist z w := by
  open MobiusSpec D12Complex.Chordal in
  obtain ⟨m, _, hm, _⟩ := sphericalMetric
  have hpos {x y : DiskSpec.S} (h : x ≠ y) : 0 < DiskSpec.sphericalDist x y :=
    hm x y ▸ @dist_pos DiskSpec.S m x y |>.mpr h
  obtain ⟨M, hM, rfl⟩ := hP
  let P := mobiusMap M
  have hPi : Injective P := (mobiusMap_inverse M hM).1.injective
  have hPc : Continuous P :=
    continuous_iff_continuousAt.mpr fun x => (mobiusMap_holomorphic M hM).2 x (mem_univ x) |>.1
  refine ⟨hPc.comp D12Complex.continuous_sphereFinite, hPi.comp D12Complex.sphereFinite_injective, ?_⟩
  let p : DiskSpec.S := DiskSpec.sphereFinite 0
  let q : DiskSpec.S := DiskSpec.sphereFinite 1
  let s : DiskSpec.S := DiskSpec.sphereInfty
  have hpq : p ≠ q := fun h => zero_ne_one (D12Complex.sphereFinite_injective h)
  have hps : p ≠ s := OnePoint.coe_ne_infty _
  have hqs : q ≠ s := OnePoint.coe_ne_infty _
  let t : MobiusSpec.MobiusTriple := ⟨(p, q, s), hpq, hps, hqs⟩
  let u : MobiusSpec.MobiusTriple := ⟨(P p, P q, P s), hPi.ne hpq, hPi.ne hps, hPi.ne hqs⟩
  let e₁ := min (DiskSpec.sphericalDist p q) (min (DiskSpec.sphericalDist p s) (DiskSpec.sphericalDist q s))
  let e₂ := min (DiskSpec.sphericalDist (P p) (P q))
    (min (DiskSpec.sphericalDist (P p) (P s)) (DiskSpec.sphericalDist (P q) (P s)))
  let ε := min e₁ e₂
  have hε : 0 < ε := lt_min
    (lt_min (hpos hpq) (lt_min (hpos hps) (hpos hqs)))
    (lt_min (hpos (hPi.ne hpq)) (lt_min (hpos (hPi.ne hps)) (hpos (hPi.ne hqs))))
  have ht : MobiusSpec.tripleSeparation ε t :=
    ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hu : MobiusSpec.tripleSeparation ε u :=
    ⟨(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have heq : P = MobiusSpec.mobiusNormalization t u :=
    (mobiusNormalization_unique t u).2.2.2.2 P ⟨M, hM, rfl⟩ rfl rfl rfl
  obtain ⟨C, hC, hbi⟩ := mobiusNormalization_biLipschitz ε hε
  have hC0 : 0 < C := by linarith
  have hPdist := hbi t u ht hu
  rw [← heq] at hPdist
  let B := 1 + (R + ‖a‖)^2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨1 / (B * C), C * (Real.pi / 2), by positivity, by positivity, ?_⟩
  intro z hz w hw
  have hweight (v : ℂ) (hv : v ∈ Metric.closedBall a R) :
      1 ≤ Real.sqrt (1 + ‖v‖ ^ 2) ∧ Real.sqrt (1 + ‖v‖ ^ 2) ≤ Real.sqrt B := by
    have hv' : ‖v - a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have hvn : ‖v‖ ≤ R + ‖a‖ := by
      calc
        ‖v‖ = ‖v - a + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_left hv' _
    refine ⟨?_, Real.sqrt_le_sqrt (by dsimp [B]; nlinarith [norm_nonneg v, norm_nonneg a])⟩
    simp
  let W := Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)
  have hW1 : 1 ≤ W := by
    simpa [W] using mul_le_mul (hweight z hz).1 (hweight w hw).1 zero_le_one (Real.sqrt_nonneg _)
  have hWB : W ≤ B := by
    calc
      _ ≤ Real.sqrt B * Real.sqrt B :=
        mul_le_mul (hweight z hz).2 (hweight w hw).2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB.le
  let z' := DiskSpec.sphereFinite z
  let w' := DiskSpec.sphereFinite w
  have hch : D12Complex.Chordal.chordal z' w' = dist z w / W := by
    simp only [z', w', DiskSpec.sphereFinite, D12Complex.Chordal.chordal_finite, dist_eq_norm, W]
  have hlo : dist z w / B ≤ DiskSpec.sphericalDist z' w' :=
    (div_le_div_of_nonneg_left dist_nonneg (by linarith : 0 < W) hWB).trans
      (hch ▸ (sphericalChordalBounds z' w').2.2)
  have hhi : DiskSpec.sphericalDist z' w' ≤ (Real.pi / 2) * dist z w := by
    have hbound := (sphericalChordalBounds z' w').2.1
    rw [hch] at hbound
    have hquot : dist z w / W ≤ dist z w := div_le_self dist_nonneg hW1
    have h' : 2 * DiskSpec.sphericalDist z' w' ≤ dist z w * Real.pi :=
      (div_le_iff₀ Real.pi_pos).1 (by simpa [div_mul_eq_mul_div] using hbound.trans hquot)
    nlinarith
  exact ⟨by
    change (1 / (B * C)) * dist z w ≤ DiskSpec.sphericalDist (P z') (P w')
    rw [one_div, inv_mul_eq_div, ← div_div]
    exact (div_le_div_of_nonneg_right hlo hC0.le).trans (hPdist z' w').1,
    (hPdist z' w').2.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hhi hC0.le)⟩

set_option maxHeartbeats 450000 in
private theorem coded_length_zero {a : ℂ} {R : ℝ} (hR : 0 < R)
    {g : Fin 2 → ℂ → ℂ} {X : ℂ → DiskSpec.S} {L : ℝ} (hL : 0 < L)
    (hg : ∀ i, MapsTo (g i) (Metric.closedBall a R) (Metric.closedBall a R))
    (hl : ∀ i, LipschitzOnWith (1 / 4) (g i) (Metric.closedBall a R))
    (hX : ∀ z ∈ Metric.closedBall a R, ∀ w ∈ Metric.closedBall a R,
      DiskSpec.sphericalDist (X z) (X w) ≤ L * dist z w) :
    SphericalLengthZero (X '' codedSet g (Metric.closedBall a R)) := by
  obtain ⟨m, ht, hm, _⟩ := sphericalMetric
  let _ : MetricSpace DiskSpec.S := m
  let _ : @BorelSpace DiskSpec.S m.toUniformSpace.toTopologicalSpace inferInstance := by
    rw [ht]
    infer_instance
  refine ⟨m, ht, hm, ?_⟩
  let D := Metric.closedBall a R
  let t (n : ℕ) (w : Fin n → Fin 2) := X '' (wordMap g n w '' D)
  let C : ℝ≥0 := ⟨L * (2 * R), by positivity⟩
  let q : ℝ≥0∞ := 1 / 4
  have hq : q < 1 := by norm_num [q]
  have hdiam (n : ℕ) (w : Fin n → Fin 2) : ediam (t n w) ≤ (C : ℝ≥0∞) * q ^ n := by
    have hb : ediam (t n w) ≤ ENNReal.ofReal (L * (2 * R) * (1 / 4 : ℝ)^n) := by
      apply Metric.ediam_le_of_forall_dist_le
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hm]
      have hzy : dist z y ≤ 2 * R := by
        have hz' : dist z a ≤ R := hz
        have hy' : dist y a ≤ R := hy
        linarith [dist_triangle_right z y a]
      have hw := word_mapsTo hg n w
      have hzw := (word_lipschitz hg hl n w).dist_le_mul z hz y hy
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hzw
      calc
        _ ≤ L * dist (wordMap g n w z) (wordMap g n w y) := hX _ (hw hz) _ (hw hy)
        _ ≤ L * ((1 / 4 : ℝ)^n * (2 * R)) :=
          mul_le_mul_of_nonneg_left (hzw.trans (mul_le_mul_of_nonneg_left hzy (by positivity))) hL.le
        _ = _ := by ring
    convert hb using 1
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    · rw [ENNReal.ofReal_eq_coe_nnreal]
      congr 1
      exact C.property
    · rw [ENNReal.ofReal_pow (by norm_num)]
      congr 1
      norm_num [q, ENNReal.ofReal_div_of_pos]
  have htend {p : ℝ≥0∞} (hp : p < 1) :
      Tendsto (fun n : ℕ => (C : ℝ≥0∞) * p ^ n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) (Or.inr ENNReal.coe_ne_top)
  have hlim := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum 1
    (X '' codedSet g D) (fun n => (C : ℝ≥0∞) * q ^ n) (htend hq) t
    (Eventually.of_forall hdiam) (Eventually.of_forall fun n => by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw⟩ := mem_iUnion.1 (mem_iInter.1 hz n)
      exact mem_iUnion.2 ⟨w, mem_image_of_mem X hw⟩)
  simp only [ENNReal.rpow_one] at hlim
  have hsum (n : ℕ) :
      (∑ w : Fin n → Fin 2, ediam (t n w)) ≤ (C : ℝ≥0∞) * (2 * q)^n := by
    calc
      _ ≤ ∑ _ : Fin n → Fin 2, (C : ℝ≥0∞) * q^n :=
        Finset.sum_le_sum fun w _ => hdiam n w
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]
        simp only [Nat.cast_ofNat]
        ac_rfl
  have hq2 : 2 * q < 1 := by
    have hcoe : q = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by simp [q]
    rw [hcoe, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    norm_num
  exact le_antisymm (hlim.trans ((liminf_le_liminf (Eventually.of_forall hsum)).trans_eq
    (htend hq2).liminf_eq)) zero_le


private theorem return_word {d N : ℕ} (f : Rat d) {g : Fin 2 → ℂ → ℂ}
    {D : Set ℂ} {X : ℂ → DiskSpec.S} (hg : ∀ i, MapsTo (g i) D D)
    (hret : ∀ i, ∀ z ∈ D, ratIterate f N (X (g i z)) = X z)
    (n : ℕ) (w : Fin n → Fin 2) {z : ℂ} (hz : z ∈ D) :
    ratIterate f (N * n) (X (wordMap g n w z)) = X z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f.val^[N * (n + 1)] (X (g (w 0) (wordMap g n (Fin.tail w) z))) = X z
    rw [iterate_mul, iterate_succ_apply]
    change (f.val^[N])^[n] (ratIterate f N (X (g (w 0) (wordMap g n (Fin.tail w) z)))) = X z
    rw [hret _ _ (word_mapsTo hg n _ hz), ← iterate_mul]
    exact ih (Fin.tail w)

-- Points with a common arbitrarily long inverse prefix have separated returns.
-- This contradicts local normality directly, without computing a multiplier.
private theorem coded_subset_julia {d N : ℕ} (f : Rat d)
    {g : Fin 2 → ℂ → ℂ} {D : Set ℂ} {X : ℂ → DiskSpec.S}
    (hc : Continuous X) (hi : Injective X)
    (hD : D.Nontrivial) (hDb : Bornology.IsBounded D)
    (hg : ∀ i, MapsTo (g i) D D) (hl : ∀ i, LipschitzOnWith (1 / 4) (g i) D)
    (hret : ∀ i, ∀ z ∈ D, ratIterate f N (X (g i z)) = X z) :
    X '' codedSet g D ⊆ DynSpec.juliaSet f := by
  classical
  obtain ⟨m, ht, hm, _⟩ := sphericalMetric
  let _ : MetricSpace DiskSpec.S := m
  let _ : TopologicalSpace DiskSpec.S := m.toUniformSpace.toTopologicalSpace
  have hcM : Continuous X := by
    change @Continuous ℂ DiskSpec.S _ m.toUniformSpace.toTopologicalSpace X
    rw [ht]
    exact hc
  rintro _ ⟨z, hz, rfl⟩ hF
  obtain ⟨U, hU, hzU⟩ := mem_sUnion.1 hF
  have hnorm : @NormalSpec.NormalOn DiskSpec.S OnePoint.instTopologicalSpace
      U (DynSpec.iterateFamily f) := hU
  let F (n : ℕ) := ratIterate f (N * n)
  obtain ⟨σ, G, hσ, hG, _, hu⟩ := hnorm.2 F (fun n => mem_range_self (N * n))
  have hw (n : ℕ) : ∃ w : Fin n → Fin 2, ∃ y ∈ D, wordMap g n w y = z :=
    mem_iUnion.1 (mem_iInter.1 hz n)
  choose w y hy hyz using hw
  obtain ⟨p, hp, q, hq, hpq⟩ := hD
  let u (b : ℂ) (n : ℕ) := X (wordMap g n (w n) b)
  have htend (b) (hb : b ∈ D) : Tendsto (u b) atTop (𝓝 (X z)) := by
    have hzt : Tendsto (fun n => wordMap g n (w n) b) atTop (𝓝 z) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      have htq : Tendsto (fun n => (1 / 4 : ℝ)^n * Metric.diam D) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (Metric.diam D)
      apply eventually_atTop.1
      filter_upwards [htq.eventually (gt_mem_nhds hε)] with n hn'
      have hh := (word_lipschitz hg hl n (w n)).dist_le_mul b hb (y n) (hy n)
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, hyz] at hh
      exact (hh.trans (mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hDb hb (hy n)) (by positivity))).trans_lt hn'
    exact hcM.continuousAt.tendsto.comp hzt
  have hUm : @IsOpen DiskSpec.S m.toUniformSpace.toTopologicalSpace U := ht ▸ hnorm.1
  have hpu : ∀ᶠ n in atTop, u p n ∈ U := (htend p hp).eventually (hUm.mem_nhds hzU)
  have hqu : ∀ᶠ n in atTop, u q n ∈ U := (htend q hq).eventually (hUm.mem_nhds hzU)
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hpu.and hqu)
  let E := insert (X z) (range (fun n : ℕ => u p (n + k))) ∪
    insert (X z) (range (fun n : ℕ => u q (n + k)))
  have htail (b) (hb : b ∈ D) : Tendsto (fun n : ℕ => u b (n + k)) atTop (𝓝 (X z)) :=
    (htend b hb).comp (tendsto_add_atTop_nat k)
  have hEc : @IsCompact DiskSpec.S m.toUniformSpace.toTopologicalSpace E :=
    (htail p hp).isCompact_insert_range.union (htail q hq).isCompact_insert_range
  have hEU : E ⊆ U := by
    have hmem (n : ℕ) := hk (n + k) (by omega)
    rintro v (hv | hv)
    · rcases hv with rfl | ⟨n, rfl⟩
      · exact hzU
      · exact (hmem n).1
    · rcases hv with rfl | ⟨n, rfl⟩
      · exact hzU
      · exact (hmem n).2
  have hGm : ContinuousOn G U := by
    change @ContinuousOn DiskSpec.S DiskSpec.S m.toUniformSpace.toTopologicalSpace
      m.toUniformSpace.toTopologicalSpace G U
    rw [ht]
    exact hG
  have hGlim (b) (hb : b ∈ D) (hbu : ∀ᶠ n in atTop, u b n ∈ U) :
      Tendsto (fun n => G (u b (σ n))) atTop (𝓝 (G (X z))) := by
    exact (hGm (X z) hzU).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((htend b hb).comp hσ.tendsto_atTop) (hσ.tendsto_atTop.eventually hbu))
  let δ := dist (X p) (X q)
  have hδ : 0 < δ := dist_pos.mpr (hi.ne hpq)
  have he : 0 < δ / 5 := by positivity
  have hGc (b) (hb : b ∈ D) (hbu : ∀ᶠ n in atTop, u b n ∈ U) :
      ∀ᶠ n in atTop, dist (G (u b (σ n))) (G (X z)) < δ / 5 :=
    (hGlim b hb hbu).eventually (Metric.ball_mem_nhds _ he)
  have hEc' : @IsCompact DiskSpec.S OnePoint.instTopologicalSpace E :=
    (congrArg (fun t => @IsCompact DiskSpec.S t E) ht).mp hEc
  have hevent := hu E hEc' hEU (δ / 5) he
  have hσk : ∀ᶠ n in atTop, k ≤ σ n := hσ.tendsto_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n, hn₁, hn₂, hn₃, hn₄⟩ := (hevent.and (hGc p hp hpu |>.and
    (hGc q hq hqu |>.and hσk))).exists
  have hpE : u p (σ n) ∈ E := Or.inl (Or.inr ⟨σ n - k, by simp [Nat.sub_add_cancel hn₄]⟩)
  have hqE : u q (σ n) ∈ E := Or.inr (Or.inr ⟨σ n - k, by simp [Nat.sub_add_cancel hn₄]⟩)
  have hp' := hn₁ _ hpE
  have hq' := hn₁ _ hqE
  have hpF : (F ∘ σ) n (u p (σ n)) = X p := return_word f hg hret (σ n) (w (σ n)) hp
  have hqF : (F ∘ σ) n (u q (σ n)) = X q := return_word f hg hret (σ n) (w (σ n)) hq
  rw [hpF, ← hm] at hp'
  rw [hqF, ← hm] at hq'
  have hd₁ := dist_triangle4 (X p) (G (u p (σ n))) (G (X z)) (G (u q (σ n)))
  have hd₂ := dist_triangle (X p) (G (u q (σ n))) (X q)
  rw [dist_comm (G (X z)) (G (u q (σ n)))] at hd₁
  rw [dist_comm (G (u q (σ n))) (X q)] at hd₂
  change 0 < dist (X p) (X q) at hδ
  dsimp [δ] at hp' hq' hn₂ hn₃
  linarith

end RepellerCodes

open RepellerCodesSpec in
theorem repellerCodes : repellerCodes_type := by
  classical
  intro d f hd N hN P hP a R R' hR hRR g hu hg hdis hder hinv
  let X := P ∘ DiskSpec.sphereFinite
  let D := Metric.closedBall a R
  let K := codedSet g D
  let U := DiskSpec.disk a R
  change (X '' K).Nonempty ∧ IsCompact (X '' K) ∧
    X '' K ⊆ X '' (g 0 '' D ∪ g 1 '' D) ∧
    RatdefsSpec.ratIterate f N '' (X '' K) = X '' K ∧
    SphericalLengthZero (X '' K) ∧ X '' K ⊆ DynSpec.juliaSet f ∧
    CoverdefsSpec.IsUniformlyPerfect {X '' K}
  have hUD : U ⊆ D := Metric.ball_subset_closedBall
  have hD' : D ⊆ DiskSpec.disk a R' := Metric.closedBall_subset_ball hRR
  have hDc : IsCompact D := isCompact_closedBall a R
  have haD : a ∈ D := Metric.mem_closedBall_self hR.le
  have hmaps (i : Fin 2) : MapsTo (g i) D D := (hg i).mono_right hUD
  have hginj (i : Fin 2) : InjOn (g i) D := (hu i).2.mono hD'
  have hl (i : Fin 2) : LipschitzOnWith (1 / 4) (g i) D :=
    RepellerCodes.contraction_of_deriv hRR (hu i) (hder i)
  obtain ⟨hKc, hKne, hKD, hsplit⟩ :=
    RepellerCodes.coded_properties hDc ⟨a, haD⟩ hmaps hl hginj hdis
  have hchild (i : Fin 2) : MapsTo (g i) K K := by
    intro z hz
    change g i z ∈ codedSet g D
    rw [hsplit]
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩
  have hfirst : K ⊆ g 0 '' D ∪ g 1 '' D := by
    intro z hz
    have hz' : z ∈ ⋃ i, g i '' K := hsplit ▸ hz
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz'
    fin_cases i
    · exact Or.inl (mem_image_of_mem _ (hKD hy))
    · exact Or.inr (mem_image_of_mem _ (hKD hy))
  have hKU : K ⊆ U := hfirst.trans (union_subset (hg 0).image_subset (hg 1).image_subset)
  have hKnt : K.Nontrivial := by
    obtain ⟨z, hz⟩ := hKne
    refine ⟨g 0 z, hchild 0 hz, g 1 z, hchild 1 hz, ?_⟩
    intro he
    exact Set.disjoint_left.1 hdis (mem_image_of_mem _ (hKD hz))
      ⟨z, hKD hz, he.symm⟩
  have huniv (n : ℕ) (w : Fin n → Fin 2) :
      DiskSpec.UnivalentOn U (wordMap g n w) :=
    RepellerCodes.word_univalent (fun i => (hg i).mono_left hUD) Metric.isOpen_ball
      (fun i => ⟨⟨Metric.isOpen_ball, fun z hz => (hu i).1.2 z (hD' (hUD hz))⟩,
        (hginj i).mono hUD⟩) n w
  have hret (i : Fin 2) (z : ℂ) (hz : z ∈ D) :
      RatdefsSpec.ratIterate f N (X (g i z)) = X z := hinv i z (hD' hz)
  obtain ⟨hXc, hXi, l, L, hl₀, hL₀, hX⟩ := RepellerCodes.chart_bounds P hP a R hR
  refine ⟨hKne.image X, hKc.image hXc, image_mono hfirst, ?_,
    RepellerCodes.coded_length_zero hR hL₀ hmaps hl (fun z hz w hw => (hX z hz w hw).2),
    RepellerCodes.coded_subset_julia f hXc hXi (hKnt.mono hKD) hDc.isBounded hmaps hl hret, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz' : z ∈ ⋃ i, g i '' K := hsplit ▸ hz
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz'
      rw [hret i y (hKD hy)]
      exact mem_image_of_mem X hy
    · rintro ⟨z, hz, rfl⟩
      exact ⟨X (g 0 z), mem_image_of_mem _ (hchild 0 hz), hret 0 z (hKD hz)⟩
  · have hpair (i : Fin 2) : (g i '' K).Nontrivial := by
      obtain ⟨p, hp, q, hq, hpq⟩ := hKnt
      exact ⟨_, mem_image_of_mem _ hp, _, mem_image_of_mem _ hq,
        fun h => hpq (hginj i (hKD hp) (hKD hq) h)⟩
    obtain ⟨A, hA, hratio⟩ := RepellerCodes.cylinder_ratio hR hKc hKne hKU hchild hpair huniv
    obtain ⟨θ, r₀, hθ, hr₀, hplane⟩ :=
      RepellerCodes.uniformlyPerfect_plane hKc hKnt hKD hDc.isBounded hsplit hmaps hl hA hratio
    refine ⟨l * θ / L, L * r₀, by positivity, by positivity, ?_⟩
    intro E hE
    have hEq : E = X '' K := hE
    subst E
    refine ⟨hKc.image hXc, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ r hr hrr
    have hr' : r / L < r₀ := (div_lt_iff₀ hL₀).2 (by rwa [mul_comm])
    obtain ⟨w, hw, hlo, hhi⟩ := hplane z hz (r / L) (by positivity) hr'
    have hb := hX z (hKD hz) w (hKD hw)
    refine ⟨X w, mem_image_of_mem _ hw, ?_, ?_⟩
    · calc
        _ = l * (θ * (r / L)) := by ring
        _ ≤ l * dist z w := mul_le_mul_of_nonneg_left hlo hl₀.le
        _ ≤ _ := hb.1
    · calc
        _ ≤ L * dist z w := hb.2
        _ ≤ L * (r / L) := mul_le_mul_of_nonneg_left hhi hL₀.le
        _ = r := by field_simp

end YeChenII
