import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.GraphGluing
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ExteriorEstimate

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 Filter
open ExpandedFA.Distributions (Domain)
open scoped ENNReal ContDiff Topology NNReal
namespace JointAnalysis.AN11.Exterior
open BoxPoly Geometry Interior
set_option maxHeartbeats 800000

variable {d n j : ℕ} {𝕜 : Type} [RCLike 𝕜]
local notation "Smooth" => ContDiff ℝ ∞

lemma meanControl (V : Opens (Space d)) {z : Space d} {r : ℝ}
    (hV : Convex ℝ (V : Set (Space d))) (hz : z ∈ V) (hs : (V : Set (Space d)) ⊆ Metric.ball z r)
    {g : Space d → 𝕜} (hg : Smooth g) (he : (⨍ x in V, g x) = 0)
    {b : ℝ} (hb : 0 ≤ b) (hd : ∀ y ∈ Metric.ball z r, ‖fderiv ℝ g y‖ ≤ b)
    (x : Space d) (hx : x ∈ Metric.ball z r) : ‖g x‖ ≤ 3*r*b := by
  have hr := Metric.pos_of_mem_ball hx
  have h := boxPoincareSup V (Metric.isBounded_ball.subset hs) hV g
    (hg.of_le (by simp)).contDiffOn b hb (fun y hy => hd y (hs hy)) z hz
  rw [he, sub_zero] at h
  have h₁ := h.trans (mul_le_mul_of_nonneg_right
    ((Metric.diam_mono hs Metric.isBounded_ball).trans (Metric.diam_ball hr.le)) hb)
  have h₂ := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg.differentiable (by simp) y) hd (hs hz) hx
  rw [← dist_eq_norm] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hx).le hb)
  rw [dist_eq_norm] at h₃
  linarith [norm_sub_norm_le (g x) (g z)]

lemma meanTaylor (V : Opens (Space d)) {z : Space d} {r A : ℝ}
    (hr : 0 < r) (ha : 1 ≤ A) (hs : AtScale V z r A)
    {f : Space d → 𝕜} (hf : Smooth f) (c : Coeff d j 𝕜)
    (hc : means V c = smoothData V f)
    {B : ℝ} (hB : 0 ≤ B) (ht : ∀ β : MultiIndex d, β.card = j+1 →
      ∀ x, ‖multiPartial f β x‖ ≤ B) (α : MultiIndex d) (hα : α.card ≤ j+1)
    (x : Space d) (hx : x ∈ Metric.ball z (A*r)) :
    ‖multiPartial f α x - multiPartial (polynomial c) α x‖ ≤
      (1+3*A*d)^(j+1) * r^(j+1-α.card) * B := by
  have ha' : 0 < A := by linarith
  have hz := hs.2.1 (Metric.mem_ball_self (div_pos hr ha'))
  have hb := Metric.isBounded_ball.subset hs.2.2
  let R := fun k b => ∀ β : MultiIndex d, β.card = k → ∀ y ∈ Metric.ball z (A*r),
    ‖multiPartial f β y - multiPartial (polynomial c) β y‖ ≤ (b : ℝ)
  refine iterateBound (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+3*A*d)
    hr hB R (fun _ _ _ h t β e y hy => (t β e y hy).trans h) ?_ ?_ _ hα α rfl x hx
  · intro β e y _
    rw [polyTop c (by omega : j < β.card), sub_zero]
    exact ht β e y
  intro k hk b h0 ih β e y hy
  let g := multiPartial f β - multiPartial (polynomial c) β
  have hg : Smooth g := (partialWord_contDiff hf _).sub (partialWord_contDiff (polySmooth c) _)
  have he : (⨍ t in V, g t) = 0 := by
    refine (average_sub (intSmooth hb hf β) (intSmooth hb (polySmooth c) β)).trans ?_
    exact sub_eq_zero.mpr (congrFun hc (⟨β, by omega⟩ : SobolevIndex d j)).symm
  refine (meanControl V hs.1 hz hs.2.2 hg he (by positivity : 0 ≤ (d:ℝ)*b) ?_ y hy).trans ?_
  · intro t ht'
    apply opBound _ h0
    intro i
    have df : DifferentiableAt ℝ (multiPartial f β) t :=
      (partialWord_contDiff hf _).differentiable (by simp) t
    have dp : DifferentiableAt ℝ (multiPartial (polynomial c) β) t :=
      (partialWord_contDiff (polySmooth c) _).differentiable (by simp) t
    unfold g
    rw [fderiv_sub df dp, sub_apply, partialCons hf, partialCons (polySmooth c)]
    exact ih _ (by simp [e]) t ht'
  · nlinarith [show 0 ≤ r*b by positivity]

lemma jetBound (m : ℕ) {f : Space d → 𝕜} (hf : Smooth f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 < B ∧ ∀ α : MultiIndex d, α.card ≤ m → ∀ x, ‖multiPartial f α x‖ ≤ B := by
  have h (l : List (Fin d)) : HasCompactSupport (partialWord f l) := by
    induction l with
    | nil => exact hc
    | cons i l ih => exact ih.fderiv_apply ℝ _
  have hb (α : SobolevIndex d m) : ∃ b : ℝ, ∀ x, ‖multiPartial f α.val x‖ ≤ b := by
    obtain ⟨b,hb⟩ := ((h (α.val.sort (· ≤ ·))).isCompact_range
      (partialWord_contDiff hf _).continuous).exists_bound_of_continuousOn continuousOn_id
    exact ⟨b, fun x => hb _ ⟨x,rfl⟩⟩
  choose b hb' using hb
  refine ⟨1 + ∑ i, |b i|, by positivity, fun α hα x => ?_⟩
  let i : SobolevIndex d m := ⟨α,hα⟩
  exact (hb' i x).trans ((le_abs_self _).trans ((Finset.single_le_sum
    (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)))

lemma pointProduct {a : Space d → ℝ} {g : Space d → 𝕜} (ha : Smooth a) (hg : Smooth g)
    (x : Space d) (l : List (Fin d)) (M : ℝ)
    (h : ∀ u v : List (Fin d), u.length + v.length = l.length →
      ‖partialWord a u x • partialWord g v x‖ ≤ M) :
    ‖partialWord (a • g) l x‖ ≤ 2 ^ l.length * M := by
  suffices H : ∀ k u v : List (Fin d), u.length + v.length + k.length = l.length →
      ‖partialWord (partialWord a u • partialWord g v) k x‖ ≤ 2 ^ k.length * M by
    exact H l [] [] (by simp)
  intro k
  induction k using List.reverseRecOn with
  | nil =>
    intro u v e
    rw [List.length_nil, pow_zero, one_mul]; exact h u v e
  | append_singleton k i ih =>
    intro u v e
    simp only [List.length_append, List.length_singleton] at e ⊢
    have hu := partialWord_contDiff ha u
    have hv := partialWord_contDiff hg v
    rw [partialWord_append, word_smul hu hv, word_add
      (hu.smul (partialWord_contDiff hv [i])) ((partialWord_contDiff hu [i]).smul hv), Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add (ih u (i :: v) (by simp; omega))
      (ih (i :: u) v (by simp; omega))).trans ?_)
    exact le_of_eq (by ring)

variable (W : Cover n) (j : ℕ) (f : Space (n+1) → 𝕜)
def term (T : W.S) := weight W T • (P W (ambientJet j f) T - f)

lemma smoothTerm (hf : Smooth f) (T : W.S) : Smooth (term W j f T) :=
  (weight_smooth W T).smul ((smooth_P W _ T).sub hf)

lemma polyError (hf : Smooth f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 < D ∧ ∀ Q T : W.S, T ∈ adjacent W Q → ∀ x ∈ cube W Q,
      ∀ l : List (Fin (n+1)), l.length ≤ j+1 →
        ‖partialWord (P W (ambientJet j f) T - f) l x‖ ≤ D * Q.val.side^(j+1-l.length) := by
  obtain ⟨B,hB,hb⟩ := jetBound (j+1) hf hc
  let A := 2 * scale W
  have ha : 1 ≤ A := by unfold A; linarith [scale_one W]
  have ha' : 0 < A := by linarith
  refine ⟨(1+3*A*(↑(n+1 : ℕ):ℝ))^(j+1)*B, by positivity, ?_⟩
  intro Q T ht x hx l hl
  have hr := Q.val.side_pos
  have hs := raised_scale W Q T ht
  have hs' : AtScale (raised W T) (eu n (Geometry.center W T)) Q.val.side A := by
    have hle : scale W ≤ A := by unfold A; linarith [scale_one W]
    exact ⟨hs.1, (Metric.ball_subset_ball (div_le_div_of_nonneg_left hr.le
      (by linarith [scale_one W]) hle)).trans hs.2.1,
      hs.2.2.trans (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hle hr.le))⟩
  have hx' : x ∈ Metric.ball (eu n (Geometry.center W T)) (A*Q.val.side) := by
    have h₁ := Metric.mem_ball.mp ((outer_scale W Q).2.2 (cube_outer W Q hx))
    have h₂ := nearby W Q T ht
    rw [dist_comm] at h₂
    apply Metric.mem_ball.mpr
    unfold A
    linarith [dist_triangle x (eu n Q.val.center) (eu n (Geometry.center W T))]
  have hm := project_means (V := raised W T) (Metric.isBounded_ball.subset hs.2.2)
    ⟨_, hs'.2.1 (Metric.mem_ball_self (div_pos hr ha'))⟩ (ambientJet j f)
  have h := meanTaylor (raised W T) hr ha hs' hf _ hm hB.le
    (fun β e => hb β e.le) (l : Multiset (Fin (n+1))) (by simpa using hl) x hx'
  have hw := congrFun (wordLinear hf (smooth_P W (ambientJet j f) T) (-1) l) x
  simp only [neg_one_mul, Pi.add_apply, Pi.neg_apply, neg_one_smul,
    neg_add_eq_sub] at hw
  rw [show P W (ambientJet j f) T - f = fun y => P W (ambientJet j f) T y - f y from rfl,
    hw, as_multi hf, as_multi (smooth_P W _ T), norm_sub_rev]
  rw [mul_right_comm]
  exact h

lemma termEstimate (hf : Smooth f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 < D ∧ ∀ Q T : W.S, T ∈ adjacent W Q → ∀ x ∈ cube W Q,
      ∀ α : SobolevIndex (n+1) (j+1),
        ‖multiPartial (term W j f T) α.val x‖ ≤ D * Q.val.side^(j+1-α.val.card) := by
  obtain ⟨A,hA,ha⟩ := weight_bound W (j+1)
  obtain ⟨B,hB,hb⟩ := polyError W j f hf hc
  refine ⟨2^(j+1)*(A*B), by positivity, ?_⟩
  intro Q T ht x hx α
  let l := α.val.sort (· ≤ ·)
  have hl : l.length = α.val.card := Multiset.length_sort _
  have hm := α.property
  have hr := Q.val.side_pos
  refine (pointProduct (weight_smooth W T) ((smooth_P W (ambientJet j f) T).sub hf) x l
    (A*B*Q.val.side^(j+1-α.val.card)) ?_).trans ?_
  · intro u v e
    rw [norm_smul]
    refine (mul_le_mul (ha Q T ht u (by omega) x) (hb Q T ht x hx v (by omega))
      (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show j+1-v.length = u.length+(j+1-α.val.card) by omega, pow_add]
    field_simp
  · rw [← mul_assoc]
    gcongr
    · norm_num
    · omega

def approxGlue (s : Finset W.S) := f + ∑ T ∈ s, term W j f T

lemma smoothSum (hf : Smooth f) (s : Finset W.S) : Smooth (∑ T ∈ s, term W j f T) := by
  rw [show (∑ T ∈ s, term W j f T) = fun x => ∑ T ∈ s, term W j f T x by ext; simp]
  exact ContDiff.sum fun T _ => smoothTerm W j f hf T

lemma approxFormula (hf : Smooth f) (s : Finset W.S) (α : MultiIndex (n+1)) (x : Space (n+1)) :
    multiPartial (approxGlue W j f s) α x = multiPartial f α x +
      ∑ T ∈ s, multiPartial (term W j f T) α x := by
  unfold multiPartial approxGlue
  rw [word_add hf (smoothSum W j f hf s), word_sum s _ (smoothTerm W j f hf),
    Pi.add_apply, Finset.sum_apply]

lemma offTerm (T : W.S) (α : MultiIndex (n+1)) (x : Space (n+1))
    (hx : coords _ x ∉ T.val.star) : multiPartial (term W j f T) α x = 0 := by
  have ho := notMem_tsupport_iff_eventuallyEq.mp (show coords _ x ∉ tsupport (W.φ T) from fun h => hx (W.supp T h))
  have he : term W j f T =ᶠ[𝓝 x] 0 := by
    filter_upwards [(coords _).continuous.continuousAt.eventually ho] with y hy
    change W.φ T (coords _ y) • _ = (0 : 𝕜)
    rw [show W.φ T (coords _ y) = 0 from hy, zero_smul]
  refine (word_congr he _).eq_of_nhds.trans ?_
  suffices h : ∀ l : List (Fin (n+1)), partialWord (0 : Space (n+1) → 𝕜) l = 0 by rw [h]; rfl
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => funext y; simp [partialWord, ih]

lemma approxOff (hf : Smooth f) (s : Finset W.S) (α : MultiIndex (n+1)) (x : Space (n+1))
    (hx : x ∉ outsideSet W) :
    multiPartial (approxGlue W j f s) α x = multiPartial f α x := by
  rw [approxFormula W j f hf, Finset.sum_eq_zero, add_zero]
  exact fun T _ => offTerm W j f T α x (fun h => hx ((W.geom.2.2.1 T).2 h))

lemma cubeAt {x : Space (n+1)} (hx : x ∈ outsideSet W) : ∃ Q : W.S, x ∈ cube W Q := by
  change coords _ x ∈ (W.U : Set (Domain (n+1))) at hx
  rw [← W.geom.1] at hx
  obtain ⟨Q,hQ⟩ := mem_iUnion.mp hx
  exact ⟨Q,hQ⟩

lemma approxNear (Q : W.S) {x : Space (n+1)} (hx : x ∈ cube W Q)
    (s : Finset W.S) (hs : adjacent W Q ⊆ s) :
    approxGlue W j f s =ᶠ[𝓝 x] extension W (ambientJet j f) := by
  have h : coords _ x ∈ Metric.ball Q.val.center ((9 / 8) * Q.val.side / 2) := by
    change dist (coords _ x) Q.val.center ≤ 1 * Q.val.side / 2 at hx
    apply Metric.mem_ball.mpr
    linarith [Q.val.side_pos]
  filter_upwards [(coords _).continuous.continuousAt (Metric.isOpen_ball.mem_nhds h)] with y hy
  have hy' : coords _ y ∈ Q.val.star := Metric.ball_subset_closedBall hy
  have hsub (T : W.S) (ht : W.φ T (coords _ y) ≠ 0) : T ∈ s := by
    apply hs
    rw [adjacent, Set.Finite.mem_toFinset]
    exact ⟨_,hy',W.supp T (subset_tsupport _ ht)⟩
  have hu : ∑ T ∈ s, W.φ T (coords _ y) = 1 := by
    rw [← W.unity _ ((W.geom.2.2.1 Q).2 hy')]
    symm
    apply finsum_eq_sum_of_support_subset
    exact fun T hT => hsub T hT
  have he : extension W (ambientJet j f) y =
      ∑ T ∈ s, W.φ T (coords _ y) • P W (ambientJet j f) T y := by
    apply finsum_eq_sum_of_support_subset
    intro T hT
    exact hsub T (fun e => hT (by simp [e]))
  rw [he, approxGlue, Pi.add_apply, Finset.sum_apply]
  change f y + (∑ T ∈ s, W.φ T (coords _ y) • (P W (ambientJet j f) T y - f y)) = _
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hu, one_smul, add_sub_cancel]

lemma stabilize (hf : Smooth f) (α : SobolevIndex (n+1) (j+1)) (x : Space (n+1)) :
    ∀ᶠ s : Finset W.S in atTop, multiPartial (approxGlue W j f s) α.val x =
      joined W (ambientJet j f) α x := by
  unfold joined
  split
  · rename_i hx
    obtain ⟨Q,hQ⟩ := cubeAt W hx
    filter_upwards [eventually_ge_atTop (adjacent W Q)] with s hs
    exact (word_congr (approxNear W j f Q hQ s hs) _).eq_of_nhds
  · rename_i hx
    exact Eventually.of_forall fun s => approxOff W j f hf s _ _ hx

lemma finiteError (hf : Smooth f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : W.S, ∀ x ∈ cube W Q,
      ∀ (s : Finset W.S) (α : SobolevIndex (n+1) (j+1)),
      ‖multiPartial (approxGlue W j f s) α.val x - multiPartial f α.val x‖ ≤
        C * Q.val.side^(j+1-α.val.card) := by
  classical
  obtain ⟨D,hD,hd⟩ := termEstimate W j f hf hc
  refine ⟨(30:ℝ)^(n+1)*D, by positivity, ?_⟩
  intro Q x hx s α
  let t := s ∩ adjacent W Q
  have ht : t.card ≤ 30^(n+1) := by
    refine (Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := adjacent W Q))).trans ?_
    simpa only [adjacent, Set.ncard_eq_toFinset_card _ (W.neighbors Q).1] using (W.neighbors Q).2
  have he : ∑ T ∈ t, multiPartial (term W j f T) α.val x =
      ∑ T ∈ s, multiPartial (term W j f T) α.val x := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro T hT h
    apply offTerm
    intro hstar
    apply h
    refine Finset.mem_inter.mpr ⟨hT,?_⟩
    rw [adjacent, Set.Finite.mem_toFinset]
    exact ⟨_, Q.val.carrier_subset_star hx, hstar⟩
  rw [approxFormula W j f hf, add_sub_cancel_left, ← he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun T hT =>
    hd Q T (Finset.mem_inter.mp hT).2 x hx α)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hr := Q.val.side_pos
  have ht' : (t.card:ℝ) ≤ 30^(n+1) := by exact_mod_cast ht
  gcongr

lemma sideGraph {a : Domain n → ℝ} (ha : fitsGraph W a) (Q : W.S)
    {x : Space (n+1)} (hx : x ∈ cube W Q) :
    Q.val.side ≤ Metric.infDist x (graphSet a) := by
  have hne : (graphSet a).Nonempty := by
    let y := Fin.snoc (α := fun _ : Fin (n+1) => ℝ) (0 : Domain n) (a 0)
    refine ⟨(coords _).symm y, ?_⟩
    change y (Fin.last n) = a (fun i => y i.castSucc)
    simp [y]
    rfl
  apply (Metric.le_infDist hne).mpr
  intro y hy
  have hcy : coords _ y ∈ (W.U : Set (Domain (n+1)))ᶜ := by
    rw [ha.2]
    change ¬ y (Fin.last n) < a (fun i => y i.castSucc)
    exact not_lt.mpr (le_of_eq (Eq.symm hy))
  have h := (W.geom.2.2.2.2.2.2 Q.val Q.property _ (Q.val.carrier_subset_star hx)).1
  have he : dist (coords _ x) (coords _ y) ≤ dist x y := contract _ _
  linarith [h.trans ((Metric.infDist_le_dist_of_mem hcy).trans he), Q.val.side_pos]

lemma graphError (hf : Smooth f) (hc : HasCompactSupport f) {a : Domain n → ℝ}
    (ha : fitsGraph W a) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : SobolevIndex (n+1) (j+1), ∀ x ∈ outsideSet W,
      ‖multiPartial (extension W (ambientJet j f)) α.val x - ambientJet j f α x‖ ≤
        C * Metric.infDist x (graphSet a) ^ (j+1-α.val.card) := by
  obtain ⟨C,hC,h⟩ := finiteError W j f hf hc
  refine ⟨C,hC,?_⟩
  intro α x hx
  obtain ⟨Q,hQ⟩ := cubeAt W hx
  have he := (word_congr (approxNear W j f Q hQ _ (Finset.Subset.refl _))
    (α.val.sort (· ≤ ·))).eq_of_nhds
  unfold multiPartial
  rw [← he]
  exact (h Q x hQ (adjacent W Q) α).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ Q.val.side_nonneg (sideGraph W ha Q hQ) _) hC.le)

lemma approxBound (hf : Smooth f) (hc : HasCompactSupport f)
    (K : Set (Space (n+1))) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Finset W.S) (α : SobolevIndex (n+1) (j+1)),
      ∀ x ∈ K, ‖multiPartial (approxGlue W j f s) α.val x‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := finiteError W j f hf hc
  obtain ⟨R,hR,hr⟩ := bounded_sides W hK
  obtain ⟨D,hD,hd⟩ := jetBound (j+1) hf hc
  have hr0 : 0 ≤ R := zero_le_one.trans hR
  refine ⟨D+C*R^(j+1), by positivity, ?_⟩
  intro s α x hx
  have h₁ := hd _ α.property x
  by_cases ho : x ∈ outsideSet W
  · obtain ⟨Q,hQ⟩ := cubeAt W ho
    have h₂ := (norm_sub_norm_le _ _).trans (h Q x hQ s α)
    have h₃ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ Q.val.side_nonneg (hr Q ⟨x,hx,hQ⟩) (j+1-α.val.card)).trans
        (pow_le_pow_right₀ hR (Nat.sub_le _ _))) hC.le
    linarith
  rw [approxOff W j f hf _ _ _ ho]
  exact h₁.trans (le_add_of_nonneg_right (by positivity))

lemma joinedLip (hf : Smooth f) (hc : HasCompactSupport f)
    (α : SobolevIndex (n+1) (j+1)) (hα : α.val.card < j+1) :
    LocallyLipschitz (joined W (ambientJet j f) α) := by
  intro z
  obtain ⟨B,hB,h⟩ := approxBound W j f hf hc _ (isCompact_closedBall z 1)
  refine ⟨⟨↑(n+1 : ℕ)*B,by positivity⟩, Metric.closedBall z 1,
    Metric.closedBall_mem_nhds _ one_pos, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  obtain ⟨s,hs,ht⟩ := ((stabilize W j f hf α x).and (stabilize W j f hf α y)).exists
  have hg : Smooth (approxGlue W j f s) := hf.add (smoothSum W j f hf s)
  have hd : ∀ t ∈ Metric.closedBall z 1,
      ‖fderiv ℝ (multiPartial (approxGlue W j f s) α.val) t‖ ≤ ↑(n+1 : ℕ)*B := by
    intro t h₁
    apply opBound _ hB
    intro i
    rw [partialCons hg]
    exact h s ⟨i ::ₘ α.val, by simp; omega⟩ t h₁
  rw [← hs, ← ht, dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall z 1).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (partialWord_contDiff hg _).differentiable (by simp) t) hd hy hx

lemma smoothApprox (hf : Smooth f) (s : Finset W.S) : Smooth (approxGlue W j f s) :=
  hf.add (smoothSum W j f hf s)

lemma joinedIntegrable (hf : Smooth f) (hc : HasCompactSupport f)
    (α : SobolevIndex (n+1) (j+1)) :
    LocallyIntegrable (joined W (ambientJet j f) α) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨B,_,hb⟩ := approxBound W j f hf hc K hK
  have hi : IntegrableOn (fun _ => B) K volume := integrableOn_const hK.measure_lt_top.ne
  refine Integrable.mono' hi ?_ ?_
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset W.S))
      (f := fun s => multiPartial (approxGlue W j f s) α.val)
    · exact fun s => (partialWord_contDiff (smoothApprox W j f hf s) _).continuous.aestronglyMeasurable
    · exact Eventually.of_forall fun x => tendsto_nhds_of_eventually_eq (stabilize W j f hf α x)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    obtain ⟨s,hs⟩ := (stabilize W j f hf α x).exists
    rw [← hs]
    exact hb s α x hx

local notation "Tests" => TestSpace 𝕜 (⊤ : Opens (Space (n+1)))

lemma pairingLimit (hf : Smooth f) (hc : HasCompactSupport f)
    (α : SobolevIndex (n+1) (j+1)) (φ : Tests) :
    Tendsto (fun s => ∫ x, multiPartial (approxGlue W j f s) α.val x * φ x)
      atTop (𝓝 (∫ x, joined W (ambientJet j f) α x * φ x)) := by
  obtain ⟨B,_,hb⟩ := approxBound W j f hf hc (tsupport φ) φ.hasCompactSupport
  refine tendsto_integral_filter_of_dominated_convergence (fun x => B * ‖φ x‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s =>
      ((partialWord_contDiff (smoothApprox W j f hf s) _).continuous.mul
        φ.continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
    by_cases h : φ x = 0
    · simp [h]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb s α x (subset_tsupport _ h)) (norm_nonneg _)
  · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.const_mul B
  · refine Eventually.of_forall fun x => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [stabilize W j f hf α x] with s hs
    rw [hs]

lemma joinedWeak (hf : Smooth f) (hc : HasCompactSupport f)
    (α : SobolevIndex (n+1) (j+1)) (φ : Tests) :
    (∫ x, joined W (ambientJet j f) α x * φ x) = (-1 : 𝕜) ^ α.val.card *
        ∫ x, joined W (ambientJet j f) (zeroSobolevIndex _ _) x * multiPartial φ α.val x := by
  let l := α.val.sort (· ≤ ·)
  let ψ := testPartialWord ⊤ l φ
  have he : ⇑ψ = multiPartial φ α.val := testPartialWord_coe _ _ _
  rw [← he]
  have h₁ := pairingLimit W j f hf hc α φ
  have h₂ := (pairingLimit W j f hf hc (zeroSobolevIndex _ _) ψ).const_mul
    ((-1 : 𝕜) ^ α.val.card)
  refine tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun s => ?_))
  have hi := integral_test_mul_partialWord ⊤ (f := approxGlue W j f s) l
    ((smoothApprox W j f hf s).of_le (by simp)).contDiffOn φ
  have hzero : multiPartial (approxGlue W j f s) (zeroSobolevIndex _ (j+1)).val =
      approxGlue W j f s := by simp [zeroSobolevIndex, multiPartial, partialWord]
  rw [hzero]
  rw [show l.length = α.val.card from Multiset.length_sort _] at hi
  simpa only [mul_comm (φ _) _, mul_comm (testPartialWord ⊤ l φ _) _] using! hi.symm

theorem graphGluing : Expected.GraphGluing := by
  intro n j 𝕜 _ W L a _ ha f hf hc
  exact ⟨graphError W j f hf hc ha, joinedIntegrable W j f hf hc,
    joinedLip W j f hf hc, joinedWeak W j f hf hc⟩

end JointAnalysis.AN11.Exterior
