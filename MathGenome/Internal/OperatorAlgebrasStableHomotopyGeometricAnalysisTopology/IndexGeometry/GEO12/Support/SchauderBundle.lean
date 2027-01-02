import Mathlib.Geometry.Manifold.Algebra.Monoid
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SchauderBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderCharts

noncomputable section
open Set Filter Topology
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.Localization
open Sobolev Parabolic.Systems Flat Charts
namespace Bundle
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {I : Set ℝ} {α l L H : ℝ}

lemma trace_regular {D : Set (X M)} {v : Fn M K} {a : ℝ}
    (ha : a ∈ I) (hv : Regular (M := M) D I 2 v) :
    Regular (M := M) D I 2 (fun p => v (p.1,a)) := by
  intro s hs
  refine ⟨fun x _ => contDiffOn_const (c := v (x,a)), ?_, ?_⟩
  · intro t ht
    by_cases h : s = 0
    · subst s
      simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] using
        (hv 0 (by decide)).2.1 a ha
    · simp only [iteratedFDerivWithin_const_of_ne h, Pi.zero_apply]
      exact contDiffOn_const
  · intro r hr
    unfold mixed
    by_cases h : s = 0
    · subst s
      have hc := ((hv 0 (by decide)).2.2 r hr).comp
        (continuous_fst.prodMk (continuous_const (y := a))).continuousOn
        (show MapsTo (fun p : X M × ℝ => (p.1,a)) (D ×ˢ I) (D ×ˢ I) from
          fun _ hp => ⟨hp.1,ha⟩)
      simpa only [mixed, Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using hc
    · simp only [mixed, iteratedFDerivWithin_const_of_ne h, Pi.zero_apply, Charts.deriv_zero]
      exact continuousOn_const

/-- On every outer ball the equation has an ordinary coordinate expression with a common coefficient bound. -/
def Reduction (P : SchauderCover G) (α l L H : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : ℝ, a < b →
  let I := Icc a b
  ∀ A : LinearData E, LinearSystem G I α l L A →
  coefficientNorm G.atlas I α A ≤ ENNReal.ofReal H →
  ∀ v f : Path E, (∀ t ∈ I, timeDerivative I v t - linearOperator G A v t = f t) →
  ∀ j, let D := Metric.ball (P.center j) (P.R j)
       (∀ i, Regular (M := M) D I 2 (rawComponents P v j i)) →
       ∃ Q : Coeff M K E.rank, bounds D I 0 α l L B Q ∧
         solves (M := M) D I Q (rawComponents P v j) (rawComponents P f j)

lemma margins (P : SchauderCover G) (n : ℕ) :
    ∃ W : ℝ, 0 < W ∧ ∀ j, ∃ δ ∈ Ioc (0:ℝ) 1, P.r j + δ ≤ P.R j ∧ (δ⁻¹)^n ≤ W := by
  let d := fun j => min 1 (P.R j - P.r j)
  have hd (j) : 0 < d j := lt_min one_pos (sub_pos.mpr (P.margin j))
  obtain ⟨W,hW,h⟩ := uniform_finite (Q := fun j c => (d j)⁻¹ ^ n = c)
    (fun j => ⟨_, pow_pos (inv_pos.mpr (hd j)) n,rfl⟩)
  refine ⟨W,hW,fun j => ⟨d j,⟨hd j,min_le_left _ _⟩,?_,?_⟩⟩
  · exact (le_sub_iff_add_le'.mp (min_le_right _ _))
  · obtain ⟨c,hc,he⟩ := h j
    exact he.le.trans hc

/-- Use the same data budget on all charts, including the initial edge. -/
theorem assemble (hcyl : cylinderEstimate)
    (reduce : ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
      {B : Background F} (P : SchauderCover B) (α l L H : ℝ),
      0 < α → α < 1 → 0 < l → l ≤ L → 0 ≤ H → Reduction P α l L H) :
    slabEstimate := by
  intro N V inst F B α l L H T hT hH
  by_cases h : 0 < α ∧ α < 1 ∧ 0 < l ∧ l ≤ L
  case neg =>
    refine ⟨1,one_pos,?_⟩
    intro a b hab ht I A hA
    exact (h ⟨hA.1,hA.2.1,hA.2.2.1,hA.2.2.2.1⟩).elim
  obtain ⟨ha,ha',hl,hL⟩ := h
  obtain ⟨P⟩ := exists_schauderCover B
  obtain ⟨U,hU,hu⟩ := chart_control P α T ha ha' hT
  obtain ⟨S,hS,hs⟩ := chart_sup P
  obtain ⟨Y,hY,hy⟩ := chart_assembly P α T ha ha' hT
  obtain ⟨D,hD,hd⟩ := reduce P α l L H ha ha' hl hL hH
  obtain ⟨C,n,hC,localEst⟩ := hcyl N V F.rank 0 α l L D T ha ha' hl hL hD hT
  obtain ⟨W,hW,hw⟩ := margins P n
  let J := C * W * (U + S + U)
  have hj : 0 < J := by unfold J; positivity
  refine ⟨Y * J, mul_pos hY hj,?_⟩
  intro a b hab ht I A hA hcost v hv f hf he
  let R := holderNorm B.atlas I 0 α f + holderNorm B.atlas I 2 α (fun _ => v a) +
    uniformCost B I v
  by_cases hR : R = ⊤
  · change _ ≤ ENNReal.ofReal (Y*J) * R
    rw [hR, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hY hj)).ne']
    exact le_top
  let Z := R.toReal
  have hz : 0 ≤ Z := ENNReal.toReal_nonneg
  have ez : ENNReal.ofReal Z = R := ENNReal.ofReal_toReal hR
  have hf' : holderNorm B.atlas I 0 α f ≤ ENNReal.ofReal Z := by
    rw [ez]; exact le_self_add.trans le_self_add
  have hi : holderNorm B.atlas I 2 α (fun _ => v a) ≤ ENNReal.ofReal Z := by
    rw [ez]; exact le_add_self.trans le_self_add
  have hi' : (fun _ => v a) ∈ Holder B.atlas I 2 α :=
    ⟨B.closed,ha,ha',hi.trans_lt ENNReal.ofReal_lt_top,
      fun j i => trace_regular (left_mem_Icc.mpr hab.le) (hv.2.2.2.2 j i)⟩
  have hv' := hu a b hab ht 2 (.inr rfl) v hv _ ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hv.2.2.2.1.ne).ge
  have hf'' := hu a b hab ht 0 (.inl rfl) f hf Z hz hf'
  have hi'' := hu a b hab ht 2 (.inr rfl) _ hi' Z hz hi
  change _ ≤ ENNReal.ofReal (Y*J) * R
  rw [← ez, ← ENNReal.ofReal_mul (mul_pos hY hj).le, mul_assoc]
  apply hy a b hab ht v hv (J*Z) (mul_nonneg hj.le hz)
  intro j i
  obtain ⟨δ,hδ,hgap,hn⟩ := hw j
  obtain ⟨Q,hq,hsol⟩ := hd a b hab A hA hcost v f he j (fun u => (hv' j u).1)
  have hs' (u) : supCost (M := N) (Metric.ball (P.center j) (P.R j) ×ˢ I)
      (rawComponents P v j u) ≤ ENNReal.ofReal (S*Z) := by
    rw [ENNReal.ofReal_mul hS.le, ez]
    exact (hs I v j u).trans (mul_le_mul_right le_add_self _)
  have est := localEst (P.center j) (P.r j) (P.R j) a b a δ (P.pos j) hδ hgap
    le_rfl hab ht (.inl rfl) Q hq (rawComponents P v j) (rawComponents P f j) hsol
    (U*Z) (S*Z) (U*Z) (mul_nonneg hU.le hz) (mul_nonneg hS.le hz) (mul_nonneg hU.le hz)
    (hf'' j) (fun u => ⟨(hv' j u).1,(hv' j u).2.trans_lt ENNReal.ofReal_lt_top,hs' u⟩)
    (fun _ => hi'' j) i
  rw [ite_eq_left rfl, ← add_mul, ← add_mul, ← mul_assoc] at est
  exact increase est (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC.le)
    (by positivity)) hz

section Estimates
variable {D : Set (X M)} {B : ℝ} {V : Type} [NormedAddCommGroup V]

lemma hb_cost {f : Fn M V} (hH : 0 ≤ H)
    (h : supCost (M := M) (D ×ˢ I) f + seminorm (M := M) (D ×ˢ I) α f ≤ ENNReal.ofReal H) :
    HB M D I α H f := by
  refine ⟨hH,fun p hp => ?_,fun p hp q hq => ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff hH).mp
    exact le_trans (le_iSup₂_of_le p hp le_rfl) (le_self_add.trans h)
  by_cases he : p = q
  · subst q
    rw [sub_self,norm_zero]
    exact mul_nonneg hH (Real.rpow_nonneg (distance_nonneg _ _) _)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (par_pos he) _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff hH).mp
  refine le_trans ?_ (le_add_self.trans h)
  exact le_iSup₂_of_le p hp (le_iSup₂_of_le q hq (le_iSup_of_le he le_rfl))

lemma hb_apply {ι : Type} [Fintype ι] {f : Fn M (ι → V)}
    (h : HB M D I α H f) (i : ι) : HB M D I α H (fun p => f p i) :=
  ⟨h.pos,fun p hp => (norm_le_pi_norm (f p) i).trans (h.size p hp),
    fun p hp q hq => (norm_le_pi_norm (f p - f q) i).trans (h.diff p hp q hq)⟩

lemma hb_cast {f : Fn M ℝ} (h : HB M D I α H f) :
    HB M D I α H (fun p => (f p : K)) := by
  refine ⟨h.pos,fun p hp => ?_,fun p hp q hq => ?_⟩
  · simpa using h.size p hp
  · rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]
    exact h.diff p hp q hq

lemma hb_add {f g : Fn M K} (h : HB M D I α H f) (k : HB M D I α B g) :
    HB M D I α (H+B) (fun p => f p + g p) := by
  refine ⟨add_nonneg h.pos k.pos,fun p hp =>
    (norm_add_le _ _).trans (add_le_add (h.size p hp) (k.size p hp)),fun p hp q hq => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.diff p hp q hq) (k.diff p hp q hq))

lemma hb_sum {ι : Type} [Fintype ι] {f : ι → Fn M K} (hH : 0 ≤ H)
    (h : ∀ i, HB M D I α H (f i)) :
    HB M D I α (Fintype.card ι * H) (fun p => ∑ i, f i p) := by
  refine ⟨by positivity,fun p hp => ?_,fun p hp q hq => ?_⟩
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (h i).size p hp).trans_eq
      (by simp))
  rw [← Finset.sum_sub_distrib, mul_assoc]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (h i).diff p hp q hq).trans_eq
    (by simp))

lemma hb_mul {f g : Fn M K} (h : HB M D I α H f) (k : HB M D I α B g) :
    HB M D I α (2*H*B) (fun p => f p * g p) := by
  have hH := h.pos
  have hk := k.pos
  refine ⟨by positivity,fun p hp => ?_,fun p hp q hq => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (h.size p hp) (k.size p hp) (norm_nonneg _) hH).trans
      (by linarith [mul_nonneg hH hk])
  rw [show f p * g p - f q * g q =
      f p * (g p - g q) + (f p - f q) * g q by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (h.size p hp) (k.diff p hp q hq) (norm_nonneg _) hH)
    (mul_le_mul (h.diff p hp q hq) (k.size q hq) (norm_nonneg _)
      (mul_nonneg hH (Real.rpow_nonneg (distance_nonneg _ _) _)))).trans_eq (by ring)

lemma hb_control {f : Fn M K} (ha : 0 < α) (h : HB M D I α H f) (hb : H+H ≤ B) :
    controlled (M := M) D I 0 α B f := by
  refine ⟨regular_zero_iff.mpr (h.cont ha),?_⟩
  rw [norm_zero_eq]
  exact (add_le_add h.sup h.semi).trans ((ENNReal.ofReal_add h.pos h.pos).ge.trans
    (ENNReal.ofReal_le_ofReal hb))
end Estimates

/-- In a local frame the first derivative differs from the ordinary
derivative by a matrix. The second derivative has two lower orders. -/
structure Correction (E : SmoothBundle M K) where
  firstOrder : Ix M → Fin E.rank → Fin E.rank → X M → K
  gradient : Ix M → Ix M → Ix M → Fin E.rank → Fin E.rank → X M → K
  value : Ix M → Ix M → Fin E.rank → Fin E.rank → X M → K

variable (P : SchauderCover G)

abbrev outer (j : Fin P.count) := Metric.ball (P.center j) (P.R j)
abbrev frame (j : Fin P.count) := G.atlas.center (P.index j)

def Correction.smooth (W : Correction E) (D : Set (X M)) :=
  (∀ i u w, ContDiffOn ℝ ∞ (W.firstOrder i u w) D) ∧
  (∀ i j k u w, ContDiffOn ℝ ∞ (W.gradient i j k u w) D) ∧
  (∀ i j u w, ContDiffOn ℝ ∞ (W.value i j u w) D)

def corrected (j : Fin P.count) (W : Correction E) (A : LinearData E) : Coeff M K E.rank where
  A := A.A (frame P j)
  B p k u w := A.B (frame P j) p k u w + ∑ i, ∑ r,
    (A.A (frame P j) p i r : K) * W.gradient i r k u w p.1
  C p u w := A.C (frame P j) p u w + (∑ i, ∑ r,
    (A.A (frame P j) p i r : K) * W.value i r u w p.1) +
    ∑ i, ∑ z, A.B (frame P j) p i u z * W.firstOrder i z w p.1

lemma uniform_smooth {ι : Type} [Fintype ι] {z : X M} {R : ℝ}
    (ha : 0 < α) (ha' : α < 1) (w : ι → X M → K)
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) (Metric.closedBall z R)) :
    ∃ L : ℝ, 0 < L ∧ ∀ i I, HB M (Metric.ball z R) I α L (fun p => w i p.1) := by
  obtain ⟨B,hB,h⟩ := uniform_finite
    (Q := fun i c => ∀ I, HB M (Metric.ball z R) I α c (fun p => w i p.1))
    (fun i => smooth_bound ha ha' (hw i))
  refine ⟨B,hB,fun i I => ?_⟩
  obtain ⟨c,hc,h'⟩ := h i
  exact (h' I).mono hc

lemma original_bounds (j : Fin P.count) {A : LinearData E} (hH : 0 ≤ H)
    (h : coefficientNorm G.atlas I α A ≤ ENNReal.ofReal H) :
    HB M (outer P j) I α H (A.A (frame P j)) ∧
    HB M (outer P j) I α H (A.B (frame P j)) ∧
    HB M (outer P j) I α H (A.C (frame P j)) := by
  unfold coefficientNorm at h
  have hj := (Finset.single_le_sum (f := fun u =>
    let a := G.atlas.center u
    let S := core G.atlas u ×ˢ I
    supCost S (A.A a) + seminorm S α (A.A a) +
    supCost S (A.B a) + seminorm S α (A.B a) +
    supCost S (A.C a) + seminorm S α (A.C a)) (fun _ _ => bot_le)
      (Finset.mem_univ (P.index j))).trans h
  have part {V : Type} [NormedAddCommGroup V] {f : Fn M V}
      (hh : supCost (M := M) (core G.atlas (P.index j) ×ˢ I) f +
        seminorm (M := M) (core G.atlas (P.index j) ×ˢ I) α f ≤ ENNReal.ofReal H) :
      HB M (outer P j) I α H f := by
    have b := hb_cost hH hh
    have m : outer P j ×ˢ I ⊆ core G.atlas (P.index j) ×ˢ I :=
      fun _ hp => ⟨outer_core P j (Metric.ball_subset_closedBall hp.1), hp.2⟩
    exact ⟨hH,fun p hp => b.size p (m hp),fun p hp q hq => b.diff p (m hp) q (m hq)⟩
  dsimp only at hj
  rw [add_assoc (_ + _ + _ + _),add_assoc (_ + _) _ (seminorm _ _ _)] at hj
  exact ⟨part (le_self_add.trans (le_self_add.trans hj)),
    part (le_add_self.trans (le_self_add.trans hj)), part (le_add_self.trans hj)⟩

lemma corrected_bounds (j : Fin P.count) (W : Correction E)
    (hw : W.smooth (Metric.closedBall (P.center j) (P.R j)))
    (ha : 0 < α) (ha' : α < 1) (hH : 0 ≤ H) (l L : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ I A, LinearSystem G I α l L A →
      coefficientNorm G.atlas I α A ≤ ENNReal.ofReal H →
      bounds (outer P j) I 0 α l L B (corrected P j W A) := by
  obtain ⟨U,hU,hu⟩ := uniform_smooth ha ha'
    (fun t : Ix M × Fin E.rank × Fin E.rank => W.firstOrder t.1 t.2.1 t.2.2)
    (fun _ => hw.1 _ _ _)
  obtain ⟨V,hV,hv⟩ := uniform_smooth ha ha'
    (fun t : Ix M × Ix M × Ix M × Fin E.rank × Fin E.rank =>
      W.gradient t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) (fun _ => hw.2.1 _ _ _ _ _)
  obtain ⟨Z,hZ,hz⟩ := uniform_smooth ha ha'
    (fun t : Ix M × Ix M × Fin E.rank × Fin E.rank =>
      W.value t.1 t.2.1 t.2.2.1 t.2.2.2) (fun _ => hw.2.2 _ _ _ _)
  let d : ℝ := Fintype.card (Ix M)
  let m : ℝ := Fintype.card (Fin E.rank)
  let b := H + d * (d * (2*H*V))
  let c := H + d * (d * (2*H*Z)) + d * (m * (2*H*U))
  have hd : 0 ≤ d := by unfold d; positivity
  have hm : 0 ≤ m := by unfold m; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨1 + 2*H + 2*b + 2*c,by positivity,?_⟩
  intro I A hA h
  obtain ⟨h₁,h₂,h₃⟩ := original_bounds P j hH h
  refine ⟨fun p hp => hA.2.2.2.2.2.1 (P.index j) p
    ⟨outer_core P j (Metric.ball_subset_closedBall hp.1), hp.2⟩,?_,?_,?_⟩
  · intro i r
    exact hb_control ha (hb_apply (hb_apply h₁ i) r) (by linarith)
  · intro k u w
    have hB := hb_add (hb_apply (hb_apply (hb_apply h₂ k) u) w)
      (hb_sum (show 0 ≤ d * (2*H*V) by positivity) fun i =>
        hb_sum (show 0 ≤ 2*H*V by positivity) fun r =>
          hb_mul (hb_cast (hb_apply (hb_apply h₁ i) r)) (hv (i,r,k,u,w) I))
    exact hb_control ha hB (show b+b ≤ _ by linarith)
  · intro u w
    have hC := hb_add (hb_add (hb_apply (hb_apply h₃ u) w)
      (hb_sum (show 0 ≤ d * (2*H*Z) by positivity) fun i =>
        hb_sum (show 0 ≤ 2*H*Z by positivity) fun r =>
          hb_mul (hb_cast (hb_apply (hb_apply h₁ i) r)) (hz (i,r,u,w) I)))
      (hb_sum (show 0 ≤ m * (2*H*U) by positivity) fun i =>
        hb_sum (show 0 ≤ 2*H*U by positivity) fun z =>
          hb_mul (hb_apply (hb_apply (hb_apply h₂ i) u) z) (hu (i,z,w) I))
    exact hb_control ha hC (show c+c ≤ _ by linarith)

lemma time_chart (a x : M) (v : Path E) {t : ℝ} (ht : UniqueDiffWithinAt ℝ I t)
    (hv : ∀ i, DifferentiableWithinAt ℝ (fun s => E.coord a x (v s x) i) I t) (u : Fin E.rank) :
    derivWithin (fun s => E.coord a x (v s x) u) I t =
    E.coord a x (timeDerivative I v t x) u := by
  let e := ((E.coord a x).symm.trans (E.coord x x)).toContinuousLinearEquiv
  let z := fun s => E.coord a x (v s x)
  let w := fun i => derivWithin (fun s => E.coord a x (v s x) i) I t
  have h : HasDerivWithinAt z w I t :=
    hasDerivWithinAt_pi.mpr (fun i => (hv i).hasDerivWithinAt)
  have he := (((e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivWithinAt
    t h).derivWithin ht
  have eq : (e.toContinuousLinearMap.restrictScalars ℝ) ∘ z =
      fun s => E.coord x x (v s x) := by
    funext s
    change E.coord x x ((E.coord a x).symm (E.coord a x (v s x))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [eq] at he
  unfold timeDerivative
  rw [he]
  change w u = E.coord a x ((E.coord x x).symm (E.coord x x ((E.coord a x).symm w))) u
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]

lemma raw_space (j : Fin P.count) {v : Path E}
    (hv : ∀ i, Regular (M := M) (outer P j) I 2 (rawComponents P v j i))
    (t : ℝ) (ht : t ∈ I) (i : Fin E.rank) :
    ContDiffOn ℝ 2 (fun y => rawComponents P v j i (y,t)) (outer P j) := by
  let e := continuousMultilinearCurryFin0 ℝ ℝ K
  have hc := (hv i 0 (by decide)).2.1 t ht
  simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] at hc
  simpa [e,Function.comp_def] using e.contDiff.comp_contDiffOn hc

def localField (a : M) (v : Field E) (i : Fin E.rank) (y : X M) :=
  E.coord a ((chart a).symm y) (v ((chart a).symm y)) i

def expression (Q : Coeff M K E.rank) (a : M) (v : Field E) (y : X M) (t : ℝ)
    (u : Fin E.rank) : K :=
  (∑ i, ∑ r, Q.A (y,t) i r • d2 (M := M) (localField a v u) y i r) +
  (∑ i, ∑ w, Q.B (y,t) i u w * fderiv ℝ (localField a v w) y (Pi.single i 1)) +
  (∑ w, Q.C (y,t) u w * localField a v w y)

def Represents (j : Fin P.count) (W : Correction E) : Prop :=
  ∀ {I : Set ℝ} {α l L : ℝ} {A : LinearData E}, LinearSystem G I α l L A →
  ∀ t ∈ I, ∀ v : Field E, (∀ i, ContDiffOn ℝ 2 (localField (frame P j) v i) (outer P j)) →
  ∀ y ∈ outer P j, ∀ u,
    let a := frame P j
    let x := (chart a).symm y
    E.coord a x (linearAt G A x t v x) u = expression (corrected P j W A) a v y t u

lemma raw_solves {a b : ℝ} (hab : a < b) {A : LinearData E}
    (hA : LinearSystem G (Icc a b) α l L A)
    {v f : Path E} (he : ∀ t ∈ Icc a b, timeDerivative (Icc a b) v t - linearOperator G A v t = f t)
    (j : Fin P.count) {W : Correction E} (hw : Represents P j W)
    (hv : ∀ i, Regular (M := M) (outer P j) (Icc a b) 2 (rawComponents P v j i)) :
    solves (M := M) (outer P j) (Icc a b) (corrected P j W A)
      (rawComponents P v j) (rawComponents P f j) := by
  intro y hy t ht u
  let c := frame P j
  let x := (chart c).symm y
  have eq : timeDerivative (Icc a b) v t x = linearAt G A x t (v t) x + f t x :=
    congrFun (sub_eq_iff_eq_add'.mp (he t ht)) x
  have h := hw hA t ht (v t) (raw_space P j hv t ht) y hy u
  change derivWithin (fun s => E.coord c x (v s x) u) (Icc a b) t =
    expression (corrected P j W A) c (v t) y t u + E.coord c x (f t x) u
  rw [time_chart c x v (uniqueDiffOn_Icc hab t ht)
    (fun i => ((hv i 1 (by decide)).1 y hy).differentiableOn (by simp) t ht),
    eq,map_add,Pi.add_apply]
  exact congrArg (· + E.coord c x (f t x) u) h

lemma reduction_of_representation
    (rep : ∀ j, ∃ W : Correction E,
      W.smooth (Metric.closedBall (P.center j) (P.R j)) ∧ Represents P j W)
    (α l L H : ℝ) (ha : 0 < α) (ha' : α < 1) (hH : 0 ≤ H) : Reduction P α l L H := by
  choose W hs hr using rep
  obtain ⟨C,hC,h⟩ := uniform_finite
    (Q := fun j B => ∀ I A, LinearSystem G I α l L A →
      coefficientNorm G.atlas I α A ≤ ENNReal.ofReal H →
      bounds (outer P j) I 0 α l L B (corrected P j (W j) A))
    (fun j => corrected_bounds P j (W j) (hs j) ha ha' hH l L)
  refine ⟨C,hC.le,?_⟩
  intro a b hab I A hA hcost v f he j D hv
  obtain ⟨B,hB,hb⟩ := h j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb I A hA hcost
  have inc {V : Type} [RCLike V] {g : Fn M V} (hg : controlled (M := M) D I 0 α B g) :
      controlled (M := M) D I 0 α C g :=
    ⟨hg.1,hg.2.trans (ENNReal.ofReal_le_ofReal hB)⟩
  exact ⟨_,⟨h₁,fun i r => inc (h₂ i r),fun i u w => inc (h₃ i u w),fun u w => inc (h₄ u w)⟩,
    raw_solves P hab hA he j (hr j) hv⟩

section Taylor
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The quadratic Taylor polynomial realizes a finite two-jet by a smooth function. -/
lemma match_jet {g : V → W} {x : V} (h : ContDiffAt ℝ 2 g x) :
    ∃ p : V → W, ContDiff ℝ ∞ p ∧ p x = g x ∧ fderiv ℝ p x = fderiv ℝ g x ∧
      fderiv ℝ (fderiv ℝ p) x = fderiv ℝ (fderiv ℝ g) x := by
  let A := fderiv ℝ g x
  let B := fderiv ℝ (fderiv ℝ g) x
  have symm : ∀ u v, B u v = B v u := h.isSymmSndFDerivAt (by simp)
  let p := fun y => g x + A (y-x) + (2:ℝ)⁻¹ • B (y-x) (y-x)
  have hp (y : V) : HasFDerivAt p (A + B (y-x)) y := by
    have hy : HasFDerivAt (fun z => z - x) (ContinuousLinearMap.id ℝ V) y :=
      (hasFDerivAt_id y).sub_const x
    have hf := ((hasFDerivAt_const (g x) y (𝕜 := ℝ)).add
      (A.hasFDerivAt.comp y hy)).add
      (((B.hasFDerivAt.comp y hy).clm_apply hy).const_smul (2:ℝ)⁻¹)
    convert hf using 1
    · rfl
    ext u
    simp only [_root_.add_apply, _root_.zero_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_add,
      _root_.smul_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]
    rw [symm u (y-x),← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨p,by unfold p; fun_prop,by simp [p],by rw [(hp x).fderiv]; simp [A],?_⟩
  rw [show fderiv ℝ p = fun y => A + B (y-x) by funext y; exact (hp y).fderiv]
  have hf := (B.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add A
  exact hf.fderiv

end Taylor

open scoped Manifold

lemma section_from_components (a : M) (p : Fin E.rank → X M → K)
    (hp : ∀ i, ContDiff ℝ ∞ (p i)) :
    E.SectionOn (patch E a) (fun x => (E.coord a x).symm (fun i => p i (chart a x))) := by
  intro b i
  let U := patch E a ∩ E.patch b
  have hc : ContMDiffOn M.model (modelWithCornersSelf ℝ (X M)) ∞ (chart a) (chart a).source := by
    rw [show (chart a).source = _ from extChartAt_source (I := M.model) a]
    exact contMDiffOn_extChartAt
  have h (k : Fin E.rank) : ScalarOn M U (fun x =>
      E.coord b x ((E.coord a x).symm (Pi.single k 1)) i * p k (chart a x)) :=
    (show ContDiff ℝ ∞ (fun p : K × K => p.1 * p.2) by fun_prop).contMDiff.comp_contMDiffOn <|
    ((E.transition b a (Pi.single k 1) i).mono (show U ⊆ _ from fun _ hx => ⟨hx.2,hx.1.2⟩)).prodMk_space
      ((hp k).contMDiff.comp_contMDiffOn (hc.mono (fun _ hx => hx.1.1)))
  unfold ScalarOn
  refine (contMDiffOn_finsetSum (t := Finset.univ) (fun k _ => h k)).congr ?_
  intro x _
  rw [frame_expansion b a]
  simp only [LinearEquiv.apply_symm_apply]

def sameJet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) (f g : V → K) : Prop :=
  f x = g x ∧ fderiv ℝ f x = fderiv ℝ g x ∧ fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x

lemma match_section {a : M} {y : X M} (hy : (chart a).target ∈ 𝓝 y)
    (v : Field E) (hv : ∀ i, ContDiffAt ℝ 2 (localField a v i) y) :
    ∃ w : Field E, E.SectionOn (patch E a) w ∧
      ∀ i, sameJet y (localField a w i) (localField a v i) := by
  choose p hp h₀ h₁ h₂ using fun i => match_jet (hv i)
  let w : Field E := fun x => (E.coord a x).symm (fun i => p i (chart a x))
  refine ⟨w,section_from_components a p hp,fun i => ?_⟩
  have he : localField a w i =ᶠ[𝓝 y] p i := by
    filter_upwards [hy] with z hz
    simp only [localField,w,LinearEquiv.apply_symm_apply,(chart a).right_inv hz]
  exact ⟨he.eq_of_nhds.trans (h₀ i),he.fderiv_eq.trans (h₁ i),
    (he.fderiv (𝕜 := ℝ)).fderiv_eq.trans (h₂ i)⟩

open Geometry

lemma sum_swap_three {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (f : ι → κ → μ → K) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  rw [Finset.sum_comm (f := fun k i => ∑ j, f i j k)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum_swap_four {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    (f : ι → κ → μ → ν → K) :
    (∑ i, ∑ j, ∑ k, ∑ r, f i j k r) = ∑ k, ∑ r, ∑ i, ∑ j, f i j k r := by
  rw [sum_swap_three (fun i j k => ∑ r, f i j k r)]
  exact Finset.sum_congr rfl fun k _ => sum_swap_three (fun i j r => f i j k r)

lemma expand_sums {ι μ : Type} [Fintype ι] [Fintype μ]
    (A : ι → ι → K) (B : ι → μ → K) (C : μ → K)
    (R : ι → ι → ι → μ → K) (S : ι → ι → μ → K) (T : ι → μ → μ → K)
    (h : ι → ι → K) (d : ι → μ → K) (v : μ → K) :
    (∑ i, ∑ j, A i j * (h i j + (∑ k, ∑ w, R i j k w * d k w) + ∑ w, S i j w * v w)) +
      ((∑ i, ∑ z, B i z * (d i z + ∑ w, T i z w * v w)) + ∑ w, C w * v w) =
    (∑ i, ∑ j, A i j * h i j) + (∑ k, ∑ w, (B k w + ∑ i, ∑ j, A i j * R i j k w) * d k w) +
      ∑ w, (C w + (∑ i, ∑ j, A i j * S i j w) + ∑ i, ∑ z, B i z * T i z w) * v w := by
  simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,mul_assoc]
  rw [sum_swap_four (fun i j k w => A i j * (R i j k w * d k w)),
    sum_swap_three (fun i j w => A i j * (S i j w * v w)),
    sum_swap_three (fun i z w => B i z * (T i z w * v w))]
  ac_rfl

def spatialPartial (a : M) (v : Field E) (y : X M) (i : Ix M) (w : Fin E.rank) :=
  fderiv ℝ (localField a v w) y (Pi.single i 1)

def Expansion (a : M) (W : Correction E) (v : Field E) (y : X M) (G : Background E) :=
  let x := (chart a).symm y
  (∀ i u, E.coord a x (first G.conn v x (axis a x i)) u =
    spatialPartial a v y i u + ∑ w, W.firstOrder i u w y * localField a v w y) ∧
  (∀ i r u, E.coord a x (second G.metric G.conn a v x i r) u =
    d2 (M := M) (localField a v u) y i r +
      (∑ k, ∑ w, W.gradient i r k u w y * spatialPartial a v y k w) +
      ∑ w, W.value i r u w y * localField a v w y)

lemma expand_operator (j : Fin P.count) (W : Correction E) (v : Field E)
    (A : LinearData E) (t : ℝ) {y : X M} (hy : y ∈ outer P j)
    (hex : Expansion (frame P j) W v y G) (u : Fin E.rank) :
    let a := frame P j
    let x := (chart a).symm y
    E.coord a x (linearAt G A a t v x) u = expression (corrected P j W A) a v y t u := by
  intro a x
  have hr : chart a x = y := (chart a).right_inv
    (domain_target (P.inside j (Metric.ball_subset_closedBall hy))).1
  have hx : E.coord a x (v x) = fun w => localField a v w y := rfl
  dsimp only [x,a] at hr hx ⊢
  simp only [linearAt,hr,Parabolic.Systems.principal,map_add,map_sum,map_smul,LinearEquiv.apply_symm_apply,
    Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,act,hex.1,hex.2,hx,
    expression,corrected,RCLike.real_smul_eq_coe_mul]
  exact expand_sums (fun i r => (A.A a (y,t) i r : K)) (fun i => A.B a (y,t) i u)
    (A.C a (y,t) u) (fun i r k w => W.gradient i r k u w y)
    (fun i r w => W.value i r u w y) (fun i z w => W.firstOrder i z w y)
    (d2 (M := M) (localField a v u) y) (spatialPartial a v y) (fun w => localField a v w y)

section JetCalculus
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f g w : V → K} {x : V}

structure Contact (x : V) (f g : V → K) : Prop where
  left : ContDiffAt ℝ 2 f x
  right : ContDiffAt ℝ 2 g x
  jet : sameJet x f g

lemma Contact.congr {f' g' : V → K} (h : Contact x f g)
    (hf : f' =ᶠ[𝓝 x] f) (hg : g' =ᶠ[𝓝 x] g) : Contact x f' g' :=
  ⟨h.left.congr_of_eventuallyEq hf,h.right.congr_of_eventuallyEq hg,
    hf.eq_of_nhds.trans (h.jet.1.trans hg.eq_of_nhds.symm),
    hf.fderiv_eq.trans (h.jet.2.1.trans hg.fderiv_eq.symm),
    (hf.fderiv (𝕜 := ℝ)).fderiv_eq.trans
      (h.jet.2.2.trans (hg.fderiv (𝕜 := ℝ)).fderiv_eq.symm)⟩

lemma diff₂ (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (h.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)

lemma nearby (h : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

lemma Contact.precomp (φ : V → V) (h : Contact (φ x) f g) (hp : ContDiffAt ℝ 2 φ x) :
    Contact x (f ∘ φ) (g ∘ φ) := by
  have hd := hp.differentiableAt (by simp)
  have he {u : V → K} (hu : ContDiffAt ℝ 2 u (φ x)) :
      fderiv ℝ (u ∘ φ) =ᶠ[𝓝 x] fun y => (fderiv ℝ u (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hd.continuousAt.eventually (nearby hu),hp.eventually (by simp)] with y hy hy'
    exact fderiv_comp y hy (hy'.differentiableAt (by simp))
  have hp' := (hp.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)
  refine ⟨h.left.comp x hp,h.right.comp x hp,h.jet.1,?_,?_⟩
  · rw [(he h.left).eq_of_nhds,(he h.right).eq_of_nhds,h.jet.2.1]
  · erw [(he h.left).fderiv_eq,(he h.right).fderiv_eq,
        fderiv_clm_comp ((diff₂ h.left).comp x hd) hp',
        fderiv_clm_comp ((diff₂ h.right).comp x hd) hp',
        fderiv_comp x (diff₂ h.left) hd, fderiv_comp x (diff₂ h.right) hd]
    simp only [Function.comp_apply,h.jet.2.1,h.jet.2.2]

lemma Contact.mul (h : Contact x f g) (hw : ContDiffAt ℝ 2 w x) :
    Contact x (fun y => w y * f y) (fun y => w y * g y) := by
  have hd := hw.differentiableAt (by simp)
  have he {u : V → K} (hu : ContDiffAt ℝ 2 u x) :
      fderiv ℝ (fun y => w y * u y) =ᶠ[𝓝 x]
        fun y => w y • fderiv ℝ u y + u y • fderiv ℝ w y := by
    filter_upwards [nearby hw,nearby hu] with y hy hy'
    exact fderiv_fun_mul hy hy'
  have hf := h.left.differentiableAt (by simp)
  have hg := h.right.differentiableAt (by simp)
  refine ⟨hw.mul h.left,hw.mul h.right,congrArg (w x * ·) h.jet.1,?_,?_⟩
  · rw [(he h.left).eq_of_nhds,(he h.right).eq_of_nhds,h.jet.2.1,h.jet.1]
  · erw [(he h.left).fderiv_eq,(he h.right).fderiv_eq,
        fderiv_fun_add (hd.smul (diff₂ h.left)) (hf.smul (diff₂ hw)),
        fderiv_fun_add (hd.smul (diff₂ h.right)) (hg.smul (diff₂ hw)),
        fderiv_smul hd (diff₂ h.left),fderiv_smul hd (diff₂ h.right),
        fderiv_smul hf (diff₂ hw),fderiv_smul hg (diff₂ hw),
        h.jet.2.2,h.jet.2.1,h.jet.1]

lemma Contact.add {u v : V → K} (h : Contact x f g) (k : Contact x u v) :
    Contact x (fun y => f y + u y) (fun y => g y + v y) := by
  have he {a b : V → K} (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
      fderiv ℝ (fun y => a y + b y) =ᶠ[𝓝 x] fun y => fderiv ℝ a y + fderiv ℝ b y := by
    filter_upwards [nearby ha,nearby hb] with y hy hy'
    exact fderiv_fun_add hy hy'
  refine ⟨h.left.add k.left,h.right.add k.right,congrArg₂ (· + ·) h.jet.1 k.jet.1,?_,?_⟩
  · rw [(he h.left k.left).eq_of_nhds,(he h.right k.right).eq_of_nhds,h.jet.2.1,k.jet.2.1]
  · rw [(he h.left k.left).fderiv_eq,(he h.right k.right).fderiv_eq,
      fderiv_fun_add (diff₂ h.left) (diff₂ k.left),fderiv_fun_add (diff₂ h.right) (diff₂ k.right),
      h.jet.2.2,k.jet.2.2]

lemma contact_sum {ι : Type} (s : Finset ι) {a b : ι → V → K}
    (h : ∀ i, Contact x (a i) (b i)) :
    Contact x (fun y => ∑ i ∈ s, a i y) (fun y => ∑ i ∈ s, b i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffAt_const,contDiffAt_const,rfl,rfl,rfl⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih
end JetCalculus

lemma contact_change (hc : Closed M) {a b x : M} (ha : x ∈ patch E a) (hb : x ∈ patch E b)
    {v w : Field E} (h : ∀ i, Contact (chart a x) (localField a v i) (localField a w i))
    (u : Fin E.rank) : Contact (chart b x) (localField b v u) (localField b w u) := by
  let U := domain E b univ ∩ (chart b).symm ⁻¹' patch E a
  let φ := fun y => chart a ((chart b).symm y)
  let T := fun i y => E.coord b ((chart b).symm y)
    ((E.coord a ((chart b).symm y)).symm (Pi.single i 1)) u
  have hn : U ∈ 𝓝 (chart b x) := by
    apply inter_mem (chart_domain_nhds hc hb)
    apply (continuousAt_extChartAt_symm' hb.1).preimage_mem_nhds
    rw [(chart b).left_inv hb.1]
    exact inter_mem (extChartAt_source_mem_nhds' ha.1) ((E.opened a).mem_nhds ha.2)
  have hs := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) b).mono
    (fun y (hy : y ∈ U) => (domain_target hy.1).1)
  have he : ContMDiffOn M.model (modelWithCornersSelf ℝ (X M)) ∞ (chart a) (chart a).source := by
    rw [show (chart a).source = _ from extChartAt_source (I := M.model) a]
    exact contMDiffOn_extChartAt
  have hp : ContDiffAt ℝ 2 φ (chart b x) :=
    (((he.comp hs (fun _ hy => hy.2.1)).contDiffOn).contDiffAt hn).of_le (by simp)
  have ht (i) : ContDiffAt ℝ 2 (T i) (chart b x) :=
    (((E.transition b a (Pi.single i 1) u).comp hs
      (fun _ hy => ⟨(domain_target hy.1).2.2,hy.2.2⟩)).contDiffOn.contDiffAt hn).of_le (by simp)
  have eq (s : Field E) : localField b s u =ᶠ[𝓝 (chart b x)]
      fun y => ∑ i, T i y * (localField a s i ∘ φ) y := by
    filter_upwards [hn] with y hy
    unfold localField
    rw [frame_expansion b a]
    have hl : (chart a).symm (chart a ((chart b).symm y)) = (chart b).symm y :=
      (chart a).left_inv hy.2.1
    exact Finset.sum_congr rfl fun i _ => congrArg (T i y * ·)
      (congrArg (fun z => E.coord a z (s z) i) hl.symm)
  have h' (i) : Contact (φ (chart b x)) (localField a v i) (localField a w i) := by
    unfold φ
    rw [(chart b).left_inv hb.1]
    exact h i
  exact (contact_sum Finset.univ (fun i => ((h' i).precomp φ hp).mul (ht i))).congr (eq v) (eq w)

lemma Contact.d2_eq {f g : X M → K} {y : X M} (h : Contact y f g) (i r : Ix M) :
    d2 (M := M) f y i r = d2 (M := M) g y i r := by
  unfold d2
  rw [fderiv_clm_apply (diff₂ h.left) (differentiableAt_const _),
      fderiv_clm_apply (diff₂ h.right) (differentiableAt_const _),h.jet.2.1,h.jet.2.2]

def ChartFormula (G : Background E) (a : M) (W : Correction E) : Prop :=
  W.smooth (domain E a univ) ∧
    ∀ y ∈ domain E a univ, ∀ v : Field E, (∀ i, ContDiffAt ℝ 2 (localField a v i) y) →
      Expansion a W v y G

lemma operator_contact {a : M} {W : Correction E} (hw : ChartFormula G a W)
    {v w : Field E} {x : M} (hx : x ∈ patch E a)
    (h : ∀ i, Contact (chart a x) (localField a v i) (localField a w i))
    (A : LinearData E) (t : ℝ) :
    linearAt G A a t v x = linearAt G A a t w x := by
  have hy : chart a x ∈ domain E a univ := ⟨x,⟨hx,trivial⟩,rfl⟩
  have hv := hw.2 _ hy v (fun i => (h i).left)
  have hw' := hw.2 _ hy w (fun i => (h i).right)
  unfold Expansion at hv hw'
  dsimp only at hv hw'
  rw [(chart a).left_inv hx.1] at hv hw'
  have h0 (i) := (h i).jet.1
  have h1 (i) := (h i).jet.2.1
  have h2 (i) := (h i).d2_eq (M := M)
  have eq : E.coord a x (v x) = E.coord a x (w x) := by
    funext i
    exact (congrArg (fun z => E.coord a z (v z) i) ((chart a).left_inv hx.1)).symm.trans
      ((h0 i).trans (congrArg (fun z => E.coord a z (w z) i) ((chart a).left_inv hx.1)))
  have ef (i) : E.coord a x (first G.conn v x (axis a x i)) =
      E.coord a x (first G.conn w x (axis a x i)) := by
    funext u
    rw [hv.1,hw'.1]
    simp only [spatialPartial,h0,h1]
  have es (i r) : second G.metric G.conn a v x i r = second G.metric G.conn a w x i r := by
    apply (E.coord a x).injective
    funext u
    rw [hv.2,hw'.2]
    simp only [spatialPartial,h0,h1,h2]
  simp only [linearAt,Parabolic.Systems.principal,es,ef,eq]

/-- Apply descent only to the smooth test section, then use contact in both charts. -/
lemma descent (form : ∀ a, ∃ W, ChartFormula G a W)
    {a x : M} (hx : x ∈ patch E a) {A : LinearData E} (hA : LinearSystem G I α l L A)
    {t : ℝ} (ht : t ∈ I) (v : Field E)
    (hv : ∀ i, ContDiffAt ℝ 2 (localField a v i) (chart a x)) :
    linearAt G A x t v x = linearAt G A a t v x := by
  have hn : (chart a).target ∈ 𝓝 (chart a x) :=
    mem_of_superset (chart_domain_nhds G.closed hx) fun _ h => (domain_target h).1
  obtain ⟨w,hw,hj⟩ := match_section hn v hv
  have h (i) : Contact (chart a x) (localField a w i) (localField a v i) := by
    have hs := ((hw a i).comp (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a |>.mono
      (fun y (hy : y ∈ domain E a univ) => (domain_target hy).1))
      (fun y hy => ⟨(domain_target hy).2,(domain_target hy).2.2⟩)).contDiffOn
    exact ⟨(hs.contDiffAt (chart_domain_nhds G.closed hx)).of_le (by simp),hv i,hj i⟩
  have xx : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
  obtain ⟨_,hX⟩ := form x
  obtain ⟨_,hY⟩ := form a
  have ho : IsOpen (patch E a) := by
    unfold patch chart
    rw [extChartAt_source]
    exact (chartAt _ a).open_source.inter (E.opened a)
  rw [← operator_contact hX xx (contact_change G.closed hx xx h) A t,
    ← operator_contact hY hx h A t]
  exact (hA.2.2.2.2.2.2 a x hx t ht w _ ho hx hw).symm

lemma represents_of_formula (form : ∀ a, ∃ W, ChartFormula G a W) (j : Fin P.count) :
    ∃ W : Correction E, W.smooth (Metric.closedBall (P.center j) (P.R j)) ∧ Represents P j W := by
  obtain ⟨W,hW⟩ := form (frame P j)
  refine ⟨W,⟨fun i u w => (hW.1.1 i u w).mono (P.inside j),
    fun i r k u w => (hW.1.2.1 i r k u w).mono (P.inside j),
    fun i r u w => (hW.1.2.2 i r u w).mono (P.inside j)⟩,?_⟩
  intro I α l L A hA t ht v hv y hy u a x
  have hd := P.inside j (Metric.ball_subset_closedBall hy)
  have hp : x ∈ patch E a := (domain_target hd).2
  have he : chart a x = y := (chart a).right_inv (domain_target hd).1
  have hc (i) := (hv i).contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  rw [descent form hp hA ht v (by rw [he]; exact hc)]
  exact expand_operator P j W v A t hy (hW.2 y hd v hc) u

theorem slab_of_formula (hcyl : cylinderEstimate)
    (form : ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
      (B : Background F) (a : N), ∃ W, ChartFormula B a W) : slabEstimate := by
  apply assemble hcyl
  intro N V inst F B Q α l L H ha ha' _ _ hH
  exact reduction_of_representation Q (represents_of_formula Q (form B)) α l L H ha ha' hH

abbrev ConnectionMatrix (E : SmoothBundle M K) :=
  Ix M → Fin E.rank → Fin E.rank → X M → K
abbrev Christoffel (M : Manifold) := Ix M → Ix M → Ix M → X M → ℝ

def FrameLaw (G : Background E) (a : M) (F : ConnectionMatrix E) : Prop :=
  (∀ i u w, ContDiffOn ℝ ∞ (F i u w) (domain E a univ)) ∧
  ∀ y ∈ domain E a univ, ∀ v : Field E, (∀ i, DifferentiableAt ℝ (localField a v i) y) →
  ∀ i u, localField a (fun x => first G.conn v x (axis a x i)) u y =
    spatialPartial a v y i u + ∑ w, F i u w y * localField a v w y

def MetricLaw (G : Background E) (a : M) (Γ : Christoffel M) : Prop :=
  (∀ i r k, ContDiffOn ℝ ∞ (Γ i r k) (domain E a univ)) ∧
  ∀ y ∈ domain E a univ, ∀ i r,
    let x := (chart a).symm y
    leviCivita G.metric (coordField a r) x (axis a x i) =
      ∑ k, Γ i r k y • axis a x k

def correction (F : ConnectionMatrix E) (Γ : Christoffel M) : Correction E where
  firstOrder := F
  gradient i r k u w y := (if i = k then F r u w y else 0) +
    (if r = k then F i u w y else 0) - if u = w then (Γ i r k y : K) else 0
  value i r u w y := fderiv ℝ (F r u w) y (Pi.single i 1) +
    (∑ z, F i u z y * F r z w y) - ∑ k, (Γ i r k y : K) * F k u w y

lemma correction_smooth {a : M} {F : ConnectionMatrix E} {Γ : Christoffel M}
    (hf : FrameLaw G a F) (hg : MetricLaw G a Γ) :
    (correction F Γ).smooth (domain E a univ) := by
  have hc (i r k) := (RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn (hg.1 i r k)
  refine ⟨hf.1,?_,?_⟩
  · intro i r k u w
    dsimp only [correction]
    apply ContDiffOn.sub
    · apply ContDiffOn.add
      · split <;> first | exact hf.1 _ _ _ | exact contDiffOn_const
      · split <;> first | exact hf.1 _ _ _ | exact contDiffOn_const
    · split <;> first | exact hc _ _ _ | exact contDiffOn_const
  intro i r u w
  exact ((((hf.1 r u w).fderiv_of_isOpen (domain_open G.closed a)
    (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).clm_apply (contDiffOn_const (c := Pi.single i 1))).add
    (ContDiffOn.sum fun z _ => (hf.1 i u z).mul (hf.1 r z w))).sub
      (ContDiffOn.sum fun k _ => (hc i r k).mul (hf.1 k u w))

lemma first_linear (D : E.Connection) (a x : M) (v : Field E) (u : Fin E.rank)
    (c : Ix M → ℝ) :
    E.coord a x (first D v x (∑ k, c k • axis a x k)) u =
      ∑ k, (c k : K) * E.coord a x (first D v x (axis a x k)) u := by
  let e := ((E.coord x x).symm.trans (E.coord a x)).toContinuousLinearEquiv
  let d : Tangent M x →L[ℝ] Vec E := mfderiv M.model (modelWithCornersSelf ℝ (Vec E)) (fun y => E.coord x y (v y)) x
  have h (t : Tangent M x) : E.coord a x (first D v x t) u =
      e (d t) u + ∑ i, E.coord x x (v x) i *
        E.coord a x (covD D (fun y => (E.coord x y).symm (Pi.single i 1)) x t) u := by
    simp only [first,map_add,map_sum,map_smul,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  have hd : e (d (∑ k, c k • axis a x k)) =
      ∑ k, c k • e (d (axis a x k)) := by
    let b := (e.toContinuousLinearMap.restrictScalars ℝ).comp d
    exact (map_sum b _ _).trans (Finset.sum_congr rfl fun k _ => map_smul b _ _)
  have hD (s : Field E) : covD D s x (∑ k, c k • axis a x k) =
      ∑ k, (c k : K) • covD D s x (axis a x k) := by
    have hh := (map_sum (D.D s x) (fun k => c k • axis a x k) Finset.univ).trans
      (Finset.sum_congr rfl fun k _ => map_smul (D.D s x) _ _)
    exact hh
  simp only [h,hd,hD]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,RCLike.real_smul_eq_coe_mul,
    smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma second_algebra (F : ConnectionMatrix E) (Γ : Christoffel M)
    (y : X M) (i r : Ix M) (u : Fin E.rank) (d : Ix M → Fin E.rank → K)
    (v : Fin E.rank → K) (s : K) :
    (s + ∑ w, (fderiv ℝ (F r u w) y (Pi.single i 1) * v w + F r u w y * d i w)) +
      (∑ z, F i u z y * (d r z + ∑ w, F r z w y * v w)) -
      (∑ k, (Γ i r k y : K) * (d k u + ∑ w, F k u w y * v w)) =
    s + (∑ k, ∑ w, (correction F Γ).gradient i r k u w y * d k w) +
      ∑ w, (correction F Γ).value i r u w y * v w := by
  simp only [correction,add_mul,sub_mul,mul_add,ite_mul,MulZeroClass.zero_mul,Finset.sum_mul,
    Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm (f := fun z w => F i u z y * (F r z w y * v w)),
      Finset.sum_comm (f := fun k w => (Γ i r k y : K) * (F k u w y * v w))]
  abel

lemma first_diff {a : M} {F : ConnectionMatrix E} (hf : FrameLaw G a F)
    {y : X M} (hy : y ∈ domain E a univ) (v : Field E)
    (hv : ∀ i, ContDiffAt ℝ 2 (localField a v i) y) (r : Ix M) (u : Fin E.rank) :
    let s := fun x => first G.conn v x (axis a x r)
    DifferentiableAt ℝ (localField a s u) y ∧ ∀ i,
      spatialPartial a s y i u = d2 (M := M) (localField a v u) y i r +
        ∑ w, (fderiv ℝ (F r u w) y (Pi.single i 1) * localField a v w y +
          F r u w y * spatialPartial a v y i w) := by
  intro s
  have hn := (domain_open G.closed a).mem_nhds hy
  have he : localField a s u =ᶠ[𝓝 y] fun z =>
      spatialPartial a v z r u + ∑ w, F r u w z * localField a v w z := by
    filter_upwards [hn,eventually_all.mpr (fun i => nearby (hv i))] with z hz hv'
    exact hf.2 z hz v hv' r u
  have h₁ : DifferentiableAt ℝ (fun z => spatialPartial a v z r u) y :=
    (diff₂ (hv u)).clm_apply (differentiableAt_const _)
  have hF (w) := ((hf.1 r u w).contDiffAt hn).differentiableAt (by simp)
  have hV (w) := (hv w).differentiableAt (by simp)
  have h₂ (w) : DifferentiableAt ℝ (fun z => F r u w z * localField a v w z) y :=
    (hF w).mul (hV w)
  have h₃ : DifferentiableAt ℝ (fun z => ∑ w, F r u w z * localField a v w z) y :=
    DifferentiableAt.fun_sum fun w _ => h₂ w
  refine ⟨(h₁.add h₃).congr_of_eventuallyEq he,fun i => ?_⟩
  unfold spatialPartial
  rw [he.fderiv_eq,fderiv_fun_add h₁ h₃,
    fderiv_fun_sum (A := fun w z => F r u w z * localField a v w z) (fun w _ => h₂ w),
    _root_.add_apply,_root_.sum_apply]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun w _ => ?_)
  rw [fderiv_fun_mul (hF w) (hV w)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

/-- Expand the two covariant derivatives and collect the first and zeroth order terms. -/
lemma formula_of_laws {a : M} {F : ConnectionMatrix E} {Γ : Christoffel M}
    (hf : FrameLaw G a F) (hg : MetricLaw G a Γ) :
    ChartFormula G a (correction F Γ) := by
  refine ⟨correction_smooth hf hg,?_⟩
  intro y hy v hv
  have hv' (i) := (hv i).differentiableAt (by simp)
  have h := hf.2 y hy v hv'
  refine ⟨h,?_⟩
  intro i r u
  let x := (chart a).symm y
  let s := fun z => first G.conn v z (axis a z r)
  have hs := hf.2 y hy s (fun w => (first_diff hf hy v hv r w).1) i u
  change E.coord a x (first G.conn s x (axis a x i)) u = _ at hs
  have hvx (k w) : E.coord a x (first G.conn v x (axis a x k)) w = _ := h k w
  change E.coord a x (second G.metric G.conn a v x i r) u = _
  unfold second
  rw [map_sub,Pi.sub_apply,hs,(first_diff hf hy v hv r u).2 i,
    hg.2 y hy i r,first_linear]
  have hs' (w) : localField a s w y = _ := h r w
  simp only [hs',hvx]
  exact second_algebra F Γ y i r u (spatialPartial a v y) (fun w => localField a v w y) _

lemma patch_open (E : SmoothBundle M K) (a : M) : IsOpen (patch E a) := by
  unfold patch chart
  rw [extChartAt_source]
  exact (chartAt _ a).open_source.inter (E.opened a)

lemma chart_smooth {a x : M} (hx : x ∈ (chart a).source) :
    ContMDiffAt M.model (modelWithCornersSelf ℝ (X M)) ∞ (chart a) x :=
  contMDiffAt_extChartAt' (by simpa only [chart,extChartAt_source] using hx)

lemma axis_smooth (a : M) (i : Ix M) :
    VectorFieldOn M (chart a).source (fun x => axis a x i) := by
  intro x hx
  let T := fun _ : X M => components a a (basis a i)
  have h := (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (n := ∞)
    (V := T) (x := chart a x)).mpr (contDiffAt_const (c := components a a (basis a i)))
  exact (h.mpullback_vectorField_preimage (chart_smooth hx)
    (isInvertible_mfderiv_extChartAt hx) (by simp)).contMDiffWithinAt

lemma axis_component {a x : M} (hx : x ∈ (chart a).source) (i : Ix M) :
    components a x (axis a x i) = Pi.single i 1 := by
  unfold axis coordField extend components
  refine Eq.trans ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm ?_
  rw [mfderiv_extChartAt_self]
  simp only [basis,Module.Basis.map_apply,Pi.basisFun_apply]
  rfl

lemma chart_differential {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a x : M} (hx : x ∈ (chart a).source) (f : M → V)
    (hf : DifferentiableAt ℝ (f ∘ (chart a).symm) (chart a x)) (i : Ix M) :
    (mfderiv M.model (modelWithCornersSelf ℝ V) f x (axis a x i) : V) =
      fderiv ℝ (f ∘ (chart a).symm) (chart a x) (Pi.single i 1) := by
  have he : f =ᶠ[𝓝 x] (f ∘ (chart a).symm) ∘ (chart a) := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with z hz
    simp only [Function.comp_apply,(chart a).left_inv hz]
  rw [he.mfderiv_eq, mfderiv_comp x hf.mdifferentiableAt
    ((chart_smooth hx).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ (f ∘ (chart a).symm) (chart a x)) (axis_component hx i)

def unitSection (E : SmoothBundle M K) (a : M) (u : Fin E.rank) : Field E :=
  fun x => (E.coord a x).symm (Pi.single u 1)

lemma unit_smooth (E : SmoothBundle M K) (a : M) (u : Fin E.rank) :
    E.SectionOn (E.patch a) (unitSection E a u) :=
  fun b i => (E.transition b a (Pi.single u 1) i).mono fun _ h => ⟨h.2,h.1⟩

lemma section_smooth_in_chart {a : M} {s : Field E} (hs : E.SectionOn (patch E a) s)
    (i : Fin E.rank) : ContDiffOn ℝ ∞ (localField a s i) (domain E a univ) :=
  ((hs a i).comp ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
    (fun y (hy : y ∈ domain E a univ) => (domain_target hy).1))
    (fun _ hy => ⟨(domain_target hy).2,(domain_target hy).2.2⟩)).contDiffOn

def connMatrix (G : Background E) (a : M) : ConnectionMatrix E := fun i u w =>
  localField a (fun x => covD G.conn (unitSection E a w) x (axis a x i)) u

lemma conn_smooth (G : Background E) (a : M) (i : Ix M) (u w : Fin E.rank) :
    ContDiffOn ℝ ∞ (connMatrix G a i u w) (domain E a univ) :=
  section_smooth_in_chart (G.conn.smooth _ (patch_open E a) _ _
    (fun b j => (unit_smooth E a w b j).mono fun _ h => ⟨h.1.2,h.2⟩)
    ((axis_smooth a i).mono (fun _ h => h.1))) u

lemma section_add {U : Set M} {s t : Field E} (hs : E.SectionOn U s) (ht : E.SectionOn U t) :
    E.SectionOn U (s+t) := by
  intro a i
  simp only [Pi.add_apply,map_add]
  exact (hs a i).add (ht a i)

lemma section_smul {U : Set M} {f : M → K} {s : Field E} (hf : ScalarOn M U f)
    (hs : E.SectionOn U s) : E.SectionOn U (fun x => f x • s x) := by
  intro a i
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  exact (show ContDiff ℝ ∞ (fun p : K × K => p.1 * p.2) by fun_prop).contMDiff.comp_contMDiffOn
    ((hf.mono inter_subset_left).prodMk_space (hs a i))

lemma cov_sum {U : Set M} (D : E.Connection) (ho : IsOpen U) {x : M} (hx : x ∈ U)
    (d : Tangent M x) {ι : Type} (s : ι → Field E) (hs : ∀ i, E.SectionOn U (s i))
    (t : Finset ι) : E.SectionOn U (∑ i ∈ t, s i) ∧
      covD D (∑ i ∈ t, s i) x d = ∑ i ∈ t, covD D (s i) x d := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : E.SectionOn U 0 := by
      intro a i
      simp only [Pi.zero_apply,map_zero]
      exact contMDiffOn_const
    have h := D.add U ho 0 0 hz hz x hx
    change D.D (0+0) x = D.D 0 x + D.D 0 x at h
    rw [zero_add] at h
    have hh : covD D 0 x d = covD D 0 x d + covD D 0 x d := DFunLike.congr_fun h d
    exact ⟨hz,left_eq_add.mp hh⟩
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨section_add (hs i) ih.1,?_⟩
    rw [← ih.2]
    exact DFunLike.congr_fun (D.add U ho _ _ (hs i) ih.1 x hx) d

lemma reconstruct (a x : M) (z : E.fiber x) :
    (∑ i, (E.coord a x z i) • unitSection E a i x) = z := by
  apply (E.coord a x).injective
  rw [map_sum]
  funext u
  simp only [unitSection,Finset.sum_apply,map_smul,LinearEquiv.apply_symm_apply,
    Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,MulZeroClass.mul_zero]
  simp

lemma cov_expansion {U : Set M} (D : E.Connection) (ho : IsOpen U) {x : M} (hx : x ∈ U)
    (d : Tangent M x) (a : M) (hu : U ⊆ E.patch a) (s : Field E) (hs : E.SectionOn U s) :
    covD D s x d = ∑ i,
      (@id K (mfderiv M.model (modelWithCornersSelf ℝ K) (fun z => E.coord a z (s z) i) x d)) •
        unitSection E a i x + ∑ i, E.coord a x (s x) i • covD D (unitSection E a i) x d := by
  have hf (i) := (hs a i).mono (show U ⊆ _ from fun _ h => ⟨h,hu h⟩)
  have he (i) : E.SectionOn U (unitSection E a i) :=
    fun b j => (unit_smooth E a i b j).mono fun _ h => ⟨hu h.1,h.2⟩
  let p := fun i z => E.coord a z (s z) i • unitSection E a i z
  have eq : s = ∑ i, p i := by
    funext z
    rw [Finset.sum_apply]
    exact (reconstruct a z (s z)).symm
  conv_lhs => rw [eq]
  rw [(cov_sum D ho hx d p (fun i => section_smul (hf i) (he i)) _).2,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => D.leibniz U ho _ _ (hf i) (he i) x hx d

lemma unit_sum (a x : M) (z : Vec E) :
    (∑ i, z i • unitSection E a i x) = (E.coord a x).symm z := by
  simpa only [LinearEquiv.apply_symm_apply] using reconstruct a x ((E.coord a x).symm z)

def readField (a b : M) (v : Field E) (y : X M) : Vec E :=
  E.coord b ((chart a).symm y) (v ((chart a).symm y))

lemma transition_diff (G : Background E) {a x : M} (hx : x ∈ patch E a) (w : Fin E.rank) :
    DifferentiableAt ℝ (readField a x (unitSection E a w)) (chart a x) := by
  let T := readField a x (unitSection E a w)
  have hT (z) : DifferentiableAt ℝ (fun y => T y z) (chart a x) := by
    have hh := (E.transition x a (Pi.single w 1) z).comp
      ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
        (fun y (hy : y ∈ domain E a univ ∩ (chart a).symm ⁻¹' E.patch x) => (domain_target hy.1).1))
      (fun _ hy => ⟨hy.2,(domain_target hy.1).2.2⟩)
    have hn : (chart a).symm ⁻¹' E.patch x ∈ 𝓝 (chart a x) := by
      apply (continuousAt_extChartAt_symm' hx.1).preimage_mem_nhds
      rw [(chart a).left_inv hx.1]
      exact (E.opened x).mem_nhds (E.covers x)
    exact (hh.contDiffOn.contDiffAt (inter_mem (chart_domain_nhds G.closed hx) hn)).differentiableAt
      (by simp)
  exact differentiableAt_pi.mpr hT

lemma cov_unit (G : Background E) {a x : M} (hx : x ∈ patch E a) (i : Ix M) (w : Fin E.rank) :
    let T := readField a x (unitSection E a w)
    covD G.conn (unitSection E a w) x (axis a x i) =
      (E.coord x x).symm (fderiv ℝ T (chart a x) (Pi.single i 1)) +
      ∑ z, T (chart a x) z • covD G.conn (unitSection E x z) x (axis a x i) := by
  intro T
  let U := E.patch a ∩ E.patch x
  have hu : x ∈ U := ⟨hx.2,E.covers x⟩
  have hs : E.SectionOn U (unitSection E a w) :=
    fun b j => (unit_smooth E a w b j).mono fun _ h => ⟨h.1.1,h.2⟩
  have hT := differentiableAt_pi.mp (transition_diff G hx w)
  rw [cov_expansion G.conn ((E.opened a).inter (E.opened x)) hu _ x inter_subset_right _ hs]
  congr 1
  · rw [← unit_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h := chart_differential hx.1 (fun y => E.coord x y (unitSection E a w y) z) (hT z) i
    change _ = fderiv ℝ (fun y => T y z) (chart a x) (Pi.single i 1) at h
    rw [fderiv_apply (differentiableAt_pi.mpr hT)] at h
    exact congrArg (fun c : K => c • unitSection E x z x) h
  · have he : T (chart a x) = E.coord x x (unitSection E a w x) :=
      congrArg (fun z => E.coord x z (unitSection E a w z)) ((chart a).left_inv hx.1)
    rw [he]

lemma read_sum (a b : M) (s : Field E) :
    readField a b s = fun y => ∑ w, localField a s w y • readField a b (unitSection E a w) y := by
  funext y
  let x := (chart a).symm y
  have h := congrArg (E.coord b x) (reconstruct a x (s x))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

lemma read_derivative (G : Background E) {a x : M} (hx : x ∈ patch E a)
    (v : Field E) (hv : ∀ i, DifferentiableAt ℝ (localField a v i) (chart a x))
    (i : Ix M) :
    let T := fun w => readField a x (unitSection E a w)
    let y := chart a x
    let d := axis a x i
    @id (Vec E) (mfderiv M.model (modelWithCornersSelf ℝ (Vec E))
      (fun z => E.coord x z (v z)) x d) =
      ∑ w, (localField a v w y • fderiv ℝ (T w) y (Pi.single i 1) +
        spatialPartial a v y i w • T w y) := by
  intro T y d
  have h (w) : DifferentiableAt ℝ (fun z => localField a v w z • T w z) y :=
    (hv w).smul (transition_diff G hx w)
  have hd : DifferentiableAt ℝ (readField a x v) y := by
    rw [read_sum]
    exact DifferentiableAt.fun_sum fun w _ => h w
  refine (chart_differential hx.1 (fun z => E.coord x z (v z)) hd i).trans ?_
  change fderiv ℝ (readField a x v) y (Pi.single i 1) = _
  rw [read_sum,fderiv_fun_sum (A := fun w z => localField a v w z • T w z) (fun w _ => h w),
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  erw [fderiv_fun_smul (hv w) (transition_diff G hx w)]
  rfl

/-- Change frames by differentiating the coordinate expansion. The connection itself is applied only to smooth frame sections. -/
lemma first_in_frame (G : Background E) {a x : M} (hx : x ∈ patch E a)
    (v : Field E) (hv : ∀ i, DifferentiableAt ℝ (localField a v i) (chart a x))
    (i : Ix M) :
    first G.conn v x (axis a x i) =
      (∑ w, spatialPartial a v (chart a x) i w • unitSection E a w x) +
      ∑ w, localField a v w (chart a x) • covD G.conn (unitSection E a w) x (axis a x i) := by
  let T := fun w => readField a x (unitSection E a w)
  let y := chart a x
  have ht (w) : (E.coord x x).symm (T w y) = unitSection E a w x := by
    have e : T w y = E.coord x x (unitSection E a w x) :=
      congrArg (fun z => E.coord x z (unitSection E a w z)) ((chart a).left_inv hx.1)
    rw [e, LinearEquiv.symm_apply_apply]
  have he : E.coord x x (v x) = ∑ w, localField a v w y • T w y := by
    refine Eq.trans (b := readField a x v y)
      (congrArg (fun z => E.coord x z (v z)) ((chart a).left_inv hx.1)).symm ?_
    exact congrFun (read_sum a x v) y
  have hD (w) := cov_unit G hx i w
  dsimp only at hD
  have hd := read_derivative G hx v hv i
  dsimp only [id] at hd
  unfold first
  rw [hd,he]
  simp only [hD,map_sum,map_add,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_smul,Finset.sum_add_distrib,smul_add,Finset.smul_sum,smul_smul]
  dsimp only [T,y] at ht
  simp only [ht,unitSection]
  rw [Finset.sum_comm,add_comm _ (∑ w, spatialPartial a v (chart a x) i w • (E.coord a x).symm (Pi.single w 1)),add_assoc]
  rfl

lemma frame_law (G : Background E) (a : M) : FrameLaw G a (connMatrix G a) := by
  refine ⟨conn_smooth G a,?_⟩
  rintro _ ⟨x,hx,rfl⟩ v hv i u
  have hh (s : Field E) (z) : localField a s z (chart a x) = E.coord a x (s x) z :=
    congrArg (fun p => E.coord a p (s p) z) ((chart a).left_inv hx.1.1)
  rw [hh,first_in_frame G hx.1 v hv i,unit_sum a x (fun w => spatialPartial a v (chart a x) i w),
    map_add,LinearEquiv.apply_symm_apply,Pi.add_apply,map_sum,Finset.sum_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun w _ => ?_)
  unfold connMatrix
  rw [hh,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm,hh]

theorem slab_of_metric (hcyl : cylinderEstimate)
    (metric : ∀ {N : Manifold} {V : Type} [RCLike V] {F : SmoothBundle N V}
      (B : Background F) (a : N), ∃ Γ, MetricLaw B a Γ) : slabEstimate := by
  apply slab_of_formula hcyl
  intro N V inst F B a
  obtain ⟨Γ,hΓ⟩ := metric B a
  exact ⟨_,formula_of_laws (frame_law B a) hΓ⟩

namespace MetricFormula
open VectorField

abbrev Dual (M : Manifold) := X M →L[ℝ] ℝ
abbrev Form (M : Manifold) := X M →L[ℝ] Dual M

def proj (M : Manifold) (i : Ix M) : Dual M := ContinuousLinearMap.proj i

def matrix (g : RiemannianMetric M) (a : M) (y : X M) : Form M :=
  let x := (chart a).symm y
  ∑ i, ∑ j, g.g x (axis a x i) (axis a x j) • (proj M i).smulRight (proj M j)

lemma smooth_scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : Set (X M)}
    {f : X M → ℝ} (hf : ContDiffOn ℝ ∞ f D) (v : V) :
    ContDiffOn ℝ ∞ (fun y => f y • v) D := hf.smul (contDiffOn_const (c := v))

lemma matrix_smooth (G : Background E) (a : M) :
    ContDiffOn ℝ ∞ (matrix G.metric a) (domain E a univ) := by
  have hs := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
    (fun y (hy : y ∈ domain E a univ) => (domain_target hy).1)
  have smooth (i j : Ix M) := ((G.metric.smooth _ (patch_open E a) _ _
    ((axis_smooth a i).mono inter_subset_left) ((axis_smooth a j).mono inter_subset_left)).comp
      hs (fun _ hy => (domain_target hy).2)).contDiffOn
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    smooth_scale (M := M) (V := Form M) (smooth i j) ((proj M i).smulRight (proj M j))

lemma components_inj {a x : M} (hx : x ∈ (chart a).source) :
    Function.Injective (components a x) := by
  obtain ⟨e,he⟩ := isInvertible_mfderiv_extChartAt hx
  unfold components
  rw [← he]
  exact e.injective

def lift (a x : M) (z : X M) : Tangent M x := ∑ k, z k • axis a x k

lemma components_lift {a x : M} (hx : x ∈ (chart a).source) (z : X M) :
    components a x (lift a x z) = z := by
  have he (i) := axis_component hx i
  unfold components at *
  unfold lift
  rw [map_sum]
  funext i
  simp only [map_smul,he]
  change (∑ x : Ix M, z x • (Pi.single x 1 : X M)) i = z i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,
    mul_ite,mul_one,MulZeroClass.mul_zero]
  simp

lemma lift_components {a x : M} (hx : x ∈ (chart a).source) (v : Tangent M x) :
    lift a x (components a x v) = v :=
  components_inj hx (components_lift hx _)

lemma matrix_eval {a x : M} (g : RiemannianMetric M) (hx : x ∈ (chart a).source)
    (v w : X M) :
    matrix g a (chart a x) v w = g.g x (lift a x v) (lift a x w) := by
  unfold matrix
  rw [(chart a).left_inv hx]
  simp only [lift,_root_.sum_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,proj,ContinuousLinearMap.proj_apply,
    smul_eq_mul,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma matrix_g {a x : M} (g : RiemannianMetric M) (hx : x ∈ (chart a).source)
    (v w : Tangent M x) :
    matrix g a (chart a x) (components a x v) (components a x w) = g.g x v w := by
  rw [matrix_eval g hx,lift_components hx,lift_components hx]


lemma matrix_inv (g : RiemannianMetric M) {a : M} {y : X M} (hy : y ∈ domain E a univ) :
    (matrix g a y).IsInvertible := by
  obtain ⟨x,hx,rfl⟩ := hy
  let b := (matrix g a (chart a x)).toLinearMap
  have hi : Function.Injective b := by
    apply (injective_iff_map_eq_zero b).mpr
    intro v hv
    by_contra hn
    have hl : lift a x v ≠ 0 := by
      intro he
      have hh := components_lift hx.1.1 v
      rw [he] at hh
      exact hn (hh.symm.trans (map_zero _))
    have hp := g.positive x _ hl
    rw [← matrix_eval g hx.1.1] at hp
    change 0 < b v v at hp
    rw [hv] at hp
    exact lt_irrefl _ hp
  have hd : Module.finrank ℝ (X M) = Module.finrank ℝ (Dual M) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := X M)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := X M) (F' := ℝ)).finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  exact ⟨(LinearEquiv.ofBijective b ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

lemma gram_unit (g : RiemannianMetric M) (x : M) : IsUnit (gram g x (basis x)).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    exact g.symm x _ _
  intro z hz
  let v : Tangent M x := ∑ i, z i • basis x i
  have hv : v ≠ 0 := by
    have hr : (basis x).equivFun v = z := by
      rw [← (basis x).equivFun.apply_symm_apply z]
      exact congrArg _ ((basis x).equivFun_symm_apply z).symm
    intro h
    rw [h,map_zero] at hr
    exact hz hr.symm
  refine (g.positive x v hv).trans_eq ?_
  unfold v
  simp only [dotProduct,Matrix.mulVec,gram,Matrix.of_apply,Pi.star_apply,star_trivial,
    map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [g.symm x (basis x j)]
    ring

lemma sharp_test (g : RiemannianMetric M) (x : M) (f : Tangent M x → ℝ) (i : Ix M) :
    g.g x (basis x i) (sharp g x f) = f (basis x i) := by
  let A := gram g x (basis x)
  let z := fun k => f (basis x k)
  have he := congrFun (Matrix.mulVec_mulVec z A A⁻¹) i
  rw [Matrix.mul_nonsing_inv _ (gram_unit g x), Matrix.one_mulVec] at he
  refine Eq.trans ?_ he
  simp only [sharp, map_sum,map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    mul_comm _ _

def pulled (a : M) (V : TangentField M) (y : X M) : X M :=
  mpullback (modelWithCornersSelf ℝ (X M)) M.model (chart a).symm V y

lemma pulled_eq {a : M} {y : X M} (hn : (chart a).target ∈ 𝓝 y) (V : TangentField M) :
    pulled a V y = components a ((chart a).symm y) (V ((chart a).symm y)) := by
  have hr := mem_of_superset hn (extChartAt_target_subset_range a)
  have hi := isInvertible_mfderivWithin_extChartAt_symm (mem_of_mem_nhds hn)
  have he := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (mem_of_mem_nhds hn)
  rw [mfderivWithin_of_mem_nhds hr] at hi he
  exact hi.inverse_apply_eq.mpr (DFunLike.congr_fun he _).symm

lemma pulled_at {a x : M} (hx : x ∈ (chart a).source)
    (hn : (chart a).target ∈ 𝓝 (chart a x)) (V : TangentField M) :
    pulled a V (chart a x) = components a x (V x) := by
  rw [pulled_eq hn,(chart a).left_inv hx]

def SmoothAt (x : M) (V : TangentField M) :=
  ContMDiffAt M.model (M.model.prod (modelWithCornersSelf ℝ (X M))) ∞
    (fun z => (⟨z,V z⟩ : TangentBundle M.model M)) x

lemma extend_smooth (x : M) (v : Tangent M x) : SmoothAt x (extend x v) := by
  let T := fun _ : X M => components x x v
  have h := (contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (n := ∞)
    (V := T) (x := chart x x)).mpr (contDiffAt_const (c := components x x v))
  exact h.mpullback_vectorField_preimage (chart_smooth (a := x) (mem_extChartAt_source x))
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)) (by simp)

lemma extend_self (x : M) (v : Tangent M x) : extend x v x = v :=
  (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).inverse_apply_eq.mpr rfl

lemma pulled_smooth {a x : M} (hx : x ∈ (chart a).source)
    (hn : (chart a).target ∈ 𝓝 (chart a x)) {V : TangentField M} (hv : SmoothAt x V) :
    ContDiffAt ℝ ∞ (pulled a V) (chart a x) := by
  have hr := mem_of_superset hn (extChartAt_target_subset_range a)
  have hi := isInvertible_mfderivWithin_extChartAt_symm (mem_of_mem_nhds hn)
  rw [mfderivWithin_of_mem_nhds hr] at hi
  have hh := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt hn
  have hv' : SmoothAt ((chart a).symm (chart a x)) V := by rwa [(chart a).left_inv hx]
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    (ContMDiffAt.mpullback_vectorField_preimage hv' hh hi (by simp))

lemma bracket_components {a x : M} (hx : x ∈ (chart a).source)
    (hn : (chart a).target ∈ 𝓝 (chart a x)) {V W : TangentField M}
    (hv : SmoothAt x V) (hw : SmoothAt x W) :
    components a x (bracket V W x) =
      fderiv ℝ (pulled a W) (chart a x) (components a x (V x)) -
      fderiv ℝ (pulled a V) (chart a x) (components a x (W x)) := by
  have hh := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt hn
  have hv' : SmoothAt ((chart a).symm (chart a x)) V := by rwa [(chart a).left_inv hx]
  have hw' : SmoothAt ((chart a).symm (chart a x)) W := by rwa [(chart a).left_inv hx]
  unfold SmoothAt at hv' hw'
  rw [← pulled_at hx hn,← pulled_at hx hn V,← pulled_at hx hn W]
  unfold pulled bracket
  letI : IsManifold M.model (minSmoothness ℝ 2) M := by simp only [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [mpullback_mlieBracket (hv'.mdifferentiableAt (by simp)) (hw'.mdifferentiableAt (by simp))
    hh (by simp),← mlieBracketWithin_univ,mlieBracketWithin_eq_lieBracketWithin]
  erw [lieBracketWithin_univ]
  rfl

lemma scalar_direction {a x : M} (hx : x ∈ (chart a).source) (f : M → ℝ)
    (hf : DifferentiableAt ℝ (f ∘ (chart a).symm) (chart a x)) (v : Tangent M x) :
    Geometry.d f x v =
      fderiv ℝ (f ∘ (chart a).symm) (chart a x) (components a x v) := by
  have he : f =ᶠ[𝓝 x] (f ∘ (chart a).symm) ∘ (chart a) := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with z hz
    simp only [Function.comp_apply,(chart a).left_inv hz]
  unfold Geometry.d
  rw [he.mfderiv_eq, mfderiv_comp x hf.mdifferentiableAt
    ((chart_smooth hx).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl

lemma metric_deriv (G : Background E) {a x : M} (hx : x ∈ patch E a)
    {V W : TangentField M} (hv : SmoothAt x V) (hw : SmoothAt x W) (v : Tangent M x) :
    let y := chart a x
    let B := matrix G.metric a
    let c := components a x
    Geometry.d (fun z => G.metric.g z (V z) (W z)) x v =
      B y (c (V x)) (fderiv ℝ (pulled a W) y (c v)) +
      (B y (fderiv ℝ (pulled a V) y (c v)) (c (W x)) +
        fderiv ℝ B y (c v) (c (V x)) (c (W x))) := by
  intro y B c
  have hd := chart_domain_nhds G.closed hx
  have hn : (chart a).target ∈ 𝓝 y := mem_of_superset hd fun _ h => (domain_target h).1
  have hb : DifferentiableAt ℝ B y :=
    ((matrix_smooth G a).contDiffAt hd).differentiableAt (by simp)
  have hV := (pulled_smooth hx.1 hn hv).differentiableAt (by simp)
  have hW := (pulled_smooth hx.1 hn hw).differentiableAt (by simp)
  have eq : (fun z => G.metric.g z (V z) (W z)) ∘ (chart a).symm =ᶠ[𝓝 y]
      fun z => B z (pulled a V z) (pulled a W z) := by
    filter_upwards [eventually_eventually_nhds.mpr hn] with z hz
    have hm := mem_of_mem_nhds hz
    have h := matrix_g G.metric ((chart a).map_target hm) (V _) (W _)
    rw [(chart a).right_inv hm] at h
    rw [pulled_eq hz,pulled_eq hz]
    exact h.symm
  rw [scalar_direction hx.1 _ (((hb.clm_apply hV).clm_apply hW).congr_of_eventuallyEq eq),
    eq.fderiv_eq,fderiv_clm_apply (hb.clm_apply hV) hW,fderiv_clm_apply hb hV]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,y,c,pulled_at hx.1 hn]

lemma axis_pull_deriv {a x : M} (hn : (chart a).target ∈ 𝓝 (chart a x)) (i : Ix M) :
    fderiv ℝ (pulled a (coordField a i)) (chart a x) = 0 := by
  have he : pulled a (coordField a i) =ᶠ[𝓝 (chart a x)] fun _ => (Pi.single i 1 : X M) := by
    filter_upwards [eventually_eventually_nhds.mpr hn] with z hz
    rw [pulled_eq hz]
    exact axis_component ((chart a).map_target (mem_of_mem_nhds hz)) i
  rw [he.fderiv_eq,fderiv_const_apply]

def rhs (M : Manifold) (A : X M →L[ℝ] Form M) (v e : X M) : Dual M :=
  (2 : ℝ)⁻¹ • (A v e + (A e).flip v - (A.flip v).flip e)

lemma rhs_apply (A : X M →L[ℝ] Form M) (v e w : X M) :
    rhs M A v e w = (A v e w + A e w v - A w v e) / 2 := by
  simp only [rhs,smul_apply,_root_.add_apply,_root_.sub_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul]
  ring

lemma matrix_symm {a x : M} (g : RiemannianMetric M) (hx : x ∈ (chart a).source)
    (v w : X M) : matrix g a (chart a x) v w = matrix g a (chart a x) w v := by
  rw [matrix_eval g hx,matrix_eval g hx,g.symm]

/-- Pull the metric and brackets into one chart. Derivatives of the two auxiliary extensions cancel in the Koszul formula. -/
lemma koszul_formula (G : Background E) {a x : M} (hx : x ∈ patch E a)
    (r : Ix M) (v w : Tangent M x) :
    koszul G.metric (coordField a r) x v w =
      rhs M (fderiv ℝ (matrix G.metric a) (chart a x)) (components a x v)
        (axisVec M r) (components a x w) := by
  have hn : (chart a).target ∈ 𝓝 (chart a x) :=
    mem_of_superset (chart_domain_nhds G.closed hx) fun _ h => (domain_target h).1
  have hY : SmoothAt x (coordField a r) :=
    (axis_smooth a r).contMDiffAt (extChartAt_source_mem_nhds' hx.1)
  have hX := extend_smooth x v
  have hZ := extend_smooth x w
  have he : components a x (coordField a r x) = axisVec M r := axis_component hx.1 r
  unfold koszul
  dsimp only
  rw [metric_deriv G hx hY hZ,metric_deriv G hx hZ hX,metric_deriv G hx hX hY,
    ← matrix_g G.metric hx.1 v,← matrix_g G.metric hx.1 (coordField a r x),
    ← matrix_g G.metric hx.1 w,bracket_components hx.1 hn hY hZ,
    bracket_components hx.1 hn hZ hX,bracket_components hx.1 hn hX hY,rhs_apply]
  simp only [extend_self,he,axis_pull_deriv hn,_root_.zero_apply,map_zero,
    map_sub,zero_sub,map_neg]
  rw [matrix_symm G.metric hx.1 (fderiv ℝ (pulled a (extend x w)) (chart a x) (axisVec M r))
      (components a x v),matrix_symm G.metric hx.1
      (fderiv ℝ (pulled a (extend x v)) (chart a x) (components a x w)) (axisVec M r)]
  ring

def symbol (g : RiemannianMetric M) (a : M) (i r : Ix M) (y : X M) : X M :=
  (matrix g a y).inverse (rhs M (fderiv ℝ (matrix g a) y) (axisVec M i) (axisVec M r))

lemma dual_smooth {D : Set (X M)} (f : X M → Dual M)
    (hf : ∀ v, ContDiffOn ℝ ∞ (fun y => f y v) D) : ContDiffOn ℝ ∞ f D := by
  have he : f = fun y => ∑ k, (f y (axisVec M k)) • proj M k := by
    funext y
    ext z
    rw [expand_linear (M := M) (f y) z]
    simp only [_root_.sum_apply,smul_apply,proj,ContinuousLinearMap.proj_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact ContDiffOn.sum fun k _ => smooth_scale (M := M) (hf (axisVec M k)) (proj M k)

lemma symbol_smooth (G : Background E) (a : M) (i r : Ix M) :
    ContDiffOn ℝ ∞ (symbol G.metric a i r) (domain E a univ) := by
  have hb := matrix_smooth G a
  have hD := hb.fderiv_of_isOpen (domain_open G.closed a)
    (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))
  have hl : ContDiffOn ℝ ∞ (fun y => rhs M (fderiv ℝ (matrix G.metric a) y)
      (axisVec M i) (axisVec M r)) (domain E a univ) := by
    apply dual_smooth
    intro v
    simp only [rhs_apply]
    have hd (b c d : X M) := ((hD.clm_apply (contDiffOn_const (c := b))).clm_apply
      (contDiffOn_const (c := c))).clm_apply (contDiffOn_const (c := d))
    exact (((hd _ _ _).add (hd _ _ _)).sub (hd _ _ _)).div_const 2
  have hi : ContDiffOn ℝ ∞ (fun y => (matrix G.metric a y).inverse) (domain E a univ) :=
    fun y hy => (matrix_inv G.metric hy).contDiffAt_map_inverse.comp_contDiffWithinAt y (hb y hy)
  exact hi.clm_apply hl

lemma metric_ext (g : RiemannianMetric M) (x : M) (v w : Tangent M x)
    (h : ∀ j, g.g x (basis x j) v = g.g x (basis x j) w) : v = w := by
  have he : g.g x v = g.g x w := by
    apply (basis x).ext
    intro j
    rw [g.symm x v,g.symm x w,h]
  by_contra hn
  have hp := g.positive x (v-w) (sub_ne_zero.mpr hn)
  rw [map_sub (g.g x),he,sub_self,LinearMap.zero_apply] at hp
  exact lt_irrefl _ hp

lemma symbol_eq (G : Background E) {a x : M} (hx : x ∈ patch E a) (i r : Ix M) :
    leviCivita G.metric (coordField a r) x (axis a x i) =
      lift a x (symbol G.metric a i r (chart a x)) := by
  have hd : chart a x ∈ domain E a univ := ⟨x,⟨hx,trivial⟩,rfl⟩
  let A := matrix G.metric a (chart a x)
  let f := rhs M (fderiv ℝ (matrix G.metric a) (chart a x)) (axisVec M i) (axisVec M r)
  have hf : A (symbol G.metric a i r (chart a x)) = f :=
    ((matrix_inv G.metric hd).inverse_apply_eq.mp (rfl : A.inverse f = A.inverse f)).symm
  apply metric_ext G.metric
  intro j
  unfold leviCivita
  rw [sharp_test,koszul_formula G hx,axis_component hx.1,
    G.metric.symm x (basis x j),← matrix_g G.metric hx.1, components_lift hx.1]
  exact (DFunLike.congr_fun hf (components a x (basis x j))).symm

theorem metric_law (G : Background E) (a : M) : ∃ Γ, MetricLaw G a Γ := by
  refine ⟨fun i r k y => symbol G.metric a i r y k,fun i r k => ?_,?_⟩
  · exact (proj M k).contDiff.comp_contDiffOn (symbol_smooth G a i r)
  rintro _ ⟨x,hx,rfl⟩ i r
  dsimp only
  rw [(chart a).left_inv hx.1.1]
  exact symbol_eq G hx.1 i r

end MetricFormula
end Bundle

/-- The scalar-principal cylinder estimate implies the closed slab estimate with the supremum cost. -/
theorem slab_of_cylinder : cylinderEstimate → slabEstimate :=
  fun hcyl => Bundle.slab_of_metric hcyl Bundle.MetricFormula.metric_law

end IndexGeometry.GEO12.Localization
