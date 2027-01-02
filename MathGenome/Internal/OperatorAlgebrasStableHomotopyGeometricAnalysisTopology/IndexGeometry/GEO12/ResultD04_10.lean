import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_10
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_09
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EndpointTower

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Yamabe.Negative
open Geometry Sobolev Parabolic.C06_05.Frozen
set_option maxHeartbeats 1200000
variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M}
  {g : ℝ → RiemannianMetric M} {u : ℝ → M → ℝ}

lemma weighted {X : Type} [TopologicalSpace X] [CompactSpace X]
    {F : ℝ → X → ℝ} {T B D : ℝ} (ht : 0 ≤ T) (hd : 0 ≤ D)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hi : ∀ x, F 0 x ≤ D)
    (hr : ∀ t ∈ Ioc 0 T, ∀ x, 0 < F t x → (∀ y, F t y ≤ F t x) →
      ∃ d, HasDerivAt (fun s => F s x) d t ∧ d < B * F t x)
    (y : X) : F T y ≤ D * Real.exp (B*T) := by
  let W := fun t x => Real.exp (-(B*t)) * F t x
  have cw : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ univ) :=
    ((show Continuous (fun z : ℝ × X => Real.exp (-(B*z.1))) by fun_prop).continuousOn).mul hc
  obtain ⟨⟨t,x⟩,⟨hx,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(T,y),⟨ht,le_rfl⟩,trivial⟩ cw
  have high (s) (hs : s ∈ Icc 0 T) (z) : W s z ≤ W t x := hm (a := (s,z)) ⟨hs,trivial⟩
  suffices W t x ≤ D by
    have h := (high T ⟨ht,le_rfl⟩ y).trans this
    unfold W at h
    rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm] at h
  by_contra! bad
  have pt : 0 < t := hx.1.lt_of_ne (by rintro rfl; simp [W] at bad; exact bad.not_ge (hi x))
  have ep := Real.exp_pos (-(B*t))
  obtain ⟨d,hf,lt⟩ := hr t ⟨pt,hx.2⟩ x (pos_of_mul_pos_right (hd.trans_lt bad) ep.le)
    (fun z => le_of_mul_le_mul_left (high t hx z) ep)
  have hw := (((hasDerivAt_id' t).const_mul B).neg.exp).mul hf
  have H := (hasDerivAt_iff_tendsto_slope_left_right.mp hw).1
  have hn := ge_of_tendsto H (b := (0:ℝ)) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pt)]
      with s (hs : s < t) (hp : 0 < s)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (high s ⟨hp.le, hs.le.trans hx.2⟩ x))
      (sub_nonpos.mpr hs.le))
  dsimp at hn
  nlinarith only [hn,mul_lt_mul_of_pos_left lt ep]

lemma lapMax (hc : Closed M) (hn : 1 ≤ M.dim) (G : RiemannianMetric M)
    {f : M → ℝ} (hf : ScalarOn M univ f) (x : M) (hm : IsMaxOn f univ x) :
    laplacian G f x ≤ 0 := by
  open Heat.C03_02 in
    have h := minLaw hc (traceFormula (scalarData hc hn G)) (fun _ => 0) f
      contMDiffOn_const hf x (by intro y hy; simpa using (show f y ≤ f x from hm hy))
    have e := ((constantSolves G 0 1 one_pos).2 x).unique (hasDerivAt_const 1 (0:ℝ))
    exact e ▸ (show laplacian G f x ≤ laplacian G (fun _ => 0) x from h)


lemma avgUpper [ConnectedSpace M] (hc : Closed M) (P : ChartPartition M)
    (G : RiemannianMetric M) {b : ℝ} (h : ∀ x, scalar G x ≤ b) : r P G ≤ b := by
  let := hc.1
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  open MeasureTheory in
    obtain ⟨μ,hμ,he⟩ := measureRep P G
    apply (div_le_iff₀ (volumePositive hc P G)).mpr
    refine (intMono P G (Conformal.smooth_cont (Conformal.scalar_smooth G))
      continuous_const h).trans_eq ?_
    unfold volume
    rw [he _ continuous_const, he _ continuous_const, integral_const, integral_const,
      smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

variable [ConnectedSpace M]
lemma decay (h : flow P (Ici 0) g₀ g) (hu : factor (Ici 0) g₀ g u)
    (neg : ∀ x, scalar g₀ x < 0) :
    ∃ A D m : ℝ, A < 0 ∧ 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t →
      r P (g t) ∈ Icc m A ∧ (∀ x, scalar (g t) x ≤ A) ∧
      ∀ x y, scalar (g t) x - scalar (g t) y ≤ D * Real.exp (A/2*t) := by
  have hc := h.1
  have hn := h.2.1
  let := hc.1
  have cs := Conformal.smooth_cont (Conformal.scalar_smooth g₀)
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cs.continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMinOn univ_nonempty cs.continuousOn
  let A := scalar g₀ a
  let m := scalar g₀ b
  have an : A < 0 := neg a
  have low := curvatureFloor h hu (neg b).le (fun x => hb (mem_univ x))
  have dn : 0 ≤ (M.dim : ℝ) - 1 := by linarith [dimPos hn]
  have cont (T : ℝ) : ContinuousOn (fun z : ℝ × M => scalar (g z.1) z.2)
      (Icc 0 T ×ˢ univ) :=
    (jointScalar (convex_Ici _) hn hu).continuousOn.mono (prod_mono Icc_subset_Ici_self Subset.rfl)
  have rate (t : ℝ) (ht : 0 < t) (x : M) :=
    ((evolution M P _ g₀ g h t ht.le).1 x).hasDerivAt (Ici_mem_nhds ht)
  have upper (T : ℝ) (ht : 0 ≤ T) (y : M) : scalar (g T) y ≤ A := by
    obtain ⟨C,hC⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn (cont T)).bddAbove
    have eq := weighted (F := fun t x => scalar (g t) x - A) (B := C-m+1) ht le_rfl
      ((cont T).sub continuousOn_const) (by
        intro x
        rw [atZero hu (self_mem_Ici)]
        exact sub_nonpos.mpr (ha (mem_univ x))) (by
        intro t ht' x hx hm
        have mx (z : M) : scalar (g t) z ≤ scalar (g t) x := (sub_le_sub_iff_right _).mp (hm z)
        have hl := lapMax hc (by omega) (g t) (Conformal.scalar_smooth (g t)) x (fun z _ => mx z)
        have hr := avgUpper hc P (g t) mx
        have hr' := avgLower P (g t) (neg b).le (low t ht'.1.le)
        have up : scalar (g t) x ≤ C := hC ⟨(t,x),⟨⟨ht'.1.le,ht'.2⟩,trivial⟩,rfl⟩
        refine ⟨_,(rate t ht'.1 x).sub_const A,?_⟩
        change 0 < scalar (g t) x - A at hx
        have hh : scalar (g t) x - r P (g t) < C-m+1 := by unfold m; linarith
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos dn hl,
          mul_lt_mul_of_pos_right hh hx, mul_nonpos_of_nonpos_of_nonneg an.le (sub_nonneg.mpr hr)]) y
    simpa using eq
  refine ⟨A,A-m,m,an,sub_nonneg.mpr (hb (mem_univ a)),?_⟩
  intro T ht
  refine ⟨⟨avgLower P _ (neg b).le (low T ht),avgUpper hc P _ (upper T ht)⟩,upper T ht,?_⟩
  intro x y
  refine weighted (B := A/2) (F := fun t (z : M × M) => scalar (g t) z.1 - scalar (g t) z.2)
    ht (sub_nonneg.mpr (show m ≤ A from hb (mem_univ a))) ?_ ?_ ?_ (x,y)
  · have aux (f : M × M → M) (hf : Continuous f) : ContinuousOn
        (fun z : ℝ × M × M => scalar (g z.1) (f z.2)) (Icc 0 T ×ˢ univ) :=
      (cont T).comp (f := fun z : ℝ × M × M => (z.1,f z.2)) (by fun_prop)
        (fun _ hz => ⟨hz.1,trivial⟩)
    exact (aux Prod.fst continuous_fst).sub (aux Prod.snd continuous_snd)
  · intro z
    rw [atZero hu (self_mem_Ici)]
    exact sub_le_sub (ha (mem_univ _)) (hb (mem_univ _))
  · intro t ht' z hz hm
    have mx (w : M) : scalar (g t) w ≤ scalar (g t) z.1 :=
      (sub_le_sub_iff_right _).mp (hm (w,z.2))
    have mn (w : M) : scalar (g t) z.2 ≤ scalar (g t) w :=
      (sub_le_sub_iff_left _).mp (hm (z.1,w))
    have hl := lapMax hc (by omega) (g t) (Conformal.scalar_smooth _) z.1 (fun w _ => mx w)
    have hh := lapMin hc (by omega) (g t) (Conformal.scalar_smooth _) z.2 (fun w _ => mn w)
    have hr := avgLower P (g t) ((upper t ht'.1.le z.2).trans an.le) mn
    refine ⟨_,(rate t ht'.1 z.1).sub (rate t ht'.1 z.2),?_⟩
    have lt : scalar (g t) z.1 + scalar (g t) z.2 - r P (g t) < A/2 := by
      linarith [upper t ht'.1.le z.1]
    nlinarith only [mul_lt_mul_of_pos_right lt hz,mul_nonpos_of_nonneg_of_nonpos dn hl,
      mul_nonneg dn hh]

lemma vanish {A : ℝ} (ha : A < 0) :
    Tendsto (fun t : ℝ => Real.exp (A/2*t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : A/2 < 0))

lemma factors (h : flow P (Ici 0) g₀ g) (hu : factor (Ici 0) g₀ g u)
    {A D m : ℝ} (ha : A < 0) (hd : 0 ≤ D)
    (bounds : ∀ t : ℝ, 0 ≤ t → r P (g t) ∈ Icc m A ∧ (∀ x, scalar (g t) x ≤ A) ∧
      ∀ x y, scalar (g t) x - scalar (g t) y ≤ D * Real.exp (A/2*t)) :
    ∃ l H : ℝ, 0 < l ∧ l ≤ H ∧ (∀ t : ℝ, 0 ≤ t → ∀ x, u t x ∈ Icc l H) ∧
      ∀ x, ∃ v : ℝ, 0 < v ∧ Tendsto (fun t => u t x) atTop (𝓝 v) := by
  let := h.1.1
  let C := c M.dim
  have cp : 0 < C := div_pos (dimPos h.2.1) (by norm_num)
  let K := C*D/(-(A/2))
  have kp : 0 ≤ K := div_nonneg (mul_nonneg cp.le hd) (by linarith)
  have ke : K*(A/2) = -(C*D) := by unfold K; have : A ≠ 0 := ha.ne; field_simp
  let E := fun t => K * Real.exp (A/2*t)
  let L := fun t x => Real.log (u t x)
  have both (x : M) : AntitoneOn (fun t => L t x + E t) (Ici 0) ∧
      AntitoneOn (fun t => E t - L t x) (Ici 0) := by
    have dl (t) (ht : t ∈ Ici (0:ℝ)) := ((rateOfFactor h hu t ht x).log (hu.2.2 t ht x).1.ne')
    have de (t : ℝ) := ((((hasDerivAt_id' t).const_mul (A/2)).exp).const_mul K).hasDerivWithinAt
      (s := Ici 0)
    have aux (t) (ht : t ∈ Ici (0:ℝ)) :
        let d := -c M.dim * (scalar (g t) x - r P (g t)) * u t x / u t x
        let e := K * (Real.exp (A/2*t) * (A/2*1))
        d + e ≤ 0 ∧ e - d ≤ 0 := by
      let B := D * Real.exp (A/2*t)
      have hl : scalar (g t) x - B ≤ r P (g t) := by
        obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
          (Conformal.smooth_cont (Conformal.scalar_smooth (g t))).continuousOn
        have hy' := avgLower P _ (((bounds t ht).2.1 y).trans ha.le) (fun z => hy (mem_univ z))
        exact (sub_le_comm.mp ((bounds t ht).2.2 x y)).trans hy'
      have hh := avgUpper h.1 P (g t) (b := scalar (g t) x + B)
        (fun y => by rw [add_comm]; exact sub_le_iff_le_add.mp ((bounds t ht).2.2 y x))
      dsimp only
      rw [mul_div_cancel_right₀ _ (hu.2.2 t ht x).1.ne',mul_one,
        mul_left_comm K,ke]
      change -C * _ + _ ≤ 0 ∧ _ - -C * _ ≤ 0
      unfold B at hl hh
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hl cp.le,
        mul_le_mul_of_nonneg_left hh cp.le]
    exact ⟨decreasing h.2.2.2.1 (fun t ht => (dl t ht).add (de t)) (fun t ht => (aux t ht).1),
      decreasing h.2.2.2.1 (fun t ht => (de t).sub (dl t ht)) (fun t ht => (aux t ht).2)⟩
  have bd (t : ℝ) (ht : 0 ≤ t) (x : M) : -K ≤ L t x ∧ L t x ≤ K := by
    have hi := (both x).1 self_mem_Ici ht ht
    have lo := (both x).2 self_mem_Ici ht ht
    have h0 : L 0 x = 0 := by simp [L,hu.2.1]
    have e0 : E 0 = K := by simp [E]
    have ep : 0 ≤ E t := mul_nonneg kp (Real.exp_pos _).le
    constructor <;> linarith
  refine ⟨Real.exp (-K),Real.exp K,Real.exp_pos _,Real.exp_le_exp.mpr (by linarith),?_,?_⟩
  · intro t ht x
    exact ⟨(Real.le_log_iff_exp_le (hu.2.2 t ht x).1).mp (bd t ht x).1,
      (Real.log_le_iff_le_exp (hu.2.2 t ht x).1).mp (bd t ht x).2⟩
  intro x
  let f := fun t : ℝ => L (max t 0) x + E (max t 0)
  have hf : Antitone f := fun _ _ hs => (both x).1 (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
    (max_le_max hs le_rfl)
  have hb : BddBelow (range f) := by
    refine ⟨-K,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (bd _ (le_max_right t 0) x).1.trans (le_add_of_nonneg_right
      (mul_nonneg kp (Real.exp_pos _).le))
  have he : Tendsto E atTop (𝓝 0) := by simpa using (vanish ha).const_mul K
  have lim := ((tendsto_atTop_ciInf hf hb).sub he).rexp
  refine ⟨_,Real.exp_pos _,lim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [f,max_eq_left ht,L,Real.exp_log (hu.2.2 t ht x).1]

variable {v : M → ℝ}

omit [ConnectedSpace M] in
lemma family (h : flow P (Ici 0) g₀ g) (hu : factor (Ici 0) g₀ g u)
    {l H B : ℝ} (hl : 0 < l) (hh : l ≤ H) (hb : 0 ≤ B)
    (bd : ∀ t : ℝ, 0 ≤ t → |r P (g t)| ≤ B ∧ ∀ x, u t x ∈ Icc l H) (z : M) :
    BoundedFamily (chart z).target (fun t : ℝ => u (max t 1) ∘ (chart z).symm) := by
  refine ⟨fun t => Coordinates.inChart z ((slice hu (mem_Ici.mpr
    (zero_le_one.trans (le_max_right t 1)))).mono (subset_univ _)),?_⟩
  intro k K hk hs
  obtain ⟨_,_,_,_,C,hC⟩ := bootstrap M g₀ z K hk hs l H B 1 1 hl hh hb one_pos le_rfl
  refine ⟨C k,?_⟩
  intro t
  have ht := le_max_right t (1:ℝ)
  have hw : Icc (max t 1 - 1) (max t 1) ⊆ Ici 0 :=
    fun _ hx => (sub_nonneg.mpr ht).trans hx.1
  exact (hC P _ g u _ _ h hu hw (by linarith) (by linarith)
    (fun s h' => bd s (hw h'))).2 k _ ⟨by linarith,le_rfl⟩

def Families (u : ℝ → M → ℝ) := ∀ z : M,
  BoundedFamily (chart z).target (fun t : ℝ => u (max t 1) ∘ (chart z).symm)

omit [ConnectedSpace M] in
lemma along (lim : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 (v x)))
    (z : M) {L : Ultrafilter ℝ} (hl : (L : Filter ℝ) ≤ atTop) :
    ∀ y ∈ (chart z).target,
      Tendsto (fun t : ℝ => (u (max t 1) ∘ (chart z).symm) y) (L : Filter ℝ)
        (𝓝 ((v ∘ (chart z).symm) y)) := by
  intro y _
  apply Tendsto.mono_left _ hl
  apply (lim ((chart z).symm y)).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  simp [max_eq_left ht]

omit [ConnectedSpace M] in
lemma smoothLimit (hc : Closed M) (hf : Families u)
    (lim : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 (v x))) :
    ScalarOn M univ v := by
  intro x _
  have hs : ContDiffOn ℝ ∞ (v ∘ (chart x).symm) (chart x).target :=
    contDiffOn_infty.mpr fun k => (family_limit (Coordinates.targetOpen x hc) (hf x)
      (along lim x (Ultrafilter.of_le (atTop : Filter ℝ))) k).1
  have he : ContMDiffOn M.model 𝓘(ℝ, X M) ∞ (chart x) (chart x).source := by
    rw [show (chart x).source = _ from extChartAt_source M.model x]
    exact contMDiffOn_extChartAt
  have ht : ContMDiffOn M.model 𝓘(ℝ, ℝ) ∞ v (chart x).source :=
    ((contMDiffOn_iff_contDiffOn.mpr hs).comp
      he (chart x).mapsTo).congr
        (fun y hy => (congrArg v ((chart x).left_inv hy)).symm)
  have hx : x ∈ (chart x).source := mem_extChartAt_source x
  exact (ht.contMDiffAt ((isOpen_extChartAt_source x).mem_nhds hx)).contMDiffWithinAt

omit [ConnectedSpace M] in
lemma second {f : X M → ℝ} {y : X M} (hs : ContDiffAt ℝ ∞ f y) (i j : Fin M.dim) :
    Flat.d2 (M := M) f y i j =
      fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single j 1) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : X M)
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact congrArg (fun A : X M →L[ℝ] ℝ => A (Pi.single i 1))
    (L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv

omit [ConnectedSpace M] in
lemma lapLimit (hc : Closed M) (hu : factor (Ici 0) g₀ g u) (hf : Families u)
    (lim : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 (v x))) (x : M) :
    Tendsto (fun t => laplacian g₀ (u t) x) atTop (𝓝 (laplacian g₀ v x)) := by
  have hx : x ∈ (chart x).source := mem_extChartAt_source x
  have hy := (chart x).map_source hx
  have ho := Coordinates.targetOpen x hc
  have form (f : M → ℝ) (hs : ScalarOn M univ f) :
      laplacian g₀ f x =
      (∑ i, ∑ j, Coordinates.entry g₀ x i j x *
        fderiv ℝ (fderiv ℝ (f ∘ (chart x).symm)) (chart x x) (Pi.single i 1) (Pi.single j 1)) +
      ∑ i, divergence g₀ (Coordinates.dual g₀ x i) x *
        fderiv ℝ (f ∘ (chart x).symm) (chart x x) (Pi.single i 1) := by
    have hs' := hs.mono (subset_univ (chart x).source)
    rw [Coordinates.laplace_chart g₀ x hc hs' hx]
    simp_rw [second (M := M) ((Coordinates.inChart x hs').contDiffAt (ho.mem_nhds hy))]
  rw [tendsto_iff_ultrafilter]
  intro L hl
  have d := (limit_deriv ho (hf x) (along lim x hl)).2
  have dd := (limit_deriv ho (deriv_family ho (hf x)) d).2
  suffices Tendsto (fun t : ℝ => laplacian g₀ (u (max t 1)) x) (L : Filter ℝ)
      (𝓝 (laplacian g₀ v x)) by
    apply this.congr'
    filter_upwards [hl (eventually_ge_atTop (1:ℝ))] with t ht
    rw [max_eq_left ht]
  have hs (t : ℝ) := form _ (slice hu (mem_Ici.mpr (zero_le_one.trans (le_max_right t 1))))
  simp_rw [hs,form v (smoothLimit hc hf lim)]
  apply Tendsto.add
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : X M)).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (X M →L[ℝ] ℝ) (Pi.single i 1 : X M)).continuous.tendsto _).comp
        (dd _ hy))
  · refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : X M)).continuous.tendsto _).comp (d _ hy)

omit [ConnectedSpace M] in
lemma scalarLimit (h : flow P (Ici 0) g₀ g) (hu : factor (Ici 0) g₀ g u)
    (hf : Families u) (lim : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 (v x)))
    {G : RiemannianMetric M} (hg : conformal g₀ G v) (x : M) :
    Tendsto (fun t => scalar (g t) x) atTop (𝓝 (scalar G x)) := by
  have form (F : RiemannianMetric M) (f : M → ℝ) (hs : ScalarOn M univ f)
      (he : conformal g₀ F f) :
      scalar F x = (-a M.dim * laplacian g₀ f x + scalar g₀ x * f x) / f x ^ p M.dim := by
    apply (eq_div_iff (Real.rpow_pos_of_pos (he x).1 _).ne').mpr
    have hh := Conformal.curvature M h.2.1 g₀ F f hs (fun y => (he y).1)
      (fun y => (he y).2) x
    rwa [critical h.2.1, q, add_sub_cancel_right] at hh
  rw [form G v (smoothLimit h.1 hf lim) hg]
  have hl := (((lapLimit h.1 hu hf lim x).const_mul (-a M.dim)).add
    ((lim x).const_mul (scalar g₀ x))).div
      ((lim x).rpow_const (p := p M.dim) (.inl (hg x).1.ne'))
      (Real.rpow_pos_of_pos (hg x).1 _).ne'
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (form _ _ (slice hu ht) (hu.2.2 t ht)).symm

omit [ConnectedSpace M] in
lemma volumeLimit (h : flow P (Ici 0) g₀ g) (hu : factor (Ici 0) g₀ g u)
    (hv : ScalarOn M univ v) (lim : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 (v x)))
    {H : ℝ} (bd : ∀ t : ℝ, 0 ≤ t → ∀ x, u t x ≤ H)
    {G : RiemannianMetric M} (hg : conformal g₀ G v) : volume P G = volume P g₀ := by
  have hn := h.2.1
  have hd (b x : M) : coordinateDensity G b x =
      v x ^ q M.dim * coordinateDensity g₀ b x := by
    let A (F : RiemannianMetric M) := Matrix.of fun i j =>
      F.g x (chartFrame b x i) (chartFrame b x j)
    have he : A G = Conformal.scale M.dim (v x) • A g₀ := by
      ext i j
      exact (hg x).2 _ _
    have hp := (hg x).1
    change Real.sqrt (A G).det = _ * Real.sqrt (A g₀).det
    rw [he, Matrix.det_smul, Fintype.card_fin,
      Real.sqrt_mul (pow_nonneg (show 0 ≤ Conformal.scale M.dim (v x) from
        (Real.rpow_pos_of_pos hp _).le) _), Conformal.scale_volume hp, critical hn]
  have eq : volume P G = integral P g₀ (fun x => v x ^ q M.dim) := by
    simp only [volume,integral,hd,one_mul]
  rw [eq]
  let := h.1.1
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,hμ,he⟩ := measureRep P g₀
  rw [he _ (Conformal.smooth_cont (Conformal.pow_smooth hv (fun x => (hg x).1) _))]
  let F := fun (n : ℕ) (x : M) => u n x ^ q M.dim
  have cont (n : ℕ) : Continuous (F n) :=
    Conformal.smooth_cont (Conformal.pow_smooth (slice hu (mem_Ici.mpr (Nat.cast_nonneg n)))
      (fun x => (hu.2.2 _ (mem_Ici.mpr (Nat.cast_nonneg n)) x).1) _)
  have hq : 0 ≤ q M.dim := by
    have := dimPos hn
    unfold q p
    positivity
  have bound (n : ℕ) (x : M) : ‖F n x‖ ≤ H ^ q M.dim := by
    have hp := (hu.2.2 _ (mem_Ici.mpr (Nat.cast_nonneg n)) x).1
    rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _)]
    exact Real.rpow_le_rpow hp.le (bd _ (Nat.cast_nonneg n) x) hq
  have hl := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := μ) (F := F) (f := fun x => v x ^ q M.dim) (fun _ => H ^ q M.dim)
    (fun n => (cont n).aestronglyMeasurable) (MeasureTheory.integrable_const _)
    (fun n => Eventually.of_forall (bound n))
    (Eventually.of_forall fun x => ((lim x).comp tendsto_natCast_atTop_atTop).rpow_const (.inr hq))
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr ?_)
  intro n
  rw [← he _ (cont n)]
  exact ((conservation M P _ g₀ g h _ (mem_Ici.mpr (Nat.cast_nonneg n))).2 u hu).symm

theorem convergence : Specs.IndexGeometry.GEO12.D04_10.result := by
  intro N _ hc hn P g₀ neg
  obtain ⟨g,u,h,hu,_⟩ := global_flow N hc hn P g₀
  obtain ⟨A,D,m,ha,hd,hb⟩ := decay h hu neg
  obtain ⟨l,H,hl,hh,bd,lim⟩ := factors h hu ha hd hb
  choose v hp hv using lim
  have hf : Families u := family h hu hl hh (abs_nonneg m) (by
    intro t ht
    refine ⟨abs_le.mpr ⟨?_,?_⟩,bd t ht⟩
    · exact (neg_le.mp (neg_le_abs m)).trans (hb t ht).1.1
    · exact (hb t ht).1.2.trans (ha.le.trans (abs_nonneg m)))
  have hs := smoothLimit hc hf hv
  let G := Conformal.rescale g₀ v hs hp
  have hg : conformal g₀ G v := fun x => ⟨hp x, fun _ _ => rfl⟩
  refine ⟨g,u,G,v,h,hu,hs,hg,volumeLimit h hu hs hv (H := H)
    (fun t ht x => (bd t ht x).2) hg,?_,?_⟩
  · have sc := scalarLimit h hu hf hv hg
    have cmp (x y : N) : scalar G x ≤ scalar G y := by
      have he : Tendsto (fun t : ℝ => D * Real.exp (A/2*t)) atTop (𝓝 0) := by
        simpa using (vanish ha).const_mul D
      apply sub_nonpos.mp
      apply le_of_tendsto_of_tendsto ((sc x).sub (sc y)) he
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact (hb t ht).2.2 x y
    obtain ⟨y⟩ := (inferInstance : Nonempty N)
    refine ⟨scalar G y,lt_of_le_of_lt (le_of_tendsto (sc y) ?_) ha,
      fun x => le_antisymm (cmp x y) (cmp y x)⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (hb t ht).2.1 y
  · intro z K hk hK k ε he
    apply mem_iff_ultrafilter.mpr
    intro L hL
    have hh' := (family_limit (Coordinates.targetOpen z hc) (hf z) (along hv z hL) k).2
      K hk hK ε he
    filter_upwards [hh',hL (eventually_ge_atTop (1:ℝ))] with t ht ht'
    rwa [max_eq_left ht'] at ht

end IndexGeometry.GEO12.Yamabe.Negative
