import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCoverage
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Set Topology

namespace YeChenExp

open private rectangle_compact rectangle_convex compact_in_rectangle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private height_cells height_period_class sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusTime_lt sliceInterpolation from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

private theorem interiorAnnulus_contains_connected {H α γ : ℝ} [Fact (0 < H)]
    {Ψ : ℝ → AddCircle H → ℂ} {K : Set ℂ} {F : ℂ → ℂ}
    (hcont : Continuous (annulusCylinderMap Ψ α γ))
    (hopen : IsOpenMap (fun w : Ioo α γ × AddCircle H => Ψ w.1.val w.2))
    (hK : IsPreconnected K) (hF : ContinuousOn F K)
    (hα : Disjoint (F '' K) (range (Ψ α))) (hγ : Disjoint (F '' K) (range (Ψ γ)))
    (hmeet : ∃ z ∈ K, ∃ x ∈ Ioo α γ, ∃ y, F z = Ψ x y) :
    ∀ z ∈ K, ∃ x ∈ Ioo α γ, ∃ y, Ψ x y = F z := by
  let _ : CompactSpace (Icc α γ) := isCompact_iff_compactSpace.mp isCompact_Icc
  let A := range (annulusCylinderMap Ψ α γ)
  let B := range (fun w : Ioo α γ × AddCircle H => Ψ w.1.val w.2)
  have hAc : IsClosed A := (isCompact_range hcont).isClosed
  have hBo : IsOpen B := by simpa only [image_univ] using hopen univ isOpen_univ
  have hBA : B ⊆ A := by
    rintro _ ⟨⟨⟨x, hx⟩, y⟩, rfl⟩
    exact ⟨(⟨x, Ioo_subset_Icc_self hx⟩, y), rfl⟩
  have hIn : F '' K ⊆ B ∪ Aᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases ht : F z ∈ A
    · obtain ⟨⟨⟨x, hx⟩, y⟩, he⟩ := ht
      change Ψ x y = F z at he
      have hl : α < x := hx.1.lt_of_ne (by
        rintro rfl
        exact Set.disjoint_left.mp hα (mem_image_of_mem F hz) ⟨y, he⟩)
      have hr : x < γ := hx.2.lt_of_ne (by
        rintro rfl
        exact Set.disjoint_left.mp hγ (mem_image_of_mem F hz) ⟨y, he⟩)
      exact Or.inl ⟨(⟨x, hl, hr⟩, y), he⟩
    · exact Or.inr ht
  have hB : F '' K ⊆ B := by
    rcases (hK.image F hF).subset_or_subset hBo hAc.isOpen_compl
      (Set.disjoint_left.mpr (fun _ hy hn => hn (hBA hy))) hIn with h | h
    · exact h
    · obtain ⟨z, hz, x, hx, y, he⟩ := hmeet
      exact (h (mem_image_of_mem F hz) ⟨(⟨x, Ioo_subset_Icc_self hx⟩, y), he.symm⟩).elim
  intro z hz
  obtain ⟨⟨⟨x, hx⟩, y⟩, he⟩ := hB (mem_image_of_mem F hz)
  exact ⟨x, hx, y, he⟩

private theorem collision_coordinates {p q : ℕ} {a b e : ℝ} {j k : ℤ}
    {X v : ℝ} {z w : ℂ} (hp : 0 < p) (hq : 0 < q)
    (hslice : ‖w - (⟨X, v⟩ : ℂ)‖ < e)
    {m l : ℤ}
    (ht : (annulusTime p q k : ℤ) - (annulusTime p q j : ℤ) =
      m * (p : ℤ) + l * (q : ℤ))
    (hclose : ‖z - w - (((m : ℝ) * a - (l : ℝ) * b : ℝ) : ℂ) * Complex.I‖ < e) :
    ∃ Y : ℝ, |X - z.re| < 2 * e ∧ |Y - z.im| < 2 * e ∧
      (↑(annulusBaseHeight p q a b j + Y) : AddCircle (returnHeight p q a b)) =
        ↑(annulusBaseHeight p q a b k + v) := by
  obtain ⟨hperiod, hheight⟩ := annulusCollisionHeight (a := a) (b := b) hp hq j k m l ht
  let Y := (m : ℝ) * a - (l : ℝ) * b + v
  have h₁ := (Complex.abs_re_le_norm _).trans_lt hslice
  have h₂ := (Complex.abs_im_le_norm _).trans_lt hslice
  have h₃ := (Complex.abs_re_le_norm _).trans_lt hclose
  have h₄ := (Complex.abs_im_le_norm _).trans_lt hclose
  change |w.re - X| < e at h₁
  change |w.im - v| < e at h₂
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, mul_one, add_zero] at h₃ h₄
  refine ⟨Y, ?_, ?_, ?_⟩
  · rw [abs_lt] at h₁ h₃ ⊢
    constructor <;> linarith
  · rw [abs_lt] at h₂ h₄ ⊢
    dsimp [Y]
    constructor <;> linarith
  · have hperiod' : (returnSliceCount p q : ℤ) ∣ k - (j + (m - l)) := by
      convert hperiod using 1
      ring
    rw [show annulusBaseHeight p q a b j + Y =
      annulusBaseHeight p q a b (j + (m - l)) + v by dsimp [Y]; linarith]
    exact (height_period_class hp hq hperiod' v).symm

private theorem inward_of_coordinates {H : ℝ} {Ψ : ℝ → AddCircle H → ℂ}
    {α γ x X σ : ℝ} {y : AddCircle H}
    (hH : 0 < H)
    (hcurve : ∃ c : Specs.YeChenExp.JordanSides.RegularJordanLoop,
      ∀ t : ℝ, c.curve (t : Specs.YeChenExp.JordanSides.ParameterCircle) = Ψ X (↑(H * t)))
    (horder : IsAnnulusInwardSign α γ (annulusInnerDisk Ψ) σ)
    (hx : x ∈ Icc α γ) (hX : X ∈ Icc α γ) (hs : 0 < σ * (X - x)) :
    Ψ X y ∈ annulusInnerDisk Ψ x := by
  obtain ⟨c, hc⟩ := hcurve
  obtain ⟨htrace, E, hside⟩ := section_sides hH hc
  apply horder.2 x hx X hX hs
  exact frontier_subset_closure (hside.frontier_inside.symm ▸ (htrace ▸ mem_range_self y))


private theorem coordinates_on_rectangle {p q : ℕ} {a b α γ s t R e : ℝ}
    {Ψ : ℝ → AddCircle (returnHeight p q a b) → ℂ}
    {Ξ : ℤ → ℂ → ℂ} {Z : ℤ → ℝ → ℝ → ℂ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hs : α + 2 * e < s) (hst : s ≤ t) (ht : t < γ - 2 * e)
    (hR : 0 ≤ R) (he : 0 < e)
    (hcont : Continuous (annulusCylinderMap Ψ α γ))
    (hopen : IsOpenMap (fun w : Ioo α γ × AddCircle (returnHeight p q a b) =>
      Ψ w.1.val w.2))
    (hXi : ∀ j, ContinuousOn (Ξ j) (returnRectangle s t (-R) R))
    (hbase : ∀ j x, Z j x 0 = (x : ℂ))
    (hpiece : ∀ k x, x ∈ Icc α γ → ∀ v, v ∈ Icc 0 (annulusSliceHeight p q a b k) →
      Ψ x (↑(annulusBaseHeight p q a b k + v)) = Ξ k (Z k x v))
    (hZ : ∀ k x, x ∈ Icc α γ → ∀ v, v ∈ Icc 0 (annulusSliceHeight p q a b k) →
      ‖Z k x v - (⟨x, v⟩ : ℂ)‖ < e)
    (hover : ∀ j k z, z ∈ returnRectangle s t (-R) R →
      ∀ x, x ∈ Icc α γ → ∀ v, v ∈ Icc 0 (annulusSliceHeight p q a b k) →
      Ξ j z = Ξ k (Z k x v) → ∃ m l : ℤ,
        (annulusTime p q k : ℤ) - (annulusTime p q j : ℤ) =
          m * (p : ℤ) + l * (q : ℤ) ∧
        ‖z - Z k x v - (((m : ℝ) * a - (l : ℝ) * b : ℝ) : ℂ) * Complex.I‖ < e) :
    ∀ j z, z ∈ returnRectangle s t (-R) R →
      ∃ X Y : ℝ, X ∈ Ioo α γ ∧ |X - z.re| < 2 * e ∧ |Y - z.im| < 2 * e ∧
        Ψ X (↑(annulusBaseHeight p q a b j + Y)) = Ξ j z := by
  obtain ⟨hH, hcells⟩ := height_cells hp hq ha hb
  let _ : Fact (0 < returnHeight p q a b) := ⟨hH⟩
  have hx : Icc s t ⊆ Ioo α γ :=
    fun _ hz => ⟨(by linarith [hz.1]), (by linarith [hz.2])⟩
  have coll (j : ℤ) (z : ℂ) (hz : z ∈ returnRectangle s t (-R) R)
      (x : ℝ) (hxx : x ∈ Icc α γ) (y : AddCircle (returnHeight p q a b))
      (hy : Ψ x y = Ξ j z) :
      ∃ Y : ℝ, |x - z.re| < 2 * e ∧ |Y - z.im| < 2 * e ∧
        (↑(annulusBaseHeight p q a b j + Y) : AddCircle (returnHeight p q a b)) = y := by
    obtain ⟨k, v, hv, rfl⟩ := hcells y
    have hv' : v ∈ Icc 0 (annulusSliceHeight p q a b k) := Ico_subset_Icc_self hv
    rw [hpiece k x hxx v hv'] at hy
    obtain ⟨m, l, hm, hl⟩ := hover j k z hz x hxx v hv' hy.symm
    exact collision_coordinates hp hq (hZ k x hxx v hv') hm hl
  have hal : α ≤ γ := by linarith
  have hd (j : ℤ) (x : ℝ) (hxx : x ∈ Icc α γ) (hx' : x = α ∨ x = γ) :
      Disjoint (Ξ j '' returnRectangle s t (-R) R) (range (Ψ x)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨y, hy⟩
    obtain ⟨_, hbound, _, _⟩ := coll j z hz x hxx y hy
    rcases hx' with rfl | rfl
    · have hre := hz.1.1
      linarith [(abs_lt.mp hbound).1]
    · have hre := hz.1.2
      linarith [(abs_lt.mp hbound).2]
  intro j z hz
  have hs' := hx (left_mem_Icc.mpr hst)
  obtain ⟨X, hX, y, hy⟩ := interiorAnnulus_contains_connected hcont hopen
    ((rectangle_convex s t (-R) R).isPreconnected) (hXi j)
    (hd j α ⟨le_rfl, hal⟩ (Or.inl rfl)) (hd j γ ⟨hal, le_rfl⟩ (Or.inr rfl))
    (by
      refine ⟨(s : ℂ), ?_, s, hs', ↑(annulusBaseHeight p q a b j + 0), ?_⟩
      · exact ⟨by simpa only [Complex.ofReal_re] using left_mem_Icc.mpr hst,
          by simpa only [Complex.ofReal_im] using (show (0 : ℝ) ∈ Icc (-R) R from ⟨by linarith, hR⟩)⟩
      · rw [hpiece j s (Ioo_subset_Icc_self hs') 0
          ⟨le_rfl, (lt_min ha hb).le.trans (sliceHeight_bounds ..).1⟩, hbase]) z hz
  obtain ⟨Y, hXerr, hYerr, heq⟩ := coll j z hz X (Ioo_subset_Icc_self hX) y hy
  exact ⟨X, Y, hX, hXerr, hYerr, heq ▸ hy⟩


/-- An analytic arc whose tangent is close to the upward unit vector is
locally a horizontal-coordinate graph with a quantitatively small slope. -/
theorem analyticArc_graph {P : ℝ → ℂ} {v e : ℝ}
    (hP : AnalyticAt ℝ P v) (he : e < 1)
    (hderiv : ‖deriv P v - Complex.I‖ < e) :
    ∃ g : ℝ → ℝ,
      AnalyticAt ℝ g (P v).im ∧
      g (P v).im = (P v).re ∧
      (∀ᶠ w in 𝓝 v, g (P w).im = (P w).re) ∧
      |deriv g (P v).im| < e / (1 - e) := by
  let J := fun w => (P w).im
  let H := fun w => (P w).re
  have hJ : AnalyticAt ℝ J v := (Complex.imCLM.analyticAt (P v)).comp hP
  have hH : AnalyticAt ℝ H v := (Complex.reCLM.analyticAt (P v)).comp hP
  have hJP : HasDerivAt J (deriv P v).im v :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt v hP.differentiableAt.hasDerivAt
  have hHP : HasDerivAt H (deriv P v).re v :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt v hP.differentiableAt.hasDerivAt
  have him : |(deriv P v).im - 1| < e :=
    (Complex.abs_im_le_norm (deriv P v - Complex.I)).trans_lt hderiv
  have hre : |(deriv P v).re| < e := by
    simpa only [Complex.sub_re, Complex.I_re, sub_zero]
      using (Complex.abs_re_le_norm (deriv P v - Complex.I)).trans_lt hderiv
  have himpos : 1 - e < (deriv P v).im := by linarith [(abs_lt.mp him).1]
  have hJpos : 0 < deriv J v := by rw [hJP.deriv]; linarith
  let F := hJ.hasStrictDerivAt.localInverse J (deriv J v) v hJpos.ne'
  have hF : AnalyticAt ℝ F (J v) := hJ.analyticAt_localInverse hJpos.ne'
  have hFv : F (J v) = v := HasStrictFDerivAt.localInverse_apply_image _
  have hleft : ∀ᶠ w in 𝓝 v, F (J w) = w :=
    HasStrictDerivAt.eventually_left_inverse ..
  have hFd : HasDerivAt F (deriv J v)⁻¹ (J v) :=
    (HasStrictDerivAt.to_localInverse ..).hasDerivAt
  have hg := hH.comp_of_eq hF hFv
  have hg' := hHP.comp_of_eq (J v) hFd hFv.symm
  refine ⟨H ∘ F, hg, congrArg H hFv, hleft.mono (fun _ hw => congrArg H hw), ?_⟩
  rw [hg'.deriv, ← div_eq_mul_inv, abs_div, abs_of_pos hJpos, hJP.deriv]
  exact (div_lt_div_of_pos_right hre (hJP.deriv ▸ hJpos)).trans_le
    (div_le_div_of_nonneg_left (norm_nonneg _ |>.trans hderiv.le) (sub_pos.mpr he) himpos.le)


/-- A collision between boundedly separated slice labels determines the height
change as a real number once the slice count exceeds the two bounds. -/
theorem annulusCollisionHeight_unwrapped {p q : ℕ} {a b : ℝ} {j k m l : ℤ}
    {N B : ℕ} (hp : 0 < p) (hq : 0 < q) (hL : N + B < returnSliceCount p q)
    (hk : (k - j).natAbs ≤ N) (hml : m.natAbs + l.natAbs ≤ B)
    (ht : (annulusTime p q k : ℤ) - (annulusTime p q j : ℤ) =
      m * (p : ℤ) + l * (q : ℤ)) :
    (m : ℝ) * a - (l : ℝ) * b =
      annulusBaseHeight p q a b k - annulusBaseHeight p q a b j := by
  obtain ⟨hd, h⟩ := annulusCollisionHeight (a := a) (b := b) hp hq j k m l ht
  have hsmall : (k - j - (m - l)).natAbs < (returnSliceCount p q : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact ((Int.natAbs_sub_le (k - j) (m - l)).trans
      (add_le_add hk ((Int.natAbs_sub_le m l).trans hml))).trans_lt hL
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall
  rwa [show j + (m - l) = k by omega] at h

open private univalent_inverse from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

/-- If every coincidence between two charts is close to the same translation,
an overlap at the center extends to the full test disk, provided the translated
disk stays a positive distance from the boundary of the receiving chart. -/
theorem translation_of_overlapping_charts {A B : ℂ → ℂ} {U V Q : Set ℂ}
    {z c : ℂ} {r e : ℝ} (hr : 0 < r)
    (hA : UnivalentOn U A) (hB : D12Complex.HolomorphicOn V B)
    (hQ : IsCompact Q) (hQU : Q ⊆ U) (hRV : Metric.ball z r ⊆ V)
    (hMargin : ∀ w ∈ Metric.ball z r, Metric.closedBall (w + c) e ⊆ interior Q)
    (hMatch : ∀ w ∈ Metric.ball z r, ∀ w' ∈ Q, A w' = B w → ‖w' - (w + c)‖ ≤ e)
    (hAnchor : B z ∈ A '' Q) :
    ∃ G : ℂ → ℂ, D12Complex.HolomorphicOn (Metric.ball z r) G ∧
      (∀ w ∈ Metric.ball z r, A (G w) = B w ∧ ‖G w - (w + c)‖ ≤ e) ∧
      ‖deriv G z - 1‖ ≤ (2 * e) / r := by
  let R := Metric.ball z r
  let O := A '' interior Q
  let S := A '' Q
  have hI : UnivalentOn (interior Q) A :=
    ⟨⟨isOpen_interior, fun w hw => hA.1.2 w (hQU (interior_subset hw))⟩,
      hA.2.mono (interior_subset.trans hQU)⟩
  have hInv := univalent_inverse hI
  have hO : IsOpen O := hInv.2.1.1
  have hS : IsClosed S :=
    (hQ.image_of_continuousOn fun w hw => (hA.1.2 w (hQU hw)).continuousAt.continuousWithinAt).isClosed
  have hOS : O ⊆ S := image_mono interior_subset
  have hm : MapsTo B R O := by
    have hSub : B '' R ⊆ O ∪ Sᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      by_cases h : B w ∈ S
      · obtain ⟨w', hw', hh⟩ := h
        have hwball : w' ∈ Metric.closedBall (w + c) e := by
          rw [Metric.mem_closedBall, dist_eq_norm_sub]
          exact hMatch w hw w' hw' hh
        exact Or.inl ⟨w', hMargin w hw hwball, hh⟩
      · exact Or.inr h
    have hc : ContinuousOn B R := fun w hw =>
      (hB.2 w (hRV hw)).continuousAt.continuousWithinAt
    rcases ((convex_ball z r).isPreconnected.image B hc).subset_or_subset
      hO hS.isOpen_compl (Set.disjoint_left.mpr (fun _ hw hn => hn (hOS hw))) hSub with h | h
    · exact fun w hw => h (mem_image_of_mem B hw)
    · exact (h (mem_image_of_mem B (Metric.mem_ball_self hr)) hAnchor).elim
  let G := fun w => Function.invFunOn A (interior Q) (B w)
  have hG (w : ℂ) (hw : w ∈ R) : DifferentiableAt ℂ G w :=
    (hInv.2.1.2 _ (hm hw)).comp w (hB.2 w (hRV hw))
  have hg (w : ℂ) (hw : w ∈ R) : A (G w) = B w ∧ ‖G w - (w + c)‖ ≤ e := by
    have heq := hInv.2.2.2.2.2 (hm hw)
    exact ⟨heq, hMatch w hw _ (interior_subset (hInv.2.2.2.1 (hm hw))) heq⟩
  refine ⟨G, ⟨Metric.isOpen_ball, hG⟩, hg, ?_⟩
  let E := fun w : ℂ => G w - (w + c)
  have hE (w : ℂ) (hw : w ∈ R) : DifferentiableAt ℂ E w :=
    (hG w hw).sub ((hasDerivAt_id w).add_const c).differentiableAt
  have hMap : MapsTo E R (Metric.closedBall (E z) (2 * e)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by
      have h₁ := (hg w hw).2
      have h₂ := (hg z (Metric.mem_ball_self hr)).2
      change ‖E w‖ ≤ e at h₁
      change ‖E z‖ ≤ e at h₂
      linarith)
  have hD := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun w hw => (hE w hw).differentiableWithinAt) hMap hr
  have hDz := ((hG z (Metric.mem_ball_self hr)).hasDerivAt.sub
    ((hasDerivAt_id z).add_const c)).deriv
  change ‖deriv E z‖ ≤ _ at hD
  change deriv E z = deriv G z - 1 at hDz
  rwa [hDz] at hD


/-- A single graph on the image of an interval. This lets a compact arc use
one smooth branch up to both ends by taking a slightly larger open interval. -/
theorem analyticArc_graph_on_open {P : ℝ → ℂ} {J : Set ℝ} {e : ℝ}
    (hJ : IsOpen J) (he : e < 1)
    (hP : ∀ v ∈ J, AnalyticAt ℝ P v)
    (hderiv : ∀ v ∈ J, ‖deriv P v - Complex.I‖ < e)
    (hinj : InjOn (fun v => (P v).im) J) :
    ∃ g : ℝ → ℝ, ∀ v ∈ J,
      g (P v).im = (P v).re ∧ AnalyticAt ℝ g (P v).im ∧
      |deriv g (P v).im| < e / (1 - e) := by
  let Y := fun v => (P v).im
  let g := fun y => (P (Function.invFunOn Y J y)).re
  have hg (v : ℝ) (hv : v ∈ J) : g (Y v) = (P v).re :=
    congrArg (fun k => (P k).re) (hinj.leftInvOn_invFunOn hv)
  refine ⟨g, fun v hv => ⟨hg v hv, ?_⟩⟩
  obtain ⟨g₀, ha, _, hlocal, hd⟩ := analyticArc_graph (hP v hv) he (hderiv v hv)
  have hYP : HasDerivAt Y (deriv P v).im v :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt v (hP v hv).differentiableAt.hasDerivAt
  have hY : AnalyticAt ℝ Y v := (Complex.imCLM.analyticAt (P v)).comp (hP v hv)
  have him : |(deriv P v).im - 1| < e :=
    (Complex.abs_im_le_norm (deriv P v - Complex.I)).trans_lt (hderiv v hv)
  have hp : 0 < (deriv P v).im := by linarith [(abs_lt.mp him).1]
  have hYc : ContDiffAt ℝ 1 Y v := hY.contDiffAt
  have hmap := (hYc.hasStrictDerivAt' hYP (by norm_num)).map_nhds_eq hp.ne'
  have heq : g₀ =ᶠ[𝓝 (Y v)] g := by
    rw [← hmap]
    apply Filter.eventually_map.mpr
    filter_upwards [hlocal, hJ.mem_nhds hv] with w hw hwJ
    exact hw.trans (hg w hwJ).symm
  refine ⟨ha.congr heq, ?_⟩
  rwa [← heq.deriv_eq]

private theorem arc_im_strictMono {P : ℝ → ℂ} {J : Set ℝ} {e : ℝ}
    (hc : Convex ℝ J) (he : e < 1) (hP : ∀ v ∈ J, AnalyticAt ℝ P v)
    (hd : ∀ v ∈ J, ‖deriv P v - Complex.I‖ < e) :
    StrictMonoOn (fun v => (P v).im) J := by
  apply strictMonoOn_of_deriv_pos hc
    (fun v hv => (Complex.imCLM.continuous.continuousAt.comp
      (hP v hv).continuousAt).continuousWithinAt)
  intro v hv
  have h := hP v (interior_subset hv)
  have hD : HasDerivAt (fun v => (P v).im) (deriv P v).im v :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt v h.differentiableAt.hasDerivAt
  have hh := (Complex.abs_im_le_norm (deriv P v - Complex.I)).trans_lt
    (hd v (interior_subset hv))
  change 0 < deriv (fun v => (P v).im) v
  rw [hD.deriv]
  simp only [Complex.sub_im, Complex.I_im] at hh
  linarith [(abs_lt.mp hh).1]

private theorem analyticArc_graph_on_closed {P : ℝ → ℂ} {a b e : ℝ}
    (he : e < 1) (hP : ∀ v ∈ Icc a b, AnalyticAt ℝ P v)
    (hd : ∀ v ∈ Icc a b, ‖deriv P v - Complex.I‖ < e) :
    ∃ g : ℝ → ℝ, ∀ v ∈ Icc a b,
      g (P v).im = (P v).re ∧ ContDiffAt ℝ 1 g (P v).im ∧
      |deriv g (P v).im| < e / (1 - e) := by
  let S := {v | AnalyticAt ℝ P v ∧ ‖deriv P v - Complex.I‖ < e}
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro v ⟨hv, hdv⟩
    have hc : ContinuousAt (fun w => ‖deriv P w - Complex.I‖) v :=
      (hv.deriv.continuousAt.sub continuousAt_const).norm
    exact hv.eventually_analyticAt.and (hc.eventually_lt continuousAt_const hdv)
  obtain ⟨r, hr, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hS
    (show Icc a b ⊆ S from fun v hv => ⟨hP v hv, hd v hv⟩)
  by_cases hab : a ≤ b
  · let J := Ioo (a - r) (b + r)
    have hJ : J ⊆ S := by
      intro v hv
      apply hsub
      refine Metric.mem_thickening_iff.mpr ⟨max a (min v b), ?_, ?_⟩
      · exact ⟨le_max_left .., max_le hab (min_le_right ..)⟩
      · rw [Real.dist_eq, abs_lt]
        change a - r < v ∧ v < b + r at hv
        by_cases hva : v < a
        · rw [max_eq_left ((min_le_left ..).trans hva.le)]
          constructor <;> linarith [hv.1]
        · rw [max_eq_right (le_min (le_of_not_gt hva) hab)]
          by_cases hvb : v ≤ b
          · simp [min_eq_left hvb, hr]
          · rw [min_eq_right (le_of_not_ge hvb)]
            constructor <;> linarith [hv.2]
    obtain ⟨g, hg⟩ := analyticArc_graph_on_open (J := J) isOpen_Ioo he
      (fun v hv => (hJ hv).1) (fun v hv => (hJ hv).2)
      ((arc_im_strictMono (convex_Ioo ..) he (fun v hv => (hJ hv).1)
        (fun v hv => (hJ hv).2)).injOn)
    refine ⟨g, fun v hv => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hg v ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact ⟨h₁, h₂.contDiffAt, h₃⟩
  · exact ⟨0, fun v hv => (hab (hv.1.trans hv.2)).elim⟩

private theorem strictMonoOn_grid {Y : ℝ → ℝ} {d : ℕ → ℝ} {n : ℕ}
    (hm : Monotone d)
    (h : ∀ k : ℕ, k < n → StrictMonoOn Y (Icc (d k) (d (k + 1)))) :
    StrictMonoOn Y (Icc (d 0) (d n)) := by
  induction n with
  | zero =>
    intro x hx y hy hxy
    exact (hxy.not_ge (hy.2.trans hx.1)).elim
  | succ n ih =>
    have h₀ := ih (fun k hk => h k (hk.trans (Nat.lt_succ_self n)))
    have h₁ := h n (Nat.lt_succ_self n)
    rw [← Icc_union_Icc_eq_Icc (hm (Nat.zero_le n))
      (hm (Nat.le_succ n))]
    exact h₀.union h₁
      ⟨⟨hm (by positivity), le_rfl⟩, fun _ hz => hz.2⟩
      ⟨⟨le_rfl, hm (Nat.le_succ _)⟩, fun _ hz => hz.1⟩

private theorem grid_interval_cover {d : ℕ → ℝ} {n : ℕ} {v : ℝ}
    (hn : n ≠ 0) (hm : Monotone d) (hv : v ∈ Icc (d 0) (d n)) :
    ∃ k : Fin n, v ∈ Icc (d k) (d ((k : ℕ) + 1)) := by
  have hcover : ∀ m, v < d m → ∃ k : Fin m, v ∈ Icc (d k) (d ((k : ℕ) + 1)) := by
    intro m
    induction m with
    | zero => exact fun h => (h.not_ge hv.1).elim
    | succ m ih =>
      intro hr
      by_cases h : v < d m
      · obtain ⟨k, hk⟩ := ih h
        exact ⟨k.castSucc, hk⟩
      · exact ⟨Fin.last m, le_of_not_gt h, hr.le⟩
  by_cases h : v < d n
  · exact hcover n h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact ⟨Fin.last m, (hm (Nat.le_succ _)).trans (le_of_not_gt h), hv.2⟩

/-- Inverting the imaginary projection glues the individual graphs along their seams. -/
private theorem finite_arc_graph {P : ℝ → ℂ} {d : ℕ → ℝ} {n : ℕ} {R e : ℝ}
    (hn : n ≠ 0) (he : e < 1) (hm : Monotone d)
    (hc : ContinuousOn P (Icc (d 0) (d n)))
    (hlo : (P (d 0)).im ≤ -R) (hhi : R ≤ (P (d n)).im)
    (hpiece : ∀ k : Fin n, ∃ A : ℝ → ℂ,
      EqOn A P (Icc (d (k : ℕ)) (d ((k : ℕ) + 1))) ∧
      ∀ v ∈ Icc (d (k : ℕ)) (d ((k : ℕ) + 1)),
        AnalyticAt ℝ A v ∧ ‖deriv A v - Complex.I‖ < e) :
    ∃ (g v : ℝ → ℝ), ContinuousOn g (Icc (-R) R) ∧
      (∀ y ∈ Icc (-R) R, v y ∈ Icc (d 0) (d n) ∧ P (v y) = ⟨g y, y⟩) ∧
      (∀ w ∈ Icc (d 0) (d n), (P w).im ∈ Icc (-R) R →
        v (P w).im = w) ∧
      ∃ (lo hi : Fin n → ℝ) (branch : Fin n → ℝ → ℝ),
        (∀ y ∈ Icc (-R) R, ∃ k, y ∈ Icc (lo k) (hi k)) ∧
        ∀ k, Icc (lo k) (hi k) ⊆ Icc (-R) R ∧
          EqOn (branch k) g (Icc (lo k) (hi k)) ∧
          ∀ y ∈ Icc (lo k) (hi k),
            ContDiffAt ℝ 1 (branch k) y ∧ |deriv (branch k) y| < e / (1 - e) := by
  classical
  let J := Icc (d 0) (d n)
  let Y := fun v => (P v).im
  choose A hA hAd using hpiece
  have hY : ContinuousOn Y J := Complex.continuous_im.comp_continuousOn hc
  have hs : StrictMonoOn Y J := by
    apply strictMonoOn_grid hm
    intro k hk v hv w hw hvw
    let i : Fin n := ⟨k, hk⟩
    have hh := arc_im_strictMono (convex_Icc (d k) (d (k + 1))) he
      (fun z hz => (hAd i z hz).1) (fun z hz => (hAd i z hz).2) hv hw hvw
    simpa only [hA i hv, hA i hw] using hh
  let F := fun w : J => Y w
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp hY
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  have hEmb := (hF.isClosedEmbedding (fun x y h => Subtype.ext (hs.injOn x.2 y.2 h))).isEmbedding
  have hy : Icc (-R) R ⊆ Y '' J := by
    rw [hY.image_Icc_of_monotoneOn (hm (by positivity)) hs.monotoneOn]
    exact Icc_subset_Icc hlo hhi
  let v := invFunOn Y J
  have hvl := hs.injOn.leftInvOn_invFunOn
  have hvr := (surjOn_image Y J).rightInvOn_invFunOn
  have hvm := (surjOn_image Y J).mapsTo_invFunOn
  have hvc : ContinuousOn v (Icc (-R) R) := by
    have hv : Continuous (fun y : Icc (-R) R => (⟨v y, hvm (hy y.2)⟩ : J)) := by
      apply hEmb.continuous_iff.mpr
      convert continuous_subtype_val using 1
      ext y
      exact hvr (hy y.2)
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hv)
  let g := fun y => (P (v y)).re
  have hgc : ContinuousOn g (Icc (-R) R) :=
    Complex.continuous_re.comp_continuousOn (hc.comp hvc (fun _ hy' => hvm (hy hy')))
  refine ⟨g, v, hgc, fun y hy' => ⟨hvm (hy hy'), Complex.ext rfl (hvr (hy hy'))⟩,
    fun w hw _ => hvl hw, ?_⟩
  choose branch hb using fun k => analyticArc_graph_on_closed he
    (fun v hv => (hAd k v hv).1) (fun v hv => (hAd k v hv).2)
  let lo := fun k : Fin n => max (-R) (Y (d (k : ℕ)))
  let hi := fun k : Fin n => min R (Y (d ((k : ℕ) + 1)))
  have hj (k : Fin n) : Icc (d (k : ℕ)) (d ((k : ℕ) + 1)) ⊆ J := fun _ hw =>
    ⟨(hm (by positivity)).trans hw.1, hw.2.trans (hm k.isLt)⟩
  have hJ (k : Fin n) : Y '' Icc (d (k : ℕ)) (d ((k : ℕ) + 1)) =
      Icc (Y (d (k : ℕ))) (Y (d ((k : ℕ) + 1))) :=
    (hY.mono (hj k)).image_Icc_of_monotoneOn (hm (Nat.le_succ _))
      (hs.monotoneOn.mono (hj k))
  refine ⟨lo, hi, branch, ?_, ?_⟩
  · intro y hy'
    obtain ⟨k, hk⟩ := grid_interval_cover hn hm (hvm (hy hy'))
    have heq := hvr (hy hy')
    have hh : y ∈ Y '' Icc (d (k : ℕ)) (d ((k : ℕ) + 1)) := ⟨v y, hk, heq⟩
    rw [hJ k] at hh
    exact ⟨k, max_le hy'.1 hh.1, le_min hy'.2 hh.2⟩
  · intro k
    have hsub : Icc (lo k) (hi k) ⊆ Icc (-R) R := fun _ hz =>
      ⟨(le_max_left ..).trans hz.1, hz.2.trans (min_le_left ..)⟩
    have hbr (y : ℝ) (hy' : y ∈ Icc (lo k) (hi k)) :
        branch k y = g y ∧ ContDiffAt ℝ 1 (branch k) y ∧
          |deriv (branch k) y| < e / (1 - e) := by
      have hy'' : y ∈ Y '' Icc (d (k : ℕ)) (d ((k : ℕ) + 1)) := by
        rw [hJ k]
        exact ⟨(le_max_right ..).trans hy'.1, hy'.2.trans (min_le_right ..)⟩
      obtain ⟨w, hw, rfl⟩ := hy''
      have heq : v (Y w) = w := hvl (hj k hw)
      change branch k (Y w) = (P (v (Y w))).re ∧ _
      rw [heq]
      simpa only [hA k hw, Y] using hb k w hw
    exact ⟨hsub, fun y hy' => (hbr y hy').1, fun y hy' => (hbr y hy').2⟩

private theorem lift_arc {F : ℂ → ℂ} {U Q : Set ℂ} {A : ℝ → ℂ} {J : Set ℝ}
    (hF : UnivalentOn U F) (hQU : Q ⊆ U) (hQ : IsCompact Q)
    (hJ : IsPreconnected J) (hA : ContinuousOn A J)
    (hmatch : ∀ v ∈ J, ∀ z ∈ Q, F z = A v → z ∈ interior Q)
    (hanchor : ∃ v ∈ J, A v ∈ F '' Q) :
    MapsTo A J (F '' interior Q) := by
  have hu : UnivalentOn (interior Q) F :=
    ⟨⟨isOpen_interior, fun z hz => hF.1.2 z (hQU (interior_subset hz))⟩,
      hF.2.mono (interior_subset.trans hQU)⟩
  have hopen := (univalent_inverse hu).2.1.1
  have hclosed := (hQ.image_of_continuousOn
    (fun z hz => (hF.1.2 z (hQU hz)).continuousAt.continuousWithinAt)).isClosed
  have hsub : A '' J ⊆ (F '' interior Q) ∪ (F '' Q)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩
    by_cases hh : A v ∈ F '' Q
    · obtain ⟨z, hz, heq⟩ := hh
      exact Or.inl ⟨z, hmatch v hv z hz heq, heq⟩
    · exact Or.inr hh
  rcases (hJ.image A hA).subset_or_subset hopen hclosed.isOpen_compl
    (Set.disjoint_left.mpr (fun _ hz hn => hn (image_mono interior_subset hz))) hsub with h | h
  · exact fun v hv => h ⟨v, hv, rfl⟩
  · obtain ⟨v, hv, hmem⟩ := hanchor
    exact (h (mem_image_of_mem A hv) hmem).elim

private theorem approx_arc_tangent {G : ℂ → ℂ} {S : ℝ → ℂ} {v e δ : ℝ}
    (hG : AnalyticAt ℂ G (S v)) (hS : AnalyticAt ℝ S v)
    (hdG : ‖deriv G (S v) - 1‖ ≤ δ) (hdS : ‖deriv S v - Complex.I‖ < δ)
    (hδ : δ ≤ 1) (he : 3 * δ ≤ e) :
    AnalyticAt ℝ (G ∘ S) v ∧ ‖deriv (G ∘ S) v - Complex.I‖ < e := by
  refine ⟨(hG.restrictScalars (𝕜 := ℝ)).comp hS, ?_⟩
  have hd := (hG.differentiableAt.hasDerivAt.comp v hS.differentiableAt.hasDerivAt).deriv
  rw [hd]
  have hsplit : deriv G (S v) * deriv S v - Complex.I =
      (deriv G (S v) - 1) * deriv S v + (deriv S v - Complex.I) := by ring
  have hd₀ := (norm_nonneg _).trans hdG
  have hSn : ‖deriv S v‖ ≤ 2 := calc
    ‖deriv S v‖ ≤ ‖deriv S v - Complex.I‖ + ‖Complex.I‖ := norm_le_norm_sub_add ..
    _ ≤ 2 := by rw [Complex.norm_I]; linarith
  rw [hsplit]
  exact (norm_add_le ..).trans_lt (by
    rw [norm_mul]
    linarith [mul_le_mul hdG hSn (norm_nonneg _) hd₀])

private theorem baseHeight_step_bounds {p q : ℕ} {a b : ℝ} (j : ℤ) (n : ℕ) :
    (n : ℝ) * min a b ≤ annulusBaseHeight p q a b (j + n) -
      annulusBaseHeight p q a b j ∧
    annulusBaseHeight p q a b (j + n) - annulusBaseHeight p q a b j ≤ (n : ℝ) * max a b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    have h := annulusBaseHeight_succ p q a b (j + n)
    have hb := sliceHeight_bounds p q a b (j + n)
    constructor <;> nlinarith [ih.1, ih.2, hb.1, hb.2]

private def SectionGraph {H : ℝ} (Ψ : ℝ → AddCircle H → ℂ) (F : ℂ → ℂ)
    (K : Set ℂ) (x R ε : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-R) R) ∧
    (∀ y ∈ Icc (-R) R, |g y - x| < ε ∧ F ⟨g y, y⟩ ∈ annulusCrossSection Ψ x) ∧
    (∃ (n : ℕ) (lo hi : Fin n → ℝ) (branch : Fin n → ℝ → ℝ),
      (∀ y ∈ Icc (-R) R, ∃ k, y ∈ Icc (lo k) (hi k)) ∧
      (∀ k, Icc (lo k) (hi k) ⊆ Icc (-R) R ∧
        EqOn (branch k) g (Icc (lo k) (hi k)) ∧
        ∀ y ∈ Icc (lo k) (hi k), ContDiffAt ℝ 1 (branch k) y ∧
          |deriv (branch k) y| < ε)) ∧
    ∀ z ∈ K, F z ∈ annulusCrossSection Ψ x ↔ z.re = g z.im

set_option maxHeartbeats 500000 in
private theorem graph_of_chart_lift {H B α γ x R ε e r δ : ℝ}
    {Ψ : ℝ → AddCircle H → ℂ} {F : ℂ → ℂ} {K Q U : Set ℂ}
    {d : ℕ → ℝ} {n : ℕ} {S : Fin n → ℝ → ℂ} {G : Fin n → ℂ → ℂ}
    (hn : n ≠ 0) (hm : Monotone d)
    (hx : x ∈ Icc α γ)
    (hlo : d 0 + 2 * e ≤ -R) (hhi : R ≤ d n - 2 * e)
    (heε : 2 * e < ε) (hr : 0 < r)
    (hδ₁ : δ ≤ 1) (hδr : 2 * e / r ≤ δ)
    (hsmall : 3 * δ < 1) (hslope : 3 * δ / (1 - 3 * δ) ≤ ε)
    (hEmb : Topology.IsEmbedding (annulusCylinderMap Ψ α γ))
    (hF : UnivalentOn U F) (hQ : IsCompact Q) (hQU : Q ⊆ U) (hKU : K ⊆ U)
    (hK : ∀ z ∈ K, z.im ∈ Icc (-R) R)
    (hcoord : ∀ z ∈ K, ∃ X Y : ℝ, X ∈ Icc α γ ∧ |Y - z.im| < 2 * e ∧
      Ψ X (↑(B + Y)) = F z)
    (hmargin : ∀ v ∈ Icc (d 0) (d n),
      Metric.closedBall (⟨x, v⟩ : ℂ) (r + 2 * e) ⊆ interior Q)
    (hanchor : ∃ v ∈ Icc (d 0) (d n), Ψ x (↑(B + v)) ∈ F '' Q)
    (hG : ∀ k, D12Complex.HolomorphicOn U (G k))
    (hpiece : ∀ (k : Fin n) (v : ℝ), v ∈ Icc (d k) (d ((k : ℕ) + 1)) →
      Ψ x (↑(B + v)) = G k (S k v) ∧ AnalyticAt ℝ (S k) v ∧
      ‖deriv (S k) v - Complex.I‖ < δ ∧
      ‖S k v + ((d k : ℝ) : ℂ) * Complex.I - (⟨x, v⟩ : ℂ)‖ < e ∧
      Metric.ball (S k v) r ⊆ U)
    (hmatch : ∀ (k : Fin n) (v : ℝ), v ∈ Icc (d k) (d ((k : ℕ) + 1)) →
      ∀ w ∈ Metric.ball (S k v) r, ∀ z ∈ Q, F z = G k w →
      ‖z - (w + ((d k : ℝ) : ℂ) * Complex.I)‖ ≤ e) :
    SectionGraph Ψ F K x R ε := by
  let J := Icc (d 0) (d n)
  let A := fun v : ℝ => Ψ x (↑(B + v))
  have hA : Continuous A := by
    have hh : Continuous (fun v : ℝ => ((⟨x, hx⟩, (↑(B + v) : AddCircle H)) :
        Icc α γ × AddCircle H)) :=
      continuous_const.prodMk (AddCircle.continuous_mk' H |>.comp
        (continuous_const.add continuous_id))
    exact hEmb.continuous.comp hh
  have hstep (k : Fin n) : Icc (d k) (d ((k : ℕ) + 1)) ⊆ J := fun _ hv =>
    ⟨(hm (Nat.zero_le _)).trans hv.1, hv.2.trans (hm k.isLt)⟩
  have hfit (v : ℝ) (hv : v ∈ J) (z : ℂ) (hz : z ∈ Q) (hzv : F z = A v) :
      ‖z - (⟨x, v⟩ : ℂ)‖ < 2 * e := by
    obtain ⟨k, hk⟩ := grid_interval_cover hn hm hv
    obtain ⟨hform, _, _, hpos, _⟩ := hpiece k v hk
    have h := hmatch k v hk _ (Metric.mem_ball_self hr) z hz (hzv.trans hform)
    exact (norm_sub_le_norm_sub_add_norm_sub z
      (S k v + ((d k : ℝ) : ℂ) * Complex.I) (⟨x, v⟩ : ℂ)).trans_lt (by linarith)
  -- A collision with the lifted section can occur only in the interior of Q.
  have hLift := lift_arc hF hQU hQ (convex_Icc ..).isPreconnected hA.continuousOn
    (fun v hv z hz heq => hmargin v hv (by
      rw [Metric.mem_closedBall, dist_eq_norm_sub]
      linarith [hfit v hv z hz heq])) hanchor
  have hU : UnivalentOn (interior Q) F :=
    ⟨⟨isOpen_interior, fun z hz => hF.1.2 z (hQU (interior_subset hz))⟩,
      hF.2.mono (interior_subset.trans hQU)⟩
  let Inv := invFunOn F (interior Q)
  have hInv := univalent_inverse hU
  let P := Inv ∘ A
  have hIc : ContinuousOn Inv (F '' interior Q) :=
    fun w hw => (hInv.2.1.2 w hw).continuousAt.continuousWithinAt
  have hPc : ContinuousOn P J := hIc.comp hA.continuousOn hLift
  have hPQ (v : ℝ) (hv : v ∈ J) : P v ∈ interior Q := hInv.2.2.2.1 (hLift hv)
  have hPA (v : ℝ) (hv : v ∈ J) : F (P v) = A v := hInv.2.2.2.2.2 (hLift hv)
  have hPpos (v : ℝ) (hv : v ∈ J) : ‖P v - (⟨x, v⟩ : ℂ)‖ < 2 * e :=
    hfit v hv _ (interior_subset (hPQ v hv)) (hPA v hv)
  have hPim (v : ℝ) (hv : v ∈ J) : |(P v).im - v| < 2 * e :=
    (Complex.abs_im_le_norm _).trans_lt (hPpos v hv)
  have harcs (k : Fin n) : ∃ T : ℝ → ℂ,
      EqOn T P (Icc (d k) (d ((k : ℕ) + 1))) ∧
      ∀ v ∈ Icc (d k) (d ((k : ℕ) + 1)),
        AnalyticAt ℝ T v ∧ ‖deriv T v - Complex.I‖ < 3 * δ := by
    let T := Inv ∘ G k ∘ S k
    have hT : EqOn T P (Icc (d k) (d ((k : ℕ) + 1))) := by
      intro v hv
      exact congrArg Inv (hpiece k v hv).1.symm
    refine ⟨T, hT, fun v hv => ?_⟩
    obtain ⟨hf, hSa, hSd, hclose, hball⟩ := hpiece k v hv
    let c : ℂ := ((d k : ℝ) : ℂ) * Complex.I
    have hmar (w : ℂ) (hw : w ∈ Metric.ball (S k v) r) :
        Metric.closedBall (w + c) e ⊆ interior Q := by
      intro z hz
      apply hmargin v (hstep k hv)
      rw [Metric.mem_closedBall, dist_eq_norm_sub] at hz ⊢
      rw [Metric.mem_ball, dist_eq_norm_sub] at hw
      have hh : ‖w + c - (S k v + c)‖ = ‖w - S k v‖ := by
        congr 1
        ring
      have ht := norm_sub_le_norm_sub_add_norm_sub (w + c) (S k v + c) (⟨x, v⟩ : ℂ)
      rw [hh] at ht
      change ‖S k v + c - (⟨x, v⟩ : ℂ)‖ < e at hclose
      exact (norm_sub_le_norm_sub_add_norm_sub z (w + c) _).trans (by linarith)
    -- The transition on a whole disk gives a derivative bound at the mark.
    obtain ⟨L, hL, hLeq, hLd⟩ := translation_of_overlapping_charts hr hF (hG k)
      hQ hQU hball hmar (hmatch k v hv) (hf ▸ image_mono interior_subset (hLift (hstep k hv)))
    have hLg : L =ᶠ[𝓝 (S k v)] Inv ∘ G k := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
      obtain ⟨hh, hc⟩ := hLeq w hw
      have hmem := hmar w hw (show L w ∈ Metric.closedBall (w + c) e from by
        simpa only [Metric.mem_closedBall, dist_eq_norm_sub] using hc)
      change L w = Inv (G k w)
      rw [← hh]
      exact (hInv.2.2.2.2.1 hmem).symm
    have hLa : AnalyticAt ℂ L (S k v) :=
      DifferentiableOn.analyticAt (fun w hw => (hL.2 w hw).differentiableWithinAt)
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hAd : ‖deriv (Inv ∘ G k) (S k v) - 1‖ ≤ δ := by
      rw [← hLg.deriv_eq]
      exact hLd.trans hδr
    exact approx_arc_tangent (G := Inv ∘ G k) (S := S k) (hLa.congr hLg) hSa hAd hSd hδ₁ le_rfl
  have hl' := (abs_lt.mp (hPim _ ⟨le_rfl, hm (Nat.zero_le _)⟩)).2
  have hh' := (abs_lt.mp (hPim _ ⟨hm (Nat.zero_le _), le_rfl⟩)).1
  obtain ⟨g, v, hgc, hgv, hv, nlo, nhi, branch, hcov, hbr⟩ :=
    finite_arc_graph (R := R) hn hsmall hm hPc (by linarith) (by linarith) harcs
  refine ⟨g, hgc, ?_, ⟨n, nlo, nhi, branch, hcov, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨hvy, hPvy⟩ := hgv y hy
    have hh := (Complex.abs_re_le_norm _).trans_lt (hPpos (v y) hvy)
    rw [hPvy] at hh
    exact ⟨hh.trans heε, ⟨↑(B + v y), (hPA (v y) hvy).symm.trans (congrArg F hPvy)⟩⟩
  · intro k
    exact ⟨(hbr k).1, (hbr k).2.1, fun y hy =>
      ⟨((hbr k).2.2 y hy).1, ((hbr k).2.2 y hy).2.trans_le hslope⟩⟩
  · intro z hz
    have hy := hK z hz
    obtain ⟨hvy, hPvy⟩ := hgv z.im hy
    constructor
    · rintro ⟨y, hy'⟩
      obtain ⟨X, Y, hX, hY, hEq⟩ := hcoord z hz
      have hi : ((⟨X, hX⟩, (↑(B + Y) : AddCircle H)) : Icc α γ × AddCircle H) =
          (⟨x, hx⟩, y) := hEmb.injective (hEq.trans hy'.symm)
      have hXeq : X = x := congrArg (fun a : Icc α γ × AddCircle H => a.1.val) hi
      have hYJ : Y ∈ J := ⟨by linarith [hy.1, (abs_lt.mp hY).1],
        by linarith [hy.2, (abs_lt.mp hY).2]⟩
      rw [hXeq] at hEq
      have hzP : z = P Y := hF.2 (hKU hz) (hQU (interior_subset (hPQ Y hYJ)))
        (hEq.symm.trans (hPA Y hYJ).symm)
      have hvY : v z.im = Y := by
        have him := congrArg Complex.im hzP
        rw [him]
        exact hv Y hYJ (him ▸ hy)
      rw [← hvY, hPvy] at hzP
      exact congrArg Complex.re hzP
    · intro hz'
      have hzP : z = P (v z.im) := Complex.ext (by rw [hPvy]; exact hz')
        (by rw [hPvy])
      exact ⟨↑(B + v z.im), (hPA (v z.im) hvy).symm.trans (congrArg F hzP.symm)⟩

open private smoothSeamCharts cylinder_open cylinder_injective cylinder_regular baseHeight_strictMono
  closeToIdentity_injective collision_vertical_error mkCoord_norm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams

set_option maxHeartbeats 700000 in
/-- Uniform rectangle coverage and the piecewise smooth section graph. -/
private theorem annulusCoordinatesOnRectangle
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ}
    (hData : ReturnData l f I chart p q a b) (hInterval : IsAnnulusInterval I α γ) :
    ∃ U V : ι → Set ℂ,
      ∀ x ∈ Ioo α γ, ∀ C > (0 : ℝ), ∀ s t : ℝ, α < s → s ≤ t → t < γ →
        ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
          ∀ (u : ℕ), (u : ℝ) ≤ C * (returnTime (p i) (q i) : ℝ) →
          let H := returnHeight (p i) (q i) a b
          let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
          let Ψ := fun x y => (f^[u]) (Φ x y)
          Topology.IsEmbedding (annulusCylinderMap Ψ α γ) ∧
          IsOpenMap (fun w : Ioo α γ × AddCircle H => Ψ w.1.val w.2) ∧
          (∀ x ∈ Icc α γ, ∃ c : Specs.YeChenExp.JordanSides.RegularJordanLoop,
            ∀ t : ℝ, c.curve (t : Specs.YeChenExp.JordanSides.ParameterCircle) = Ψ x (↑(H * t))) ∧
          (∀ (j : ℤ) (z : ℂ), z ∈ returnRectangle s t (-R) R →
            ∃ X Y : ℝ, X ∈ Ioo α γ ∧ |X - z.re| < ε ∧ |Y - z.im| < ε ∧
              Ψ X (↑(annulusBaseHeight (p i) (q i) a b j + Y)) =
                (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z)) ∧
          ∀ j : ℤ, SectionGraph Ψ
            (fun z => (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z))
            (returnRectangle s t (-R) R) x R ε := by
  obtain ⟨U, V, hSeams⟩ := smoothSeamCharts hData hInterval
  refine ⟨U, V, ?_⟩
  intro x hx C hC s t hs hst ht R hR ε hε
  obtain ⟨hf, _, hIo, hIne, hIord, ha, hb, hpos, hcharts, hpc, hqc, hov⟩ := hData
  let M := max a b
  let m := min a b
  have hm : 0 < m := lt_min ha hb
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + 1) / m)
  have hnM : R + 1 < (n : ℝ) * m := (div_lt_iff₀ hm).mp hn
  have hn₀ : n ≠ 0 := by
    rintro rfl
    simp at hnM
    linarith
  let W := max R ((n : ℝ) * M + 1)
  let Q := returnRectangle α γ (-W) W
  let K := returnRectangle α γ (-W) (max W M)
  have hM : 0 < M := ha.trans_le (le_max_left ..)
  have hK : IsCompact K := rectangle_compact ..
  have hKS : K ⊆ returnStrip I := fun _ hz => hInterval.2 hz.1
  obtain ⟨c₀, c₁, d₀, d₁, hBoxS, hKBox⟩ :=
    compact_in_rectangle hIo hIord hK hKS
  let Box := returnRectangle c₀ c₁ d₀ d₁
  obtain ⟨ρ, hρ, hKρ⟩ := hK.exists_thickening_subset_open isOpen_interior hKBox
  let ρ' := min ρ (min a b / 4)
  let r := min (min (ρ / 4) (1 / 4)) (min ((x - α) / 4) ((γ - x) / 4))
  let δ := min (1 / 12) (ε / 12)
  let e' := min ρ' (min (ε / 3) (min ((s - α) / 3) ((γ - t) / 3)))
  let e := min e' (min (r * δ / 2) (1 / 4))
  have hr : 0 < r := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 / 12 := min_le_left ..
  have hδε : δ ≤ ε / 12 := min_le_right ..
  have he' : e ≤ e' := min_le_left ..
  have heδ : 2 * e / r ≤ δ := (div_le_iff₀ hr).mpr (by
    have hh : e ≤ r * δ / 2 := (min_le_right ..).trans (min_le_left ..)
    linarith)
  have he₄ : e ≤ 1 / 4 := (min_le_right ..).trans (min_le_right ..)
  have her : e ≤ r / 2 := by
    have hh : e ≤ r * δ / 2 := (min_le_right ..).trans (min_le_left ..)
    nlinarith [mul_le_mul_of_nonneg_left (show δ ≤ 1 by linarith) hr.le]
  have hρ' : 0 < ρ' := lt_min hρ (div_pos (lt_min ha hb) (by norm_num))
  have he : 0 < e := lt_min
    (lt_min hρ' (lt_min (by positivity) (lt_min (by linarith) (by linarith))))
    (lt_min (by positivity) (by norm_num))
  have heρ : e ≤ ρ := he'.trans ((min_le_left ..).trans (min_le_left ..))
  have hem : 3 * e < min a b := by
    have hle : e ≤ min a b / 4 := he'.trans ((min_le_left ..).trans (min_le_right ..))
    linarith [lt_min ha hb]
  have heε : 2 * e < ε := by
    have : e ≤ ε / 3 := he'.trans ((min_le_right ..).trans (min_le_left ..))
    linarith
  have hes : α + 2 * e < s := by
    have : e ≤ (s - α) / 3 := he'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
    linarith
  have het : t < γ - 2 * e := by
    have : e ≤ (γ - t) / 3 := he'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
    linarith
  let d := min (1 / 2) (e / (M + 1))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd₁ : d < 1 := (min_le_left ..).trans_lt (by norm_num)
  have hdM : d * M < e := by
    have : d * (M + 1) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    linarith
  obtain ⟨D, hOverlap⟩ := returnOverlap_extended l f I chart p q a b hIo hIord hpos
    hcharts hpc hqc hov (C + 1) (by linarith) (rectangle_compact c₀ c₁ d₀ d₁) hBoxS
  have hUniv := returnIterates_univalent l f I chart p q a b hf hIo hIord hcharts hpc hqc
    (C + 1) (by linarith) c₀ c₁ d₀ d₁ hBoxS
  have hL := returnSliceCount_tendsto l f I chart p q a b hIo hIne hIord ha hb
    hpos hcharts hpc hqc
  have hlarge := (tendsto_atTop.mp hL) (n + D + 1)
  filter_upwards [hpos, hSeams C hC d hd, hOverlap e he, hUniv, hlarge] with
    i hi ⟨hch, hsmooth⟩ hover ⟨N, hBN, hN⟩ hlarge
  intro u hu
  let B := annulusBaseHeight (p i) (q i) a b
  let E := annulusSliceHeight (p i) (q i) a b
  let Z := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b
  let T := annulusTransition f (chart i) (U i) (V i) (p i) (q i)
  let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let Ψ := fun x y => (f^[u]) (Φ x y)
  let Ξ := fun j z => (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z)
  let F := fun j (z : ℂ) =>
    if z.im ≤ E j then Z j z.re z.im else T j (Z (j + 1) z.re (z.im - E j))
  have hE (j : ℤ) : 0 < E j := (lt_min ha hb).trans_le (sliceHeight_bounds ..).1
  have hpairBox (j : ℤ) : returnRectangle α γ 0 (E j) ⊆
      returnRectangle α γ 0 (E j + E (j + 1)) :=
    fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans (le_add_of_nonneg_right (hE (j + 1)).le)⟩
  have hbase (j : ℤ) (x : ℝ) : Z j x 0 = (x : ℂ) := by
    simp [Z, sliceInterpolation]
  have hval (j : ℤ) (x : ℝ) (hx : x ∈ Icc α γ) (v : ℝ) (hv : v ∈ Icc 0 (E j)) :
      ‖Z j x v - (⟨x, v⟩ : ℂ)‖ < e := by
    let z : ℂ := ⟨x, v⟩
    let w : ℂ := ⟨x, 0⟩
    have hz : z ∈ returnRectangle α γ 0 (E j) := ⟨hx, hv⟩
    have hw : w ∈ returnRectangle α γ 0 (E j) := ⟨hx, le_rfl, (hE j).le⟩
    have h := (hch j).2.2.2.1 z (hpairBox j hz) w (hpairBox j hw)
    change ‖(F j z - z) - (F j w - w)‖ ≤ d * ‖z - w‖ at h
    have hFz : F j z = Z j x v := ite_eq_left hv.2
    have hFw : F j w = w := (ite_eq_left (hE j).le).trans (hbase j x)
    rw [hFz, hFw, sub_self, sub_zero] at h
    have hnorm : ‖z - w‖ = v := by
      rw [show z = (⟨x, v⟩ : ℂ) by rfl, show w = (⟨x, 0⟩ : ℂ) by rfl,
        mkCoord_norm, abs_of_nonneg hv.1]
    rw [hnorm] at h
    exact (h.trans (mul_le_mul_of_nonneg_left
      (hv.2.trans (sliceHeight_bounds ..).2) hd.le)).trans_lt hdM
  have hZBox (j : ℤ) (x : ℝ) (hx : x ∈ Icc α γ) (v : ℝ) (hv : v ∈ Icc 0 (E j)) :
      Z j x v ∈ Box := by
    refine interior_subset (hKρ (Metric.mem_thickening_iff.mpr ⟨⟨x, v⟩,
      ⟨hx, by dsimp; linarith [hv.1, show R ≤ W from le_max_left ..], hv.2.trans ((sliceHeight_bounds ..).2.trans (le_max_right ..))⟩,
      ?_⟩))
    rw [dist_eq_norm_sub]
    exact (hval j x hx v hv).trans_le heρ
  have hzTime (j : ℤ) : ((u + annulusTime (p i) (q i) j : ℕ) : ℝ) ≤
      (C + 1) * (returnTime (p i) (q i) : ℝ) := by
    have hT := annulusTime_lt (Nat.add_pos_left hi.1 (q i)) j
    have hh : (annulusTime (p i) (q i) j : ℝ) ≤ returnTime (p i) (q i) := by exact_mod_cast hT.le
    push_cast
    linarith
  have hΞ (j : ℤ) : UnivalentOn N (Ξ j) := by
    simpa only [Ξ, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
      iterate_add_apply] using hN _ (hzTime j)
  have hΦ (u' : ℕ) (hu' : (u' : ℝ) ≤ C * returnTime (p i) (q i)) (j : ℤ)
      (x : ℝ) (hx : x ∈ Icc α γ) (v : ℝ) (hv : v ∈ Icc 0 (E j)) :
      (f^[u']) (Φ x (↑(B j + v))) =
        (f^[u']) (annulusIterateChart f (chart i) (p i) (q i) j (Z j x v)) := by
    obtain ⟨_, _, _, h⟩ := (hch j).2.2.2.2 u' hu'
    have hz : (⟨x, v⟩ : ℂ) ∈ returnRectangle α γ 0 (E j) := ⟨hx, hv⟩
    have hh := h _ (hpairBox j hz)
    change (f^[u']) (Φ x (↑(B j + v))) =
      (f^[u']) (annulusIterateChart f (chart i) (p i) (q i) j (F j ⟨x, v⟩)) at hh
    rwa [show F j ⟨x, v⟩ = Z j x v from ite_eq_left hv.2] at hh
  have hzero : (0 : ℝ) ≤ C * returnTime (p i) (q i) := by positivity
  have hΦ₀ (j : ℤ) (x : ℝ) (hx : x ∈ Icc α γ) (v : ℝ) (hv : v ∈ Icc 0 (E j)) :
      Φ x (↑(B j + v)) = annulusIterateChart f (chart i) (p i) (q i) j (Z j x v) := by
    simpa only [iterate_zero, id_eq] using hΦ 0 (by simpa using hzero) j x hx v hv
  have hcont : Continuous (annulusCylinderMap Ψ α γ) := by
    apply (hf.continuous.iterate u).comp
    apply (annulusGlue hi.1 hi.2 ha hb ?_ ?_).1
    · intro j
      let Zj := fun w : ℂ => Z j w.re w.im
      let coord := Complex.equivRealProdCLM.symm
      have hz : ContinuousOn Zj (returnRectangle α γ 0 (E j)) :=
        fun z hz => ((hch j).2.1 z hz).1.continuousAt.continuousWithinAt
      have h₀ : (annulusTime (p i) (q i) j : ℝ) ≤ (C + 1) * returnTime (p i) (q i) := by
        have := hzTime j
        push_cast at this
        linarith [show 0 ≤ (u : ℝ) by positivity]
      have hc := (hN _ h₀).1.2
      have hc' : ContinuousOn (annulusIterateChart f (chart i) (p i) (q i) j) N :=
        fun z hz => (hc z hz).continuousAt.continuousWithinAt
      exact (hc'.comp hz (fun z hz => hBN (hZBox j z.re hz.1 z.im hz.2))).comp
        coord.continuous.continuousOn (fun _ hz => hz)
    · intro j x hx
      change annulusIterateChart f (chart i) (p i) (q i) j (Z j x (E j)) =
        annulusIterateChart f (chart i) (p i) (q i) (j + 1) (Z (j + 1) x 0)
      rw [← hΦ₀ j x hx _ ⟨(hE j).le, le_rfl⟩,
        ← hΦ₀ (j + 1) x hx _ ⟨le_rfl, (hE (j + 1)).le⟩]
      congr 2
      have h := annulusBaseHeight_succ (p i) (q i) a b j
      change B (j + 1) - B j = E j at h
      linarith
  have hopen : IsOpenMap (fun w : Ioo α γ × AddCircle (returnHeight (p i) (q i) a b) =>
      Ψ w.1.val w.2) := by
    apply cylinder_open hi.1 hi.2 ha hb hd.le hd₁ Ψ
    intro j
    obtain ⟨U', hmap, hG, hP⟩ := (hch j).2.2.2.2 u hu
    exact ⟨F j, Ξ j, U', (hch j).2.2.2.1, hmap, hG, hP⟩
  have hPairInj (j : ℤ) : InjOn (fun z : ℂ => Ψ z.re (↑(B j + z.im)))
      (returnRectangle α γ 0 (E j + E (j + 1))) := by
    obtain ⟨N', hmap, hG, hh⟩ := (hch j).2.2.2.2 u hu
    intro z hz w hw heq
    have heq' : (Ξ j) (F j z) = (Ξ j) (F j w) := (hh z hz).symm.trans (heq.trans (hh w hw))
    exact closeToIdentity_injective hd₁ (hch j).2.2.2.1 hz hw (hG.2 (hmap hz) (hmap hw) heq')
  have h_injective : Injective (annulusCylinderMap Ψ α γ) := by
    apply cylinder_injective hi.1 hi.2 ha hb Ψ hPairInj
    intro j k x x' v w hx hx' hv hw heq
    have heq' : (Ξ j) (Z j x v) = (Ξ k) (Z k x' w) :=
      (hΦ u hu j x hx v hv).symm.trans (heq.trans (hΦ u hu k x' hx' w hw))
    have heq'' : (f^[u + annulusTime (p i) (q i) j]) (chart i (Z j x v)) =
        (f^[u + annulusTime (p i) (q i) k]) (chart i (Z k x' w)) := by
      simpa only [Ξ, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
        iterate_add_apply] using heq'
    obtain ⟨m, n, _, htime, hnorm⟩ := hover _ _ _ _ (hzTime j) (hzTime k)
      (hZBox j x hx v hv) (hZBox k x' hx' w hw) heq''
    have h₁ : |(Z j x v).im - v| < e :=
      (Complex.abs_im_le_norm (Z j x v - (⟨x, v⟩ : ℂ))).trans_lt (hval j x hx v hv)
    have h₂ : |(Z k x' w).im - w| < e :=
      (Complex.abs_im_le_norm (Z k x' w - (⟨x', w⟩ : ℂ))).trans_lt (hval k x' hx' w hw)
    refine ⟨m, n, ?_, (collision_vertical_error h₁ h₂ hnorm).trans hem⟩
    push_cast at htime
    linarith
  have hH := (height_cells hi.1 hi.2 ha hb).1
  let _ : Fact (0 < returnHeight (p i) (q i) a b) := ⟨hH⟩
  let _ : CompactSpace (Icc α γ) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hEmb := (hcont.isClosedEmbedding h_injective).isEmbedding
  have hregular : ∀ x ∈ Icc α γ, ∃ c : Specs.YeChenExp.JordanSides.RegularJordanLoop,
      ∀ t : ℝ, c.curve (t : Specs.YeChenExp.JordanSides.ParameterCircle) =
        Ψ x (↑(returnHeight (p i) (q i) a b * t)) := by
    apply cylinder_regular hi.1 hi.2 ha hb hd₁ Ψ hEmb
    intro j
    obtain ⟨N', hmap, hG, hh⟩ := (hch j).2.2.2.2 u hu
    exact ⟨(fun z => Z j z.re z.im), (fun z => T j (Z (j + 1) z.re (z.im - E j))),
      Ξ j, N', (hch j).1, (fun z hz => ⟨(hsmooth j).1 z hz, ((hch j).2.1 z hz).2⟩),
      (fun z hz => ⟨(hsmooth j).2 z hz, ((hch j).2.2.1 z hz).2⟩), hmap, hG, hh⟩
  have hKsub : returnRectangle s t (-R) R ⊆ Box := fun z hz =>
    interior_subset (hKBox ⟨⟨hs.le.trans hz.1.1, hz.1.2.trans (by linarith)⟩,
      (neg_le_neg (le_max_left ..)).trans hz.2.1, hz.2.2.trans ((le_max_left ..).trans (le_max_left ..))⟩)
  have hCoords := coordinates_on_rectangle hi.1 hi.2 ha hb hes hst het hR.le he hcont hopen
    (fun j z hz => ((hΞ j).1.2 z (hBN (hKsub hz))).continuousAt.continuousWithinAt)
    hbase (hΦ u hu) hval (by
      intro j k z hz x hx v hv heq
      have heq' : (f^[u + annulusTime (p i) (q i) j]) (chart i z) =
          (f^[u + annulusTime (p i) (q i) k]) (chart i (Z k x v)) := by
        simpa only [Ξ, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
          iterate_add_apply] using heq
      obtain ⟨m, n, _, ht, hnorm⟩ := hover _ _ _ _ (hzTime j) (hzTime k)
        (hKsub hz) (hZBox k x hx v hv) heq'
      refine ⟨m, n, ?_, hnorm⟩
      push_cast at ht
      linarith)
  refine ⟨hEmb, hopen, hregular, ?_, ?_⟩
  · intro j z hz
    obtain ⟨X, Y, hX, hXerr, hYerr, heq⟩ := hCoords j z hz
    exact ⟨X, Y, hX, hXerr.trans heε, hYerr.trans heε, heq⟩
  · intro j
    -- Start n slices below the reference seam and end n slices above it.
    let k₀ : ℤ := j - n
    let k := fun i : ℕ => k₀ + (i : ℤ)
    let grid := fun i : ℕ => B (k i) - B j
    let S := fun l : Fin (2 * n) => fun v : ℝ => Z (k l) x (v - grid l)
    let G := fun l : Fin (2 * n) => Ξ (k l)
    have hk₀ : k 0 = j - n := by simp [k, k₀]
    have hk₂ : k (2 * n) = j + n := by dsimp [k, k₀]; omega
    have hh₀ := baseHeight_step_bounds (p := p i) (q := q i) (a := a) (b := b) (j - n) n
    have hh₂ := baseHeight_step_bounds (p := p i) (q := q i) (a := a) (b := b) j n
    rw [show j - (n : ℤ) + n = j by omega] at hh₀
    have hleft : -(n : ℝ) * M ≤ grid 0 ∧ grid 0 ≤ -(n : ℝ) * m := by
      rw [show grid 0 = B (j - n) - B j by simp [grid, hk₀]]
      exact ⟨by linarith [hh₀.2], by linarith [hh₀.1]⟩
    have hright : (n : ℝ) * m ≤ grid (2 * n) ∧ grid (2 * n) ≤ (n : ℝ) * M := by
      simpa only [grid, hk₂] using hh₂
    have hmono : Monotone grid := by
      intro k₁ k₂ h
      have hh := baseHeight_strictMono (p := p i) (q := q i) ha hb
      have hc : (k₁ : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast h
      exact sub_le_sub_right (hh.monotone (add_le_add (le_refl k₀) hc)) _
    have hQU : Q ⊆ N := fun z hz => hBN (interior_subset (hKBox
      ⟨hz.1, hz.2.1, hz.2.2.trans (le_max_left ..)⟩))
    have hr₄ : r ≤ 1 / 4 := (min_le_left ..).trans (min_le_right ..)
    have hmar (v : ℝ) (hv : v ∈ Icc (grid 0) (grid (2 * n))) :
        Metric.closedBall (⟨x, v⟩ : ℂ) (r + 2 * e) ⊆ interior Q := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm_sub] at hz
      have hre : |z.re - x| ≤ r + 2 * e :=
        (Complex.abs_re_le_norm (z - (⟨x, v⟩ : ℂ))).trans hz
      have him : |z.im - v| ≤ r + 2 * e :=
        (Complex.abs_im_le_norm (z - (⟨x, v⟩ : ℂ))).trans hz
      have hro : r ≤ (x - α) / 4 := (min_le_right ..).trans (min_le_left ..)
      have hri : r ≤ (γ - x) / 4 := (min_le_right ..).trans (min_le_right ..)
      have hW : (n : ℝ) * M + 1 ≤ W := le_max_right ..
      refine interior_maximal (t := {w : ℂ | α < w.re ∧ w.re < γ ∧ -W < w.im ∧ w.im < W})
        (s := Q) ?_ ?_ ?_
      · exact fun _ h => ⟨⟨h.1.le, h.2.1.le⟩, h.2.2.1.le, h.2.2.2.le⟩
      · exact (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const)))
      · exact ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2],
          by linarith [(abs_le.mp him).1, hv.1, hleft.1],
          by linarith [(abs_le.mp him).2, hv.2, hright.2]⟩
    have hbnd (l : Fin (2 * n)) (v : ℝ) (hv : v ∈ Icc (grid l) (grid ((l : ℕ) + 1))) :
        v - grid l ∈ Icc 0 (E (k l)) := by
      have hh := annulusBaseHeight_succ (p i) (q i) a b (k l)
      change B (k l + 1) - B (k l) = E (k l) at hh
      have heq : k ((l : ℕ) + 1) = k l + 1 := by simp [k, add_assoc]
      exact ⟨sub_nonneg.mpr hv.1, by dsimp [grid] at hv ⊢; rw [heq] at hv; linarith [hv.2]⟩
    have hball (l : Fin (2 * n)) (v : ℝ) (hv : v ∈ Icc (grid l) (grid ((l : ℕ) + 1))) :
        Metric.ball (S l v) r ⊆ Box := by
      intro w hw
      have hv' := hbnd l v hv
      have hmark : (⟨x, v - grid l⟩ : ℂ) ∈ K := ⟨Ioo_subset_Icc_self hx,
        by dsimp; linarith [hv'.1, show R ≤ W from le_max_left ..],
        hv'.2.trans ((sliceHeight_bounds ..).2.trans (le_max_right ..))⟩
      apply interior_subset (hKρ (Metric.mem_thickening_iff.mpr ⟨_, hmark, ?_⟩))
      rw [Metric.mem_ball, dist_eq_norm_sub] at hw
      rw [dist_eq_norm_sub]
      have hh := hval (k l) x (Ioo_subset_Icc_self hx) _ hv'
      change ‖S l v - (⟨x, v - grid l⟩ : ℂ)‖ < e at hh
      have hrr : r ≤ ρ / 4 := (min_le_left ..).trans (min_le_left ..)
      exact (norm_sub_le_norm_sub_add_norm_sub w (S l v) _).trans_lt
        (by linarith)
    have hdδ : d ≤ δ := by
      have hd' : d * (M + 1) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
      have he' : e ≤ r * δ / 2 := (min_le_right ..).trans (min_le_left ..)
      nlinarith [mul_nonneg hd.le hM.le, mul_le_mul_of_nonneg_right hr₄ hδ.le]
    have hslope : 3 * δ / (1 - 3 * δ) ≤ ε := (div_le_iff₀ (by linarith)).mpr (by
      nlinarith [mul_nonneg hε.le (show 0 ≤ 1 / 12 - δ by linarith)])
    apply graph_of_chart_lift (n := 2 * n) (d := grid) (S := S) (G := G)
      (B := B j) (Q := Q) (U := N) (e := e) (r := r) (δ := δ)
      (by omega) hmono (Ioo_subset_Icc_self hx)
      (by linarith [hleft.2]) (by linarith [hright.1]) heε hr (by linarith)
      heδ (by linarith) hslope hEmb (hΞ j) (rectangle_compact ..) hQU
      (hKsub.trans hBN) (fun _ hz => hz.2) ?_ hmar ?_ (fun l => (hΞ (k l)).1) ?_ ?_
    · intro z hz
      obtain ⟨X, Y, hX, _, hY, heq⟩ := hCoords j z hz
      exact ⟨X, Y, Ioo_subset_Icc_self hX, hY, heq⟩
    · refine ⟨0, ⟨by linarith [hleft.2], by linarith [hright.1]⟩, (x : ℂ), ?_, ?_⟩
      · exact ⟨by simpa using Ioo_subset_Icc_self hx,
          by simp only [Complex.ofReal_im]; constructor <;>
            linarith [show R ≤ W from le_max_left ..]⟩
      · exact ((hΦ u hu j x (Ioo_subset_Icc_self hx) 0 ⟨le_rfl, (hE j).le⟩).trans
          (congrArg (Ξ j) (hbase j x))).symm
    · intro l v hv
      let vl := v - grid l
      have hv' := hbnd l v hv
      have hswap : B (k l) + vl = B j + v := by dsimp [vl, grid]; ring
      have heq := hΦ u hu (k l) x (Ioo_subset_Icc_self hx) vl hv'
      rw [hswap] at heq
      let w₀ : ℂ := ⟨x, vl⟩
      let A := fun w : ℂ => Z (k l) w.re w.im
      let line := fun v : ℝ => (⟨x, v - grid l⟩ : ℂ)
      have hline : HasDerivAt line Complex.I v := by
        have hh := ((Complex.ofRealCLM.hasDerivAt (x := v)).sub_const (grid l : ℂ)).mul_const Complex.I
        convert hh.const_add (x : ℂ) using 1
        · ext t : 1
          apply Complex.ext <;> simp [line, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.sub_re, Complex.sub_im]
        · simp
      have ha' : AnalyticAt ℝ (S l) v := by
        have hh : AnalyticAt ℝ (fun v : ℝ => v - grid l) v := analyticAt_id.sub analyticAt_const
        let L : ℝ →L[ℝ] ℂ :=
          (ContinuousLinearMap.id ℝ ℝ).smulRight ((E (k l))⁻¹ • (T (k l) x - (x : ℂ)))
        have hL := (L.analyticAt (v - grid l)).comp (f := fun w : ℝ => w - grid l) hh
        convert (analyticAt_const (v := (x : ℂ))).add hL using 1
        ext t : 1
        rw [show S l t = Z (k l) x (t - grid l) from rfl]
        simp [Z, sliceInterpolation, L, E, T, div_eq_mul_inv, mul_assoc]
      have hAd := (hch (k l)).2.1 w₀ ⟨Ioo_subset_Icc_self hx, hv'⟩
      change DifferentiableAt ℝ A w₀ ∧ ‖fderiv ℝ A w₀ - ContinuousLinearMap.id ℝ ℂ‖ < d at hAd
      have hAD : HasFDerivAt A (fderiv ℝ A w₀) (line v) := hAd.1.hasFDerivAt
      have hder : deriv (S l) v = (fderiv ℝ A w₀) Complex.I :=
        (hAD.comp_hasDerivAt v hline).deriv
      have hdS : ‖deriv (S l) v - Complex.I‖ < δ := by
        rw [hder]
        change ‖(fderiv ℝ A w₀ - ContinuousLinearMap.id ℝ ℂ) Complex.I‖ < δ
        exact ((ContinuousLinearMap.le_opNorm ..).trans_lt
          (by rw [Complex.norm_I, mul_one]; exact hAd.2)).trans_le hdδ
      have hSpos := hval (k l) x (Ioo_subset_Icc_self hx) vl hv'
      have hsplit : S l v + ((grid l : ℝ) : ℂ) * Complex.I - (⟨x, v⟩ : ℂ) =
          Z (k l) x vl - (⟨x, vl⟩ : ℂ) := by
        change Z (k l) x vl + _ - _ = _
        apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, vl] <;> ring
      exact ⟨heq, ha', hdS, by rw [hsplit]; exact hSpos, (hball l v hv).trans hBN⟩
    · intro l v hv w hw z hz heq
      have hzBox : z ∈ Box := interior_subset (hKBox
        ⟨hz.1, hz.2.1, hz.2.2.trans (le_max_left ..)⟩)
      have heq' : (f^[u + annulusTime (p i) (q i) j]) (chart i z) =
          (f^[u + annulusTime (p i) (q i) (k l)]) (chart i w) := by
        simpa only [G, Ξ, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
          iterate_add_apply] using heq
      obtain ⟨m', l', hb', ht, hd'⟩ := hover _ _ _ _ (hzTime j) (hzTime (k l))
        hzBox (hball l v hv hw) heq'
      have hdist : (k l - j).natAbs ≤ n := by
        have hl := l.isLt
        dsimp [k, k₀]
        omega
      have ht' : (annulusTime (p i) (q i) (k l) : ℤ) - (annulusTime (p i) (q i) j : ℤ) =
          m' * (p i : ℤ) + l' * (q i : ℤ) := by push_cast at ht; linarith
      have hlarge' : n + D < returnSliceCount (p i) (q i) := Nat.lt_of_succ_le hlarge
      have hheight := annulusCollisionHeight_unwrapped (a := a) (b := b) hi.1 hi.2 hlarge' hdist hb' ht'
      change (m' : ℝ) * a - (l' : ℝ) * b = grid l at hheight
      rw [hheight, sub_sub] at hd'
      exact hd'.le


open private period_positive section_family cylinderNesting section_image from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

/-- Lemma 4.3(ii). Uniform coordinate estimates and a piecewise smooth section
graph in each test rectangle, with the inward side given by a positive margin. -/
theorem annulusCoverage : Specs.YeChenExp.CCoverage.annulusCoverage_type := by
  intro ι l f I chart p q a b α γ hData hInterval
  have hIo := hData.2.2.1
  have hIord := hData.2.2.2.2.1
  have ha := hData.2.2.2.2.2.1
  have hb := hData.2.2.2.2.2.2.1
  have hpos := hData.2.2.2.2.2.2.2.1
  obtain ⟨L, L', _, hLn, hLI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hIo.mem_nhds (hInterval.2 ⟨le_rfl, hInterval.1⟩))
  obtain ⟨G', G, _, hGn, hGI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hIo.mem_nhds (hInterval.2 ⟨hInterval.1, le_rfl⟩))
  have hL : α ∈ Ioo L L' := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hLn
  have hG : γ ∈ Ioo G' G := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hGn
  have hLG := hL.1.le.trans (hInterval.1.trans hG.2.le)
  have hWide : IsAnnulusInterval I L G :=
    ⟨hLG, hIord.out (hLI ⟨le_rfl, hL.1.le.trans hL.2.le⟩)
      (hGI ⟨hG.1.le.trans hG.2.le, le_rfl⟩)⟩
  have hSub : Icc α γ ⊆ Ioo L G :=
    fun _ hz => ⟨hL.1.trans_le hz.1, hz.2.trans_lt hG.2⟩
  obtain ⟨U, V, hGeo⟩ := annulusCoordinatesOnRectangle hData hWide
  let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let D := fun i => annulusInnerDisk (Φ i)
  let Good := fun i σ => IsAnnulusInwardSign α γ (D i) σ
  have hsigns : ∀ᶠ i in l.toFilter, Good i 1 ∨ Good i (-1) := by
    filter_upwards [hpos, hGeo α ⟨hL.1, hInterval.1.trans_lt hG.2⟩ 1 zero_lt_one α α hL.1 le_rfl
      (hInterval.1.trans_lt hG.2) 1 zero_lt_one 1 zero_lt_one] with i hi hgeo
    have hH := period_positive hi.1 hi.2 ha hb
    let _ : Fact (0 < returnHeight (p i) (q i) a b) := ⟨hH⟩
    obtain ⟨he, ho, hreg, _⟩ := hgeo 0 (by simp only [Nat.cast_zero, one_mul]; exact Nat.cast_nonneg _)
    simp only [iterate_zero, id_eq] at he ho hreg
    obtain ⟨_, _, _, htrace, hside⟩ := section_family (Φ := Φ i) hH hLG hreg
    rcases cylinderNesting he ho htrace hside with h | h
    · refine Or.inl ⟨Or.inl rfl, fun x hx y hy hxy => h (hSub hx) (hSub hy) ?_⟩
      linarith
    · refine Or.inr ⟨Or.inr rfl, fun x hx y hy hxy => h (hSub hy) (hSub hx) ?_⟩
      linarith
  obtain ⟨σ, hσ, hOrder⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ i in l.toFilter, Good i σ := by
    rcases l.eventually_or.mp hsigns with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  refine ⟨U, V, σ, hσ, ?_⟩
  intro x hx C hC s t hs hst ht R hR ε hε
  let d := min ε (min (s - α) (γ - t))
  have hd : 0 < d := lt_min hε (lt_min (by linarith) (by linarith))
  have hde : d ≤ ε := min_le_left ..
  have hds : d ≤ s - α := (min_le_right ..).trans (min_le_left ..)
  have hdt : d ≤ γ - t := (min_le_right ..).trans (min_le_right ..)
  filter_upwards [hpos, hOrder, hGeo x ⟨hL.1.trans hx.1, hx.2.trans hG.2⟩ C hC s t (hL.1.trans hs) hst (ht.trans hG.2) R hR d hd]
    with i hi hD hgeo
  intro u hu j
  have hH := period_positive hi.1 hi.2 ha hb
  let H := returnHeight (p i) (q i) a b
  let Ψ := fun x y => (f^[u]) (Φ i x y)
  let A := annulusInnerDisk Ψ
  let Ξ := fun z => (f^[u]) (annulusIterateChart f (chart i) (p i) (q i) j z)
  have hzero : (0 : ℝ) ≤ C * returnTime (p i) (q i) := by positivity
  obtain ⟨_, _, hOriginal, _⟩ := hgeo 0 (by simpa using hzero)
  simp only [iterate_zero, id_eq] at hOriginal
  obtain ⟨hEmb, _, hRegular, hCoord, hGraph⟩ := hgeo u hu
  have hImage (x : ℝ) (hx : x ∈ Icc α γ) :
      BijOn (f^[u]) (closure (D i x)) (closure (A x)) ∧ (f^[u]) '' D i x = A x := by
    obtain ⟨c, hc⟩ := hOriginal x (Ioo_subset_Icc_self (hSub hx))
    obtain ⟨c', hc'⟩ := hRegular x (Ioo_subset_Icc_self (hSub hx))
    exact section_image hH (hData.1.iterate u) hc hc'
  have hA : IsAnnulusInwardSign α γ A σ := by
    refine ⟨hσ, ?_⟩
    intro x hx y hy hxy z hz
    obtain ⟨w, hw, rfl⟩ := (hImage y hy).1.surjOn hz
    rw [← (hImage x hx).2]
    exact ⟨w, hD.2 x hx y hy hxy hw, rfl⟩
  let inc : Icc α γ × AddCircle H → Icc L G × AddCircle H :=
    fun w => (⟨w.1.val, Ioo_subset_Icc_self (hSub w.1.property)⟩, w.2)
  have hinc : Topology.IsEmbedding inc := by
    have hv : Topology.IsEmbedding (fun x : Icc α γ =>
        (⟨x.val, Ioo_subset_Icc_self (hSub x.property)⟩ : Icc L G)) :=
      (IsEmbedding.of_comp_iff (g := ((↑) : Icc L G → ℝ))
        IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal
    exact hv.prodMap Topology.IsEmbedding.id
  have coords (z : ℂ) (hz : z ∈ returnRectangle s t (-R) R) :
      ∃ X Y : ℝ, X ∈ Ioo α γ ∧ |X - z.re| < ε ∧ |Y - z.im| < ε ∧
        Ψ X (↑(annulusBaseHeight (p i) (q i) a b j + Y)) = Ξ z := by
    obtain ⟨X, Y, _, hX, hY, heq⟩ := hCoord j z hz
    have hlo := hz.1.1
    have hhi := hz.1.2
    exact ⟨X, Y, ⟨by linarith [(abs_lt.mp hX).1], by linarith [(abs_lt.mp hX).2]⟩,
      hX.trans_le hde, hY.trans_le hde, heq⟩
  obtain ⟨g, hgc, hg, ⟨n, lo, hi, br, hcov, hbr⟩, heq⟩ := hGraph j
  refine ⟨hEmb.comp hinc, hD, hA, coords, ⟨g, hgc, ?_,
    ⟨n, lo, hi, br, hcov, ?_⟩, heq⟩, ?_⟩
  · exact fun y hy => ⟨(hg y hy).1.trans_le hde, (hg y hy).2⟩
  · exact fun k => ⟨(hbr k).1, (hbr k).2.1,
      fun y hy => ⟨((hbr k).2.2 y hy).1, ((hbr k).2.2 y hy).2.trans_le hde⟩⟩
  intro z hz hmargin
  obtain ⟨X, Y, hX, hXe, _, heq⟩ := coords z hz
  have hσX : 0 < σ * (X - x) := by
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_mul] at hmargin ⊢
    · linarith [(abs_lt.mp hXe).1]
    · linarith [(abs_lt.mp hXe).2]
  change Ξ z ∈ (f^[u]) '' D i x
  rw [(hImage x (Ioo_subset_Icc_self hx)).2, ← heq]
  exact inward_of_coordinates hH (hRegular X (Ioo_subset_Icc_self (hSub (Ioo_subset_Icc_self hX))))
    hA (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hX) hσX

end YeChenExp
