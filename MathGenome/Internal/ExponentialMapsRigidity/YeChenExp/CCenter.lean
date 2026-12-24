import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCenter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
noncomputable section

open Filter Function Set Topology
open scoped unitInterval

namespace YeChenExp

open Specs.YeChenExp.CReturnDef Specs.YeChenExp.CAnnulusDef
  Specs.YeChenExp.CAnnulus Specs.YeChenExp.CNesting
  Specs.YeChenExp.CCenter Specs.YeChenExp.Jordan Specs.YeChenExp.JordanSides
  Specs.YeChenExp.Winding

open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private spherical_complement_connected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
open private height_cells sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private circle_closed from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Jordan
open private winding_translate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Winding

private theorem cylinder_inj {H α γ : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (h : IsEmbedding (annulusCylinderMap Φ α γ)) {x X : ℝ}
    (hx : x ∈ Icc α γ) (hX : X ∈ Icc α γ) {y Y : AddCircle H}
    (heq : Φ x y = Φ X Y) : x = X ∧ y = Y := by
  have he := h.injective (show annulusCylinderMap Φ α γ (⟨x, hx⟩, y) =
      annulusCylinderMap Φ α γ (⟨X, hX⟩, Y) from heq)
  exact ⟨congrArg (fun z : Icc α γ × AddCircle H => z.1.val) he, congrArg Prod.snd he⟩

private theorem coe_addCircle_inj {H l r : ℝ} [Fact (0 < H)]
    (hlen : r < l + H) : InjOn ((↑) : ℝ → AddCircle H) (Icc l r) := by
  intro x hx y hy he
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      ⟨hx.1, hx.2.trans_lt hlen⟩ ⟨hy.1, hy.2.trans_lt hlen⟩).mp he

/-- A chart whose parameter graph is close to vertical parametrizes each
section point with height in the interior of the chart's vertical range. -/
private theorem section_in_chart {H α γ sign x s t R e B : ℝ} [Fact (0 < H)]
    {Φ : ℝ → AddCircle H → ℂ} {Ξ : ℂ → ℂ}
    (hemb : IsEmbedding (annulusCylinderMap Φ α γ))
    (hx : x ∈ Icc α γ) (hs : s < x - e) (ht : x + e < t)
    (hR : 0 < R) (hH : 2 * (R + e) < H)
    (hΞ : ContinuousOn Ξ (returnRectangle s t (-R) R))
    (hcover : AnnulusChartOn Φ id Ξ B α γ sign x s t R e)
    {v : ℝ} (hv : v ∈ Icc (-R + e) (R - e)) :
    ∃ z ∈ returnRectangle s t (-R) R, |z.re - x| < e ∧ |z.im - v| < e ∧
      Ξ z = Φ x (↑(B + v) : AddCircle H) := by
  obtain ⟨hcoords, ⟨g, hg, hgraph, _, _⟩, _⟩ := hcover
  let Z : ℝ → ℂ := fun w => ⟨g w, w⟩
  have hZ (w : ℝ) (hw : w ∈ Icc (-R) R) : Z w ∈ returnRectangle s t (-R) R := by
    have hb := abs_lt.mp (hgraph w hw).1
    exact ⟨⟨by change s ≤ g w; linarith, by change g w ≤ t; linarith⟩, hw⟩
  let K := Icc (-(R + e)) (R + e)
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let Q : K → ℂ := fun W => Φ x (↑(B + W.val))
  have hQarg : Continuous (fun W : K =>
      ((⟨x, hx⟩, (↑(B + W.val) : AddCircle H)) : Icc α γ × AddCircle H)) :=
    continuous_const.prodMk ((AddCircle.continuous_mk' _).comp
      (continuous_const.add continuous_subtype_val))
  have hQc : Continuous Q := hemb.continuous.comp hQarg
  have hQi : Injective Q := by
    intro u w h
    have hcircle := (cylinder_inj hemb hx hx h).2
    have hcoe : (↑(u.val) : AddCircle H) = ↑(w.val) := by
      simpa only [AddCircle.coe_add, add_right_inj] using hcircle
    exact Subtype.ext (coe_addCircle_inj (by dsimp [K] at *; linarith)
      u.property w.property hcoe)
  have hex (w : Icc (-R) R) : ∃ W : K, |W.val - w.val| < e ∧ Q W = Ξ (Z w) := by
    obtain ⟨X, Y, hX, _, hY, hEq⟩ := hcoords (Z w) (hZ w w.property)
    obtain ⟨y, hy⟩ := (hgraph w w.property).2
    have hsim : Φ X (↑(B + Y)) = Φ x y := hEq.trans hy.symm
    have h := (cylinder_inj hemb (Ioo_subset_Icc_self hX) hx hsim).1
    have hb := abs_lt.mp hY
    refine ⟨⟨Y, ?_⟩, hY, ?_⟩
    · have hw := w.property
      change -R ≤ w.val ∧ w.val ≤ R at hw
      exact ⟨by change -(R + e) ≤ Y; linarith [hw.1, hb.1],
        by change Y ≤ R + e; linarith [hw.2, hb.2]⟩
    · simpa only [Q, h, id_eq] using hEq
  choose W hW hQ using hex
  have hZc : Continuous (fun w : Icc (-R) R => Z w) := by
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.mp hg).prodMk continuous_subtype_val)
  have hWc : Continuous W := (hQc.isClosedEmbedding hQi).isEmbedding.continuous_iff.mpr <| by
    change Continuous (fun w : Icc (-R) R => Q (W w))
    simp only [hQ]
    exact hΞ.comp_continuous hZc (fun w => hZ w w.property)
  let u : ℝ → ℝ := fun w => if hw : w ∈ Icc (-R) R then (W ⟨w, hw⟩).val else 0
  have hu : ContinuousOn u (Icc (-R) R) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun w : Icc (-R) R => u w.val)
    convert continuous_subtype_val.comp hWc using 1
    funext w
    simp only [u, w.property, dite_true]
    rfl
  have huerr (w : ℝ) (hw : w ∈ Icc (-R) R) : |u w - w| < e := by
    simpa only [u, hw, dite_true] using hW ⟨w, hw⟩
  have hends := hv
  change -R + e ≤ v ∧ v ≤ R - e at hends
  obtain ⟨w, hw, hwv⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hu
    (show v ∈ Icc (u (-R)) (u R) from ⟨
      by linarith [(abs_lt.mp (huerr (-R) ⟨le_rfl, by linarith⟩)).2, hends.1],
      by linarith [(abs_lt.mp (huerr R ⟨by linarith, le_rfl⟩)).1, hends.2]⟩)
  refine ⟨Z w, hZ w hw, (hgraph w hw).1, ?_, ?_⟩
  · rw [abs_sub_comm, ← hwv]
    exact huerr w hw
  · rw [← hQ ⟨w, hw⟩]
    have hval : (W ⟨w, hw⟩).val = v := by simpa only [u, hw, dite_true] using hwv
    simp only [Q, hval]

/-- The positive displacement in a compact interval shorter than one period
and the new horizontal coordinate are continuous functions of the mark. -/
private theorem continuous_displacement {H α γ x l r : ℝ} [Fact (0 < H)]
    {Φ : ℝ → AddCircle H → ℂ} {F : ℂ → ℂ}
    (hemb : IsEmbedding (annulusCylinderMap Φ α γ)) (hx : x ∈ Icc α γ)
    (hF : Continuous F) (hlen : r < l + H)
    (hmove : ∀ y : AddCircle H, ∃ X ∈ Icc α γ, ∃ d ∈ Icc l r,
      Φ X (y + (↑d : AddCircle H)) = F (Φ x y)) :
    ∃ X d : AddCircle H → ℝ, Continuous X ∧ Continuous d ∧
      (∀ y, X y ∈ Icc α γ) ∧ (∀ y, d y ∈ Icc l r) ∧
      ∀ y, Φ (X y) (y + (↑(d y) : AddCircle H)) = F (Φ x y) := by
  let K := Icc α γ
  let J := Icc l r
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let P : AddCircle H × (K × J) → AddCircle H × ℂ :=
    fun z => (z.1, Φ z.2.1.val (z.1 + ↑z.2.2.val))
  have hPc : Continuous P := continuous_fst.prodMk <| hemb.continuous.comp <|
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.add ((AddCircle.continuous_mk' _).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  have hPi : Injective P := by
    rintro ⟨y, X, d⟩ ⟨w, Y, u⟩ h
    have hw := congrArg Prod.fst h
    change y = w at hw
    subst w
    have he := cylinder_inj hemb X.property Y.property (congrArg Prod.snd h)
    have hd := coe_addCircle_inj hlen d.property u.property (add_left_cancel he.2)
    exact Prod.ext rfl (Prod.ext (Subtype.ext he.1) (Subtype.ext hd))
  choose X hX d hd he using hmove
  let G : AddCircle H → AddCircle H × (K × J) := fun y => (y, ⟨X y, hX y⟩, ⟨d y, hd y⟩)
  have hGc : Continuous G := (hPc.isClosedEmbedding hPi).isEmbedding.continuous_iff.mpr <| by
    have hh : P ∘ G = fun y => (y, F (Φ x y)) := funext fun y => Prod.ext rfl (he y)
    rw [hh]
    exact continuous_id.prodMk (hF.comp
      (hemb.continuous.comp (continuous_const.prodMk continuous_id :
        Continuous (fun t : AddCircle H => ((⟨x, hx⟩, t) : Icc α γ × AddCircle H)))))
  exact ⟨X, d, continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp hGc)),
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp hGc)), hX, hd, he⟩

private theorem unique_fixed_of_displacement {H α γ x x' l r : ℝ} [Fact (0 < H)]
    {Φ : ℝ → AddCircle H → ℂ} {F : ℂ → ℂ}
    (hemb : IsEmbedding (annulusCylinderMap Φ α γ))
    (hF : Differentiable ℂ F) (hx : x ∈ Icc α γ) (hx' : x' ∈ Icc α γ) (hne : x' ≠ x)
    (hc : ∃ c : RegularJordanLoop, ∀ t : ℝ,
      c.curve (t : ParameterCircle) = Φ x (↑(H * t)))
    (hD : ∀ y, Φ x' y ∈ annulusInnerDisk Φ x)
    (hl : 0 < l) (hr : r < H)
    (hmove : ∀ y : AddCircle H, ∃ X ∈ Icc α γ, ∃ d ∈ Icc l r,
      Φ X (y + (↑d : AddCircle H)) = F (Φ x y)) :
    ∃ c ∈ annulusInnerDisk Φ x, F c = c ∧
      analyticOrderNatAt (fun z => F z - z) c = 1 ∧
      ∀ z ∈ annulusInnerDisk Φ x, F z = z → z = c := by
  let D := annulusInnerDisk Φ x
  obtain ⟨c, hparam⟩ := hc
  obtain ⟨htrace, E, hsides⟩ := section_sides (show 0 < H from Fact.out) hparam
  obtain ⟨X, d, hXc, hdc, hX, hd, he⟩ :=
    continuous_displacement hemb hx hF.continuous (by linarith) hmove
  let y : I → AddCircle H := fun t => ↑(H * t.val)
  have hy : Continuous y := (AddCircle.continuous_mk' _).comp (continuous_const.mul continuous_subtype_val)
  have hγ (t : I) : c.traversal t = Φ x (y t) := hparam t.val
  have hclosed : c.traversal 1 = c.traversal 0 := circle_closed c.curve
  have hyclosed : y 1 = y 0 :=
    (cylinder_inj hemb hx hx ((hγ 1).symm.trans (hclosed.trans (hγ 0)))).2
  have hneq : ∀ y : AddCircle H, F (Φ x y) ≠ Φ x y := by
    intro t hh
    have hf := (cylinder_inj hemb (hX t) hx ((he t).trans hh)).2
    have hzero : (↑(d t) : AddCircle H) = ↑(0 : ℝ) := by
      apply add_left_cancel (a := t)
      simpa using hf
    have hh' := coe_addCircle_inj (l := 0) (r := r) (by simpa using hr)
      ⟨hl.le.trans (hd t).1, (hd t).2⟩
      ⟨le_rfl, hl.le.trans ((hd t).1.trans (hd t).2)⟩ hzero
    linarith [(hd t).1]
  let G : ℂ → ℂ := fun z => F z - z
  have hG : Differentiable ℂ G := hF.sub differentiable_id
  have hGn : ∀ z ∈ c.trace, G z ≠ 0 := by
    rw [htrace]
    rintro z ⟨t, rfl⟩
    exact sub_ne_zero.mpr (hneq t)
  obtain ⟨k, hk, hkD, n, hn, hcount⟩ := jordanArgumentPrinciple c D E univ G 0 hsides
    (subset_univ _) ⟨isOpen_univ, fun z _ => hG z⟩ hGn
  let δ : ComplexCurve := ⟨fun t => Φ x' (y t),
    hemb.continuous.comp (continuous_const.prodMk hy :
      Continuous (fun t : I => ((⟨x', hx'⟩, y t) : Icc α γ × AddCircle H)))⟩
  let A : ComplexCurve := imageTraversal c.traversal G hG.continuous.continuousOn
  let A' : ComplexCurve := δ - c.traversal
  let horiz : I × I → ℝ := fun z => (1 - z.2.val) * X (y z.1) + z.2.val * x'
  have hhoriz (z : I × I) : horiz z ∈ Icc α γ := by
    exact convex_Icc α γ (hX (y z.1)) hx' (sub_nonneg.mpr z.2.2.2) z.2.2.1 (by ring)
  let angle : I × I → ℝ := fun z => (1 - z.2.val) * d (y z.1)
  let hom : C(I × I, ℂ) :=
    ⟨fun z => Φ (horiz z) (y z.1 + ↑(angle z)) - c.traversal z.1, by
      have hcyl : Continuous (fun z : I × I =>
          ((⟨horiz z, hhoriz z⟩, y z.1 + (↑(angle z) : AddCircle H)) : Icc α γ × AddCircle H)) := by
        refine (Continuous.subtype_mk ?_ hhoriz).prodMk
          ((hy.comp continuous_fst).add ((AddCircle.continuous_mk' _).comp ?_))
        · dsimp [horiz]
          fun_prop
        · dsimp [angle]
          fun_prop
      exact (hemb.continuous.comp hcyl).sub (c.traversal.continuous.comp continuous_fst)⟩
  have hhom : winding A 0 = winding A' 0 := by
    apply winding_homotopy A A' 0 hom
    · intro z hh
      have hh' := sub_eq_zero.mp hh
      rw [hγ] at hh'
      have hh'' := cylinder_inj hemb (hhoriz z) hx hh'
      by_cases hz : z.2.val = 1
      · apply hne
        simpa [horiz, hz] using hh''.1
      · have hfactor : 0 < 1 - z.2.val :=
          sub_pos.mpr (lt_of_le_of_ne z.2.2.2 hz)
        have hdpos := hl.trans_le (hd (y z.1)).1
        have hapos : 0 < angle z := mul_pos hfactor hdpos
        have halim : angle z ≤ r := by
          dsimp [angle]
          calc
            _ ≤ 1 * d (y z.1) := mul_le_mul_of_nonneg_right (by linarith [z.2.2.1]) hdpos.le
            _ ≤ r := by simpa using (hd (y z.1)).2
        have hzcoe : (↑(angle z) : AddCircle H) = ↑(0 : ℝ) := by
          apply add_left_cancel (a := y z.1)
          simpa using hh''.2
        have ha0 := coe_addCircle_inj (l := 0) (r := r) (by simpa using hr)
          ⟨hapos.le, halim⟩ ⟨le_rfl, hapos.le.trans halim⟩ hzcoe
        exact hapos.ne' ha0
    · intro s
      change Φ (horiz (1, s)) (y 1 + ↑(angle (1, s))) - c.traversal 1 =
        Φ (horiz (0, s)) (y 0 + ↑(angle (0, s))) - c.traversal 0
      simp only [horiz, angle, hyclosed, hclosed]
    · intro t
      change Φ (horiz (t, 0)) (y t + ↑(angle (t, 0))) - c.traversal t =
        F (c.traversal t) - c.traversal t
      rw [hγ]
      simpa [horiz, angle] using congrArg (fun z => z - Φ x (y t)) (he (y t))
    · intro t
      change Φ (horiz (t, 1)) (y t + ↑(angle (t, 1))) - c.traversal t =
        Φ x' (y t) - c.traversal t
      simp [horiz, angle]
  have hsc : IsSimplyConnected D :=
    (simplyConnected_iff_sphericalComplement_connected D
      ⟨hsides.connected_inside.nonempty, hsides.open_inside,
        hsides.connected_inside.isPreconnected⟩).mpr (spherical_complement_connected hsides)
  let loop : Path (δ 0) (δ 0) :=
    { toContinuousMap := δ
      source' := rfl
      target' := by change Φ x' (y 1) = Φ x' (y 0); rw [hyclosed] }
  obtain ⟨P, hP⟩ :=
    (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hsc).2 _ loop (fun t => hD (y t))
  let Af : ComplexCurve := ContinuousMap.const I (δ 0) - c.traversal
  let Hf : C(I × I, ℂ) :=
    ⟨fun z => P (z.2, z.1) - c.traversal z.1,
      (P.continuous.comp (continuous_snd.prodMk continuous_fst)).sub
        (c.traversal.continuous.comp continuous_fst)⟩
  have hdisj : ∀ t, c.traversal t ∉ D := by
    intro t hh
    have hcnot : c.traversal t ∈ c.traceᶜ := hsides.union_eq ▸ Or.inl hh
    exact hcnot (by rw [htrace, hγ]; exact mem_range_self _)
  have hwf : winding A' 0 = winding Af 0 := by
    apply winding_homotopy A' Af 0 Hf
    · rintro ⟨t, s⟩ h
      exact hdisj t ((sub_eq_zero.mp h) ▸ hP (s, t))
    · intro s
      change P (s, 1) - c.traversal 1 = P (s, 0) - c.traversal 0
      rw [P.target, P.source, hclosed]
    · intro t
      change P (0, t) - c.traversal t = δ t - c.traversal t
      rw [P.apply_zero]
    · intro t
      change P (1, t) - c.traversal t = δ 0 - c.traversal t
      rw [P.apply_one]
      rfl
  have hwAf : winding Af 0 = winding c.traversal (δ 0) := by
    let w := δ 0
    let Hneg : C(I × I, ℂ) :=
      ⟨fun z => Complex.exp ((Real.pi : ℂ) * Complex.I * (z.2.val : ℂ)) *
          (c.traversal z.1 - w), by fun_prop⟩
    calc
      winding Af 0 = winding (c.traversal - ContinuousMap.const I w) 0 := by
        symm
        apply winding_homotopy _ _ 0 Hneg
        · intro ⟨t, s⟩
          exact mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr
            (fun hh => hdisj t (hh ▸ hD (y 0))))
        · intro s
          change _ * (c.traversal 1 - w) = _ * (c.traversal 0 - w)
          rw [hclosed]
        · intro t
          simp [Hneg]
        · intro t
          simp [Hneg, Complex.exp_pi_mul_I, Af, w]
      _ = winding c.traversal w :=
        winding_translate c.traversal w hclosed (fun t h => hdisj t (h ▸ hD (y 0)))
  have hmul : k * (n : ℤ) = k := by
    rw [← hcount hG.continuous.continuousOn]
    exact hhom.trans (hwf.trans (hwAf.trans (hkD _ (hD (y 0)))))
  have hn1 : n = 1 := by rcases hk with rfl | rfl <;> simp_all
  obtain ⟨c₀, hc₀, hfix, hord, huniq⟩ := preimageCount_one (hn1 ▸ hn)
  refine ⟨c₀, hc₀, sub_eq_zero.mp hfix, ?_, fun z hz heq => huniq z hz (sub_eq_zero.mpr heq)⟩
  simpa only [sub_zero, G] using hord

private theorem eventually_return_displacement
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {J : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ sign x : ℝ}
    {Φ : (i : ι) → ℝ → AddCircle (returnHeight (p i) (q i) a b) → ℂ}
    (hData : ReturnData l f J chart p q a b)
    (hinterval : IsAnnulusInterval J α γ) (hx : x ∈ Ioo α γ)
    (hemb : ∀ᶠ i in l.toFilter, IsEmbedding (annulusCylinderMap (Φ i) α γ))
    (hcover : ∀ s t, α < s → s ≤ t → t < γ → ∀ R > (0 : ℝ), ∀ e > (0 : ℝ),
      ∀ᶠ i in l.toFilter, ∀ j : ℤ, AnnulusChartOn (Φ i) id
        (annulusIterateChart f (chart i) (p i) (q i) j)
        (annulusBaseHeight (p i) (q i) a b j) α γ sign x s t R e) :
    ∀ᶠ i in l.toFilter, 3 * a / 2 < returnHeight (p i) (q i) a b ∧
      ∀ y : AddCircle (returnHeight (p i) (q i) a b),
        ∃ X ∈ Icc α γ, ∃ d ∈ Icc (a / 2) (3 * a / 2),
          Φ i X (y + (↑d : AddCircle (returnHeight (p i) (q i) a b))) =
            (f^[p i]) (Φ i x y) := by
  obtain ⟨hf, _, hJo, hJne, hJord, ha, hb, hpos, hcharts, hp, hq, _⟩ := hData
  let δ := min (x - α) (γ - x) / 2
  have hδ : 0 < δ :=
    div_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)) (by norm_num)
  have hleft : α < x - δ := by
    have h := min_le_left (x - α) (γ - x)
    dsimp [δ]
    linarith [hx.1]
  have hright : x + δ < γ := by
    have h := min_le_right (x - α) (γ - x)
    dsimp [δ]
    linarith [hx.2]
  let ε := min (δ / 4) (min (a / 8) (1 / 4))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hδε : ε ≤ δ / 4 := min_le_left ..
  have haε : ε ≤ a / 8 := (min_le_right ..).trans (min_le_left ..)
  have hε1 : ε ≤ 1 / 4 := (min_le_right ..).trans (min_le_right ..)
  let R := max a b + a + 2
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left a b]
  let K := returnRectangle (x - δ) (x + δ) (-R) R
  have hKS : K ⊆ returnStrip J := fun z hz =>
    hinterval.2 ⟨hleft.le.trans hz.1.1, hz.1.2.trans hright.le⟩
  obtain ⟨s, t, lower, w, _, _, _, hdom, hunif⟩ := hp (rectangle_compact ..) hKS
  have hun := (Metric.tendstoUniformlyOn_iff.mp hunif) ε hε
  have hHor := returnHeight_tendsto l p q a b ha hb
    (returnSliceCount_tendsto l f J chart p q a b hJo hJne hJord ha hb hpos hcharts hp hq)
  have hbig := hHor.eventually_gt_atTop (max (2 * (R + ε)) (3 * a / 2))
  filter_upwards [hpos, hbig, hemb, hcover (x - δ) (x + δ) hleft (by linarith) hright
    R hR ε hε, hdom, hun, hcharts (x - δ) (x + δ) (-R) R hKS]
    with i hi hbig hem hcov hdm herr ⟨O, hO, hchart⟩
  let H := returnHeight (p i) (q i) a b
  have hH : 0 < H := by linarith [lt_of_le_of_lt (le_max_right (2 * (R + ε)) (3 * a / 2)) hbig]
  let : Fact (0 < H) := ⟨hH⟩
  refine ⟨(le_max_right ..).trans_lt hbig, ?_⟩
  intro y
  obtain ⟨j, v, hv, hy⟩ := (height_cells hi.1 hi.2 ha hb).2 y
  have hv0 : 0 ≤ v := hv.1
  have hvM : v ≤ max a b := hv.2.le.trans (sliceHeight_bounds (p i) (q i) a b j).2
  let Ξ := annulusIterateChart f (chart i) (p i) (q i) j
  let B := annulusBaseHeight (p i) (q i) a b j
  have hΞ : ContinuousOn Ξ K := by
    have ch : ContinuousOn (chart i) O :=
      fun z hz => (hchart.1.2 z hz).continuousAt.continuousWithinAt
    exact (hf.iterate _).continuous.comp_continuousOn (ch.mono hO)
  have hvR : v ∈ Icc (-R + ε) (R - ε) := by
    dsimp [R]
    exact ⟨by linarith [le_max_left a b], by linarith⟩
  obtain ⟨z, hz, hzx, hzv, hzEq⟩ := section_in_chart hem (Ioo_subset_Icc_self hx)
    (by linarith : x - δ < x - ε) (by linarith : x + ε < x + δ)
    hR ((le_max_left ..).trans_lt hbig) hΞ (hcov j) hvR
  let z' := returnMap f (chart i) (interior (returnRectangle s t lower w)) (p i) z
  have hret := (returnMap_spec (hdm hz)).2
  have hnorm : ‖z' - (z + (a : ℂ) * Complex.I)‖ < ε := by
    rw [← dist_eq_norm, dist_comm]
    exact herr z hz
  have hre : |z'.re - z.re| < ε := by
    have hh := (Complex.abs_re_le_norm (z' - (z + (a : ℂ) * Complex.I))).trans_lt hnorm
    simpa [Complex.sub_re, Complex.add_re, Complex.mul_re] using hh
  have him : |z'.im - (z.im + a)| < ε := by
    have hh := (Complex.abs_im_le_norm (z' - (z + (a : ℂ) * Complex.I))).trans_lt hnorm
    simpa [Complex.sub_im, Complex.add_im, Complex.mul_im] using hh
  have hK' : z' ∈ K := by
    obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hre
    obtain ⟨hr₃, hr₄⟩ := abs_lt.mp hzx
    obtain ⟨hi₁, hi₂⟩ := abs_lt.mp him
    obtain ⟨hi₃, hi₄⟩ := abs_lt.mp hzv
    change z'.re ∈ Icc (x - δ) (x + δ) ∧ z'.im ∈ Icc (-R) R
    exact ⟨⟨by linarith, by linarith⟩, ⟨by dsimp [R]; linarith [le_max_left a b],
      by dsimp [R]; linarith⟩⟩
  obtain ⟨X, Y, hX, _, hY, heq⟩ := (hcov j).1 z' hK'
  have hY' : Y - v ∈ Icc (a / 2) (3 * a / 2) := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hY
    obtain ⟨h₃, h₄⟩ := abs_lt.mp him
    obtain ⟨h₅, h₆⟩ := abs_lt.mp hzv
    exact ⟨by linarith, by linarith⟩
  refine ⟨X, Ioo_subset_Icc_self hX, Y - v, hY', ?_⟩
  have hangle : y + (↑(Y - v) : AddCircle H) = (↑(B + Y) : AddCircle H) := by
    rw [← hy, ← AddCircle.coe_add]
    congr 1
    ring
  rw [hangle]
  change Φ i X (↑(B + Y)) = (f^[p i]) (Φ i x y)
  rw [← hy, ← hzEq]
  change Φ i X (↑(B + Y)) = Ξ z' at heq
  rw [heq]
  change (f^[annulusTime (p i) (q i) j]) (chart i z') =
    (f^[p i]) ((f^[annulusTime (p i) (q i) j]) (chart i z))
  rw [show chart i z' = (f^[p i]) (chart i z) from hret]
  exact (Function.Commute.iterate_iterate_self (f := f) _ _) _

private theorem exists_inward_section {α γ sign x : ℝ} (hx : x ∈ Ioo α γ)
    (hsign : sign = 1 ∨ sign = -1) :
    ∃ x' ∈ Ioo α γ, 0 < sign * (x' - x) := by
  obtain ⟨hl, hr⟩ := hx
  rcases hsign with rfl | rfl
  · refine ⟨(x + γ) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simpa using (show 0 < (x + γ) / 2 - x by linarith)
  · refine ⟨(α + x) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simpa using (show 0 < x - (α + x) / 2 by linarith)

theorem commonPeriodicCenter_conditional
    (annulus : annulus_type) : commonPeriodicCenter_type := by
  intro ι l f J chart p q a b α γ hData hInt
  have hα := hInt.2 (left_mem_Icc.mpr hInt.1)
  have hγ := hInt.2 (right_mem_Icc.mpr hInt.1)
  obtain ⟨s₁, t₁, hαst, hst₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hData.2.2.1.mem_nhds hα)
  obtain ⟨s₂, t₂, hγst, hst₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hData.2.2.1.mem_nhds hγ)
  let α₀ := (s₁ + α) / 2
  let γ₀ := (γ + t₂) / 2
  have hα₀ : α₀ < α := by dsimp [α₀]; linarith [hαst.1]
  have hγ₀ : γ < γ₀ := by dsimp [γ₀]; linarith [hγst.2]
  have hwide : IsAnnulusInterval J α₀ γ₀ := by
    refine ⟨hα₀.le.trans (hInt.1.trans hγ₀.le), ?_⟩
    exact hData.2.2.2.2.1.out
      (hst₁ ⟨by dsimp [α₀]; linarith [hαst.1], hα₀.trans hαst.2⟩)
      (hst₂ ⟨hγst.1.trans hγ₀, by dsimp [γ₀]; linarith [hγst.2]⟩)
  have hsub : Icc α γ ⊆ Ioo α₀ γ₀ := fun z hz =>
    ⟨hα₀.trans_le hz.1, hz.2.trans_lt hγ₀⟩
  obtain ⟨U, V, sign, hsign, hNest, hCover, _, hImage⟩ := annulus hData hwide
  let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let D i := annulusInnerDisk (Φ i)
  have hN0 : ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α₀ γ₀ sign :=
    (hNest 1 zero_lt_one).mono fun i hi =>
      hi 0 (by simp)
  have hOrder : ∀ᶠ i in l.toFilter, IsAnnulusInwardSign α₀ γ₀ (D i) sign :=
    hN0.mono fun i hi =>
      (hi.2.2.2 α₀ (left_mem_Icc.mpr hwide.1) γ₀ (right_mem_Icc.mpr hwide.1) hwide.1).1
  have hone (x : ℝ) (hx : x ∈ Ioo α₀ γ₀) :
      ∀ᶠ i in l.toFilter, ∃ c ∈ D i x, (f^[p i]) c = c ∧
        analyticOrderNatAt (fun z => (f^[p i]) z - z) c = 1 ∧
        ∀ z ∈ D i x, (f^[p i]) z = z → z = c := by
    have hCover0 (s t : ℝ) (hs : α₀ < s) (hst : s ≤ t) (ht : t < γ₀)
        (R : ℝ) (hR : 0 < R) (e : ℝ) (he : 0 < e) :
        ∀ᶠ i in l.toFilter, ∀ j : ℤ, AnnulusChartOn (Φ i) id
          (annulusIterateChart f (chart i) (p i) (q i) j)
          (annulusBaseHeight (p i) (q i) a b j) α₀ γ₀ sign x s t R e := by
      filter_upwards [hCover α₀ γ₀ Subset.rfl x hx 1 zero_lt_one s t hs hst ht R hR e he]
        with i hi j
      exact hi 0 (by simp) j
    have hdisplacement := eventually_return_displacement hData hwide hx
      (hN0.mono fun _ hi => hi.1) hCover0
    obtain ⟨x', hx', hin⟩ := exists_inward_section hx hsign
    have hne : x' ≠ x := by
      intro h; simp [h] at hin
    have hxc := Ioo_subset_Icc_self hx
    have hx'c := Ioo_subset_Icc_self hx'
    filter_upwards [hN0, hOrder, hdisplacement] with i hi ho ⟨hperiod, hmove⟩
    have ha := hData.2.2.2.2.2.1
    have hH : 0 < returnHeight (p i) (q i) a b := by linarith
    let : Fact (0 < returnHeight (p i) (q i) a b) := ⟨hH⟩
    obtain ⟨c', hc'⟩ := hi.2.1 x' hx'c
    obtain ⟨htrace, E, hsides⟩ := section_sides hH (fun t => hc' t)
    refine unique_fixed_of_displacement hi.1 (hData.1.iterate _) hxc hx'c hne
      (hi.2.1 x hxc) ?_ (by positivity) hperiod hmove
    intro y
    apply ho.2 x hxc x' hx'c hin
    apply frontier_subset_closure
    rw [hsides.frontier_inside, htrace]
    exact mem_range_self y
  refine ⟨U, V, ?_⟩
  intro x hx S hS
  have hx₀ := hsub hx
  obtain ⟨x', hx'₀, hxx'⟩ := exists_inward_section hx₀ hsign
  have hxc := Ioo_subset_Icc_self hx₀
  have hx'c := Ioo_subset_Icc_self hx'₀
  have hfam : ∀ᶠ i in l.toFilter, ∀ t ∈ S, ∃ c ∈ D i t, (f^[p i]) c = c ∧
      analyticOrderNatAt (fun z => (f^[p i]) z - z) c = 1 ∧
      ∀ z ∈ D i t, (f^[p i]) z = z → z = c := by
    apply S.eventually_all.2
    exact fun t ht => hone t (hsub (hS ht))
  have hgImage := hImage x hxc x' hx'c hxx' 1 zero_lt_one
  filter_upwards [hone x hx₀, hone x' hx'₀, hfam, hgImage, hOrder, hData.2.2.2.2.2.2.2.1]
    with i ⟨c, hc, hfix, hord, huniq⟩ ⟨c', hc', hfix', _, _⟩ hfin himage ho hpq
  have hcc' : c' = c := huniq _ (ho.2 x hxc x' hx'c hxx' (subset_closure hc')) hfix'
  have hcIn : c ∈ D i x' := hcc' ▸ hc'
  have hgBound : returnGCD (p i) (q i) ≤ returnTime (p i) (q i) :=
    Nat.gcd_le_right _ (show 0 < returnTime (p i) (q i) from by
      unfold returnTime Specs.YeChenExp.CReturnDef.returnTime
      omega)
  have hgIn : (f^[returnGCD (p i) (q i)]) c ∈ D i x :=
    himage _ (by simpa using (Nat.cast_le.mpr hgBound : (_ : ℝ) ≤ _)) (dvd_refl _)
      ⟨c, subset_closure hcIn, rfl⟩
  refine ⟨c, hfix, huniq _ hgIn ?_, hord, ?_⟩
  · rw [(Function.Commute.iterate_iterate_self (f := f) (p i) (returnGCD (p i) (q i))) c, hfix]
  · intro t ht
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact ⟨hc, huniq⟩
    obtain ⟨d, hd, hdfix, _, hduniq⟩ := hfin t ht
    have ht₀ := Ioo_subset_Icc_self (hsub (hS ht))
    have hdc : d = c := by
      rcases lt_trichotomy (sign * (t - x)) 0 with h | h | h
      · have h' : 0 < sign * (x - t) := by
          rw [show x - t = -(t - x) by ring, mul_neg]
          exact neg_pos.mpr h
        exact (hduniq _ (ho.2 t ht₀ x hxc h' (subset_closure hc)) hfix).symm
      · have hsign0 : sign ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
        have htx := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsign0)
        exact huniq _ (htx ▸ hd) hdfix
      · exact huniq _ (ho.2 x hxc t ht₀ h (subset_closure hd)) hdfix
    simpa only [hdc] using And.intro hd hduniq

end YeChenExp

theorem _root_.«YeChenExp».«commonPeriodicCenter» : _root_.«Specs».«YeChenExp».«CCenter».«commonPeriodicCenter_type» :=
  @_root_.«YeChenExp».«commonPeriodicCenter_conditional» (@_root_.«YeChenExp».«annulus»)
