import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClCurve

open Set Filter Topology Function
open scoped Topology BigOperators

noncomputable section

namespace YeChenII.ClCurve

abbrev Roots : ClCurveSpec.Roots_type := @ClCurveSpec.Roots
abbrev quartic : ClCurveSpec.quartic_type := @ClCurveSpec.quartic
abbrev reciprocalQuartic : ClCurveSpec.reciprocalQuartic_type := @ClCurveSpec.reciprocalQuartic
abbrev Locus : ClCurveSpec.Locus_type := @ClCurveSpec.Locus
abbrev FinitePatch : ClCurveSpec.FinitePatch_type := @ClCurveSpec.FinitePatch
abbrev ReciprocalPatch : ClCurveSpec.ReciprocalPatch_type := @ClCurveSpec.ReciprocalPatch
abbrev Curve : ClCurveSpec.Curve_type := @ClCurveSpec.Curve
abbrev finiteInclusion : ClCurveSpec.finiteInclusion_type := @ClCurveSpec.finiteInclusion
abbrev reciprocalInclusion : ClCurveSpec.reciprocalInclusion_type := @ClCurveSpec.reciprocalInclusion
abbrev curveTopology : ClCurveSpec.curveTopology_type := @ClCurveSpec.curveTopology
abbrev finiteCoordinates : ClCurveSpec.finiteCoordinates_type := @ClCurveSpec.finiteCoordinates
abbrev reciprocalCoordinates : ClCurveSpec.reciprocalCoordinates_type := @ClCurveSpec.reciprocalCoordinates
abbrev projection : ClCurveSpec.projection_type := @ClCurveSpec.projection
abbrev involution : ClCurveSpec.involution_type := @ClCurveSpec.involution
abbrev ChartKind : ClCurveSpec.ChartKind_type := @ClCurveSpec.ChartKind
abbrev coordinates : ClCurveSpec.coordinates_type := @ClCurveSpec.coordinates
abbrev chartDomain : ClCurveSpec.chartDomain_type := @ClCurveSpec.chartDomain
abbrev chartCoordinate : ClCurveSpec.chartCoordinate_type := @ClCurveSpec.chartCoordinate
abbrev Chart : ClCurveSpec.Chart_type := @ClCurveSpec.Chart
abbrev transition : ClCurveSpec.transition_type := @ClCurveSpec.transition
abbrev transitionDomain : ClCurveSpec.transitionDomain_type := @ClCurveSpec.transitionDomain
abbrev holomorphicOn : ClCurveSpec.holomorphicOn_type := @ClCurveSpec.holomorphicOn
abbrev oneForm : ClCurveSpec.oneForm_type := @ClCurveSpec.oneForm
abbrev pullCoefficient : ClCurveSpec.pullCoefficient_type := @ClCurveSpec.pullCoefficient
abbrev omega : ClCurveSpec.omega_type := @ClCurveSpec.omega

theorem reciprocalEquation : ClCurveSpec.reciprocalEquation_type := by
  intro s z w hz hw
  rw [div_pow, hw, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hz))]
  have h (i : Fin 4) : z - s i = (1 - s i * z⁻¹) * z := by
    rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  simp only [ClCurveSpec.quartic, ClCurveSpec.reciprocalQuartic, h, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem finiteEquation : ClCurveSpec.finiteEquation_type := by
  intro s t v ht hv
  rw [div_pow, hv, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ ht))]
  have h (i : Fin 4) : 1 - s i * t = (t⁻¹ - s i) * t := by
    rw [sub_mul, inv_mul_cancel₀ ht]
  simp only [ClCurveSpec.quartic, ClCurveSpec.reciprocalQuartic, h, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private def swap (p : ℂ × ℂ) : ℂ × ℂ := (p.1⁻¹, p.2 / p.1 ^ 2)

private theorem swap_swap {p : ℂ × ℂ} (h : p.1 ≠ 0) : swap (swap p) = p := by
  apply Prod.ext
  · exact inv_inv p.1
  · change p.2 / p.1 ^ 2 / (p.1⁻¹) ^ 2 = p.2
    simp [inv_pow, div_inv_eq_mul, pow_ne_zero _ h]

private theorem continuousOn_swap : ContinuousOn swap {p : ℂ × ℂ | p.1 ≠ 0} := by
  intro p hp
  exact ((continuous_fst.continuousAt.inv₀ hp).prodMk
    (continuous_snd.continuousAt.div (continuous_fst.continuousAt.pow 2)
      (pow_ne_zero _ hp))).continuousWithinAt

private theorem recip_zero (s : Roots) (p : ReciprocalPatch s) (h : p.val.1 = 0) :
    reciprocalInclusion s p = Sum.inr ⟨p.val.2, by
      simpa [h, ClCurveSpec.reciprocalQuartic] using p.property⟩ := by
  classical
  simp [ClCurveSpec.reciprocalInclusion, h]
  rfl

private theorem recip_ne (s : Roots) (p : ReciprocalPatch s) (h : p.val.1 ≠ 0) :
    reciprocalInclusion s p = finiteInclusion s ⟨swap p.val, finiteEquation s _ _ h p.property⟩ := by
  classical
  simp [ClCurveSpec.reciprocalInclusion, ClCurveSpec.finiteInclusion, h, swap]
  rfl

private theorem recip_leftInverse (s : Roots) (p : ReciprocalPatch s) :
    reciprocalCoordinates s (reciprocalInclusion s p) = p.val := by
  by_cases h : p.val.1 = 0
  · rw [recip_zero s p h]
    exact Prod.ext h.symm rfl
  · rw [recip_ne s p h]
    exact swap_swap h

private theorem finite_inj (s : Roots) : Injective (finiteInclusion s) := Sum.inl_injective

private theorem reciprocal_inj (s : Roots) : Injective (reciprocalInclusion s) := by
  intro p q h
  apply Subtype.ext
  rw [← recip_leftInverse s p, ← recip_leftInverse s q, h]

private theorem curve_isOpen (s : Roots) (U : Set (Curve s)) :
    IsOpen U ↔ IsOpen ((finiteInclusion s) ⁻¹' U) ∧
      IsOpen ((reciprocalInclusion s) ⁻¹' U) := Iff.rfl

private theorem finite_continuous (s : Roots) : Continuous (finiteInclusion s) :=
  continuous_def.2 fun U hU => ((curve_isOpen s U).1 hU).1

private theorem reciprocal_continuous (s : Roots) : Continuous (reciprocalInclusion s) :=
  continuous_def.2 fun U hU => ((curve_isOpen s U).1 hU).2

private theorem patch_image_open {P : ℂ → ℂ} (U : Set (Locus P)) (hU : IsOpen U) :
    ∃ V : Set (ℂ × ℂ), IsOpen V ∧ Subtype.val ⁻¹' V = U :=
  isOpen_induced_iff.mp hU

theorem finiteInclusion_openEmbedding : ClCurveSpec.finiteInclusion_openEmbedding_type := by
  intro s
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨finite_continuous s, finite_inj s, ?_⟩
  intro U hU
  obtain ⟨V, hV, rfl⟩ := patch_image_open U hU
  apply (curve_isOpen s _).mpr
  refine ⟨by simpa only [preimage_image_eq _ (finite_inj s)], ?_⟩
  have H : reciprocalInclusion s ⁻¹' (finiteInclusion s '' (Subtype.val ⁻¹' V)) =
      Subtype.val ⁻¹' ({p : ℂ × ℂ | p.1 ≠ 0} ∩ swap ⁻¹' V) := by
    ext p
    by_cases h : p.val.1 = 0
    · simp [recip_zero s p h, ClCurveSpec.finiteInclusion, h]
      rintro ⟨q, -, hq⟩
      cases hq
    · rw [mem_preimage, recip_ne s p h, ← mem_preimage]
      rw [preimage_image_eq _ (finite_inj s)]
      simp [h]
  rw [H]
  exact (continuousOn_swap.isOpen_inter_preimage (isOpen_ne.preimage continuous_fst)
    hV).preimage continuous_subtype_val

theorem reciprocalInclusion_openEmbedding : ClCurveSpec.reciprocalInclusion_openEmbedding_type := by
  intro s
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨reciprocal_continuous s, reciprocal_inj s, ?_⟩
  intro U hU
  obtain ⟨V, hV, rfl⟩ := patch_image_open U hU
  apply (curve_isOpen s _).mpr
  refine ⟨?_, by simpa only [preimage_image_eq _ (reciprocal_inj s)]⟩
  have H : finiteInclusion s ⁻¹' (reciprocalInclusion s '' (Subtype.val ⁻¹' V)) =
      Subtype.val ⁻¹' ({p : ℂ × ℂ | p.1 ≠ 0} ∩ swap ⁻¹' V) := by
    ext p
    constructor
    · rintro ⟨q, hq, he⟩
      by_cases h : q.val.1 = 0
      · rw [recip_zero s q h] at he
        cases he
      · rw [recip_ne s q h] at he
        have hp := congrArg Subtype.val (finite_inj s he)
        change swap q.val = p.val at hp
        change p.val.1 ≠ 0 ∧ swap p.val ∈ V
        rw [← hp, swap_swap h]
        exact ⟨inv_ne_zero h, hq⟩
    · rintro ⟨hp, hV'⟩
      let q : ReciprocalPatch s := ⟨swap p.val, reciprocalEquation s _ _ hp p.property⟩
      refine ⟨q, hV', ?_⟩
      rw [recip_ne s q (inv_ne_zero hp)]
      exact congrArg (finiteInclusion s) (Subtype.ext (swap_swap hp))
  rw [H]
  exact (continuousOn_swap.isOpen_inter_preimage (isOpen_ne.preimage continuous_fst)
    hV).preimage continuous_subtype_val


private def axis (rev : Bool) (p : ℂ × ℂ) : ℂ := if rev then p.2 else p.1

private def pair (rev : Bool) (u v : ℂ) : ℂ × ℂ := if rev then (v, u) else (u, v)

private theorem axis_pair (rev : Bool) (u v : ℂ) : axis rev (pair rev u v) = u := by
  cases rev <;> rfl

private theorem other_axis_pair (rev : Bool) (u v : ℂ) : axis (!rev) (pair rev u v) = v := by
  cases rev <;> rfl

private theorem pair_axes (rev : Bool) (p : ℂ × ℂ) :
    pair rev (axis rev p) (axis (!rev) p) = p := by
  cases rev <;> rfl

private theorem axis_continuous (rev : Bool) : Continuous (axis rev) := by
  cases rev
  · exact continuous_fst
  · exact continuous_snd

private theorem pair_continuousOn (rev : Bool) {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ContinuousOn (fun u => pair rev (f u) (g u)) U := by
  cases rev
  · exact hf.prodMk hg
  · exact hg.prodMk hf

/-- The graph in either orientation, obtained by inverting the dependent
coordinate's defining function. -/
private theorem graph_chart {M : Set (ℂ × ℂ)} (rev : Bool) (G P : ℂ → ℂ)
    (equation : ∀ q, q ∈ M ↔ G (axis (!rev) q) = P (axis rev q))
    (hP : ∀ u, AnalyticAt ℂ P u) (p : M)
    (hG : AnalyticAt ℂ G (axis (!rev) p.val))
    (hG' : deriv G (axis (!rev) p.val) ≠ 0) :
    ∃ e : OpenPartialHomeomorph M ℂ,
      p ∈ e.source ∧ (e : M → ℂ) = (fun q => axis rev q.val) ∧
      AnalyticOnNhd ℂ (fun u => (e.symm u).val.1) e.target ∧
      AnalyticOnNhd ℂ (fun u => (e.symm u).val.2) e.target := by
  classical
  let a := axis rev p.val
  let b := axis (!rev) p.val
  have hp : G b = P a := (equation p.val).1 p.property
  let hD := hG.hasStrictDerivAt.hasStrictFDerivAt_equiv hG'
  let E := hD.toOpenPartialHomeomorph G
  have hE : (E : ℂ → ℂ) = G := hD.toOpenPartialHomeomorph_coe
  have hb : b ∈ E.source := hD.mem_toOpenPartialHomeomorph_source
  let J : ℂ → ℂ := E.symm ∘ P
  let T := P ⁻¹' E.target ∩ {u | AnalyticAt ℂ J u}
  have hT : IsOpen T := (E.open_target.preimage
    (continuous_iff_continuousAt.mpr fun u => (hP u).continuousAt)).inter (isOpen_analyticAt ℂ J)
  have ha : a ∈ T := by
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, ← hp, ← congrFun hE b]
      exact E.map_source hb
    · have hJ : AnalyticAt ℂ E.symm (G b) := hG.analyticAt_localInverse hG'
      change AnalyticAt ℂ J a
      exact (hp ▸ hJ).comp (hP a)
  let U : Set M := (fun q : M => axis rev q.val) ⁻¹' T ∩
    (fun q : M => axis (!rev) q.val) ⁻¹' E.source
  have hU : IsOpen U := (hT.preimage ((axis_continuous rev).comp continuous_subtype_val)).inter
    (E.open_source.preimage ((axis_continuous (!rev)).comp continuous_subtype_val))
  let I (u : ℂ) : M := if hu : u ∈ T then
    ⟨pair rev u (J u), (equation _).2 (by
      rw [other_axis_pair, axis_pair, ← hE]
      exact E.right_inv hu.1)⟩ else p
  have hI (u : ℂ) (hu : u ∈ T) : (I u).val = pair rev u (J u) := by
    simp [I, hu]
  let e : OpenPartialHomeomorph M ℂ :=
    { toFun := fun q => axis rev q.val
      invFun := I
      source := U
      target := T
      map_source' := fun _ h => h.1
      map_target' := fun u hu => by
        change axis rev (I u).val ∈ T ∧ axis (!rev) (I u).val ∈ E.source
        rw [hI u hu, axis_pair, other_axis_pair]
        exact ⟨hu, E.map_target hu.1⟩
      left_inv' := fun q hq => by
        apply Subtype.ext
        rw [hI _ hq.1]
        have hq' := (equation q.val).1 q.property
        change G (axis (!rev) q.val) = P (axis rev q.val) at hq'
        have hL : J (axis rev q.val) = axis (!rev) q.val := by
          unfold J
          rw [comp_apply, ← hq', ← hE]
          exact E.left_inv hq.2
        rw [hL, pair_axes]
      right_inv' := fun u hu => by rw [hI u hu, axis_pair]
      open_source := hU
      open_target := hT
      continuousOn_toFun := ((axis_continuous rev).comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        apply IsInducing.subtypeVal.continuousOn_iff.mpr
        exact (pair_continuousOn rev continuous_id.continuousOn
          (fun u hu => (show AnalyticAt ℂ J u from hu.2).continuousAt.continuousWithinAt)).congr (fun u hu => hI u hu) }
  refine ⟨e, ⟨ha, hb⟩, rfl, ?_, ?_⟩
  all_goals
    intro u hu
    have he : ∀ᶠ v in 𝓝 u, (e.symm v).val = pair rev v (J v) :=
      Filter.mem_of_superset (hT.mem_nhds hu) fun v hv => hI v hv
    have hJu : AnalyticAt ℂ J u := hu.2
    cases rev
    · first | exact analyticAt_id.congr (he.mono fun v hv => congrArg Prod.fst hv.symm)
            | exact hJu.congr (he.mono fun v hv => congrArg Prod.snd hv.symm)
    · first | exact hJu.congr (he.mono fun v hv => congrArg Prod.fst hv.symm)
            | exact analyticAt_id.congr (he.mono fun v hv => congrArg Prod.snd hv.symm)

private theorem quartic_analytic (s : Roots) (u : ℂ) : AnalyticAt ℂ (quartic s) u :=
  Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_id.sub analyticAt_const

private theorem reciprocal_analytic (s : Roots) (u : ℂ) :
    AnalyticAt ℂ (reciprocalQuartic s) u :=
  Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_const.sub (analyticAt_const.mul analyticAt_id)

private theorem simple_root (s : Roots) {z : ℂ} (h : quartic s z = 0) : deriv (quartic s) z ≠ 0 := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
  have hz : z = s i := sub_eq_zero.mp hi
  let R (u : ℂ) := ∏ j ∈ Finset.univ.erase i, (u - s j)
  have fac : quartic s = fun u => (u - s i) * R u := by
    funext u
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hR : AnalyticAt ℂ R z :=
    Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_id.sub analyticAt_const
  have hd := ((hasDerivAt_id z).sub_const (s i)).mul hR.differentiableAt.hasDerivAt
  have hD : HasDerivAt (quartic s) (1 * R z + (z - s i) * deriv R z) z := by
    rw [fac]
    exact hd
  rw [hD.deriv]
  simp only [hi, zero_mul, one_mul, add_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (s.injective (hz.symm.trans he)).symm)


private theorem chart_of_patch {s : Roots} {P : ℂ → ℂ} (k : ChartKind)
    (i : Locus P → Curve s) (hi : IsOpenEmbedding i)
    (coords : ∀ p, coordinates s k (i p) = p.val)
    (rev : Bool) (haxis : ∀ x, chartCoordinate s k x = axis rev (coordinates s k x))
    (A : Set (Locus P)) (hA : IsOpen A) (Ain : MapsTo i A (chartDomain s k))
    (p : Locus P) (hp : p ∈ A) (e : OpenPartialHomeomorph (Locus P) ℂ)
    (he : p ∈ e.source) (heq : (e : Locus P → ℂ) = fun q => axis rev q.val)
    (h₁ : AnalyticOnNhd ℂ (fun u => (e.symm u).val.1) e.target)
    (h₂ : AnalyticOnNhd ℂ (fun u => (e.symm u).val.2) e.target) :
    ∃ c : Chart s, c.kind = k ∧ i p ∈ c.chart.source := by
  let : Nonempty (Locus P) := ⟨p⟩
  let B := hi.toOpenPartialHomeomorph i
  let E := e.restrOpen A hA
  let D := B.symm.trans E
  have hB : (B : Locus P → Curve s) = i := hi.toOpenPartialHomeomorph_apply i
  have hBt : B.target = range i := hi.toOpenPartialHomeomorph_target i
  have hEmb {x} (hx : x ∈ D.source) : i (B.symm x) = x :=
    (congrFun hB _).symm.trans (B.right_inv hx.1)
  have hSubset : D.source ⊆ chartDomain s k := by
    intro x hx
    rw [← hEmb hx]
    exact Ain hx.2.2
  have hCoord : EqOn D (chartCoordinate s k) D.source := by
    intro x hx
    change e (B.symm x) = chartCoordinate s k x
    rw [heq, haxis]
    exact congrArg (axis rev) ((coords _).symm.trans (congrArg (coordinates s k) (hEmb hx)))
  have ht : D.target ⊆ e.target := fun _ hu => hu.1.1
  have hDX (u : ℂ) : coordinates s k (D.symm u) = (e.symm u).val := by
    change coordinates s k (B (e.symm u)) = (e.symm u).val
    rw [hB, coords]
  refine ⟨⟨k, D, hSubset, hCoord, ?_, ?_⟩, rfl, ?_⟩
  · intro u hu
    exact (h₁ u (ht hu)).congr (Eventually.of_forall fun v => (congrArg Prod.fst (hDX v)).symm)
  · intro u hu
    exact (h₂ u (ht hu)).congr (Eventually.of_forall fun v => (congrArg Prod.snd (hDX v)).symm)
  · exact ⟨hBt.symm ▸ mem_range_self p, by
      change B.symm (i p) ∈ e.source ∩ A
      rw [hi.toOpenPartialHomeomorph_left_inv i]
      exact ⟨he, hp⟩⟩

private theorem square_noncritical (z : ℂ) (hz : z ≠ 0) : deriv (fun u : ℂ => u ^ 2) z ≠ 0 := by
  change deriv ((id : ℂ → ℂ) ^ 2) z ≠ 0
  rw [((hasDerivAt_id z).pow 2).deriv]
  simpa using mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) hz

theorem chart_exists : ClCurveSpec.chart_exists_type := by
  intro s k x hx
  cases k with
  | finite =>
    obtain ⟨⟨p, rfl⟩, hp⟩ := hx
    change p.val.2 ≠ 0 at hp
    let A : Set (FinitePatch s) := {q | q.val.2 ≠ 0}
    have hA : IsOpen A := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
    obtain ⟨e, he, hc, h₁, h₂⟩ := graph_chart false (fun u : ℂ => u ^ 2) (quartic s)
      (M := {q | q.2 ^ 2 = quartic s q.1}) (fun _ => Iff.rfl)
      (quartic_analytic s) p (analyticAt_id.pow 2) (square_noncritical _ hp)
    exact chart_of_patch .finite _ (finiteInclusion_openEmbedding s) (fun _ => rfl)
      false (fun _ => rfl) A hA (fun q hq => ⟨mem_range_self q, hq⟩) p hp e he hc h₁ h₂
  | branch =>
    obtain ⟨⟨p, rfl⟩, hp⟩ := hx
    change deriv (quartic s) p.val.1 ≠ 0 at hp
    let A : Set (FinitePatch s) := {q | deriv (quartic s) q.val.1 ≠ 0}
    have hcd : Continuous (deriv (quartic s)) :=
      continuous_iff_continuousAt.mpr fun u => (quartic_analytic s u).deriv.continuousAt
    have hA : IsOpen A := isOpen_ne.preimage
      (hcd.comp (continuous_fst.comp continuous_subtype_val))
    obtain ⟨e, he, hc, h₁, h₂⟩ := graph_chart true (quartic s) (fun u : ℂ => u ^ 2)
      (M := {q | q.2 ^ 2 = quartic s q.1}) (fun _ => eq_comm)
      (fun _ => analyticAt_id.pow 2) p (quartic_analytic s _) hp
    exact chart_of_patch .branch _ (finiteInclusion_openEmbedding s) (fun _ => rfl)
      true (fun _ => rfl) A hA (fun q hq => ⟨mem_range_self q, hq⟩) p hp e he hc h₁ h₂
  | reciprocal =>
    obtain ⟨⟨p, rfl⟩, hp⟩ := hx
    change (reciprocalCoordinates s (reciprocalInclusion s p)).2 ≠ 0 at hp
    rw [recip_leftInverse] at hp
    let A : Set (ReciprocalPatch s) := {q | q.val.2 ≠ 0}
    have hA : IsOpen A := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
    obtain ⟨e, he, hc, h₁, h₂⟩ := graph_chart false (fun u : ℂ => u ^ 2) (reciprocalQuartic s)
      (M := {q | q.2 ^ 2 = reciprocalQuartic s q.1}) (fun _ => Iff.rfl)
      (reciprocal_analytic s) p (analyticAt_id.pow 2) (square_noncritical _ hp)
    refine chart_of_patch .reciprocal _ (reciprocalInclusion_openEmbedding s) (recip_leftInverse s)
      false (fun _ => rfl) A hA ?_ p hp e he hc h₁ h₂
    intro q hq
    refine ⟨mem_range_self q, ?_⟩
    change (reciprocalCoordinates s (reciprocalInclusion s q)).2 ≠ 0
    rw [recip_leftInverse]
    exact hq

theorem chart_covers : ClCurveSpec.chart_covers_type := by
  intro s x
  cases (show FinitePatch s ⊕ {v : ℂ // v ^ 2 = 1} from x) with
  | inl p =>
    change ∃ c : Chart s, finiteInclusion s p ∈ c.chart.source
    by_cases hw : p.val.2 = 0
    · have hq : quartic s p.val.1 = 0 := by simpa [hw] using p.property.symm
      obtain ⟨c, -, hc⟩ := chart_exists s .branch _ ⟨mem_range_self p, simple_root s hq⟩
      exact ⟨c, hc⟩
    · obtain ⟨c, -, hc⟩ := chart_exists s .finite _ ⟨mem_range_self p, hw⟩
      exact ⟨c, hc⟩
  | inr v =>
    let p : ReciprocalPatch s := ⟨(0, v.val), by simpa [ClCurveSpec.reciprocalQuartic] using v.property⟩
    have hi : reciprocalInclusion s p = Sum.inr v := recip_zero s p rfl
    change ∃ c : Chart s, (Sum.inr v : Curve s) ∈ c.chart.source
    rw [← hi]
    have hv : v.val ≠ 0 := by
      intro h
      simpa [h] using v.property
    have h : reciprocalInclusion s p ∈ chartDomain s .reciprocal :=
      ⟨mem_range_self p, by
        change (reciprocalCoordinates s (reciprocalInclusion s p)).2 ≠ 0
        simpa only [recip_leftInverse] using hv⟩
    obtain ⟨c, -, hc⟩ := chart_exists s .reciprocal _ h
    exact ⟨c, hc⟩


private theorem overlap_finite {s : Roots} {x : Curve s}
    (hf : x ∈ range (finiteInclusion s)) (hr : x ∈ range (reciprocalInclusion s)) :
    (finiteCoordinates s x).1 ≠ 0 ∧ (reciprocalCoordinates s x).1 ≠ 0 ∧
      reciprocalCoordinates s x = swap (finiteCoordinates s x) ∧
      finiteCoordinates s x = swap (reciprocalCoordinates s x) := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨q, hq⟩ := hr
  by_cases h : q.val.1 = 0
  · rw [recip_zero s q h] at hq
    cases hq
  · have hp : p.val = swap q.val := by
      rw [recip_ne s q h] at hq
      exact (congrArg Subtype.val (finite_inj s hq)).symm
    change p.val.1 ≠ 0 ∧ (swap p.val).1 ≠ 0 ∧ swap p.val = swap p.val ∧ p.val = swap (swap p.val)
    rw [hp, swap_swap h]
    exact ⟨inv_ne_zero h, h, rfl, rfl⟩

private def usesReciprocal : ChartKind → Bool
  | .reciprocal => true
  | _ => false

private def usesSecond : ChartKind → Bool
  | .branch => true
  | _ => false

private theorem chart_axis (s : Roots) (k : ChartKind) (x : Curve s) :
    chartCoordinate s k x = axis (usesSecond k) (coordinates s k x) := by
  cases k <;> rfl

private theorem coordinates_overlap {s : Roots} {k l : ChartKind} {x : Curve s}
    (hk : x ∈ chartDomain s k) (hl : x ∈ chartDomain s l) :
    if usesReciprocal k = usesReciprocal l then coordinates s l x = coordinates s k x
    else (coordinates s k x).1 ≠ 0 ∧ coordinates s l x = swap (coordinates s k x) := by
  cases k <;> cases l
  all_goals
    first
    | solve | simp [usesReciprocal, ClCurveSpec.coordinates]
    | change (finiteCoordinates s x).1 ≠ 0 ∧
        reciprocalCoordinates s x = swap (finiteCoordinates s x)
      obtain ⟨ha, -, hab, -⟩ := overlap_finite hk.1 hl.1
      exact ⟨ha, hab⟩
    | change (reciprocalCoordinates s x).1 ≠ 0 ∧
        finiteCoordinates s x = swap (reciprocalCoordinates s x)
      obtain ⟨-, ha, -, hab⟩ := overlap_finite hl.1 hk.1
      exact ⟨ha, hab⟩

theorem transition_analytic : ClCurveSpec.transition_analytic_type := by
  intro s c d u hu
  let U := transitionDomain c d
  have hU : IsOpen U :=
    c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target d.chart.open_source
  let a (v : ℂ) := (coordinates s c.kind (c.chart.symm v)).1
  let b (v : ℂ) := (coordinates s c.kind (c.chart.symm v)).2
  have h₁ : AnalyticAt ℂ a u := c.first_analytic u hu.1
  have h₂ : AnalyticAt ℂ b u := c.second_analytic u hu.1
  have hFormula (v : ℂ) (hv : v ∈ U) :
      transition c d v = axis (usesSecond d.kind) (coordinates s d.kind (c.chart.symm v)) :=
    (d.coordinate_eq hv.2).trans (chart_axis s d.kind _)
  have hOverlap (v : ℂ) (hv : v ∈ U) :=
    coordinates_overlap (c.source_subset (c.chart.map_target hv.1)) (d.source_subset hv.2)
  by_cases he : usesReciprocal c.kind = usesReciprocal d.kind
  · have hEq : (fun v => axis (usesSecond d.kind) (a v, b v)) =ᶠ[𝓝 u] transition c d := by
      filter_upwards [hU.mem_nhds hu] with v hv
      have H := hOverlap v hv
      rw [ite_eq_left he] at H
      exact ((hFormula v hv).trans (congrArg (axis (usesSecond d.kind)) H)).symm
    apply AnalyticAt.congr _ hEq
    cases h : usesSecond d.kind
    · exact h₁
    · exact h₂
  · have H := hOverlap u hu
    rw [ite_eq_right he] at H
    have ha : a u ≠ 0 := H.1
    have hEq : (fun v => axis (usesSecond d.kind) ((a v)⁻¹, b v / a v ^ 2))
        =ᶠ[𝓝 u] transition c d := by
      filter_upwards [hU.mem_nhds hu] with v hv
      have hv' := hOverlap v hv
      rw [ite_eq_right he] at hv'
      exact ((hFormula v hv).trans (congrArg (axis (usesSecond d.kind)) hv'.2)).symm
    apply AnalyticAt.congr _ hEq
    cases h : usesSecond d.kind
    · exact h₁.inv ha
    · exact h₂.div (h₁.pow 2) (pow_ne_zero _ ha)


abbrev oneFormCompatible : ClCurveSpec.oneFormCompatible_type := @ClCurveSpec.oneFormCompatible

private theorem chart_coordinate_inverse {s : Roots} (c : Chart s) {u : ℂ}
    (hu : u ∈ c.chart.target) : chartCoordinate s c.kind (c.chart.symm u) = u :=
  (c.coordinate_eq (c.chart.map_target hu)).symm.trans (c.chart.right_inv hu)

private theorem finite_derivative {s : Roots} (c : Chart s) {u : ℂ}
    (hu : u ∈ c.chart.target) (hf : c.chart.symm u ∈ range (finiteInclusion s))
    (hw : (finiteCoordinates s (c.chart.symm u)).2 ≠ 0) :
    HasDerivAt (fun v => (finiteCoordinates s (c.chart.symm v)).1)
      (omega c u * (finiteCoordinates s (c.chart.symm u)).2) u := by
  let z (v : ℂ) := (finiteCoordinates s (c.chart.symm v)).1
  let w (v : ℂ) := (finiteCoordinates s (c.chart.symm v)).2
  have htarget := c.chart.open_target.mem_nhds hu
  have hsource : c.chart.symm u ∈ c.chart.source := c.chart.map_target hu
  have hd := c.source_subset hsource
  have hfOpen : IsOpen (range (finiteInclusion s)) := (finiteInclusion_openEmbedding s).isOpen_range
  have htz : ∀ᶠ v in 𝓝 u, v ∈ c.chart.target ∧ c.chart.symm v ∈ range (finiteInclusion s) :=
    (c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target hfOpen).mem_nhds ⟨hu, hf⟩
  have hcoord (v : ℂ) (hv : v ∈ c.chart.target) := chart_coordinate_inverse c hv
  change HasDerivAt z (omega c u * w u) u
  cases hk : c.kind with
  | finite =>
    have hid : z =ᶠ[𝓝 u] id := Filter.mem_of_superset htarget fun v hv => by
      have h := hcoord v hv
      rw [hk] at h
      exact h
    have hω : omega c u = 1 / w u := by
      unfold omega ClCurveSpec.omega
      rw [hk]
      rfl
    rw [hω, div_mul_cancel₀ _ hw]
    exact (hasDerivAt_id u).congr_of_eventuallyEq hid
  | branch =>
    have hid : w =ᶠ[𝓝 u] id := Filter.mem_of_superset htarget fun v hv => by
      have h := hcoord v hv
      rw [hk] at h
      exact h
    have hz : DifferentiableAt ℂ z u := by
      have h := c.first_analytic u hu
      rw [hk] at h
      exact h.differentiableAt
    have hQz : HasDerivAt (fun v => quartic s (z v))
        (deriv (quartic s) (z u) * deriv z u) u :=
      (quartic_analytic s (z u)).differentiableAt.hasDerivAt.comp u hz.hasDerivAt
    have hEq : (fun v => quartic s (z v)) =ᶠ[𝓝 u] (fun v => w v ^ 2) := by
      filter_upwards [htz] with v hv
      obtain ⟨p, hp⟩ := hv.2
      simp only [z, w, ← hp]
      exact p.property.symm
    have hwD := ((hasDerivAt_id u).congr_of_eventuallyEq hid).pow 2
    have he := hQz.deriv.symm.trans (hEq.deriv_eq.trans hwD.deriv)
    change deriv (quartic s) (z u) * deriv z u = _ at he
    have hQ : deriv (quartic s) (z u) ≠ 0 := by
      rw [hk] at hd
      exact hd.2
    have hω : omega c u = 2 / deriv (quartic s) (z u) := by
      unfold omega ClCurveSpec.omega
      rw [hk]
      rfl
    have hD : deriv z u = omega c u * w u := by
      apply (mul_right_inj' hQ).mp
      rw [he, hω]
      push_cast
      field_simp [hQ]
    rw [← hD]
    exact hz.hasDerivAt
  | reciprocal =>
    let t (v : ℂ) := (reciprocalCoordinates s (c.chart.symm v)).1
    let V (v : ℂ) := (reciprocalCoordinates s (c.chart.symm v)).2
    have hid : t =ᶠ[𝓝 u] id := Filter.mem_of_superset htarget fun v hv => by
      have h := hcoord v hv
      rw [hk] at h
      exact h
    have hrec (v : ℂ) (hv : v ∈ c.chart.target) :
        c.chart.symm v ∈ range (reciprocalInclusion s) := by
      have h := c.source_subset (c.chart.map_target hv)
      rw [hk] at h
      exact h.1
    have hov := overlap_finite hf (hrec u hu)
    have ht : t u ≠ 0 := hov.2.1
    have hv : V u ≠ 0 := by
      rw [hk] at hd
      exact hd.2
    have hEq : z =ᶠ[𝓝 u] (fun v => (t v)⁻¹) := by
      filter_upwards [htz] with v h
      exact congrArg Prod.fst (overlap_finite h.2 (hrec v h.1)).2.2.2
    have hD := ((hasDerivAt_id u).congr_of_eventuallyEq hid).inv ht
    have hω : omega c u = -1 / V u := by
      unfold omega ClCurveSpec.omega
      rw [hk]
      rfl
    have hW : w u = V u / t u ^ 2 := congrArg Prod.snd hov.2.2.2
    have hval : omega c u * w u = -(1 : ℂ) / t u ^ 2 := by
      rw [hω, hW]
      field_simp
    rw [hval]
    exact hD.congr_of_eventuallyEq hEq

private theorem different_chart_finite {s : Roots} {k l : ChartKind} {x : Curve s}
    (h : k ≠ l) (hk : x ∈ chartDomain s k) (hl : x ∈ chartDomain s l) :
    x ∈ range (finiteInclusion s) ∧ (finiteCoordinates s x).2 ≠ 0 := by
  have fromRecip (hf : x ∈ range (finiteInclusion s)) (hr : x ∈ chartDomain s .reciprocal) :
      x ∈ range (finiteInclusion s) ∧ (finiteCoordinates s x).2 ≠ 0 := by
    refine ⟨hf, ?_⟩
    have hv := congrArg Prod.snd (overlap_finite hf hr.1).2.2.2
    rw [hv]
    exact div_ne_zero hr.2 (pow_ne_zero _ (overlap_finite hf hr.1).2.1)
  cases k <;> cases l
  all_goals first | exact (h rfl).elim | exact hk | exact hl |
    exact fromRecip hk.1 hl | exact fromRecip hl.1 hk

theorem omega_compatible : ClCurveSpec.omega_compatible_type := by
  intro s c d u hu
  let U := transitionDomain c d
  have hU : IsOpen U :=
    c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target d.chart.open_source
  have hu' : d.chart (c.chart.symm u) ∈ d.chart.target := d.chart.map_source hu.2
  have hsame (v : ℂ) (hv : v ∈ U) : d.chart.symm (transition c d v) = c.chart.symm v :=
    d.chart.left_inv hv.2
  change omega c u = omega d (transition c d u) * deriv (transition c d) u
  by_cases h : c.kind = d.kind
  · have he : transition c d =ᶠ[𝓝 u] id := by
      filter_upwards [hU.mem_nhds hu] with v hv
      exact (d.coordinate_eq hv.2).trans (by
        rw [← h]
        exact chart_coordinate_inverse c hv.1)
    rw [he.deriv_eq, (hasDerivAt_id u).deriv, mul_one]
    unfold omega ClCurveSpec.omega
    rw [hsame u hu, h]
  · have ⟨hf, hw⟩ := different_chart_finite h (c.source_subset (c.chart.map_target hu.1))
      (d.source_subset hu.2)
    have hdc := finite_derivative c hu.1 hf hw
    have hsymm := d.chart.left_inv hu.2
    have hdd := finite_derivative d hu' (by rwa [hsymm]) (by rwa [hsymm])
    have ht := (transition_analytic s c d u hu).differentiableAt.hasDerivAt
    have hD := hdd.comp u ht
    have hEq : (fun v => (finiteCoordinates s (c.chart.symm v)).1) =ᶠ[𝓝 u]
        ((fun v => (finiteCoordinates s (d.chart.symm v)).1) ∘ transition c d) := by
      filter_upwards [hU.mem_nhds hu] with v hv
      exact (congrArg (fun x => (finiteCoordinates s x).1) (hsame v hv)).symm
    have he := hdc.deriv.symm.trans (hEq.deriv_eq.trans hD.deriv)
    rw [hsymm] at he
    apply (mul_left_inj' hw).mp
    exact he.trans (by
      change omega d (transition c d u) * _ * _ = _
      ac_rfl)

end YeChenII.ClCurve
