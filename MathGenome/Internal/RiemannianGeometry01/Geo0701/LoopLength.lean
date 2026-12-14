import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LoopLength
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0101
import MathGenome.Internal.RiemannianGeometry01.Geo0701.FreeLoops
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LengthLaws

set_option autoImplicit false

namespace Geo0701.LoopLength

open Set unitInterval
open scoped ENNReal BigOperators
open SmoothManifolds.AtlasData P202.MetricData P202.CompleteExponentialData
open P202.CurveData
open P202.Geometry

universe u v w

noncomputable abbrev arcLength : Specs.arcLengthType.{u,v} := Specs.arcLength

private theorem arcLength_eq_eVariationOn
    {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (d : MetricSpace M) (hd : ∀ x y, @dist M d.toDist x y = lengthDistance g x y)
    {A : Type v} [LinearOrder A] (f : A → M) (s : Set A) :
    arcLength g f s =
      @eVariationOn A _ M d.toUniformSpace.toTopologicalSpace
        d.toPseudoMetricSpace.toPseudoEMetricSpace.toWeakPseudoEMetricSpace f s := by
  unfold arcLength Specs.arcLength eVariationOn
  congr 1
  funext p
  apply Finset.sum_congr rfl
  intro i _
  rw [@edist_dist M d.toPseudoMetricSpace, hd]

theorem loop_length : Specs.loop_lengthType.{u} := by
  intro n M _ _ S g α
  obtain ⟨d, _, hd⟩ := C0101.lengthDistance_metric g
  exact (FreeLoops.length_eq_eVariationOn g α d hd).trans
    (arcLength_eq_eVariationOn g d hd _ _).symm

theorem subarc_add : Specs.subarc_addType.{u,v} := by
  intro n M _ _ S g A _ f a b c hab hbc
  obtain ⟨d, _, hd⟩ := C0101.lengthDistance_metric g
  simp_rw [arcLength_eq_eVariationOn g d hd]
  let : TopologicalSpace M := d.toUniformSpace.toTopologicalSpace
  let : WeakPseudoEMetricSpace M :=
    d.toPseudoMetricSpace.toPseudoEMetricSpace.toWeakPseudoEMetricSpace
  simpa only [univ_inter] using
    (eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)).symm

theorem subdivision : Specs.subdivisionType.{u,v} := by
  intro n M _ _ S g A _ f t ht k
  obtain ⟨d, _, hd⟩ := C0101.lengthDistance_metric g
  simp_rw [arcLength_eq_eVariationOn g d hd]
  let : TopologicalSpace M := d.toUniformSpace.toTopologicalSpace
  let : WeakPseudoEMetricSpace M :=
    d.toPseudoMetricSpace.toPseudoEMetricSpace.toWeakPseudoEMetricSpace
  exact (eVariationOn.sum' f ht (n := k)).symm

theorem monotone_parameter : Specs.monotone_parameterType.{u,v,w} := by
  intro n M _ _ S g A _ B _ f h φ s hφ heq
  obtain ⟨d, _, hd⟩ := C0101.lengthDistance_metric g
  simp_rw [arcLength_eq_eVariationOn g d hd]
  let : TopologicalSpace M := d.toUniformSpace.toTopologicalSpace
  let : WeakPseudoEMetricSpace M :=
    d.toPseudoMetricSpace.toPseudoEMetricSpace.toWeakPseudoEMetricSpace
  exact (eVariationOn.eq_of_eqOn heq).trans (eVariationOn.comp_eq_of_monotoneOn f φ hφ)

theorem constant_arc : Specs.constant_arcType.{u,v} := by
  intro n M _ _ S g A _ f s hs
  obtain ⟨d, _, hd⟩ := C0101.lengthDistance_metric g
  simp_rw [arcLength_eq_eVariationOn g d hd]
  let : TopologicalSpace M := d.toUniformSpace.toTopologicalSpace
  let : WeakPseudoEMetricSpace M :=
    d.toPseudoMetricSpace.toPseudoEMetricSpace.toWeakPseudoEMetricSpace
  exact eVariationOn.constant_on hs

theorem cyclic_concat : Specs.cyclic_concatType.{u} := by
  intro n M _ _ S g α k t ht h0 hk e φ hφ hr he
  have hI : Icc (t 0) (t k) = univ := by rw [h0, hk, ← unitInterval.univ_eq_Icc]
  rw [loop_length]
  refine ((congrArg (Specs.arcLength g (fun s : I => α.2 s)) hI.symm).trans
    (subdivision g _ t ht k)).trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := monotone_parameter g (fun s : I => α.2 s) (e i) (φ i) univ
    ((hφ i (Finset.mem_range.mp hi)).monotoneOn univ)
    (fun s _ => he i (Finset.mem_range.mp hi) s)
  rw [image_univ, hr i (Finset.mem_range.mp hi)] at h
  exact h.symm

theorem reparam_length : Specs.reparam_lengthType.{u} := by
  intro n M _ _ S g α β φ hφ h0 h1 he
  have hsurj : φ '' (univ : Set I) = univ := by
    apply eq_univ_of_univ_subset
    have hi := intermediate_value_Icc (show (0 : I) ≤ 1 from bot_le)
      φ.continuous.continuousOn
    rwa [h0, h1, ← unitInterval.univ_eq_Icc] at hi
  rw [loop_length, loop_length,
    monotone_parameter g (fun t : I => α.2 t) (fun t : I => β.2 t) φ univ
      (hφ.monotoneOn univ) (fun t _ => he t), hsurj]

private theorem loop_endpoints {X : Type u} [TopologicalSpace X] (α : FreeLoops.Loop X) :
    α.2 0 = α.2 1 := α.2.source.trans α.2.target.symm

theorem reparam_homotopic : Specs.reparam_homotopicType.{u} := by
  intro X _ α β φ _ h0 h1 he
  let param (p : I × I) : ℝ :=
    (1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ) * (φ p.2 : ℝ)
  have hparam : Continuous param := by dsimp [param]; fun_prop
  let H : C(I × I, X) :=
    ⟨fun p => α.2 (projIcc 0 1 zero_le_one (param p)),
      α.2.continuous.comp (continuous_projIcc.comp hparam)⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro t
    change α.2 (projIcc 0 1 zero_le_one (param (0, t))) = _
    have hh : param (0, t) = (t : ℝ) := by simp [param]
    rw [hh, projIcc_of_mem zero_le_one t.property]
  · intro t
    change α.2 (projIcc 0 1 zero_le_one (param (1, t))) = _
    have hh : param (1, t) = (φ t : ℝ) := by simp [param]
    rw [hh, projIcc_of_mem zero_le_one (φ t).property, he]
  · intro s
    change α.2 (projIcc 0 1 zero_le_one (param (s, 0))) =
      α.2 (projIcc 0 1 zero_le_one (param (s, 1)))
    have ha : param (s, 0) = 0 := by simp [param, h0]
    have hb : param (s, 1) = 1 := by simp [param, h1]
    rw [ha, hb, projIcc_left, projIcc_right]
    exact loop_endpoints α

/-- Collapse a constant interval by measuring only the parameter outside it. -/
theorem delete_constant_subarc : Specs.delete_constant_subarcType.{u} := by
  intro n M _ _ S g α a b hab hconst
  have hmin (t : I) : (0 : ℝ) ≤ t := t.property.1
  have hmax (t : I) : (t : ℝ) ≤ 1 := t.property.2
  by_cases hwhole : a = 0 ∧ b = 1
  · let β : FreeLoops.Loop M := FreeLoops.constant (α.2 a)
    let φ : C(I, I) := ContinuousMap.id I
    have he (t : I) : α.2 t = β.2 (φ t) :=
      hconst t ⟨hwhole.1.symm ▸ (bot_le : (0 : I) ≤ t),
        hwhole.2.symm ▸ (le_top : t ≤ (1 : I))⟩
    refine ⟨β, φ, monotone_id, rfl, rfl, he, ?_,
      reparam_homotopic β α φ monotone_id rfl rfl he,
      (reparam_length g β α φ monotone_id rfl rfl he).symm⟩
    exact fun h => (h.elim (fun h => h hwhole.1) (fun h => h hwhole.2)).elim
  let F (t : I) : ℝ := min (t : ℝ) a + max ((t : ℝ) - b) 0
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hmono : Monotone F := by
    intro x y hxy
    have hxy' : (x : ℝ) ≤ y := hxy
    exact add_le_add (min_le_min_right _ hxy') (max_le_max_right _ (sub_le_sub_right hxy' _))
  have h0 : F 0 = 0 := by simp [F, min_eq_left (hmin a), max_eq_right (by linarith [hmin b] : -(b : ℝ) ≤ 0)]
  have h1 : F 1 = (a : ℝ) + (1 - b) := by
    simp [F, min_eq_right (hmax a), max_eq_left (sub_nonneg.mpr (hmax b))]
  have hpos : 0 < F 1 := by
    rw [h1]
    by_contra! hh
    have ha : (a : ℝ) = 0 := by linarith [hmin a, hmax b]
    have hb : (b : ℝ) = 1 := by linarith [hmin a, hmax b]
    exact hwhole ⟨(Subtype.ext ha), (Subtype.ext hb)⟩
  let φ : C(I, I) :=
    ⟨fun t => ⟨F t / F 1, div_nonneg (h0 ▸ hmono (bot_le : (0 : I) ≤ t)) hpos.le,
      (div_le_one hpos).mpr (hmono (le_top : t ≤ (1 : I)))⟩,
      (hF.div_const _).subtype_mk _⟩
  have hφ : Monotone φ := fun _ _ hxy => div_le_div_of_nonneg_right (hmono hxy) hpos.le
  have hφ0 : φ 0 = 0 := Subtype.ext (by change F 0 / F 1 = 0; rw [h0, zero_div])
  have hφ1 : φ 1 = 1 := Subtype.ext (by change F 1 / F 1 = 1; exact div_self hpos.ne')
  have hflat (x : I) (hx : x ∈ Icc a b) : F x = a := by
    have hax : (a : ℝ) ≤ x := hx.1
    have hxb : (x : ℝ) ≤ b := hx.2
    simp [F, min_eq_right hax, max_eq_right (sub_nonpos.mpr hxb)]
  have hfiber_le (x y : I) (hxy : x ≤ y) (he : φ x = φ y) :
      x = y ∨ (x ∈ Icc a b ∧ y ∈ Icc a b) := by
    have hxy' : (x : ℝ) ≤ y := hxy
    have heF : F x = F y := by
      have hh : F x / F 1 = F y / F 1 := congrArg Subtype.val he
      exact (div_left_inj' hpos.ne').mp hh
    have hleft : min (x : ℝ) a = min (y : ℝ) a := by
      have hm := min_le_min_right (a : ℝ) hxy'
      have hn := max_le_max_right (0 : ℝ) (sub_le_sub_right hxy' (b : ℝ))
      dsimp [F] at heF
      linarith
    have hright : max ((x : ℝ) - b) 0 = max ((y : ℝ) - b) 0 := by
      dsimp [F] at heF
      linarith
    rcases hxy.lt_or_eq with hlt | he
    · right
      have hx : a ≤ x := by
        by_contra! hn
        have hn' : (x : ℝ) < a := hn
        have hlt' : (x : ℝ) < y := hlt
        exact (lt_min hlt' hn').ne (by rwa [min_eq_left hn'.le] at hleft)
      have hy : y ≤ b := by
        by_contra! hn
        have hn' : (b : ℝ) < y := hn
        have hlt' : (x : ℝ) < y := hlt
        have hlt'' : max ((x : ℝ) - b) 0 < (y : ℝ) - b :=
          max_lt (sub_lt_sub_right hlt' _) (sub_pos.mpr hn')
        exact hlt''.ne (by rwa [max_eq_left (sub_nonneg.mpr hn'.le)] at hright)
      exact ⟨⟨hx, hxy.trans hy⟩, ⟨hx.trans hxy, hy⟩⟩
    · exact Or.inl he
  have hfiber (x y : I) : φ x = φ y ↔ x = y ∨ (x ∈ Icc a b ∧ y ∈ Icc a b) := by
    constructor
    · intro he
      rcases le_total x y with hxy | hyx
      · exact hfiber_le x y hxy he
      · simpa only [eq_comm, and_comm] using hfiber_le y x hyx he.symm
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · apply Subtype.ext
        change F x / F 1 = F y / F 1
        rw [hflat x hx, hflat y hy]
  have hsurj : Function.Surjective φ := by
    intro t
    have hi := intermediate_value_Icc (show (0 : I) ≤ 1 from bot_le)
      φ.continuous.continuousOn
    rw [hφ0, hφ1, ← unitInterval.univ_eq_Icc] at hi
    obtain ⟨s, _, hs⟩ := hi (mem_univ t)
    exact ⟨s, hs⟩
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hsurj φ.continuous
  have hfactor : Function.FactorsThrough α.2.toContinuousMap φ := by
    intro x y hxy
    rcases (hfiber x y).mp hxy with rfl | ⟨hx, hy⟩
    · rfl
    · exact (hconst x hx).trans (hconst y hy).symm
  let f := hquot.lift α.2.toContinuousMap hfactor
  have he (t : I) : f (φ t) = α.2 t :=
    DFunLike.congr_fun (hquot.lift_comp α.2.toContinuousMap hfactor) t
  let β : FreeLoops.Loop M :=
    ⟨α.1, { toContinuousMap := f
            source' := by
              change f 0 = α.1
              rw [← hφ0, he]
              exact α.2.source
            target' := by
              change f 1 = α.1
              rw [← hφ1, he]
              exact α.2.target }⟩
  have he' (t : I) : α.2 t = β.2 (φ t) := (he t).symm
  exact ⟨β, φ, hφ, hφ0, hφ1, he', fun _ => hfiber,
    reparam_homotopic β α φ hφ hφ0 hφ1 he',
    (reparam_length g β α φ hφ hφ0 hφ1 he').symm⟩

private theorem rotation_start {X : Type u} [TopologicalSpace X] (α : FreeLoops.Loop X) (r : I) :
    Specs.rotationValue α r 0 = α.2 r := by
  simp [Specs.rotationValue, r.property.2, projIcc_of_mem zero_le_one r.property]

private theorem rotation_finish {X : Type u} [TopologicalSpace X] (α : FreeLoops.Loop X) (r : I) :
    Specs.rotationValue α r 1 = α.2 r := by
  by_cases hr : r = 0
  · subst r
    simp [Specs.rotationValue, projIcc_right, Path.source, Path.target]
  · have hpos : 0 < (r : ℝ) :=
      lt_of_le_of_ne r.property.1 (unitInterval.coe_ne_zero.mpr hr).symm
    simp [Specs.rotationValue, not_le.mpr (by linarith : 1 < (r : ℝ) + 1),
      projIcc_of_mem zero_le_one r.property]

private theorem continuous_rotation {X : Type u} [TopologicalSpace X] (α : FreeLoops.Loop X) :
    Continuous (fun p : I × I => Specs.rotationValue α p.1 p.2) := by
  let f (p : I × I) : ℝ := (p.1 : ℝ) + p.2
  have hf : Continuous f := by dsimp [f]; fun_prop
  change Continuous fun p : I × I => if f p ≤ 1 then
    α.2 (projIcc 0 1 zero_le_one (f p)) else α.2 (projIcc 0 1 zero_le_one (f p - 1))
  apply Continuous.if_le
    (α.2.continuous.comp (continuous_projIcc.comp hf))
    (α.2.continuous.comp (continuous_projIcc.comp (hf.sub continuous_const))) hf continuous_const
  intro p hp
  change α.2 (projIcc 0 1 zero_le_one (f p)) =
    α.2 (projIcc 0 1 zero_le_one (f p - 1))
  rw [hp, sub_self, projIcc_right, projIcc_left]
  exact (loop_endpoints α).symm

theorem rotate : Specs.rotateType.{u} := by
  intro X _ α r
  let f : C(I, X) :=
    ⟨fun t => Specs.rotationValue α r t,
      (continuous_rotation α).comp (continuous_const.prodMk continuous_id)⟩
  let β : FreeLoops.Loop X :=
    ⟨α.2 r, { toContinuousMap := f
              source' := rotation_start α r
              target' := rotation_finish α r }⟩
  let param (s : I) := projIcc 0 1 zero_le_one ((s : ℝ) * (r : ℝ))
  have hparam : Continuous param :=
    continuous_projIcc.comp (continuous_subtype_val.mul continuous_const)
  have ha : param 0 = 0 := by simp [param, projIcc_left]
  have hb : param 1 = r := by simp [param, projIcc_of_mem zero_le_one r.property]
  refine ⟨β, fun _ => rfl, ⟨⟨fun p => Specs.rotationValue α (param p.1) p.2,
    (continuous_rotation α).comp ((hparam.comp continuous_fst).prodMk continuous_snd)⟩,
    ?_, ?_, ?_⟩⟩
  · intro t
    change Specs.rotationValue α (param 0) t = _
    simp [ha, Specs.rotationValue, t.property.2, projIcc_of_mem zero_le_one t.property]
  · intro t
    change Specs.rotationValue α (param 1) t = Specs.rotationValue α r t
    rw [hb]
  · intro s
    exact (rotation_start α (param s)).trans (rotation_finish α (param s)).symm

private theorem monotone_image_Icc {f : I → I} (hf : Monotone f) (hc : Continuous f)
    {a b : I} (hab : a ≤ b) : f '' Icc a b = Icc (f a) (f b) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc hab hc.continuousOn)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hf hx.1, hf hx.2⟩

theorem rotate_length : Specs.rotate_lengthType.{u} := by
  intro n M _ _ S g α β r heq
  let l (t : I) := projIcc 0 1 zero_le_one ((r : ℝ) + t)
  let h (t : I) := projIcc 0 1 zero_le_one ((r : ℝ) + t - 1)
  have hl : Monotone l := fun a b hab =>
    monotone_projIcc zero_le_one (add_le_add_right (show (a : ℝ) ≤ b from hab) _)
  have hh : Monotone h := fun a b hab => monotone_projIcc zero_le_one
    (sub_le_sub_right (add_le_add_right (show (a : ℝ) ≤ b from hab) _) _)
  have hcl : Continuous l :=
    continuous_projIcc.comp (continuous_const.add continuous_subtype_val)
  have hch : Continuous h :=
    continuous_projIcc.comp ((continuous_const.add continuous_subtype_val).sub continuous_const)
  have hcut : (r : ℝ) + (σ r : ℝ) = 1 := by rw [coe_symm_eq]; ring
  have hl0 : l 0 = r := by simp [l, projIcc_of_mem zero_le_one r.property]
  have hl1 : l (σ r) = 1 := by simp [l, projIcc_right]
  have hh0 : h (σ r) = 0 := by simp [h, projIcc_left]
  have hh1 : h 1 = r := by simp [h, projIcc_of_mem zero_le_one r.property]
  have hleft : EqOn (fun t : I => β.2 t) ((fun t : I => α.2 t) ∘ l) (Icc 0 (σ r)) := by
    intro t ht
    change β.2 t = α.2 (l t)
    have ht' : (t : ℝ) ≤ σ r := ht.2
    have hle : (r : ℝ) + t ≤ 1 := by linarith
    rw [heq, Specs.rotationValue, ite_eq_left hle]
  have hright : EqOn (fun t : I => β.2 t) ((fun t : I => α.2 t) ∘ h) (Icc (σ r) 1) := by
    intro t ht
    change β.2 t = α.2 (h t)
    have ht' : (σ r : ℝ) ≤ t := ht.1
    have hle : 1 ≤ (r : ℝ) + t := by linarith
    rcases hle.eq_or_lt with he | he
    · rw [heq, Specs.rotationValue, ite_eq_left he.ge]
      dsimp only [h]
      rw [← he, sub_self, projIcc_right, projIcc_left]
      exact (loop_endpoints α).symm
    · rw [heq, Specs.rotationValue, ite_eq_right he.not_ge]
  have hL := monotone_parameter g (fun t : I => α.2 t) (fun t : I => β.2 t)
    l _ (hl.monotoneOn _) hleft
  have hR := monotone_parameter g (fun t : I => α.2 t) (fun t : I => β.2 t)
    h _ (hh.monotoneOn _) hright
  rw [monotone_image_Icc hl hcl (show (0 : I) ≤ σ r from bot_le), hl0, hl1] at hL
  rw [monotone_image_Icc hh hch (show σ r ≤ (1 : I) from le_top), hh0, hh1] at hR
  have left (s : I) : (0 : I) ≤ s := bot_le
  have right (s : I) : s ≤ (1 : I) := le_top
  rw [loop_length, loop_length, unitInterval.univ_eq_Icc,
    subarc_add g (fun t : I => β.2 t) (left _) (right _), hL, hR, add_comm]
  exact (subarc_add g (fun t : I => α.2 t) (left r) (right r)).symm

theorem normalize_length : Specs.normalize_lengthType.{u} := by
  intro n M _ _ S g a b hab γ hγ f heq
  let φ : I → ℝ := fun t => (iccHomeoI a b hab).symm t
  have hφ : Monotone φ := (FreeLoops.affineParameter hab).monotone
  have hr : φ '' univ = Icc a b := by
    ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ((iccHomeoI a b hab).symm t).property
    · intro hx
      refine ⟨iccHomeoI a b hab ⟨x, hx⟩, mem_univ _, ?_⟩
      exact congrArg Subtype.val ((iccHomeoI a b hab).symm_apply_apply ⟨x, hx⟩)
  rw [loop_length, monotone_parameter g f _ φ univ (hφ.monotoneOn univ), hr]
  intro t _
  exact heq ((iccHomeoI a b hab).symm t)

theorem piecewiseC1_bound : Specs.piecewiseC1_boundType.{u} := by
  intro n M _ _ S g a b c
  unfold Specs.arcLength
  refine iSup_le fun ⟨k, ⟨t, ht, hm⟩⟩ => ?_
  let sub := PiecewiseCurves.restrict c (t 0) (t k) (hm 0).1 (ht (Nat.zero_le k)) (hm k).2
  let nodes : Fin (k + 1) → ℝ := fun i => t i
  obtain ⟨e, he, hsum⟩ :=
    LengthLaws.subdivision_length_exists g sub nodes (fun _ _ hij => ht hij) rfl rfl
  calc
    _ = ∑ i : Fin k, ENNReal.ofReal (lengthDistance g (c (nodes i.succ)) (c (nodes i.castSucc))) := by
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        ENNReal.ofReal (lengthDistance g (c (t (i + 1))) (c (t i)))) k).symm
    _ ≤ ∑ i : Fin k, ENNReal.ofReal (P202.CurveData.length g (e i)) := by
      refine Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_
      rw [CompleteExponentialMinimizers.lengthDistance_comm, ← show sub (nodes i.castSucc) =
        c (nodes i.castSucc) from rfl, ← show sub (nodes i.succ) = c (nodes i.succ) from rfl,
        ← he i (nodes i.castSucc), ← he i (nodes i.succ)]
      exact CompleteExponentialMinimizers.lengthDistance_le_length g (e i)
    _ = ENNReal.ofReal (P202.CurveData.length g sub) := by
      rw [hsum, ENNReal.ofReal_sum_of_nonneg fun i _ => LengthDistance.length_nonneg g (e i)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (NormalMinimality.length_restrict_le g c (hm 0).1 (ht (Nat.zero_le k)) (hm k).2)

theorem minimizing_edges : Specs.minimizing_edgesType.{u} := by
  intro n M _ _ S g a b c k t ht h0 hk e he hmin
  have hlen : P202.CurveData.length g c =
      ∑ i : Fin k, lengthDistance g (c (t i.castSucc)) (c (t i.succ)) := by
    rw [LengthLaws.subdivision_length g c t ht h0 hk e he]
    exact Finset.sum_congr rfl fun i _ => hmin i
  refine ⟨le_antisymm ?_ ?_, hlen⟩
  · exact (piecewiseC1_bound g c).trans
      (by rw [hlen, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        CompleteExponentialMinimizers.lengthDistance_nonneg g _ _])
  · let p : ℕ → ℝ := fun j => t ⟨min j k, Nat.lt_succ_of_le (min_le_right j k)⟩
    have hp : Monotone p := fun i j hij => ht (min_le_min_right k hij)
    have hp0 : p 0 = a := by simpa [p] using h0
    have hpk : p k = b := by simpa [p, Fin.last] using hk
    have hmem (i : ℕ) : p i ∈ Icc a b := by
      refine ⟨?_, ?_⟩
      · rw [← hp0]
        exact hp (Nat.zero_le i)
      · rw [← hpk]
        apply ht
        change min i k ≤ min k k
        simp
    unfold Specs.arcLength
    refine le_iSup_of_le ⟨k, p, hp, hmem⟩ ?_
    apply le_of_eq
    calc
      _ = ∑ i : Fin k,
          ENNReal.ofReal (lengthDistance g (c (p (i + 1))) (c (p i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h₁ : min (i : ℕ) k = i := min_eq_left i.isLt.le
        have h₂ : min ((i : ℕ) + 1) k = (i : ℕ) + 1 :=
          min_eq_left (Nat.succ_le_of_lt i.isLt)
        rw [CompleteExponentialMinimizers.lengthDistance_comm]
        have hcast : p i = t i.castSucc := congrArg t (Fin.ext h₁)
        have hsucc : p ((i : ℕ) + 1) = t i.succ := congrArg t (Fin.ext h₂)
        rw [hcast, hsucc]
      _ = _ := Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        ENNReal.ofReal (lengthDistance g (c (p (i + 1))) (c (p i)))) k

end Geo0701.LoopLength
