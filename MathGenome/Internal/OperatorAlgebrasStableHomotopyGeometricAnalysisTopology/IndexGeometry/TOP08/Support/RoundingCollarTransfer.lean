import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RoundingCollarTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison

noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology TopologicalSpace Filter JointTopology.HandleData SmoothManifolds.ModelData
open IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.Surgery IndexGeometry.TOP08.Surgery.Rounding
namespace IndexGeometry.TOP08.CollarTransfer

variable {M : Space} {p q : ℕ} {A : Datum M p q} (G : Germs A)
variable {d : ℕ} {s : Set (Euclidean d)} {x : s}

lemma chart_congr {N : Space} {f g : s → N} (h : charts N.presentation s f x)
    (e : f =ᶠ[𝓝 x] g) : charts N.presentation s g x := by
  refine ⟨h.1.congr e,fun c hc hx => ?_⟩
  rw [← e.eq_of_nhds] at hx
  obtain ⟨U,ho,hu,F,hF,he⟩ := h.2 c hc hx
  refine ⟨U,ho,hu,F,hF,he.trans ?_⟩
  filter_upwards [e] with y hy using congrArg (fun z => (c z).val) hy

lemma half_ray_horizontal {r t : ℝ} (ht : t ∈ Icc 0 Real.pi)
    (he : (ray r (1/2*t)).2 = 0) :
    (ray r (1/2*t)).1 = (ray r t).1 ∧ (ray r t).1 = r := by
  change r * Real.sin (1/2*t) = 0 at he
  by_cases hr : r = 0
  · simp [ray,hr]
  have hz : t = 0 := by
    by_contra hn
    have h := Real.sin_pos_of_pos_of_lt_pi (x := 1/2*t)
      (by linarith [lt_of_le_of_ne ht.1 (Ne.symm hn)]) (by linarith [ht.2,Real.pi_pos])
    exact (mul_ne_zero hr h.ne') he
  simp [ray,hz]

theorem topSlice : TopSliceType := by
  intro M p q A G hc casesOn d s f x safe
  constructor
  · intro h
    classical
    by_cases hb : f x ∈ M.model.boundary M
    · rw [← G.full] at hb
      obtain ⟨z,hz⟩ := hb
      let c := G.product
      let t : Ico (0 : ℝ) c.width := ⟨0,le_rfl,c.positive⟩
      let j := fun u : G.B × Ico (0 : ℝ) c.width => c.enter (u.1,u.2.val)
      have hj := (Atlas.collars _ _ G.side c).2.2
      have hx : j (z,t) = f x := (c.zero z).trans hz
      let g := fun y : s => if e : f y ∈ range j then e.choose else (z,t)
      have eq : j ∘ g =ᶠ[𝓝 x] f := by
        filter_upwards [h.1.eventually (hj.1.isOpen_range.eventually_mem
          (show f x ∈ range j from ⟨_,hx⟩))] with y hy
        change j (g y) = f y
        rw [show g y = hy.choose from dite_eq_left hy]
        exact hy.choose_spec
      have eg : g x = (z,t) := hj.1.injective (eq.eq_of_nhds.trans hx.symm)
      have hg := (hj.2 _ d s g x rfl).mpr (chart_congr h eq.symm)
      let r := fun y => (g y).2.val
      have hr : Atlas.Plot r x := hg.2
      have h0 : r x = 0 := by simp [r,eg,t]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨true,Prod.fst ∘ g,r,fun _ => 0,hg.1,h0,?_,?_⟩)))
      · apply hr.comp isOpen_univ (mem_univ _) (H := fun a => (a,(0:ℝ)))
          (contDiff_id.prodMk contDiff_const).contDiffOn
        simp [Function.comp_def,ray]
      · filter_upwards [eq,hr.cont.eventually (gt_mem_nhds (show r x < 1 by rw [h0]; norm_num))]
          with y hy h1
        refine ⟨⟨(g y).2.property.1,lt_min (g y).2.property.2 h1⟩,⟨le_rfl,Real.pi_pos.le⟩,
          1,by simp [ray],?_⟩
        change j (g y) = f y at hy
        simp only [Function.comp_apply, ray,mul_zero,Real.cos_zero,mul_one,← hy]
        rfl
    · exact Or.inl ⟨fun y => (f y,1),fun _ => safe,fun e => (hb e).elim,
        ⟨h,univ,isOpen_univ,trivial,fun _ => 1,contDiff_const.contDiffOn,EventuallyEq.rfl⟩,
        EventuallyEq.rfl⟩

  intro h
  rcases casesOn (f := fun y => (f y,1)) (fun _ => safe) h with
    h|⟨top,g,r,t,hg,h0,hp,he⟩
  · exact h.1
  have hz := he.self_of_nhds
  obtain ⟨b,hb,eb⟩ := hz.2.2
  have eb0 : (1 : unitInterval) = b := congrArg Prod.snd (hc.injective eb)
  cases top
  case false => simp [← eb0,ray,h0] at hb
  case true =>
    let c := G.product
    have eq : ∀ᶠ y in 𝓝 x, r y ∈ Ico 0 c.width ∧
        (ray (r y) (t y)).1 = r y ∧ c.enter (g y,r y) = f y := by
      filter_upwards [he] with y hy
      obtain ⟨v,hv,ev⟩ := hy.2.2
      have e := hc.injective ev
      have ev0 : (1 : unitInterval) = v := congrArg Prod.snd e
      have h2 : (ray (r y) (1/2*t y)).2 = 0 := by
        rw [← ev0] at hv
        change (1:ℝ) = 1 - _ at hv
        exact sub_eq_self.mp hv.symm
      have h1 := half_ray_horizontal hy.2.1 h2
      refine ⟨⟨hy.1.1,lt_of_lt_of_le hy.1.2 (min_le_left _ _)⟩,h1.2,?_⟩
      rw [← h1.1.trans h1.2]
      exact (congrArg Prod.fst e).symm
    classical
    let v := fun y => if e : r y ∈ Ico 0 c.width then (⟨r y,e⟩ : Ico (0:ℝ) c.width)
      else ⟨0,le_rfl,c.positive⟩
    have hv : ∀ᶠ y in 𝓝 x, (v y).val = r y := by
      filter_upwards [eq] with y hy
      simp only [v,dite_eq_left hy.1]
    have hp' : Atlas.Plot (fun y => (v y).val) x := by
      apply Atlas.Plot.comp (g := fun y => ray (r y) (t y)) hp isOpen_univ (mem_univ _)
        contDiff_fst.contDiffOn
      filter_upwards [eq,hv] with y hy hy' using hy.2.1.trans hy'.symm
    apply chart_congr (( (Atlas.collars _ _ G.side c).2.2.2 _ d s
      (fun y => (g y,v y)) x rfl).mp ⟨hg,hp'⟩)
    filter_upwards [eq,hv] with y hy hy'
    change c.enter (g y,(v y).val) = f y
    rw [hy',hy.2.2]

variable (P : Presentation A G)

/-- A patch avoiding the attachment is saturated on the retained face alone. -/
lemma patch_open (U : Opens M) (hu : (↑U : Set M) ⊆ (range A.a)ᶜ)
    (j : U → P.N) (hj : ∀ x, j x = P.level (keep A ⟨x.val, by
      rintro ⟨z,_,e⟩
      exact hu x.property ⟨z,e⟩⟩)) : IsOpen (range j) := by
  let Q : Outgoing A → Prop := Quot.lift
    (Sum.elim (fun x : ↥(exterior A) => x.val ∈ U) (fun _ => False)) (by
      rintro _ _ ⟨z,rfl,rfl⟩
      exact propext ⟨fun h => hu h ⟨(z.1,edge z.2),rfl⟩,False.elim⟩)
  have ho : IsOpen {y | Q y} := by
    apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
    rw [isOpen_sum_iff]
    exact ⟨U.isOpen.preimage continuous_subtype_val,isOpen_empty⟩
  have eq : range j = P.level '' {y | Q y} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      rw [hj]
      exact ⟨_,x.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      induction z using Quot.inductionOn with
      | h z =>
        cases z with
        | inl x => exact ⟨⟨x.val,hz⟩,hj _⟩
        | inr w => exact False.elim hz
  rw [eq]
  exact P.level.isOpenMap _ ho

lemma level_test (hc : IsClosedEmbedding (cylinder A)) (cs : CylinderCases G)
    (f : s → M) (g : s → P.N) (safe : f x ∉ range A.a)
    (he : ∀ᶠ y in 𝓝 x, topEnd G P (g y) = P.body (cylinder A (f y,1))) :
    charts M.presentation s f x ↔ charts P.N.presentation s g x := by
  have h := P.levelAtlas _ d s (P.level.symm ∘ g) x rfl
  rw [show P.level ∘ P.level.symm ∘ g = g from funext fun y => P.level.apply_symm_apply (g y)] at h
  have k := h.symm.trans (P.traceAtlas _ d s (outgoingMap A ∘ P.level.symm ∘ g) x rfl)
  have l := (topSlice G hc cs s f x safe).trans
    (P.traceAtlas _ d s (fun y => cylinder A (f y,1)) x rfl)
  exact l.trans ((Iff.intro (fun a => chart_congr a (EventuallyEq.symm he))
    (fun a => chart_congr a he)).trans k.symm)

private lemma restrict_smooth {N : Space} (V : Opens M) (j : V → N)
    (h : ∀ (f : M → N), (∀ x : V, f x = j x) →
      ∀ x : V, ContMDiffAt M.model N.model ∞ f x) :
    ContMDiff M.model N.model ∞ j := by
  classical
  intro x
  let f := fun y : M => if e : y ∈ V then j ⟨y,e⟩ else j x
  have eq (y : V) : f y = j y := dite_eq_left y.property
  rw [show j = fun y : V => f y from funext fun y => (eq y).symm]
  exact contMDiffAt_subtype_iff.mpr (h f eq x)

set_option maxHeartbeats 1000000 in
theorem transfer : TransferType := by
  classical
  intro test intoOpen M p q A G hc cs hout P old full join c safe
  have extMem (x : c.patch) : x.val ∈ exterior A := by
    rintro ⟨z,_,e⟩
    exact safe x.property ⟨z,e⟩
  let j := fun x : c.patch => P.level (keep A ⟨x.val,extMem x⟩)
  have key (x : c.patch) : topEnd G P (j x) = P.body (cylinder A (x.val,1)) := by
    simp only [topEnd,Function.comp_apply,j,Homeomorph.symm_apply_apply]
    rfl
  have inj : Function.Injective j := by
    intro x y e
    have h := (key x).symm.trans ((congrArg (topEnd G P) e).trans (key y))
    exact Subtype.ext (congrArg Prod.fst (hc.injective (P.body.injective h)))
  let W : Opens P.N := ⟨range j,patch_open G P c.patch safe j (fun _ => rfl)⟩
  let back := fun y : W => (show y.val ∈ range j from y.property).choose
  have right (y : W) : j (back y) = y.val :=
    (show y.val ∈ range j from y.property).choose_spec
  have inv : ContMDiff P.N.model M.model ∞ back := by
    apply intoOpen
    apply restrict_smooth
    intro f hf y
    apply test
    intro d s g z hz hg
    have eq : ∀ᶠ u in 𝓝 z, topEnd G P (g u) = P.body (cylinder A ((f ∘ g) u,1)) := by
      filter_upwards [hg.1.eventually (W.isOpen.eventually_mem (hz.symm ▸ y.property))] with u hu
      let v : W := ⟨g u,hu⟩
      change topEnd G P v.val = P.body (cylinder A (f v.val,1))
      rw [hf v]
      exact (congrArg (topEnd G P) (right v).symm).trans (key _)
    apply (level_test G P hc cs _ g _ eq).mpr hg
    rw [Function.comp_apply,hz,hf y]
    exact safe (back y).property
  let enter := fun z : G.B × ℝ =>
    if h : c.enter z ∈ c.patch then j ⟨c.enter z,h⟩ else old.incl z.1
  have apply_enter (z : G.B × ℝ) (h : z.2 ∈ Ico 0 c.width) :
      enter z = j ⟨c.enter z,c.into z h⟩ := dite_eq_left (c.into z h)
  have eq (z : G.B × ℝ) (h : z.2 ∈ Ico 0 c.width) :
      topEnd G P (enter z) = P.body (cylinder A (c.enter z,1)) := by
    rw [apply_enter z h]
    exact key _
  have mem (z : G.B × ℝ) (h : z.2 ∈ Ico 0 c.width) : enter z ∈ W :=
    ⟨_,(apply_enter z h).symm⟩
  refine ⟨⟨c.width,c.positive,enter,?_,?_,W,mem,?_,c.coord ∘ back,
    c.inverseSmooth.comp inv,fun y => c.bounds (back y),?_,?_⟩,rfl,eq⟩
  · intro x
    apply P.level.symm.injective
    apply hout.injective
    apply P.body.injective
    change topEnd G P (enter (x,0)) = topEnd G P (old.incl x)
    rw [eq _ ⟨le_rfl,c.positive⟩,c.zero,join]
  · intro z hz
    let f := fun x : M => if h : x ∈ c.patch then j ⟨x,h⟩ else old.incl z.1
    have smooth : ContMDiffAt M.model P.N.model ∞ f (c.enter z) := by
      apply test
      intro d s g t ht hg
      have hm : g t ∈ c.patch := ht.symm ▸ c.into z hz
      apply (level_test G P hc cs g (f ∘ g) (safe hm) ?_).mp hg
      filter_upwards [hg.1.eventually (c.patch.isOpen.eventually_mem hm)] with u hu
      rw [Function.comp_apply,show f (g u) = j ⟨g u,hu⟩ from dite_eq_left hu]
      exact key _
    apply (smooth.comp_contMDiffWithinAt z (c.smooth z hz)).congr_of_mem _ hz
    intro w hw
    rw [apply_enter w hw]
    simp only [Function.comp_apply,f,dite_eq_left (c.into w hw)]
  · intro z hz
    rw [← P.N.model.compl_boundary,← full]
    rintro ⟨x,hx⟩
    have e := (join x).symm.trans ((congrArg (topEnd G P) hx).trans
      (eq z ⟨hz.1.le,hz.2⟩))
    have h := congrArg Prod.fst (hc.injective (P.body.injective e))
    have hi := c.inside z hz
    rw [← M.model.compl_boundary,← G.full] at hi
    exact hi ⟨x,h⟩
  · intro z h
    let y : W := ⟨enter z,mem z h⟩
    have he : back y = ⟨c.enter z,c.into z h⟩ :=
      inj ((right y).trans (apply_enter z h))
    change c.coord (back y) = z
    rw [he,c.left z h]
  · intro y
    change enter (c.coord (back y)) = y.val
    rw [apply_enter _ (c.bounds _)]
    exact (congrArg j (Subtype.ext (c.right (back y)))).trans (right y)

end IndexGeometry.TOP08.CollarTransfer
