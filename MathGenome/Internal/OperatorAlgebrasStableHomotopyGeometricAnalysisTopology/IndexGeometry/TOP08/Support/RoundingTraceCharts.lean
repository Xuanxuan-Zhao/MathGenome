import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RoundingTraceCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RoundingAngles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison

noncomputable section
open scoped Topology ContDiff Real
open Set Topology JointTopology.HandleData SmoothManifolds.ModelData SmoothManifolds.BoundaryData Filter
namespace IndexGeometry.TOP08.TraceCharts
open Geometry Surgery Atlas Angles

variable {d : ℕ} {s : Set (Euclidean d)} {x : s}

lemma plot_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : s → E} (h : Plot f x) (e : f =ᶠ[𝓝 x] g) : Plot g x := by
  obtain ⟨U,ho,hx,F,hF,hf⟩ := h
  exact ⟨U,ho,hx,F,hF,hf.trans e⟩

lemma plot_change {S T : Set Plane} {j : S → T} (hj : ExtendsSmoothly j)
    {u : s → S} (hu : (u x).val ≠ 0) (hp : Plot (fun y => (u y).val) x) :
    Plot (fun y => (j (u y)).val) x := by
  obtain ⟨U,F,ho,hx,hF,he⟩ := hj _ hu
  have hc : ContinuousAt u x := IsInducing.subtypeVal.continuousAt_iff.mpr hp.cont
  exact hp.comp ho hx hF (hc.eventually he)

def Turns {T : Set Plane} (e : Upper ≃ₜ T) (k : ℝ) : Prop :=
  ∀ r t : ℝ, 0 ≤ r → t ∈ Icc 0 π → ∀ u : Upper,
    u.val = ray r t → (e u).val = ray r (k*t)

variable {T : Set Plane} {e : Upper ≃ₜ T} {k w : ℝ}

lemma turns_zero (h : Turns e k) (u : Upper) : (e u).val = 0 ↔ u.val = 0 := by
  let z : Upper := ⟨0,le_rfl⟩
  have hz : (e z).val = 0 := by
    rw [h 0 0 le_rfl ⟨le_rfl, Real.pi_pos.le⟩ z (by simp [z,ray]; rfl)]
    simp [ray]
  exact ⟨fun a => congrArg Subtype.val (e.injective (Subtype.ext (a.trans hz.symm) : e u = e z)),
    fun a => by rw [show u = z from Subtype.ext a]; exact hz⟩

lemma turns_regular (h : Turns e k) (hf : ExtendsSmoothly e) (hg : ExtendsSmoothly e.symm)
    {u : s → Upper} (hu : (u x).val ≠ 0) :
    Plot (fun y => (u y).val) x ↔ Plot (fun y => (e (u y)).val) x := by
  refine ⟨plot_change hf hu, fun hp => ?_⟩
  have ha := plot_change hg (u := e ∘ u) (x := x) (mt (turns_zero h _).mp hu) hp
  simpa using ha

private lemma radius_sq (r t : ℝ) : (ray r t).1^2 + (ray r t).2^2 = r^2 := by
  simp only [ray,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]

lemma small_ray {r t : ℝ} (hr : r ∈ Ico 0 w) :
    |(ray r t).1| < w ∧ |(ray r t).2| < w := by
  simp only [ray,abs_mul,abs_of_nonneg hr.1]
  exact ⟨lt_of_le_of_lt (mul_le_of_le_one_right hr.1 (Real.abs_cos_le_one t)) hr.2,
    lt_of_le_of_lt (mul_le_of_le_one_right hr.1 (Real.abs_sin_le_one t)) hr.2⟩

variable {X Y : Type} {P : Plots X} {R : X → Plane → Y → Prop} {f : s → Y}

/-- The polar parameters in the definition can be eliminated, even at the vertex.
Continuity is required only of their Cartesian combination. -/
lemma sector_iff (h : Turns e k) (hw : 0 < w) :
    sector P k w R s f x ↔
      ∃ (g : s → X) (u : s → Upper), P s g x ∧ (u x).val = 0 ∧
        Plot (fun y => (u y).val) x ∧ ∀ᶠ y in 𝓝 x, R (g y) (e (u y)).val (f y) := by
  classical
  constructor
  · rintro ⟨g,r,t,hg,hx,hp,he⟩
    let u : s → Upper := fun y =>
      if a : 0 ≤ (ray (r y) (t y)).2 then ⟨ray (r y) (t y),a⟩ else ⟨0,le_rfl⟩
    have eq : ∀ᶠ y in 𝓝 x, (u y).val = ray (r y) (t y) := by
      filter_upwards [he] with y hy
      have a : 0 ≤ (ray (r y) (t y)).2 :=
        mul_nonneg hy.1.1 (Real.sin_nonneg_of_nonneg_of_le_pi hy.2.1.1 hy.2.1.2)
      simp [u,a]
    refine ⟨g,u,hg,by rw [eq.self_of_nhds,hx]; simp [ray],plot_congr hp
      (show (fun y => (u y).val) =ᶠ[𝓝 x] _ from eq).symm,?_⟩
    filter_upwards [he,eq] with y hy ey
    rw [h _ _ hy.1.1 hy.2.1 _ ey]
    exact hy.2.2
  · rintro ⟨g,u,hg,hx,hp,he⟩
    choose r t hr ht eq using fun y => sectorEquiv.1 (u y)
    have es (y) : (u y).val.1^2 + (u y).val.2^2 = (r y)^2 := by
      rw [eq y,radius_sq]
    have hc := (hp.cont.fst.pow 2).add (hp.cont.snd.pow 2)
    have hl : (u x).val.1^2 + (u x).val.2^2 < w^2 := by
      simpa [hx] using pow_pos hw 2
    have h0 := es x
    simp [hx] at h0
    refine ⟨g,r,t,hg,by nlinarith,plot_congr hp (Eventually.of_forall eq),?_⟩
    filter_upwards [he,hc.eventually (gt_mem_nhds hl)] with y hy ly
    change (u y).val.1^2 + (u y).val.2^2 < w^2 at ly
    rw [es] at ly
    exact ⟨⟨hr y,by nlinarith⟩,ht y,by rw [← h _ _ (hr y) (ht y) _ (eq y)]; exact hy⟩

lemma axis_map {b : ℝ} (h : Turns e k) (hc : Real.cos (k * π) = 0)
    (hs : Real.sin (k * π) = b) (u : Upper) :
    (u.val.2 = 0 ↔ (∃ r : ℝ, 0 ≤ r ∧ (e u).val = (r,0)) ∨
      (∃ r : ℝ, 0 ≤ r ∧ (e u).val = (0,r*b))) := by
  have pos (r : ℝ) (hr : 0 ≤ r) (v : Upper) (hv : v.val = (r,0)) :
      (e v).val = (r,0) := by
    rw [h r 0 hr ⟨le_rfl,Real.pi_pos.le⟩ v (by simp [hv,ray])]
    simp [ray]
  have neg (r : ℝ) (hr : 0 ≤ r) (v : Upper) (hv : v.val = (-r,0)) :
      (e v).val = (0,r*b) := by
    rw [h r π hr ⟨Real.pi_pos.le,le_rfl⟩ v (by simp [hv,ray])]
    simp [ray,hc,hs]
  constructor
  · intro hu
    rcases le_total 0 u.val.1 with ha|ha
    · exact Or.inl ⟨_,ha,pos _ ha u (Prod.ext rfl hu)⟩
    · exact Or.inr ⟨_,neg_nonneg.mpr ha,neg _ (neg_nonneg.mpr ha) u
        (Prod.ext (neg_neg _).symm hu)⟩
  · rintro (⟨r,hr,ha⟩|⟨r,hr,ha⟩)
    · let v : Upper := ⟨(r,0),le_rfl⟩
      rw [e.injective (Subtype.ext (ha.trans (pos r hr v rfl).symm) : e u = e v)]
    · let v : Upper := ⟨(-r,0),le_rfl⟩
      rw [e.injective (Subtype.ext (ha.trans (neg r hr v rfl).symm) : e u = e v)]

theorem quarter_map :
    ∃ a : Upper ≃ₜ Quarter, Turns a (1/2) ∧ ExtendsSmoothly a ∧ ExtendsSmoothly a.symm ∧
      ∀ u, u.val.2 = 0 ↔ (a u).val.1 = 0 ∨ (a u).val.2 = 0 := by
  obtain ⟨a,h,hf,hg⟩ := sectorEquiv.2.1
  refine ⟨a,h,hf,hg,fun u => ?_⟩
  rw [axis_map (e := a) (k := 1/2) (b := 1) h (by rw [one_div,inv_mul_eq_div];simp)
    (by rw [one_div,inv_mul_eq_div];simp)]
  constructor
  · rintro (⟨r,_,hr⟩|⟨r,_,hr⟩) <;> simp [hr]
  · rintro (h1|h2)
    · exact Or.inr ⟨_,(a u).property.2,Prod.ext h1 (mul_one _).symm⟩
    · exact Or.inl ⟨_,(a u).property.1,Prod.ext rfl h2⟩

theorem wide_map :
    ∃ a : Upper ≃ₜ Wide, Turns a (3/2) ∧ ExtendsSmoothly a ∧ ExtendsSmoothly a.symm ∧
      ∀ u, u.val.2 = 0 ↔ (a u).val.1 - (a u).val.2 = |(a u).val.1 + (a u).val.2| := by
  obtain ⟨a,h,hf,hg⟩ := sectorEquiv.2.2
  refine ⟨a,h,hf,hg,fun u => ?_⟩
  have angle : (3:ℝ)/2 * π = π/2 + π := by ring
  rw [axis_map (e := a) (k := 3/2) (b := -1) h (by rw [angle];simp) (by rw [angle];simp)]
  constructor
  · rintro (⟨r,hr,he⟩|⟨r,hr,he⟩) <;> simp [he, abs_of_nonneg hr]
  · intro he
    rcases le_total 0 ((a u).val.1 + (a u).val.2) with hs|hs
    · rw [abs_of_nonneg hs] at he
      exact Or.inl ⟨(a u).val.1,by linarith,Prod.ext rfl (by dsimp;linarith)⟩
    · rw [abs_of_nonpos hs] at he
      exact Or.inr ⟨-(a u).val.2,by linarith,Prod.ext (by dsimp;linarith) (by simp)⟩

variable {M : Space} {p q : ℕ} {A : Datum M p q} {G : Germs A}

lemma sector_congr {g : s → Y} (h : sector P k w R s f x) (he : f =ᶠ[𝓝 x] g) :
    sector P k w R s g x := by
  obtain ⟨z,r,t,hz,hr,hp,ha⟩ := h
  refine ⟨z,r,t,hz,hr,hp,?_⟩
  filter_upwards [ha,he] with y hy ey
  rw [← ey]
  exact hy

lemma trace_congr {f g : s → Trace A} (h : tracePlots A G s f x) (he : f =ᶠ[𝓝 x] g) :
    tracePlots A G s g x := by
  rcases h with ⟨a,h1,h2,h3,h4⟩|⟨a,h1,h2,h3⟩|⟨z,u,h1,h2,h3,h4⟩|h|⟨b,h⟩
  · exact Or.inl ⟨a,h1,h2,h3,he.symm.trans h4⟩
  · exact Or.inr (.inl ⟨a,h1,h2,he.symm.trans h3⟩)
  · refine Or.inr (.inr (.inl ⟨z,u,h1,h2,h3,?_⟩))
    filter_upwards [h4,he] with y hy ey
    rw [← ey]
    exact hy
  · exact Or.inr (.inr (.inr (.inl (sector_congr h he))))
  · exact Or.inr (.inr (.inr (.inr ⟨b,sector_congr h he⟩)))

lemma old_cont (hc : Continuous (cylinder A)) {f : s → Trace A}
    (h : oldSmooth A s f x) : ContinuousAt f x := by
  obtain ⟨g,_,_,⟨hg,ht⟩,he⟩ := h
  have hp : Plot (fun y => (g y).2.val) x := ht
  have cg : ContinuousAt g x := hg.1.prodMk_nhds
    (IsEmbedding.subtypeVal.continuousAt_iff.mpr hp.cont)
  exact (hc.continuousAt.comp cg).congr he.symm

lemma new_cont (hb : Continuous (block A)) {f : s → Trace A}
    (h : newSmooth A s f x) : ContinuousAt f x := by
  obtain ⟨g,_,hp,he⟩ := h
  have h : Plot (fun y => ((g y).1.val,(g y).2.val)) x := hp
  have cg : ContinuousAt g x := (IsEmbedding.subtypeVal.continuousAt_iff.mpr
    h.cont.fst).prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr h.cont.snd)
  exact (hb.continuousAt.comp cg).congr he.symm

lemma wall_cont (hc : Continuous (cylinder A)) (hb : Continuous (block A))
    {f : s → Trace A} (h : wallSmooth A s f x) : ContinuousAt f x := by
  obtain ⟨z,u,_,hu,hp,he⟩ := h
  have h : Plot (fun y => ((z y).1.val,(z y).2.val,u y)) x := hp
  have hz : ContinuousAt z x := (IsEmbedding.subtypeVal.continuousAt_iff.mpr
    h.cont.fst).prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr h.cont.snd.fst)
  have eq : cylinder A (A.a (z x),1) = block A (edge (z x).1,(z x).2) :=
    Quot.sound ⟨z x,rfl,rfl⟩
  have fx : f x = cylinder A (A.a (z x),1) := by
    rcases he.self_of_nhds with ⟨t,ht,ef⟩|⟨a,ha,ef⟩
    · rw [ef,show t = 1 from Subtype.ext (by simpa [hu] using ht)]
    · rw [ef,eq,show a = edge (z x).1 from Subtype.ext (by simpa [hu,edge] using ha)]
  let i := Prod.map (id : M → M) (Subtype.val : unitInterval → ℝ)
  let j := Prod.map (Subtype.val : D p → V (p+1)) (id : D q → D q)
  have hi : IsEmbedding i := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have c : Tendsto (fun y => (A.a (z y),1+u y)) (𝓝 x) (𝓝 (i (A.a (z x),1))) := by
    simpa [i,hu,ContinuousAt,Function.comp_def] using
      (A.embedding.continuous.continuousAt.comp hz).prodMk_nhds
        (continuousAt_const (y := (1:ℝ)) |>.add h.cont.snd.snd)
  have b : Tendsto (fun y => ((1-u y) • (z y).1.val,(z y).2)) (𝓝 x)
      (𝓝 (j (edge (z x).1,(z x).2))) := by
    simpa [j,edge,hu,ContinuousAt] using
      (((continuousAt_const (y := (1:ℝ))).sub h.cont.snd.snd).smul h.cont.fst).prodMk_nhds hz.snd
  intro U hU
  rw [fx] at hU
  have cu := hc.continuousAt (x := (A.a (z x),1)) hU
  rw [eq] at hU
  have bu := hb.continuousAt (x := (edge (z x).1,(z x).2)) hU
  rw [hi.nhds_eq_comap] at cu
  rw [hj.nhds_eq_comap] at bu
  obtain ⟨V,hV,hcV⟩ := cu
  obtain ⟨W,hW,hbW⟩ := bu
  change f ⁻¹' U ∈ 𝓝 x
  have cv : ∀ᶠ y in 𝓝 x, (A.a (z y),1+u y) ∈ V := c hV
  have bw : ∀ᶠ y in 𝓝 x, ((1-u y) • (z y).1.val,(z y).2) ∈ W := b hW
  filter_upwards [he,cv,bw] with y hy cy by'
  change f y ∈ U
  rcases hy with ⟨t,ht,ef⟩|⟨a,ha,ef⟩
  · rw [ef]
    apply hcV
    change (A.a (z y),t.val) ∈ V
    rw [ht]
    exact cy
  · rw [ef]
    apply hbW
    change (a.val,(z y).2) ∈ W
    rw [ha]
    exact by'

lemma via_embedding {L H Z : Type} [TopologicalSpace L] [TopologicalSpace H]
    [TopologicalSpace Z] {i : L → H} (hi : IsEmbedding i) {j : L → Z} (hj : Continuous j)
    {a : s → H} {g : s → Z} (ha : ContinuousAt a x)
    (he : ∀ᶠ y in 𝓝 x, ∃ l, i l = a y ∧ j l = g y) : ContinuousAt g x := by
  obtain ⟨l,hl,el⟩ := he.self_of_nhds
  intro U hu
  rw [← el] at hu
  have hv := hj.continuousAt (x := l) hu
  rw [hi.nhds_eq_comap,hl] at hv
  obtain ⟨V,hV,hs⟩ := hv
  change g ⁻¹' U ∈ 𝓝 x
  filter_upwards [he,ha.eventually (eventually_mem_set.mpr hV)] with y hy ey
  obtain ⟨m,hm,em⟩ := hy
  change g y ∈ U
  rw [← em]
  exact hs (show i m ∈ V by rw [hm]; exact ey)

lemma turn_cont (h : Turns e k) {u : s → Upper} (hp : Plot (fun y => (u y).val) x)
    (h0 : (u x).val = 0) :
    ContinuousAt (fun y => (e (u y)).val) x ∧ (e (u x)).val = 0 :=
  ⟨continuous_subtype_val.continuousAt.comp (e.continuous.continuousAt.comp
    (IsEmbedding.subtypeVal.continuousAt_iff.mpr hp.cont : ContinuousAt u x)),
    (turns_zero h _).mpr h0⟩

def RimPatches (G : Germs A) := ∀ r : ℝ, 0 < r → r < G.width →
    ∃ j : RingFace p q × {u : Plane // |u.1| < r ∧ |u.2| < r ∧ (0 ≤ u.2 ∨ u.1 ≤ 0)} → Trace A,
      IsOpenEmbedding j ∧ ∀ x, corner A G x.1 x.2.val (j x)

lemma rim_cont (hj : RimPatches G)
    (hu : ∀ z u b c, corner A G z u b → corner A G z u c → b = c)
    {f : s → Trace A} (h : sector (ambient (fun z => (z.1.val,z.2.val)))
      (3/2) G.width (corner A G) s f x) : ContinuousAt f x := by
  obtain ⟨e,he,_⟩ := wide_map
  obtain ⟨z,u,hz,h0,hp,hr⟩ := (sector_iff he G.small.1).mp h
  have hpz : Plot (fun y => ((z y).1.val,(z y).2.val)) x := hz
  have cz : ContinuousAt z x := (IsEmbedding.subtypeVal.continuousAt_iff.mpr
    hpz.cont.fst).prodMk_nhds (IsEmbedding.subtypeVal.continuousAt_iff.mpr hpz.cont.snd)
  obtain ⟨cu,eu⟩ := turn_cont he hp h0
  obtain ⟨r,hr0,hrw⟩ := exists_between G.small.1
  obtain ⟨j,hj,ej⟩ := hj r hr0 hrw
  refine via_embedding (IsEmbedding.id.prodMap IsEmbedding.subtypeVal) hj.continuous
    (cz.prodMk_nhds cu) ?_
  have h1 : |(e (u x)).val.1| < r := by simpa [eu] using hr0
  have h2 : |(e (u x)).val.2| < r := by simpa [eu] using hr0
  filter_upwards [hr,cu.fst.abs.eventually (gt_mem_nhds h1),
    cu.snd.abs.eventually (gt_mem_nhds h2)] with y hy a b
  exact ⟨(z y,⟨_,a,b,(e (u y)).property⟩),rfl,hu _ _ _ _ (ej _) hy⟩

lemma side_cont (hc : Continuous (cylinder A)) {f : s → Trace A} {top : Bool}
    (h : sector (charts G.B.presentation) (1/2) (min G.product.width 1)
      (sideCorner A G top) s f x) : ContinuousAt f x := by
  obtain ⟨e,he,_⟩ := quarter_map
  obtain ⟨z,u,hz,h0,hp,hr⟩ := (sector_iff he (lt_min G.product.positive zero_lt_one)).mp h
  obtain ⟨cu,eu⟩ := turn_cont he hp h0
  let j := fun a : (G.B × Ico (0:ℝ) G.product.width) × unitInterval =>
    cylinder A (G.product.enter (a.1.1,a.1.2.val),a.2)
  have cj : Continuous j := hc.comp
    (((stripOpen G.product).continuous.comp continuous_fst).prodMk continuous_snd)
  have ct : ContinuousAt (fun y => if top then 1 - (e (u y)).val.2 else (e (u y)).val.2) x := by
    cases top
    · exact cu.snd
    · exact continuousAt_const.sub cu.snd
  refine via_embedding ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).prodMap
    IsEmbedding.subtypeVal) cj ((hz.1.prodMk_nhds cu.fst).prodMk_nhds ct) ?_
  have h1 : (e (u x)).val.1 < G.product.width := by simpa [eu] using G.product.positive
  filter_upwards [hr,cu.fst.eventually (gt_mem_nhds h1)] with y hy a
  obtain ⟨t,ht,ef⟩ := hy
  exact ⟨((z y,⟨_,(e (u y)).property.1,a⟩),t),Prod.ext rfl ht,ef.symm⟩

/-- In particular, the polar and signed wall definitions need no extra
continuity conjunct, even for arbitrary test subsets. -/
theorem trace_cont (hc : Continuous (cylinder A)) (hb : Continuous (block A))
    (hj : RimPatches G)
    (hu : ∀ z u b c, corner A G z u b → corner A G z u c → b = c)
    {f : s → Trace A} (h : tracePlots A G s f x) : ContinuousAt f x := by
  rcases h with h|h|h|h|⟨_,h⟩
  · exact old_cont hc h
  · exact new_cont hb h
  · exact wall_cont hc hb h
  · exact rim_cont hj hu h
  · exact side_cont hc h

def boundarySet (A : Datum M p q) : Set (Trace A) :=
  range (incoming A) ∪ range (outgoingMap A) ∪
    cylinder A '' {z | z.1 ∈ M.model.boundary M}

def ContinuousPlots {Y : Type} [TopologicalSpace Y] (P : Plots Y) :=
  ∀ {d : ℕ} {s : Set (Euclidean d)} {f : s → Y} {x : s}, P s f x → ContinuousAt f x

/-- Transfer the full plot criterion on an open parametrization to a chart on
the quotient. The arbitrary off-source values of a chart never enter the test. -/
theorem chart_of_patch [TopologicalSpace X] (hcont : ContinuousPlots (tracePlots A G))
    {j : X → Trace A} (hj : IsOpenEmbedding j) (a : X)
    (c : ModelChart (M.dim+1) .halfSpace X) (ha : a ∈ c.source)
    (face : ∀ z ∈ c.source, j z ∈ boundarySet A ↔
      (c z).val ∈ modelFace (M.dim+1) .halfSpace)
    (test : ∀ {d : ℕ} (s : Set (Euclidean d)) (g : s → X) (x : s), g x ∈ c.source →
      (tracePlots A G s (j ∘ g) x ↔ ContinuousAt g x ∧ Plot (fun y => (c (g y)).val) x)) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (j a) := by
  letI : Nonempty X := ⟨a⟩
  letI : Nonempty (ModelSpace (M.dim+1) .halfSpace) := ⟨c a⟩
  let b := c.lift_openEmbedding hj
  have eq (z) : b (j z) = c z := c.lift_openEmbedding_apply hj
  refine ⟨b,⟨?_,?_⟩,a,ha,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [eq]
    exact face z hz
  intro d s f x hx
  let g := (hj.toOpenPartialHomeomorph j).symm ∘ f
  have gx : g x ∈ c.source := by
    obtain ⟨z,hz,ez⟩ := hx
    simpa only [g,Function.comp_apply,← ez,hj.toOpenPartialHomeomorph_left_inv] using
      (show (hj.toOpenPartialHomeomorph j).symm (f x) ∈ c.source by
        rw [← ez,hj.toOpenPartialHomeomorph_left_inv];exact hz)
  have liftF (hf : ContinuousAt f x) : j ∘ g =ᶠ[𝓝 x] f := by
    have hr : f x ∈ range j := image_subset_range _ _ hx
    filter_upwards [hf.eventually (hj.isOpen_range.eventually_mem hr)] with y hy
    exact hj.toOpenPartialHomeomorph_right_inv _ hy
  have ec (hf : ContinuousAt f x) : (fun y => (b (f y)).val) =ᶠ[𝓝 x]
      (fun y => (c (g y)).val) := by
    filter_upwards [liftF hf] with y hy
    exact congrArg Subtype.val ((congrArg b hy.symm).trans (eq _))
  constructor
  · intro hp
    have hf := hcont hp
    exact ⟨hf,plot_congr ((test s g x gx).mp (trace_congr hp (liftF hf).symm)).2 (ec hf).symm⟩
  · rintro ⟨hf,hp⟩
    have hg : ContinuousAt g x := hj.isEmbedding.continuousAt_iff.mpr (hf.congr (liftF hf).symm)
    exact trace_congr ((test s g x gx).mpr ⟨hg,plot_congr hp (ec hf)⟩) (liftF hf)

def LocalPlots {X : Type} (P : Plots X) :=
  ∀ {d : ℕ} {s : Set (Euclidean d)} {g l : s → X} {x : s},
    P s g x → g =ᶠ[𝓝 x] l → P s l x

lemma ambient_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : X → E) :
    LocalPlots (ambient i) := by
  intro d s g l x hp he
  exact plot_congr (f := i ∘ g) (g := i ∘ l) hp (he.fun_comp i)

lemma charts_local (N : Space) : LocalPlots (charts N.presentation) := by
  intro d s g l x hp he
  refine ⟨hp.1.congr he,fun c hc hx => ?_⟩
  rw [← he.eq_of_nhds] at hx
  exact ambient_local (fun z => (c z).val) (hp.2 c hc hx) he

def Box (w : ℝ) (v : Plane) := |v.1| < w ∧ |v.2| < w

lemma eventually_box (h : Turns e k) {u : s → Upper}
    (hp : Plot (fun y => (u y).val) x) (h0 : (u x).val = 0) (hw : 0 < w) :
    ∀ᶠ y in 𝓝 x, Box w (e (u y)).val := by
  obtain ⟨cu,eu⟩ := turn_cont h hp h0
  have h1 : |(e (u x)).val.1| < w := by simpa [eu] using hw
  have h2 : |(e (u x)).val.2| < w := by simpa [eu] using hw
  exact (cu.fst.abs.eventually (gt_mem_nhds h1)).and (cu.snd.abs.eventually (gt_mem_nhds h2))

lemma sector_test {B : Plane → Prop} (ht : Turns e k) (hw : 0 < w) (hl : LocalPlots P)
    (hi : ∀ z z' u v b, u ∈ T → v ∈ T → Box w u → B v → R z u b → R z' v b → z = z' ∧ u = v)
    {g : s → X} {u : s → Upper} (hb : ∀ y, B (e (u y)).val)
    (hr : ∀ y, R (g y) (e (u y)).val (f y)) :
    sector P k w R s f x ↔ P s g x ∧ (u x).val = 0 ∧ Plot (fun y => (u y).val) x := by
  rw [sector_iff ht hw]
  refine ⟨?_,fun ⟨hg,h0,hp⟩ => ⟨g,u,hg,h0,hp,Eventually.of_forall hr⟩⟩
  rintro ⟨a,v,ha,h0,hp,hv⟩
  have eq : ∀ᶠ y in 𝓝 x, a y = g y ∧ v y = u y := by
    filter_upwards [hv,eventually_box ht hp h0 hw] with y hy by'
    obtain ⟨h1,h2⟩ := hi _ _ _ _ _ (e (v y)).property (e (u y)).property by' (hb y) hy (hr y)
    exact ⟨h1,e.injective (Subtype.ext h2)⟩
  refine ⟨hl ha (eq.mono fun _ h => h.1),by rw [← eq.self_of_nhds.2];exact h0,plot_congr hp ?_⟩
  filter_upwards [eq] with y hy using congrArg Subtype.val hy.2

def Meet (A : Datum M p q) := ∀ x y, cylinder A x = block A y ↔
    ∃ z : Foot p q, x = (A.a z,1) ∧ y = (edge z.1,z.2)

def Safe (A : Datum M p q) (v : M × unitInterval) := v.2 = 1 → v.1 ∉ range A.a

def Regular (M : Space) (v : M × unitInterval) :=
  v.1 ∈ M.model.boundary M → v.2 ≠ 0 ∧ v.2 ≠ 1

lemma wall_zero {z : Foot p q} {b : Trace A} (h : wallPoint A z 0 b) :
    b = cylinder A (A.a z,1) := by
  rcases h with ⟨t,ht,ef⟩|⟨a,ha,ef⟩
  · rw [ef,show t = 1 from Subtype.ext (by simpa using ht)]
  · rw [ef,show a = edge z.1 from Subtype.ext (by simpa [edge] using ha)]
    exact (Quot.sound ⟨z,rfl,rfl⟩ : cylinder A (A.a z,1) = block A (edge z.1,z.2)).symm

lemma rim_zero {z : RingFace p q} {b : Trace A} (h : corner A G z 0 b) :
    b = cylinder A (A.a (z.1,edge z.2),1) := by
  apply wall_zero (z := (z.1,edge z.2))
  rcases h with ⟨r,t,hr,ht,ef⟩|⟨a,h1,h2,ef⟩
  · refine Or.inl ⟨t,by simpa using ht,?_⟩
    rw [ef,G.agrees (z,r) (edge z.2) (by simp [edge,hr])]
  · refine Or.inr ⟨a.1,by simpa using h1,?_⟩
    have ha : a.2 = edge z.2 := Subtype.ext (by simpa [edge] using h2)
    rw [ef,← ha]

lemma safe_not_block (hm : Meet A) {v : M × unitInterval} (hv : Safe A v)
    {a : D p × D q} (h : cylinder A v = block A a) : False := by
  obtain ⟨z,rfl,_⟩ := (hm _ _).mp h
  exact hv rfl (mem_range_self _)

lemma safe_cases (hc : Function.Injective (cylinder A)) (hm : Meet A)
    {g : s → M × unitInterval} (hv : Safe A (g x)) :
    tracePlots A G s (cylinder A ∘ g) x ↔
      (Regular M (g x) ∧ pair (charts M.presentation) (ambient Subtype.val) s g x) ∨
      ∃ top, sector (charts G.B.presentation) (1/2) (min G.product.width 1)
        (sideCorner A G top) s (cylinder A ∘ g) x := by
  constructor
  · have hn (z : Foot p q) (ez : cylinder A (g x) = cylinder A (A.a z,1)) : False := by
      rw [hc ez] at hv
      exact hv rfl (mem_range_self _)
    rintro (⟨a,_,ha,⟨h1,h2⟩,he⟩|⟨a,_,_,he⟩|⟨z,u,_,hu,_,he⟩|⟨z,r,t,_,hr,_,he⟩|h)
    · have eq : a =ᶠ[𝓝 x] g := he.mono fun y hy => hc hy.symm
      exact Or.inl ⟨eq.eq_of_nhds ▸ (show Regular M (a x) from ha),
        charts_local M h1 (eq.fun_comp Prod.fst),
        ambient_local Subtype.val h2 (eq.fun_comp Prod.snd)⟩
    · exact (safe_not_block hm hv he.eq_of_nhds).elim
    · have h := he.self_of_nhds
      rw [hu] at h
      exact (hn _ (wall_zero h)).elim
    · have h := he.self_of_nhds.2.2
      rw [hr,show ray 0 (3 / 2 * t x) = 0 by simp [ray]] at h
      exact (hn _ (rim_zero h)).elim
    · exact Or.inr h
  · rintro (⟨h1,h2⟩|h)
    · exact Or.inl ⟨g,hv,h1,h2,EventuallyEq.rfl⟩
    · exact Or.inr (.inr (.inr (.inr h)))

lemma side_origin (hc : Function.Injective (cylinder A))
    {g : s → M × unitInterval} {b : Bool}
    (h : sector (charts G.B.presentation) (1/2) (min G.product.width 1)
        (sideCorner A G b) s (cylinder A ∘ g) x) :
    (g x).1 ∈ M.model.boundary M ∧ (g x).2 = (if b then 1 else 0) := by
  obtain ⟨z,r,t,_,hr,_,he⟩ := h
  obtain ⟨a,ha,ea⟩ := he.self_of_nhds.2.2
  rw [hc ea]
  simp only [ray,hr,zero_mul,G.product.zero,← G.full]
  exact ⟨mem_range_self _,Subtype.ext (by cases b <;> simpa [ray,hr] using ha)⟩

lemma regular_test (hc : Function.Injective (cylinder A)) (hm : Meet A)
    {g : s → M × unitInterval} (hv : Safe A (g x)) (hr : Regular M (g x)) :
    tracePlots A G s (cylinder A ∘ g) x ↔
      pair (charts M.presentation) (ambient Subtype.val) s g x := by
  rw [safe_cases hc hm hv]
  refine ⟨?_,fun h => .inl ⟨hr,h⟩⟩
  rintro (⟨_,h⟩|⟨b,h⟩)
  · exact h
  obtain ⟨hb,he⟩ := side_origin hc h
  cases b
  · exact ((hr hb).1 he).elim
  · exact ((hr hb).2 he).elim

lemma safe_face (hc : Function.Injective (cylinder A)) (hm : Meet A)
    {v : M × unitInterval} (hv : Safe A v) :
    cylinder A v ∈ boundarySet A ↔ v.2 = 0 ∨ v.2 = 1 ∨ v.1 ∈ M.model.boundary M := by
  constructor
  · rintro ((⟨m,he⟩|⟨b,he⟩)|⟨w,hw,he⟩)
    · exact .inl (congrArg Prod.snd (hc he.symm))
    · induction b using Quot.inductionOn with
      | _ b =>
        cases b with
        | inl y => exact .inr (.inl (congrArg Prod.snd (hc he.symm)))
        | inr z => exact (safe_not_block hm hv (a := (z.1,edge z.2)) he.symm).elim
    · exact .inr (.inr (hc he ▸ (show w.1 ∈ M.model.boundary M from hw)))
  · rintro (h|h|h)
    · exact .inl (.inl ⟨v.1,congrArg (cylinder A) (Prod.ext rfl h.symm)⟩)
    · have he : v.1 ∈ exterior A := fun ⟨z,_,ez⟩ => hv h ⟨z,ez⟩
      exact .inl (.inr ⟨keep A ⟨_,he⟩,congrArg (cylinder A) (Prod.ext rfl h.symm)⟩)
    · exact .inr ⟨v,h,rfl⟩

def depth (b : Bool) (t : ℝ) := if b then 1-t else t

lemma depth_inv (b : Bool) (t : ℝ) : depth b (depth b t) = t := by
  cases b <;> simp [depth]

lemma plot_depth (b : Bool) (t : s → ℝ) : Plot (fun y => depth b (t y)) x ↔ Plot t x := by
  have add (v : s → ℝ) (h : Plot v x) : Plot (fun y => depth b (v y)) x := by
    cases b
    · exact h
    · exact h.comp isOpen_univ (mem_univ _) (H := fun a => 1-a)
        (contDiff_const.sub contDiff_id).contDiffOn EventuallyEq.rfl
  exact ⟨fun h => by simpa only [depth_inv] using add _ h,add t⟩

lemma plot_pair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : s → E × F) :
    Plot v x ↔ Plot (fun y => (v y).1) x ∧ Plot (fun y => (v y).2) x :=
  ⟨fun h => ⟨h.comp isOpen_univ (mem_univ _) contDiff_fst.contDiffOn EventuallyEq.rfl,
    h.comp isOpen_univ (mem_univ _) contDiff_snd.contDiffOn EventuallyEq.rfl⟩,
    fun h => h.1.pair h.2⟩

lemma side_inj (hc : Function.Injective (cylinder A)) (b : Bool)
    (z z' : G.B) (u v : Plane) (a : Trace A)
    (hu : 0 ≤ u.1 ∧ 0 ≤ u.2) (hv : 0 ≤ v.1 ∧ 0 ≤ v.2)
    (bu : Box (min G.product.width 1) u) (bv : v.1 < G.product.width ∧ v.2 < 1)
    (h : sideCorner A G b z u a) (h' : sideCorner A G b z' v a) :
    z = z' ∧ u = v := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨t',ht',e⟩ := h'
  have eq := hc e
  have he := (stripOpen G.product).injective
    (a₁ := (z,⟨u.1,hu.1,(le_abs_self _).trans_lt (lt_min_iff.mp bu.1).1⟩))
    (a₂ := (z',⟨v.1,hv.1,bv.1⟩))
    (congrArg Prod.fst eq)
  have et : depth b u.2 = depth b v.2 :=
    ht.symm.trans ((congrArg Subtype.val (congrArg Prod.snd eq)).trans ht')
  exact ⟨congrArg Prod.fst he,Prod.ext (congrArg Subtype.val (congrArg Prod.snd he))
    (by simpa only [depth_inv] using congrArg (depth b) et)⟩

section Side
variable {a : Upper ≃ₜ Quarter} {b : Bool} {z : s → G.B} {u : s → Upper}
    {g : s → M × unitInterval}

lemma strip_pair (hb : ∀ y, (a (u y)).val.1 < G.product.width ∧ (a (u y)).val.2 < 1)
    (hg : ∀ y, (g y).1 = G.product.enter (z y,(a (u y)).val.1))
    (ht : ∀ y, (g y).2.val = depth b (a (u y)).val.2) :
    pair (charts M.presentation) (ambient Subtype.val) s g x ↔
      charts G.B.presentation s z x ∧ Plot (fun y => (a (u y)).val) x := by
  let l : s → G.B × Ico (0:ℝ) G.product.width := fun y =>
    (z y,⟨_,(a (u y)).property.1,(hb y).1⟩)
  have eq : Prod.fst ∘ g = fun y => (stripEquiv G.product (l y)).val := funext hg
  have et : (fun y => (g y).2.val) = fun y => depth b (a (u y)).val.2 := funext ht
  change charts M.presentation s (Prod.fst ∘ g) x ∧ Plot (fun y => (g y).2.val) x ↔ _
  rw [eq,et,plot_depth,plot_pair]
  constructor
  · rintro ⟨h1,h2⟩
    have h := plotInverse G.product l h1
    exact ⟨h.1,h.2,h2⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨plotForward G.product l ⟨h1,h2⟩,h3⟩

lemma strip_face (hb : ∀ y, (a (u y)).val.1 < G.product.width ∧ (a (u y)).val.2 < 1)
    (hg : ∀ y, (g y).1 = G.product.enter (z y,(a (u y)).val.1))
    (ht : ∀ y, (g y).2.val = depth b (a (u y)).val.2) (y : s) :
    ((g y).1 ∈ M.model.boundary M ↔ (a (u y)).val.1 = 0) ∧
    ((g y).2 = 0 ∨ (g y).2 = 1 ↔ (a (u y)).val.2 = 0) ∧
    ((g y).2 = (if !b then 1 else 0) → False) := by
  have ha := (hb y).2
  constructor
  · rw [hg,Atlas.boundary]
    exact stripBoundary G.product (z y,⟨_,(a (u y)).property.1,
      (hb y).1⟩)
  · have he := ht y
    have ez : (0 : unitInterval).val = 0 := rfl
    have eo : (1 : unitInterval).val = 1 := rfl
    cases b <;> simp only [depth, Bool.not_true, Bool.not_false, ite_false, ite_true,
      Bool.false_eq_true, ← Subtype.val_inj, ez,eo] at he ⊢
    · rw [he]
      simp [ha.ne]
    · constructor
      · constructor
        · rintro (h|h) <;> linarith
        · intro h;right;linarith
      · intro h;linarith

theorem side_test (hc : Function.Injective (cylinder A)) (hm : Meet A)
    (ha : Turns a (1/2)) (hf : ExtendsSmoothly a) (hi : ExtendsSmoothly a.symm)
    (hb : ∀ y, (a (u y)).val.1 < G.product.width ∧ (a (u y)).val.2 < 1)
    (hg : ∀ y, (g y).1 = G.product.enter (z y,(a (u y)).val.1))
    (ht : ∀ y, (g y).2.val = depth b (a (u y)).val.2) (hv : Safe A (g x)) :
    tracePlots A G s (cylinder A ∘ g) x ↔
      charts G.B.presentation s z x ∧ Plot (fun y => (u y).val) x := by
  obtain ⟨h1,h2,h3⟩ := strip_face hb hg ht x
  have reg : Regular M (g x) ↔ (u x).val ≠ 0 := by
    rw [ne_eq,← turns_zero ha (u x)]
    constructor
    · intro hr he
      have h := hr (h1.mpr (congrArg Prod.fst he))
      exact (h2.mpr (congrArg Prod.snd he)).elim h.1 h.2
    · intro hn hx
      exact ⟨fun h => hn (Prod.ext (h1.mp hx) (h2.mp (.inl h))),
        fun h => hn (Prod.ext (h1.mp hx) (h2.mp (.inr h)))⟩
  by_cases h0 : (u x).val = 0
  · have hr : ∀ y, sideCorner A G b (z y) (a (u y)).val ((cylinder A ∘ g) y) :=
      fun y => ⟨(g y).2,ht y,congrArg (cylinder A) (Prod.ext (hg y) rfl)⟩
    have hs := sector_test (B := fun v => v.1 < G.product.width ∧ v.2 < 1) (x := x) ha (lt_min G.product.positive zero_lt_one)
      (charts_local G.B) (side_inj hc b) hb hr
    rw [safe_cases hc hm hv,reg]
    constructor
    · rintro (⟨hn,_⟩|⟨c,h⟩)
      · exact (hn h0).elim
      have eq : c = b := by
        by_contra hn
        have he : c = !b := by cases c <;> cases b <;> simp_all
        exact h3 (by rw [← he]; exact (side_origin hc h).2)
      subst c
      exact ⟨(hs.mp h).1,(hs.mp h).2.2⟩
    · exact fun h => .inr ⟨b,hs.mpr ⟨h.1,h0,h.2⟩⟩
  · rw [regular_test hc hm hv (reg.mpr h0),strip_pair hb hg ht,turns_regular ha hf hi h0]

end Side

lemma loose_not_cyl (hm : Meet A) {a : D p × D q} (ha : ‖a.1.val‖ < 1)
    {v : M × unitInterval} (h : cylinder A v = block A a) : False := by
  obtain ⟨z,_,rfl⟩ := (hm _ _).mp h
  exact (mem_sphere_zero_iff_norm.mp z.1.property).not_lt ha

lemma sector_origin (h : sector P k w R s f x) : ∃ z, R z 0 (f x) := by
  obtain ⟨z,r,t,_,hr,_,he⟩ := h
  have h := he.self_of_nhds.2.2
  rw [hr,show ray 0 (k*t x) = 0 by simp [ray]] at h
  exact ⟨_,h⟩

lemma handle_test (hb : Function.Injective (block A)) (hm : Meet A)
    {g : s → D p × D q} (ha : ‖(g x).1.val‖ < 1) :
    tracePlots A G s (block A ∘ g) x ↔ handlePlots _ _ s g x := by
  refine ⟨?_,fun h => .inr (.inl ⟨g,ha,h,EventuallyEq.rfl⟩)⟩
  rintro (⟨_,_,_,_,he⟩|⟨a,_,hp,he⟩|⟨z,u,_,hu,_,he⟩|h|⟨_,h⟩)
  · exact (loose_not_cyl hm ha he.eq_of_nhds.symm).elim
  · exact ambient_local (fun z : D p × D q => (z.1.val,z.2.val)) hp
      (he.mono fun y hy => hb hy.symm)
  · have h := he.self_of_nhds
    rw [hu] at h
    exact (loose_not_cyl hm ha (wall_zero h).symm).elim
  · obtain ⟨_,h⟩ := sector_origin h
    exact (loose_not_cyl hm ha (rim_zero h).symm).elim
  · obtain ⟨_,_,_,e⟩ := sector_origin h
    exact (loose_not_cyl hm ha e.symm).elim

lemma handle_face (hb : Function.Injective (block A)) (hm : Meet A)
    {a : D p × D q} (ha : ‖a.1.val‖ < 1) :
    block A a ∈ boundarySet A ↔ ‖a.2.val‖ = 1 := by
  constructor
  · rintro ((⟨_,he⟩|⟨b,he⟩)|⟨_,_,he⟩)
    · exact (loose_not_cyl hm ha he).elim
    · induction b using Quot.inductionOn with
      | _ b =>
        cases b with
        | inl y => exact (loose_not_cyl hm ha (v := (y.val,1)) he).elim
        | inr z =>
          have e : (z.1,edge z.2) = a := hb he
          rw [← e]
          exact mem_sphere_zero_iff_norm.mp z.2.property
    · exact (loose_not_cyl hm ha he).elim
  · intro h
    exact .inl (.inr ⟨insertFace A (a.1,⟨_,mem_sphere_zero_iff_norm.mpr h⟩),rfl⟩)

lemma seam_cases (hc : Function.Injective (cylinder A)) (hm : Meet A)
    {f : s → Trace A} {z : Foot p q} (hf : f x = cylinder A (A.a z,1)) :
    tracePlots A G s f x ↔
      wallSmooth A s f x ∨ sector (ambient (fun z => (z.1.val,z.2.val))) (3/2)
        G.width (corner A G) s f x := by
  refine ⟨?_,fun h => h.elim (fun a => .inr (.inr (.inl a)))
    (fun a => .inr (.inr (.inr (.inl a))))⟩
  rintro (⟨a,ha,_,_,he⟩|⟨_,ha,_,he⟩|h|h|⟨_,h⟩)
  · have eq : a x = (A.a z,1) := hc (he.eq_of_nhds.symm.trans hf)
    rw [eq] at ha
    exact (ha rfl (mem_range_self _)).elim
  · exact (loose_not_cyl hm ha (hf.symm.trans he.eq_of_nhds)).elim
  · exact .inl h
  · exact .inr h
  · obtain ⟨v,t,_,he⟩ := sector_origin h
    have eq : A.a z = G.side.incl v := by
      exact (congrArg Prod.fst (hc (hf.symm.trans he))).trans (G.product.zero v)
    have hn := (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      (A.inside (mem_range_self z))
    exact (hn (show A.a z ∈ M.model.boundary M by rw [← G.full,eq];exact mem_range_self _)).elim

lemma wall_test (hc : Function.Injective (cylinder A)) (hm : Meet A)
    {f : s → Trace A} {z : Foot p q} (hf : f x = cylinder A (A.a z,1))
    (hz : ‖z.2.val‖ < 1) : tracePlots A G s f x ↔ wallSmooth A s f x := by
  rw [seam_cases hc hm hf]
  refine or_iff_left ?_
  intro h
  obtain ⟨v,hv⟩ := sector_origin h
  have e : z = (v.1,edge v.2) :=
    A.embedding.injective (congrArg Prod.fst (hc (hf.symm.trans (rim_zero hv))))
  rw [e] at hz
  exact (mem_sphere_zero_iff_norm.mp v.2.property).not_lt hz

lemma rim_test (hc : Function.Injective (cylinder A)) (hm : Meet A)
    {f : s → Trace A} {z : RingFace p q} (hf : corner A G z 0 (f x)) :
    tracePlots A G s f x ↔ sector (ambient (fun z => (z.1.val,z.2.val))) (3/2)
        G.width (corner A G) s f x := by
  rw [seam_cases hc hm (rim_zero hf)]
  refine or_iff_right ?_
  rintro ⟨v,u,hv,hu,_,he⟩
  have h := he.self_of_nhds
  rw [hu] at h
  have e : v x = (z.1,edge z.2) :=
    A.embedding.injective (congrArg Prod.fst (hc ((wall_zero h).symm.trans (rim_zero hf))))
  rw [e] at hv
  exact (mem_sphere_zero_iff_norm.mp z.2.property).not_lt hv

lemma seam_face (hc : Function.Injective (cylinder A)) (hb : Function.Injective (block A))
    (hm : Meet A) {z : Foot p q} (hz : ‖z.2.val‖ < 1) :
    cylinder A (A.a z,1) ∉ boundarySet A := by
  rintro ((⟨_,he⟩|⟨b,he⟩)|⟨v,hv,he⟩)
  · exact zero_ne_one (congrArg Prod.snd (hc he) : (0:unitInterval) = 1)
  · induction b using Quot.inductionOn with
    | _ b =>
      cases b with
      | inl y =>
        have e : y.val = A.a z := congrArg Prod.fst (hc he)
        exact y.property ⟨z,hz,e.symm⟩
      | inr w =>
        have e : (w.1,edge w.2) = (edge z.1,z.2) :=
          hb (he.trans ((hm _ _).mpr ⟨z,rfl,rfl⟩))
        rw [← show edge w.2 = z.2 from congrArg Prod.snd e] at hz
        exact (mem_sphere_zero_iff_norm.mp w.2.property).not_lt hz
  · have e : v.1 = A.a z := congrArg Prod.fst (hc he)
    exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      (A.inside ⟨z,e.symm⟩) hv

lemma rim_face (hc : Function.Injective (cylinder A)) (hm : Meet A)
    (hi : ∀ z, G.radial z ∈ M.model.interior M)
    (ho : ∀ z u b, Box G.width u → corner A G z u b →
      (b ∈ range (outgoingMap A) ↔ u.1 - u.2 = |u.1 + u.2|))
    {z : RingFace p q} {u : Plane} {b : Trace A} (hu : Box G.width u) (h : corner A G z u b) :
    b ∈ boundarySet A ↔ u.1 - u.2 = |u.1 + u.2| := by
  rw [← ho z u b hu h]
  have hn (v : M × unitInterval) (e : cylinder A v = b) :
      v.2 ≠ 0 ∧ v.1 ∈ M.model.interior M := by
    rcases h with ⟨r,t,_,ht,eb⟩|⟨a,_,_,eb⟩
    · rw [hc (e.trans eb)]
      refine ⟨?_,hi _⟩
      intro h0
      change t = 0 at h0
      rw [h0,show (0 : unitInterval).val = 0 from rfl] at ht
      linarith [G.small.2,(le_abs_self _).trans_lt hu.2]
    · obtain ⟨w,rfl,_⟩ := (hm _ _).mp (e.trans eb)
      exact ⟨one_ne_zero,A.inside (mem_range_self _)⟩
  refine ⟨?_,fun a => .inl (.inr a)⟩
  rintro ((⟨m,e⟩|a)|⟨v,hv,e⟩)
  · exact ((hn (m,0) e).1 rfl).elim
  · exact a
  · exact ((M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (hn v e).2 hv).elim

lemma scaled {n : ℕ} (v : S n) {r : ℝ} (hr : 0 < r) :
    ‖r • v.val‖ = r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp v.property,mul_one]

lemma scaled_inj {n : ℕ} {v w : S n} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (he : r • v.val = t • w.val) : r = t ∧ v = w := by
  have h : r = t := (scaled v hr).symm.trans ((congrArg norm he).trans (scaled w ht))
  subst t
  exact ⟨rfl,Subtype.ext (smul_right_injective _ hr.ne' he)⟩

lemma wall_inj (hc : Function.Injective (cylinder A)) (hb : Function.Injective (block A))
    (hm : Meet A) {z v : Foot p q} {u r : ℝ} {b : Trace A}
    (hu : u < 1) (hr : r < 1) (h : wallPoint A z u b) (g : wallPoint A v r b) :
    z = v ∧ u = r := by
  have cross {z v : Foot p q} {t : unitInterval} {a : D p} {u r : ℝ}
      (hr : r < 1) (ht : t.val = 1+u) (ha : a.val = (1-r) • v.1.val)
      (e : cylinder A (A.a z,t) = block A (a,v.2)) : z = v ∧ u = r := by
    obtain ⟨w,hw,hv⟩ := (hm _ _).mp e
    have ez : z = w := A.embedding.injective (congrArg Prod.fst hw)
    subst w
    have et : t.val = 1 := congrArg Subtype.val (congrArg Prod.snd hw)
    have hs : (1-r) • v.1.val = (1:ℝ) • z.1.val := by
      rw [← ha,one_smul]
      exact congrArg Subtype.val (congrArg Prod.fst hv)
    obtain ⟨h1,h2⟩ := scaled_inj (sub_pos.mpr hr) zero_lt_one hs
    exact ⟨Prod.ext h2.symm (congrArg Prod.snd hv).symm,by linarith⟩
  rcases h with ⟨t,ht,rfl⟩|⟨a,ha,rfl⟩ <;> rcases g with ⟨s,hs,e⟩|⟨d,hd,e⟩
  · have h : t.val = s.val := congrArg Subtype.val (congrArg Prod.snd (hc e))
    exact ⟨A.embedding.injective (congrArg Prod.fst (hc e)),by linarith⟩
  · exact cross hr ht hd e
  · obtain ⟨h1,h2⟩ := cross hu hs ha e.symm
    exact ⟨h1.symm,h2.symm⟩
  · have hs : (1-u) • z.1.val = (1-r) • v.1.val :=
      ha.symm.trans ((congrArg Subtype.val (congrArg Prod.fst (hb e))).trans hd)
    obtain ⟨h1,h2⟩ := scaled_inj (sub_pos.mpr hu) (sub_pos.mpr hr) hs
    exact ⟨Prod.ext h2 (congrArg (@Prod.snd (D p) (D q)) (hb e)),by linarith⟩

lemma plot_polar {n : ℕ} (v : s → S n) (r : s → ℝ) (hr : ∀ᶠ y in 𝓝 x, 0 < r y) :
    Plot (fun y => r y • (v y).val) x ↔ Plot (fun y => (v y).val) x ∧ Plot r x := by
  let l := fun a : V (n+1) => (‖a‖⁻¹ • a,‖a‖)
  have hd : ContDiffOn ℝ ∞ l {a | a ≠ 0} := by
    intro a ha
    have hi : ContDiffAt ℝ ∞ (id : V (n+1) → V (n+1)) a := contDiffAt_id
    have hn := hi.norm ℝ ha
    exact (((hn.inv (norm_ne_zero_iff.mpr ha)).smul hi).prodMk hn).contDiffWithinAt
  constructor
  · intro h
    have hx : r x • (v x).val ≠ 0 := norm_ne_zero_iff.mp
      ((scaled _ hr.self_of_nhds).trans_ne hr.self_of_nhds.ne')
    apply (plot_pair (fun y => ((v y).val,r y))).mp
    apply h.comp (isOpen_ne_fun continuous_id continuous_const) hx hd
    filter_upwards [hr] with y hy
    simp [l,scaled _ hy,inv_smul_smul₀ hy.ne']
  · rintro ⟨hv,h⟩
    exact (h.pair hv).comp isOpen_univ trivial (H := fun z => z.1 • z.2)
      (contDiff_fst.smul contDiff_snd).contDiffOn EventuallyEq.rfl

lemma plot_affine (b : Bool) (r : s → ℝ) :
    Plot (fun y => if b then 1-r y else 1+r y) x ↔ Plot r x := by
  cases b
  · constructor
    · intro h
      apply h.comp isOpen_univ trivial (H := fun t => t-1)
        (contDiff_id.sub contDiff_const).contDiffOn
      filter_upwards with y
      simp
    · intro h
      exact h.comp isOpen_univ trivial (H := fun t => 1+t)
        (contDiff_const.add contDiff_id).contDiffOn EventuallyEq.rfl
  · exact plot_depth true r

lemma trace_iff_congr {f g : s → Trace A} (he : f =ᶠ[𝓝 x] g) :
    tracePlots A G s f x ↔ tracePlots A G s g x :=
  ⟨fun h => trace_congr h he,fun h => trace_congr h he.symm⟩

def Attaches (A : Datum M p q) := ∀ z, matchesAt
  (ambient (fun w : Foot p q => (w.1.val,w.2.val))) (charts M.presentation) A.a z

set_option maxHeartbeats 700000 in
lemma joint_test (hc : Function.Injective (cylinder A)) (hb : Function.Injective (block A))
    (hm : Meet A) (ha : Attaches A)
    {z : s → Foot p q} {u : s → ℝ} {f : s → Trace A}
    (hz : ‖(z x).2.val‖ < 1) (hu : ∀ y, |u y| < 1) (cu : ContinuousAt u x)
    (he : ∀ y, wallPoint A (z y) (u y) (f y)) :
    tracePlots A G s f x ↔ Plot (fun y => ((z y).1.val,(z y).2.val,u y)) x := by
  rcases lt_trichotomy (u x) 0 with hn|hn|hn
  · have ex (y) : ∃ t : unitInterval, u y < 0 →
        t.val = 1+u y ∧ f y = cylinder A (A.a (z y),t) := by
      rcases he y with ⟨t,h1,h2⟩|⟨a,h1,_⟩
      · exact ⟨t,fun _ => ⟨h1,h2⟩⟩
      · refine ⟨0,fun h => False.elim ?_⟩
        have h2 : ‖a.val‖ ≤ 1 := a.property
        rw [h1,scaled _ (by linarith)] at h2
        linarith
    choose t ht using ex
    let g := fun y => (A.a (z y),t y)
    have eq : f =ᶠ[𝓝 x] cylinder A ∘ g :=
      (cu.eventually (gt_mem_nhds hn)).mono fun y hy => (ht y hy).2
    have h1 : (g x).2 ≠ 1 := by
      intro h
      have ht1 : (t x).val = 1 := congrArg Subtype.val h
      linarith [(ht x hn).1]
    have hv : Safe A (g x) := fun h => (h1 h).elim
    have hr : Regular M (g x) := fun h => ((M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      (A.inside (mem_range_self (z x))) h).elim
    rw [trace_iff_congr eq,regular_test hc hm hv hr]
    change charts M.presentation s (A.a ∘ z) x ∧ Plot (fun y => (t y).val) x ↔ _
    have heq : Plot (fun y => ((z y).1.val,(z y).2.val)) x ↔ charts M.presentation s (A.a ∘ z) x := ha _ d s z x rfl
    rw [← heq]
    have et : (fun y => (t y).val) =ᶠ[𝓝 x] (fun y => 1+u y) :=
      (cu.eventually (gt_mem_nhds hn)).mono fun y hy => (ht y hy).1
    have ep : Plot (fun y => (t y).val) x ↔ Plot u x :=
      (Iff.intro (fun h => plot_congr h et) (fun h => plot_congr h et.symm)).trans
        (plot_affine false u)
    change Plot (fun y => ((z y).1.val,(z y).2.val)) x ∧ _ ↔ _
    simp only [ep,plot_pair,and_assoc]
  · have h := he x
    rw [hn] at h
    rw [wall_test hc hm (wall_zero h) hz]
    refine ⟨?_,fun hp => ⟨z,u,hz,hn,hp,Eventually.of_forall he⟩⟩
    rintro ⟨v,r,_,hr,hp,hy⟩
    have hp' : Plot (fun y => ((v y).1.val,(v y).2.val,r y)) x := hp
    refine plot_congr hp' ?_
    filter_upwards [hy,hp'.cont.snd.snd.eventually (gt_mem_nhds
      (show r x < 1 by rw [hr];norm_num))] with y h1 h2
    obtain ⟨e1,e2⟩ := wall_inj hc hb hm h2 (abs_lt.mp (hu y)).2 h1 (he y)
    rw [e1,e2]
  · have ex (y) : ∃ a : D p, 0 < u y →
        a.val = (1-u y) • (z y).1.val ∧ f y = block A (a,(z y).2) := by
      rcases he y with ⟨t,h1,_⟩|⟨a,h1,h2⟩
      · exact ⟨center p,fun h => False.elim (by linarith [t.property.2])⟩
      · exact ⟨a,fun _ => ⟨h1,h2⟩⟩
    choose a ha' using ex
    let g := fun y => (a y,(z y).2)
    have eq : f =ᶠ[𝓝 x] block A ∘ g :=
      (cu.eventually (lt_mem_nhds hn)).mono fun y hy => (ha' y hy).2
    have hpos (y) := sub_pos.mpr (abs_lt.mp (hu y)).2
    have hx : ‖(a x).val‖ < 1 := by rw [(ha' x hn).1,scaled _ (hpos x)];linarith
    rw [trace_iff_congr eq,handle_test (g := g) hb hm hx]
    have et : (fun y => (a y).val) =ᶠ[𝓝 x] (fun y => (1-u y) • (z y).1.val) :=
      (cu.eventually (lt_mem_nhds hn)).mono fun y hy => (ha' y hy).1
    have ep : Plot (fun y => (a y).val) x ↔ Plot (fun y => (1-u y) • (z y).1.val) x :=
      ⟨fun h => plot_congr h et,fun h => plot_congr h et.symm⟩
    change Plot (fun y => ((a y).val,(z y).2.val)) x ↔ _
    rw [plot_pair,ep,plot_polar (fun y => (z y).1) _ (Eventually.of_forall hpos),
      show Plot (fun y => 1-u y) x ↔ Plot u x from plot_affine true u,plot_pair,plot_pair]
    tauto

def UniqueCorner (G : Germs A) := ∀ z u b c, corner A G z u b → corner A G z u c → b = c

lemma plot_neg (u : s → ℝ) : Plot (fun y => -u y) x ↔ Plot u x := by
  have aux (v : s → ℝ) (h : Plot v x) : Plot (fun y => -v y) x :=
    h.comp isOpen_univ trivial (H := fun t => -t) contDiff_id.neg.contDiffOn EventuallyEq.rfl
  exact ⟨fun h => by simpa using aux _ h,aux _⟩

lemma box_lt {v : Plane} (h : Box G.width v) :
    |v.1| < 1 ∧ |v.2| < 1 := ⟨h.1.trans G.small.2,h.2.trans G.small.2⟩

lemma radial_inside {v : Plane} (h : Box G.width v) :
    0 < 1+v.1 ∧ 0 < 1+v.2 := by
  have h1 := (abs_lt.mp (box_lt h).1).1
  have h2 := (abs_lt.mp (box_lt h).2).1
  constructor <;> linarith

section Rim
variable {z : s → RingFace p q} {u : s → Plane} {f : s → Trace A}
  (hc : Function.Injective (cylinder A)) (hb : Function.Injective (block A))
  (hm : Meet A) (ha : Attaches A) (hj : UniqueCorner G)
  (hfree : ∀ z, 0 < z.2.val → G.radial z ∉ range A.a)
  (hint : ∀ z, G.radial z ∈ M.model.interior M)
  (hw : ∀ y, Box G.width (u y)) (hs : ∀ y, 0 ≤ (u y).2 ∨ (u y).1 ≤ 0)
  (cu : ContinuousAt u x) (he : ∀ y, corner A G (z y) (u y) (f y))

def normalTest (z : s → RingFace p q) (u : s → Plane) (x : s) :=
  Plot (fun y => ((z y).1.val,(z y).2.val)) x ∧ Plot u x

include hc hb hm ha hw cu he in
set_option maxHeartbeats 600000 in
lemma rim_wall (h1 : (u x).1 < 0) :
    tracePlots A G s f x ↔ normalTest z u x := by
  classical
  let m := fun y => if (u y).1 < 0 then y else x
  have em : m =ᶠ[𝓝 x] id := by
    filter_upwards [cu.fst.eventually (gt_mem_nhds h1)] with y hy
    exact if_pos hy
  have hm1 (y) : (u (m y)).1 < 0 := by unfold m;split <;> assumption
  let a : s → D q := fun y => ⟨(1+(u (m y)).1) • (z (m y)).2.val,by
    rw [scaled _ (radial_inside (hw _)).1];linarith [hm1 y]⟩
  let v : s → Foot p q := fun y => ((z (m y)).1,a y)
  let r := fun y => -(u (m y)).2
  have hx : ‖(v x).2.val‖ < 1 := by
    change ‖(1+(u (m x)).1) • (z (m x)).2.val‖ < 1
    rw [scaled _ (radial_inside (hw _)).1];linarith [hm1 x]
  have hr (y) : |r y| < 1 := by simpa [r] using (box_lt (hw (m y))).2
  have cr : ContinuousAt r x := cu.snd.neg.congr (em.mono fun y hy =>
    congrArg (fun t => -(u t).2) hy.symm)
  have hwall (y) : wallPoint A (v y) (r y) ((f ∘ m) y) := by
    rcases he (m y) with ⟨d,t,hd,ht,ef⟩|⟨b,hb1,hb2,ef⟩
    · refine .inl ⟨t,by simpa [r,sub_eq_add_neg] using ht,?_⟩
      rw [Function.comp_apply,ef,G.agrees (z (m y),d) (a y) (by simp [a,hd])]
    · refine .inr ⟨b.1,?_,?_⟩
      · simpa [v,r] using hb1
      · have eq : b.2 = a y := Subtype.ext hb2
        rw [Function.comp_apply,ef]
        exact congrArg (block A) (Prod.ext rfl eq)
  have eqf : f ∘ m =ᶠ[𝓝 x] f := em.fun_comp f
  rw [← trace_iff_congr eqf,joint_test hc hb hm ha hx hr cr hwall]
  have eqp : (fun y => ((v y).1.val,(v y).2.val,r y)) =ᶠ[𝓝 x]
      (fun y => ((z y).1.val,(1+(u y).1) • (z y).2.val,-(u y).2)) := by
    filter_upwards [em] with y hy
    simp [v,r,a,hy]
  apply Iff.trans (Iff.intro (fun h => plot_congr h eqp) (fun h => plot_congr h eqp.symm))
  have hp := plot_polar (x := x) (fun y => (z y).2) (fun y => 1+(u y).1)
    (Eventually.of_forall fun y => (radial_inside (hw y)).1)
  have hh : Plot (fun y => 1+(u y).1) x ↔ Plot (fun y => (u y).1) x :=
    plot_affine false _
  simp only [normalTest,plot_pair,hp,hh,plot_neg,and_assoc]

include hc hm hj hfree hint hw he in
set_option maxHeartbeats 600000 in
lemma rim_cyl (h1 : (u x).1 > 0 ∨ (u x).2 > 0)
    (ht : ∀ᶠ y in 𝓝 x, 0 ≤ (u y).2) :
    tracePlots A G s f x ↔ normalTest z u x := by
  let l := fun y => (z y, (⟨(u y).1,abs_lt.mp (hw y).1⟩ : Ioo (-G.width) G.width))
  let t : s → unitInterval := fun y => ⟨1-max 0 (u y).2,by
    have a := (abs_lt.mp (box_lt (hw y)).2).2
    exact ⟨sub_nonneg.mpr (max_le zero_le_one a.le),sub_le_self _ (le_max_left _ _)⟩⟩
  let g := fun y => (G.radial (l y),t y)
  have et : (fun y => (t y).val) =ᶠ[𝓝 x] (fun y => 1-(u y).2) :=
    ht.mono fun y hy => by simp [t,max_eq_right hy]
  have ef : f =ᶠ[𝓝 x] cylinder A ∘ g := by
    filter_upwards [et] with y hy
    exact hj _ _ _ _ (he y) (.inl ⟨(l y).2,t y,rfl,hy,rfl⟩)
  have hsafe : Safe A (g x) := by
    intro e
    apply hfree (l x)
    have h : (t x).val = 1 := congrArg Subtype.val e
    change 0 < (u x).1
    rcases h1 with a|a
    · exact a
    · linarith [et.eq_of_nhds]
  have hreg : Regular M (g x) := fun h =>
    ((M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (hint (l x)) h).elim
  rw [trace_iff_congr ef,regular_test hc hm hsafe hreg]
  have ez : Plot (fun y => ((z y).1.val,(z y).2.val,(u y).1)) x ↔
      charts M.presentation s (G.radial ∘ l) x := G.patch.2 _ d s l x rfl
  have ep : Plot (fun y => (t y).val) x ↔ Plot (fun y => (u y).2) x :=
    (Iff.intro (fun h => plot_congr h et) (fun h => plot_congr h et.symm)).trans
      (plot_affine true _)
  change charts M.presentation s (G.radial ∘ l) x ∧ Plot (fun y => (t y).val) x ↔ _
  rw [← ez,ep]
  simp only [normalTest,plot_pair,and_assoc]

include hb hm hw cu he in
set_option maxHeartbeats 600000 in
lemma rim_block (h2 : (u x).2 < 0) :
    tracePlots A G s f x ↔ normalTest z u x := by
  have ex (y) : ∃ a : D p × D q, (u y).2 < 0 →
      a.1.val = (1+(u y).2) • (z y).1.val ∧
      a.2.val = (1+(u y).1) • (z y).2.val ∧ f y = block A a := by
    rcases he y with ⟨_,t,_,ht,_⟩|⟨a,ha⟩
    · exact ⟨(center p,center q),fun h => False.elim (by linarith [t.property.2])⟩
    · exact ⟨a,fun _ => ha⟩
  choose g hg using ex
  have hn := cu.snd.eventually (gt_mem_nhds h2)
  have ef : f =ᶠ[𝓝 x] block A ∘ g := hn.mono fun y hy => (hg y hy).2.2
  have hx : ‖(g x).1.val‖ < 1 := by
    rw [(hg x h2).1,scaled _ (radial_inside (hw x)).2];linarith
  rw [trace_iff_congr ef,handle_test hb hm hx]
  have ep : (fun y => ((g y).1.val,(g y).2.val)) =ᶠ[𝓝 x]
      (fun y => ((1+(u y).2) • (z y).1.val,(1+(u y).1) • (z y).2.val)) :=
    hn.mono fun y hy => Prod.ext (hg y hy).1 (hg y hy).2.1
  apply Iff.trans (Iff.intro (fun h => plot_congr h ep) (fun h => plot_congr h ep.symm))
  have hp := plot_polar (x := x) (fun y => (z y).2) (fun y => 1+(u y).1)
    (Eventually.of_forall fun y => (radial_inside (hw y)).1)
  have hq := plot_polar (x := x) (fun y => (z y).1) (fun y => 1+(u y).2)
    (Eventually.of_forall fun y => (radial_inside (hw y)).2)
  have hh : Plot (fun y => 1+(u y).1) x ↔ Plot (fun y => (u y).1) x :=
    plot_affine false _
  have hi : Plot (fun y => 1+(u y).2) x ↔ Plot (fun y => (u y).2) x :=
    plot_affine false _
  simp only [normalTest,plot_pair,hp,hq,hh,hi]
  tauto

include hc hb hm ha hj hfree hint hw hs cu he in
lemma rim_regular (hn : u x ≠ 0) :
    tracePlots A G s f x ↔ normalTest z u x := by
  rcases lt_or_ge (u x).1 0 with h1|h1
  · exact rim_wall hc hb hm ha hw cu he h1
  rcases lt_trichotomy (u x).2 0 with h2|h2|h2
  · exact rim_block hb hm hw cu he h2
  · have hp : 0 < (u x).1 := h1.lt_of_ne fun h => hn (Prod.ext h.symm h2)
    apply rim_cyl hc hm hj hfree hint hw he (.inl hp)
    filter_upwards [cu.fst.eventually (lt_mem_nhds hp)] with y hy
    exact (hs y).resolve_right (not_le.mpr hy)
  · exact rim_cyl hc hm hj hfree hint hw he (.inr h2)
      ((cu.snd.eventually (lt_mem_nhds h2)).mono fun _ h => le_of_lt h)
end Rim

def CornerInj (G : Germs A) := ∀ z w u v b, Box G.width u → Box G.width v →
    corner A G z u b → corner A G w v b → z = w ∧ u = v

theorem rim_plot (hc : Function.Injective (cylinder A)) (hb : Function.Injective (block A))
    (hm : Meet A) (ha : Attaches A) (hj : UniqueCorner G) (hinj : CornerInj G)
    (hfree : ∀ z, 0 < z.2.val → G.radial z ∉ range A.a)
    (hint : ∀ z, G.radial z ∈ M.model.interior M)
    {z : s → RingFace p q} {u : s → Upper} {f : s → Trace A} {a : Upper ≃ₜ Wide}
    (ht : Turns a (3/2)) (hf : ExtendsSmoothly a) (hi : ExtendsSmoothly a.symm)
    (hw : ∀ y, Box G.width (a (u y)).val) (cu : ContinuousAt u x)
    (he : ∀ y, corner A G (z y) (a (u y)).val (f y)) :
    tracePlots A G s f x ↔ Plot (fun y => ((z y).1.val,(z y).2.val)) x ∧
      Plot (fun y => (u y).val) x := by
  by_cases h0 : (u x).val = 0
  · have h := he x
    rw [(turns_zero ht _).mpr h0] at h
    rw [rim_test hc hm h]
    have eq := sector_test (B := Box G.width) (x := x) ht G.small.1
      (ambient_local (fun v : RingFace p q => (v.1.val,v.2.val)))
      (fun v w r t b _ _ => hinj v w r t b) hw he
    exact eq.trans ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h0,h.2⟩⟩
  · have c : ContinuousAt (fun y => (a (u y)).val) x :=
      continuous_subtype_val.continuousAt.comp (a.continuous.continuousAt.comp cu)
    exact (rim_regular hc hb hm ha hj hfree hint hw (fun y => (a (u y)).property)
      c he (mt (turns_zero ht _).mp h0)).trans
        (and_congr_right fun _ => (turns_regular ht hf hi h0).symm)

section Flat
variable [TopologicalSpace X] [TopologicalSpace Y] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def Flat (P : Plots X) (z : X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∃ c : OpenPartialHomeomorph X E, z ∈ c.source ∧
    ∀ {d : ℕ} (s : Set (Euclidean d)) (g : s → X) (x : s), g x ∈ c.source →
      ContinuousAt g x → (P s g x ↔ Plot (c ∘ g) x)

lemma flat_id (z : E) : Flat (ambient id) z E :=
  ⟨OpenPartialHomeomorph.refl E,trivial,fun _ _ _ _ _ => Iff.rfl⟩

lemma Flat.prod {Q : Plots Y} {z : X} {w : Y}
    (a : Flat P z E) (b : Flat Q w F) : Flat (pair P Q) (z,w) (E × F) := by
  obtain ⟨c,hc,tc⟩ := a
  obtain ⟨d,hd,td⟩ := b
  refine ⟨c.prod d,⟨hc,hd⟩,?_⟩
  intro n s g x hx cg
  exact (and_congr (tc s _ x hx.1 cg.fst) (td s _ x hx.2 cg.snd)).trans
    (plot_pair (x := x) (c.prod d ∘ g)).symm

lemma Flat.pull {Q : Plots Y} {i : X → Y} {z : X}
    (a : Flat Q (i z) E) (hi : IsOpenEmbedding i)
    (ht : ∀ {d : ℕ} (s : Set (Euclidean d)) (g : s → X) (x : s),
      ContinuousAt g x → (P s g x ↔ Q s (i ∘ g) x)) : Flat P z E := by
  letI : Nonempty X := ⟨z⟩
  obtain ⟨c,hc,tc⟩ := a
  refine ⟨(hi.toOpenPartialHomeomorph i).trans c,⟨trivial,hc⟩,?_⟩
  intro n s g x hx cg
  exact (ht s g x cg).trans (tc s _ x hx.2 (hi.continuous.continuousAt.comp cg))

open scoped RealInnerProductSpace in
lemma flat_sphere {n : ℕ} (z : S n) : Flat (ambient Subtype.val) z (V n) := by
  letI : Fact (Module.finrank ℝ (V (n+1)) = n+1) := ⟨by simp [V]⟩
  let v := -z
  let c := stereographic' n v
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    n (ne_zero_of_mem_unit_sphere v)).repr
  have hz : z ∈ c.source := by
    rw [show c = stereographic' n v from rfl,stereographic'_source]
    exact ne_neg_of_mem_unit_sphere ℝ z
  refine ⟨c,hz,?_⟩
  intro d s g x hx cg
  constructor
  · intro h
    have hp : Plot (fun y => (g y).val) x := h
    have hne : innerSL ℝ v.val (g x).val ≠ 1 := by
      intro he
      rw [show c = stereographic' n v from rfl,stereographic'_source] at hx
      exact hx ((sphere_ext_iff v (g x)).mpr he).symm
    exact hp.comp (isOpen_ne_fun (innerSL ℝ v.val).continuous continuous_const) hne
      (U.contDiff.comp_contDiffOn (contDiffOn_stereoToFun (v := v.val))) EventuallyEq.rfl
  · intro h
    have hd := ((contDiff_stereoInvFunAux (m := ∞) (v := v.val)).comp
      (ℝ ∙ v.val)ᗮ.subtypeL.contDiff).comp U.symm.contDiff
    apply h.comp isOpen_univ trivial hd.contDiffOn
    filter_upwards [cg.eventually (c.open_source.eventually_mem hx)] with y hy
    exact congrArg Subtype.val (c.left_inv hy)

end Flat

abbrev NN := ↥(Ici (0:ℝ))

section Height
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

def splitE (hd : Module.finrank ℝ E = n) : Euclidean (n+1) ≃L[ℝ] E × ℝ :=
  (splitLast n).trans ((ContinuousLinearEquiv.ofFinrankEq
    (show Module.finrank ℝ (Euclidean n) = Module.finrank ℝ E by simp [Euclidean,hd])).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ))

def halfE (hd : Module.finrank ℝ E = n) : E × NN ≃ₜ ModelSpace (n+1) .halfSpace where
  toFun z := ⟨(splitE hd).symm (z.1,z.2.val),by
    change ((splitE hd) ((splitE hd).symm (z.1,z.2.val))).2 ≥ 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact z.2.property⟩
  invFun v := ((splitE hd v.val).1,⟨(splitE hd v.val).2,v.property⟩)
  left_inv z := by ext <;> simp
  right_inv z := by apply Subtype.ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma halfE_plot (hd : Module.finrank ℝ E = n) (g : s → E × NN) :
    Plot (fun y => (halfE hd (g y)).val) x ↔
      Plot (fun y => (g y).1) x ∧ Plot (fun y => (g y).2.val) x := by
  let v := fun y => ((g y).1,(g y).2.val)
  rw [← show Plot v x ↔ _ from plot_pair v]
  constructor
  · intro h
    apply h.comp isOpen_univ trivial (splitE hd).contDiff.contDiffOn
    filter_upwards with y using (splitE hd).apply_symm_apply _
  · intro h
    exact h.comp isOpen_univ trivial (splitE hd).symm.contDiff.contDiffOn EventuallyEq.rfl

lemma halfE_face (hd : Module.finrank ℝ E = n) (z : E × NN) :
    (halfE hd z).val ∈ modelFace (n+1) .halfSpace ↔ z.2.val = 0 := by
  change ((splitE hd) ((splitE hd).symm (z.1,z.2.val))).2 = 0 ↔ _
  rw [ContinuousLinearEquiv.apply_symm_apply]

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem height_chart (hcont : ContinuousPlots (tracePlots A G))
    {j : Y → Trace A} (hj : IsOpenEmbedding j) (a : Y)
    {i : Y → X × NN} (hi : IsOpenEmbedding i)
    (hd : Module.finrank ℝ E = M.dim) (hf : Flat P (i a).1 E)
    (face : ∀ y, j y ∈ boundarySet A ↔ (i y).2.val = 0)
    (test : ∀ {d : ℕ} (s : Set (Euclidean d)) (g : s → Y) (x : s), ContinuousAt g x →
      (tracePlots A G s (j ∘ g) x ↔
        P s (fun y => (i (g y)).1) x ∧ Plot (fun y => (i (g y)).2.val) x)) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (j a) := by
  letI : Nonempty Y := ⟨a⟩
  obtain ⟨c,hc,tc⟩ := hf
  let e := ((hi.toOpenPartialHomeomorph i).trans
    (c.prod (OpenPartialHomeomorph.refl NN))).trans (halfE hd).toOpenPartialHomeomorph
  refine chart_of_patch hcont hj a e ⟨⟨trivial,hc,trivial⟩,trivial⟩ ?_ ?_
  · intro y _
    exact (face y).trans (halfE_face hd (c (i y).1,(i y).2)).symm
  · intro d s g x hx
    have eq (cg : ContinuousAt g x) : tracePlots A G s (j ∘ g) x ↔
        Plot (fun y => (e (g y)).val) x := by
      have ct := hi.continuous.continuousAt.comp cg
      exact (test s g x cg).trans ((and_congr_left'
        (tc s _ x hx.1.2.1 ct.fst)).trans
        (halfE_plot hd (fun y => (c (i (g y)).1,(i (g y)).2))).symm)
    constructor
    · intro h
      have cg : ContinuousAt g x := hj.isEmbedding.continuousAt_iff.mpr (hcont h)
      exact ⟨cg,(eq cg).mp h⟩
    · exact fun h => (eq h.1).mpr h.2
end Height

def upperSplit : Upper ≃ₜ ℝ × NN where
  toFun u := (u.val.1,⟨u.val.2,u.property⟩)
  invFun v := ⟨(v.1,v.2.val),v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem sector_chart [TopologicalSpace X] [TopologicalSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hcont : ContinuousPlots (tracePlots A G))
    {j : Y → Trace A} (hj : IsOpenEmbedding j) (a : Y)
    {i : Y → X × Upper} (hi : IsOpenEmbedding i)
    (hd : Module.finrank ℝ E + 1 = M.dim) (hf : Flat P (i a).1 E)
    (face : ∀ y, j y ∈ boundarySet A ↔ (i y).2.val.2 = 0)
    (test : ∀ {d : ℕ} (s : Set (Euclidean d)) (g : s → Y) (x : s), ContinuousAt g x →
      (tracePlots A G s (j ∘ g) x ↔
        P s (fun y => (i (g y)).1) x ∧ Plot (fun y => (i (g y)).2.val) x)) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (j a) := by
  let l := ((Homeomorph.refl X).prodCongr upperSplit).trans
    (Homeomorph.prodAssoc X ℝ NN).symm
  apply height_chart hcont hj a (l.isOpenEmbedding.comp hi)
    (E := E × ℝ) (by simpa [Module.finrank_prod] using hd)
    (hf.prod (flat_id (i a).2.val.1)) face
  intro d s g x cg
  exact (test s g x cg).trans
    ((and_congr_right fun _ => plot_pair (x := x) (fun y => (i (g y)).2.val)).trans
      and_assoc.symm)

abbrev RimBox (r : ℝ) :=
  {u : Plane // |u.1| < r ∧ |u.2| < r ∧ (0 ≤ u.2 ∨ u.1 ≤ 0)}

def toWide {r : ℝ} (u : RimBox r) : Wide := ⟨u.val,u.property.2.2⟩

lemma wide_open (r : ℝ) : IsOpenEmbedding (@toWide r) := by
  refine ⟨(IsEmbedding.subtypeVal.of_comp_iff).mp IsEmbedding.subtypeVal,?_⟩
  have eq : range (@toWide r) = {u : Wide | |u.val.1| < r ∧ |u.val.2| < r} := by
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.property.1,w.property.2.1⟩
    · exact fun h => ⟨⟨u.val,h.1,h.2,u.property⟩,rfl⟩
  rw [eq]
  exact (isOpen_lt continuous_subtype_val.fst.abs continuous_const).inter
    (isOpen_lt continuous_subtype_val.snd.abs continuous_const)

set_option maxHeartbeats 600000 in
theorem rim_chart (hc : Function.Injective (cylinder A)) (hb : Function.Injective (block A))
    (hm : Meet A) (ha : Attaches A) (hj : UniqueCorner G) (hinj : CornerInj G)
    (hfree : ∀ z, 0 < z.2.val → G.radial z ∉ range A.a)
    (hint : ∀ z, G.radial z ∈ M.model.interior M)
    (ho : ∀ z u b, Box G.width u → corner A G z u b →
      (b ∈ range (outgoingMap A) ↔ u.1 - u.2 = |u.1 + u.2|))
    (patch : RimPatches G) (hcont : ContinuousPlots (tracePlots A G))
    (z : RingFace p q) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (cylinder A (A.a (z.1,edge z.2),1)) := by
  obtain ⟨r,hr,hrw⟩ := exists_between G.small.1
  obtain ⟨j,hj',ej⟩ := patch r hr hrw
  obtain ⟨a,ht,hf,hi,hface⟩ := wide_map
  let o : RimBox r := ⟨0,by simp [hr]⟩
  have e0 := rim_zero (z := z) (G := G) (b := j (z,o)) (ej (z,o))
  rw [← e0]
  let l := a.symm ∘ (@toWide r)
  have el (v : RimBox r) : (a (l v)).val = v.val :=
    congrArg Subtype.val (a.apply_symm_apply _)
  have hw (v : RimBox r) : Box G.width (a (l v)).val := by
    rw [el]
    exact ⟨v.property.1.trans hrw,v.property.2.1.trans hrw⟩
  have ec (v : RingFace p q × RimBox r) : corner A G v.1 (a (l v.2)).val (j v) := by
    rw [el]
    exact ej v
  have hl : IsOpenEmbedding l := a.symm.isOpenEmbedding.comp (wide_open r)
  apply sector_chart hcont hj' (z,o) (IsOpenEmbedding.id.prodMap hl)
    (E := V p × V q) (by simp [Module.finrank_prod,V,A.dim,Nat.add_assoc])
    ((flat_sphere z.1).prod (flat_sphere z.2))
  · intro v
    exact (rim_face hc hm hint ho (hw v.2) (ec v)).trans (hface _).symm
  · intro d s g x cg
    have eq := rim_plot (x := x) hc hb hm ha hj hinj hfree hint ht hf hi
      (z := fun y => (g y).1) (u := l ∘ Prod.snd ∘ g) (f := j ∘ g)
      (fun y => hw (g y).2) (hl.continuous.continuousAt.comp cg.snd) (fun y => ec (g y))
    exact eq.trans (and_congr_left' (plot_pair (x := x)
      (fun y => ((g y).1.1.val,(g y).1.2.val))))

open IndexGeometry.GEO12.Support.AtlasComparison IndexGeometry.GEO12.Atlas in
lemma flat_interior (m : M) (hi : m ∈ M.model.interior M) :
    Flat (charts M.presentation) m (Euclidean M.dim) := by
  let c := chart M m
  let U := interior (modelSet M.dim M.kind)
  have hu : IsOpen U := isOpen_interior
  have hm : (c m).val ∈ U := by
    change extChartAt M.model m m ∈ interior (range M.model) at hi
    rw [modelRange,extValue] at hi
    exact hi
  let i : U → ModelSpace M.dim M.kind := Set.inclusion interior_subset
  have hi' : IsOpenEmbedding i := IsOpenEmbedding.inclusion interior_subset
    (hu.preimage continuous_subtype_val)
  letI : Nonempty U := ⟨⟨_,hm⟩⟩
  let e := (hu.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).lift_openEmbedding hi'
  have eq (v) (hv : v ∈ e.source) : e v = v.val := by
    obtain ⟨a,_,rfl⟩ := hv
    exact (hu.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).lift_openEmbedding_apply hi'
  refine ⟨c.trans e,⟨mem_chart_source _ _,⟨⟨_,hm⟩,trivial,rfl⟩⟩,?_⟩
  intro d s g x hx cg
  have ec : c.trans e ∘ g =ᶠ[𝓝 x] (fun y => (c (g y)).val) := by
    filter_upwards [cg.eventually ((c.trans e).open_source.eventually_mem hx)] with y hy
    exact eq _ hy.2
  have hc := M.compatible (chart_mem_atlas _ m)
  constructor
  · intro h
    exact plot_congr (h.2 c hc hx.1) ec.symm
  · intro h
    have hp := plot_congr h ec
    refine ⟨cg,fun a ha hy => ?_⟩
    have hf := (maps M M id).mp contMDiff_id
    obtain ⟨V,ho,hv,H,hd,he⟩ := (hf (g x)).2 c hc a ha hx.1 hy
    exact hp.comp ho hv hd (cg.eventually he)

lemma flat_old (z : G.B) : Flat (charts G.B.presentation) z (Euclidean G.B.dim) := by
  apply flat_interior
  exact (G.B.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    (show z ∉ G.B.model.boundary G.B by rw [G.side.noBoundary];simp)

abbrev Tick := ↥(Ico (0:ℝ) 1)

def clock (b : Bool) (t : Tick) : unitInterval :=
  ⟨depth b t.val,by
    have h := t.property
    cases b
    · exact ⟨h.1,h.2.le⟩
    · exact ⟨sub_nonneg.mpr h.2.le,sub_le_self _ h.1⟩⟩

lemma clock_open (b : Bool) : IsOpenEmbedding (clock b) := by
  have h : IsOpenEmbedding (clock false) := by
    apply IsOpenEmbedding.inclusion (s := Ico (0:ℝ) 1) (t := Icc (0:ℝ) 1) Ico_subset_Icc_self
    have e : (Subtype.val : unitInterval → ℝ) ⁻¹' Ico (0:ℝ) 1 =
        {x : unitInterval | x.val < 1} := by
      ext x
      exact ⟨fun a => a.2,fun a => ⟨x.property.1,a⟩⟩
    rw [e]
    exact isOpen_lt continuous_subtype_val continuous_const
  cases b
  · exact h
  · exact unitInterval.symmHomeomorph.isOpenEmbedding.comp h

lemma clock_surj (t : unitInterval) : ∃ b v, clock b v = t := by
  rcases t.property.2.eq_or_lt with ht|ht
  · exact ⟨true,⟨0,le_rfl,zero_lt_one⟩,Subtype.ext (by simp [clock,depth,ht])⟩
  · exact ⟨false,⟨t.val,t.property.1,ht⟩,rfl⟩

def nonneg {w : ℝ} (t : Ico (0:ℝ) w) : NN := ⟨t.val,t.property.1⟩

lemma nonneg_open (w : ℝ) : IsOpenEmbedding (@nonneg w) := by
  refine ⟨(IsEmbedding.subtypeVal.of_comp_iff).mp IsEmbedding.subtypeVal,?_⟩
  have e : range (@nonneg w) = {t : NN | t.val < w} := by
    ext t
    constructor
    · rintro ⟨a,rfl⟩;exact a.property.2
    · exact fun a => ⟨⟨t.val,t.property,a⟩,rfl⟩
  rw [e]
  exact isOpen_lt continuous_subtype_val continuous_const

lemma safe_iff (hm : Meet A) (v : M × unitInterval) :
    Safe A v ↔ cylinder A v ∉ range (block A) := by
  constructor
  · rintro h ⟨a,ha⟩
    exact safe_not_block hm h ha.symm
  · rintro h ht ⟨z,hz⟩
    exact h ⟨(edge z.1,z.2),((hm _ _).mpr ⟨z,Prod.ext hz.symm ht,rfl⟩).symm⟩

lemma safe_open (hc : IsClosedEmbedding (cylinder A)) (hb : IsClosedEmbedding (block A))
    (hm : Meet A) : IsOpen {v | Safe A v} := by
  simp_rw [safe_iff hm]
  exact hb.isClosed_range.isOpen_compl.preimage hc.continuous

lemma leg_open [TopologicalSpace X] [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z]
    {W : Type} [TopologicalSpace W] {l : X → Z} {r : Y → Z}
    (hl : IsEmbedding l) (hr : IsClosed (range r)) (h : ∀ z, z ∈ range l ∨ z ∈ range r)
    {i : W → X} (hi : IsOpenEmbedding i) (hs : ∀ w, l (i w) ∉ range r) :
    IsOpenEmbedding (l ∘ i) := by
  refine ⟨hl.comp hi.isEmbedding,?_⟩
  obtain ⟨U,hU,he⟩ := hl.isInducing.isOpen_iff.mp hi.isOpen_range
  have eq : range (l ∘ i) = U ∩ (range r)ᶜ := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨show i w ∈ l ⁻¹' U by rw [he];exact mem_range_self _,hs w⟩
    · rintro ⟨hz,hn⟩
      obtain ⟨x,rfl⟩ := (h z).resolve_right hn
      have hx : x ∈ range i := by rw [← he];exact hz
      obtain ⟨w,rfl⟩ := hx
      exact ⟨w,rfl⟩
  rw [eq]
  exact hU.inter hr.isOpen_compl

lemma legs (A : Datum M p q) (b : Trace A) :
    b ∈ range (cylinder A) ∨ b ∈ range (block A) := by
  induction b using Quot.inductionOn with
  | _ v =>
    cases v with
    | inl y => exact .inl ⟨y,rfl⟩
    | inr y => exact .inr ⟨y,rfl⟩

lemma clock_face (b : Bool) (v : Tick) :
    clock b v = 0 ∨ clock b v = 1 ↔ v.val = 0 := by
  have e0 : (0:unitInterval).val = 0 := rfl
  have e1 : (1:unitInterval).val = 1 := rfl
  have hv := v.property.2
  cases b <;> simp only [← Subtype.val_inj,e0,e1,clock,depth,Bool.false_eq_true,ite_true,ite_false]
  · simp [hv.ne]
  · constructor
    · rintro (h|h) <;> linarith
    · intro h;right;linarith

set_option maxHeartbeats 600000 in
theorem cylinder_interior (hc : IsClosedEmbedding (cylinder A)) (hb : IsClosedEmbedding (block A))
    (hm : Meet A) (hcont : ContinuousPlots (tracePlots A G))
    (m : M) (b : Bool) (t : Tick) (hi : m ∈ M.model.interior M)
    (hs : Safe A (m,clock b t)) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (cylinder A (m,clock b t)) := by
  let l := Prod.map (id : M → M) (clock b)
  have hl : IsOpenEmbedding l := IsOpenEmbedding.id.prodMap (clock_open b)
  let W : Set (M × Tick) := {v | v.1 ∈ M.model.interior M ∧ Safe A (l v)}
  have hw : IsOpen W := ((M.model.isOpen_interior (n := ∞) (by simp)).preimage
    continuous_fst).inter ((safe_open hc hb hm).preimage hl.continuous)
  let i := Prod.map (id : M → M) (@nonneg 1) ∘ (Subtype.val : W → M × Tick)
  have ei : IsOpenEmbedding i :=
    (IsOpenEmbedding.id.prodMap (nonneg_open 1)).comp hw.isOpenEmbedding_subtypeVal
  let j := l ∘ (Subtype.val : W → M × Tick)
  have ej : IsOpenEmbedding (cylinder A ∘ j) :=
    leg_open hc.isEmbedding hb.isClosed_range (legs A) (hl.comp hw.isOpenEmbedding_subtypeVal)
      (fun v => (safe_iff hm _).mp v.property.2)
  let a : W := ⟨(m,t),hi,hs⟩
  have hn (v : W) : (j v).1 ∉ M.model.boundary M :=
    (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp v.property.1
  refine height_chart hcont ej a ei (by simp [Euclidean]) (flat_interior m hi) ?_ ?_
  · intro v
    rw [Function.comp_apply,safe_face (v := j v) hc.injective hm v.property.2]
    simp only [hn v,or_false]
    exact clock_face b v.val.2
  · intro d s g x _
    have hr : Regular M (j (g x)) := fun h => (hn _ h).elim
    exact (regular_test (g := j ∘ g) hc.injective hm (g x).property.2 hr).trans
      (and_congr_right fun _ => plot_depth b (fun y => (g y).val.2.val))

def splitQuarter : NN × NN ≃ₜ Quarter where
  toFun z := ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  invFun v := (⟨v.val.1,v.property.1⟩,⟨v.val.2,v.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

set_option maxHeartbeats 900000 in
theorem cylinder_side (hc : IsClosedEmbedding (cylinder A)) (hb : IsClosedEmbedding (block A))
    (hm : Meet A) (hcont : ContinuousPlots (tracePlots A G))
    (z : G.B) (b : Bool) (t : Tick) (hs : Safe A (G.side.incl z,clock b t)) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (cylinder A (G.side.incl z,clock b t)) := by
  obtain ⟨a,ha,hf,hi,face⟩ := quarter_map
  let L := G.B × Ico (0:ℝ) G.product.width
  let l : L × Tick → M × unitInterval := fun v =>
    (G.product.enter (v.1.1,v.1.2.val),clock b v.2)
  have hl : IsOpenEmbedding l := (stripOpen G.product).prodMap (clock_open b)
  let W : Set (L × Tick) := {v | Safe A (l v)}
  have hw : IsOpen W := (safe_open hc hb hm).preimage hl.continuous
  let j := l ∘ (Subtype.val : W → L × Tick)
  have ej : IsOpenEmbedding (cylinder A ∘ j) :=
    leg_open hc.isEmbedding hb.isClosed_range (legs A) (hl.comp hw.isOpenEmbedding_subtypeVal)
      (fun v => (safe_iff hm _).mp v.property)
  let qmap := a.symm ∘ splitQuarter ∘ Prod.map (@nonneg G.product.width) (@nonneg 1)
  have hq : IsOpenEmbedding qmap := a.symm.isOpenEmbedding.comp (splitQuarter.isOpenEmbedding.comp
    ((nonneg_open _).prodMap (nonneg_open _)))
  let i := Prod.map (id : G.B → G.B) qmap ∘
    (Homeomorph.prodAssoc G.B (Ico (0:ℝ) G.product.width) Tick) ∘ (Subtype.val : W → L × Tick)
  have ei : IsOpenEmbedding i := (IsOpenEmbedding.id.prodMap hq).comp
    ((Homeomorph.prodAssoc _ _ _).isOpenEmbedding.comp hw.isOpenEmbedding_subtypeVal)
  let r : Ico (0:ℝ) G.product.width := ⟨0,le_rfl,G.product.positive⟩
  have ez : l ((z,r),t) = (G.side.incl z,clock b t) := Prod.ext (G.product.zero z) rfl
  let v : W := ⟨((z,r),t),show Safe A (l ((z,r),t)) by rw [ez];exact hs⟩
  have eq (w : W) : (a (i w).2).val = (w.val.1.2.val,w.val.2.val) :=
    congrArg Subtype.val (a.apply_symm_apply _)
  rw [← ez]
  refine sector_chart hcont ej v ei (by simp [Euclidean,G.side.dim]) (flat_old z) ?_ ?_
  · intro w
    rw [Function.comp_apply,safe_face (v := j w) hc.injective hm w.property,face,eq]
    change clock b w.val.2 = 0 ∨ clock b w.val.2 = 1 ∨
      G.product.enter (w.val.1.1,w.val.1.2.val) ∈ M.model.boundary M ↔ _
    rw [← or_assoc,clock_face,Atlas.boundary,stripBoundary G.product w.val.1,or_comm]
  · intro d s g x _
    refine side_test (z := fun y => (i (g y)).1) (u := fun y => (i (g y)).2)
      (g := j ∘ g) (b := b) hc.injective hm ha hf hi ?_ ?_ ?_ (g x).property
    · intro y;rw [eq];exact ⟨(g y).val.1.2.property.2,(g y).val.2.property.2⟩
    · intro y;rw [eq];rfl
    · intro y;rw [eq];rfl

theorem cylinder_chart (hc : IsClosedEmbedding (cylinder A)) (hb : IsClosedEmbedding (block A))
    (hm : Meet A) (hcont : ContinuousPlots (tracePlots A G))
    (v : M × unitInterval) (hs : Safe A v) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (cylinder A v) := by
  obtain ⟨m,t⟩ := v
  obtain ⟨b,r,rfl⟩ := clock_surj t
  by_cases h : m ∈ M.model.boundary M
  · rw [← G.full] at h
    obtain ⟨z,rfl⟩ := h
    exact cylinder_side hc hb hm hcont z b r hs
  · exact cylinder_interior hc hb hm hcont m b r
      ((M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr h) hs

abbrev Ball (n : ℕ) := {v : V (n+1) // ‖v‖ < 1}
def ballDisk {n : ℕ} (x : Ball n) : D n := ⟨x.val,x.property.le⟩

lemma ball_open (n : ℕ) : IsOpenEmbedding (@ballDisk n) :=
  IsOpenEmbedding.inclusion (s := {x : V (n+1) | ‖x‖ < 1}) (t := {x : V (n+1) | ‖x‖ ≤ 1}) (fun x h => show ‖x‖ ≤ 1 from le_of_lt h)
    (isOpen_lt continuous_subtype_val.norm continuous_const)

lemma ball_val (n : ℕ) : IsOpenEmbedding (Subtype.val : Ball n → V (n+1)) :=
  (isOpen_lt continuous_id.norm continuous_const).isOpenEmbedding_subtypeVal

set_option maxHeartbeats 600000 in
lemma block_open (hc : IsClosedEmbedding (cylinder A)) (hb : IsClosedEmbedding (block A))
    (hm : Meet A) :
    IsOpenEmbedding (block A ∘ Prod.map (@ballDisk p) (id : D q → D q)) := by
  refine leg_open hb.isEmbedding hc.isClosed_range (fun y => (legs A y).symm)
    ((ball_open _).prodMap IsOpenEmbedding.id) ?_
  rintro y ⟨v,h⟩
  exact loose_not_cyl (a := (ballDisk y.1,y.2)) hm y.1.property h

def positiveHeight (x : ℝ) : NN := ⟨Real.exp x,(Real.exp_pos _).le⟩

lemma positive_open : IsOpenEmbedding positiveHeight := by
  refine ⟨IsEmbedding.of_comp (by unfold positiveHeight;fun_prop)
    continuous_subtype_val Real.isOpenEmbedding_exp.isEmbedding,?_⟩
  have eq : range positiveHeight = {v : NN | 0 < v.val} := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩;exact Real.exp_pos _
    · exact fun h => ⟨Real.log v.val,Subtype.ext (Real.exp_log h)⟩
  rw [eq]
  exact isOpen_lt continuous_const continuous_subtype_val

lemma exp_plot (g : s → ℝ) : Plot (fun y => Real.exp (g y)) x ↔ Plot g x := by
  constructor
  · intro h
    apply h.comp isClosed_singleton.isOpen_compl (Real.exp_pos (g x)).ne' Real.contDiffOn_log
    exact Eventually.of_forall fun y => Real.log_exp _
  · intro h
    exact h.comp isOpen_univ trivial Real.contDiff_exp.contDiffOn EventuallyEq.rfl

lemma linear_plot {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E ≃L[ℝ] F) (g : s → E) :
    Plot (l ∘ g) x ↔ Plot g x :=
  ⟨fun h => h.comp isOpen_univ trivial l.symm.contDiff.contDiffOn
    (Eventually.of_forall fun _ => l.symm_apply_apply _),
    fun h => h.comp isOpen_univ trivial l.contDiff.contDiffOn EventuallyEq.rfl⟩

set_option maxHeartbeats 600000 in
theorem handle_interior (hc : IsClosedEmbedding (cylinder A)) (hb : IsClosedEmbedding (block A))
    (hm : Meet A) (hcont : ContinuousPlots (tracePlots A G)) (z : Ball p × Ball q) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (block A (ballDisk z.1,ballDisk z.2)) := by
  let l : (V (p+1) × V (q+1)) ≃L[ℝ] Euclidean M.dim × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,V,Euclidean,A.dim];omega)
  let v : Ball p × Ball q → V (p+1) × V (q+1) := Prod.map Subtype.val Subtype.val
  let i := Prod.map (id : Euclidean M.dim → Euclidean M.dim) positiveHeight ∘ l ∘ v
  have hi : IsOpenEmbedding i := (IsOpenEmbedding.id.prodMap positive_open).comp
    (l.toHomeomorph.isOpenEmbedding.comp ((ball_val p).prodMap (ball_val q)))
  have hj := (block_open hc hb hm).comp ((IsOpenEmbedding.id (X := Ball p)).prodMap (ball_open q))
  refine height_chart hcont hj z hi (by simp [Euclidean]) (flat_id (i z).1) ?_ ?_
  · intro y
    exact (handle_face (a := (ballDisk y.1,ballDisk y.2)) hb.injective hm y.1.property).trans
      (iff_of_false y.2.property.ne (Real.exp_pos _).ne')
  · intro d s g x _
    have h := handle_test (G := G) (x := x)
      (g := fun y => (ballDisk (g y).1,ballDisk (g y).2)) hb.injective hm (g x).1.property
    exact h.trans (((linear_plot (x := x) l (v ∘ g)).symm.trans
      (plot_pair (l ∘ v ∘ g))).trans (and_congr_right fun _ =>
        (exp_plot (fun y => (l (v (g y))).2)).symm))

def collarDisk {n : ℕ} (z : S n × Tick) : D n :=
  ⟨(1-z.2.val) • z.1.val,by
    rw [scaled _ (sub_pos.mpr z.2.property.2)]
    exact sub_le_self _ z.2.property.1⟩

lemma collar_norm {n : ℕ} (z : S n × Tick) :
    ‖(collarDisk z).val‖ = 1-z.2.val := scaled _ (sub_pos.mpr z.2.property.2)

lemma collar_open (n : ℕ) : IsOpenEmbedding (@collarDisk n) := by
  let l : Tick → Ioi (0:ℝ) := fun t => ⟨1-t.val,sub_pos.mpr t.property.2⟩
  have hl : IsEmbedding l := (IsEmbedding.subtypeVal.of_comp_iff).mp
    (show IsEmbedding ((Subtype.val : unitInterval → ℝ) ∘ clock true) from IsEmbedding.subtypeVal.comp (clock_open true).isEmbedding)
  have hi0 := IsEmbedding.subtypeVal.comp ((homeomorphUnitSphereProd (V (n+1))).symm.isEmbedding.comp
      ((IsEmbedding.id (X := S n)).prodMap hl))
  have hi : IsEmbedding (@collarDisk n) := (IsEmbedding.subtypeVal.of_comp_iff).mp hi0
  refine ⟨hi,?_⟩
  have eq : range (@collarDisk n) = {v : D n | 0 < ‖v.val‖} := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      change 0 < ‖(collarDisk z).val‖
      rw [collar_norm];exact sub_pos.mpr z.2.property.2
    · intro h
      change 0 < ‖v.val‖ at h
      let t : Tick := ⟨1-‖v.val‖,sub_nonneg.mpr v.property,sub_lt_self _ h⟩
      let z : S n := ⟨‖v.val‖⁻¹ • v.val,mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne'])⟩
      exact ⟨(z,t),Subtype.ext (by simp [t,z,collarDisk,smul_inv_smul₀ h.ne'])⟩
  rw [eq]
  exact isOpen_lt continuous_const continuous_subtype_val.norm

set_option maxHeartbeats 600000 in
theorem handle_outer (hc : IsClosedEmbedding (cylinder A)) (hb : IsClosedEmbedding (block A))
    (hm : Meet A) (hcont : ContinuousPlots (tracePlots A G)) (z : Ball p) (w : S q) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (block A (ballDisk z,edge w)) := by
  let t : Tick := ⟨0,le_rfl,zero_lt_one⟩
  have e : collarDisk (w,t) = edge w := by apply Subtype.ext;simp [collarDisk,t,edge]
  rw [← e]
  let l := (Homeomorph.prodAssoc (Ball p) (S q) Tick)
  let j := Prod.map (id : Ball p → Ball p) (@collarDisk q) ∘ l
  have hj := (block_open hc hb hm).comp
    ((IsOpenEmbedding.id.prodMap (collar_open q)).comp l.isOpenEmbedding)
  have hi := (IsOpenEmbedding.id.prodMap (nonneg_open 1) :
    IsOpenEmbedding (Prod.map (id : Ball p × S q → Ball p × S q) (@nonneg 1)))
  have hz : Flat (ambient Subtype.val) z (V (p+1)) :=
    (flat_id z.val).pull (ball_val p) (fun _ _ _ _ => Iff.rfl)
  refine height_chart hcont hj ((z,w),t) hi (by simp [V,Module.finrank_prod,A.dim];omega)
    (hz.prod (flat_sphere w)) ?_ ?_
  · intro y
    apply (handle_face (a := (ballDisk y.1.1,collarDisk (y.1.2,y.2))) hb.injective hm
      y.1.1.property).trans
    rw [collar_norm]
    change 1-y.2.val = 1 ↔ y.2.val = 0
    constructor <;> intro h <;> linarith
  · intro d s g x _
    have h := handle_test (G := G) (x := x)
      (g := fun y => (ballDisk (g y).1.1,collarDisk ((g y).1.2,(g y).2)))
      hb.injective hm (g x).1.1.property
    apply h.trans
    change Plot (fun y => ((g y).1.1.val,(1-(g y).2.val) • (g y).1.2.val)) x ↔
      (Plot (fun y => (g y).1.1.val) x ∧ Plot (fun y => (g y).1.2.val) x) ∧
        Plot (fun y => (g y).2.val) x
    rw [plot_pair,plot_polar (fun y => (g y).1.2) (fun y => 1-(g y).2.val)
      (Eventually.of_forall fun y => sub_pos.mpr (g y).2.property.2),
      show Plot (fun y => 1-(g y).2.val) x ↔ _ from plot_affine true (fun y => (g y).2.val),
      and_assoc]

abbrev Base (p q : ℕ) := S p × Ball q
abbrev Span := ↥(Ioo (-1:ℝ) 1)
abbrev Joint (p q : ℕ) := Base p q × Span

def foot (z : Base p q) : Foot p q := (z.1,ballDisk z.2)

def lower (z : Base p q × Tick) : Joint p q :=
  (z.1,⟨-z.2.val,neg_lt_neg z.2.property.2,lt_of_le_of_lt (neg_nonpos.mpr z.2.property.1)
    zero_lt_one⟩)
def higher (z : Base p q × Tick) : Joint p q :=
  (z.1,⟨z.2.val,lt_of_lt_of_le neg_one_lt_zero z.2.property.1,z.2.property.2⟩)

def cylHalf (A : Datum M p q) (z : Base p q × Tick) : M × unitInterval :=
  (A.a (foot z.1),clock true z.2)
def diskHalf (z : Base p q × Tick) : D p × D q :=
  (collarDisk (z.1.1,z.2),ballDisk z.1.2)

lemma cylHalf_open (he : IsClosed (exterior A)) : IsOpenEmbedding (cylHalf A) := by
  have hi : IsEmbedding (@foot p q) := IsEmbedding.id.prodMap (ball_open q).isEmbedding
  have eo : range (A.a ∘ foot) = (exterior A)ᶜ := by
    unfold exterior
    rw [compl_compl]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨foot z,z.2.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(z.1,⟨z.2.val,hz⟩),rfl⟩
  have ho : IsOpenEmbedding (A.a ∘ foot) :=
    ⟨A.embedding.comp hi,by rw [eo];exact he.isOpen_compl⟩
  exact ho.prodMap (clock_open true)

lemma diskHalf_open (p q : ℕ) : IsOpenEmbedding (@diskHalf p q) := by
  let e := ((Homeomorph.prodAssoc (S p) (Ball q) Tick).trans
    ((Homeomorph.refl (S p)).prodCongr (Homeomorph.prodComm (Ball q) Tick))).trans
      (Homeomorph.prodAssoc (S p) Tick (Ball q)).symm
  exact ((collar_open p).prodMap (ball_open q)).comp e.isOpenEmbedding

def jointMap (A : Datum M p q) (z : Joint p q) : Trace A :=
  if h : z.2.val ≤ 0 then
    cylinder A (cylHalf A (z.1,⟨-z.2.val,neg_nonneg.mpr h,by linarith [z.2.property.1]⟩))
  else block A (diskHalf (z.1,⟨z.2.val,(not_le.mp h).le,z.2.property.2⟩))

lemma lower_eq (A : Datum M p q) (z : Base p q × Tick) :
    jointMap A (lower z) = cylinder A (cylHalf A z) := by
  unfold jointMap
  rw [dif_pos (show (lower z).2.val ≤ 0 from neg_nonpos.mpr z.2.property.1)]
  exact congrArg (cylinder A ∘ cylHalf A) (Prod.ext rfl (Subtype.ext (neg_neg _)))

lemma higher_eq (A : Datum M p q) (z : Base p q × Tick) :
    jointMap A (higher z) = block A (diskHalf z) := by
  unfold jointMap
  split
  · rename_i h
    have ht : z.2.val = 0 := le_antisymm h z.2.property.1
    apply Quot.sound
    refine ⟨foot z.1,?_,?_⟩
    · apply congrArg Sum.inl
      refine Prod.ext rfl ?_
      apply Subtype.ext
      simp [cylHalf,clock,depth,higher,ht]
    · apply congrArg Sum.inr
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      simp [diskHalf,collarDisk,ht,foot,edge]
  · rfl

lemma halves (z : Joint p q) :
    (∃ v, lower v = z) ∨ (∃ v, higher v = z) := by
  rcases le_total z.2.val 0 with h|h
  · exact .inl ⟨(z.1,⟨-z.2.val,neg_nonneg.mpr h,by linarith [z.2.property.1]⟩),
      Prod.ext rfl (Subtype.ext (neg_neg _))⟩
  · exact .inr ⟨(z.1,⟨z.2.val,h,z.2.property.2⟩),rfl⟩

lemma joint_spec (A : Datum M p q) (z : Joint p q) :
    wallPoint A (foot z.1) z.2.val (jointMap A z) := by
  rcases halves z with ⟨v,rfl⟩|⟨v,rfl⟩
  · exact .inl ⟨clock true v.2,by simp [clock,depth,lower,sub_eq_add_neg],lower_eq _ _⟩
  · exact .inr ⟨collarDisk (v.1.1,v.2),rfl,higher_eq _ _⟩

lemma joint_inj (hc : Function.Injective (cylinder A)) (hb : Function.Injective (block A))
    (hm : Meet A) : Function.Injective (jointMap A) := by
  intro v w h
  have hw := joint_spec A w
  rw [← h] at hw
  obtain ⟨h1,h2⟩ := wall_inj hc hb hm v.2.property.2 w.2.property.2 (joint_spec A v) hw
  have hi : Function.Injective (@foot p q) :=
    (IsOpenEmbedding.id.prodMap (ball_open q)).injective
  exact Prod.ext (hi h1) (Subtype.ext h2)

lemma joint_cont (hc : Continuous (cylinder A)) (hb : Continuous (block A))
    (he : IsClosed (exterior A)) : Continuous (jointMap A) := by
  let L : Set (Joint p q) := {v | v.2.val ≤ 0}
  let H : Set (Joint p q) := {v | 0 ≤ v.2.val}
  have hl : IsClosed L := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have hh : IsClosed H := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have eq : L ∪ H = univ := eq_univ_of_forall fun z => le_total z.2.val 0
  rw [← continuousOn_univ,← eq,continuousOn_union_iff_of_isClosed hl hh,
    continuousOn_iff_continuous_domRestrict,continuousOn_iff_continuous_domRestrict]
  constructor
  · let i : L → Base p q × Tick := fun v => (v.val.1,⟨-v.val.2.val,neg_nonneg.mpr v.property,
      by linarith [v.val.2.property.1]⟩)
    have ci : Continuous i := by unfold i;fun_prop
    have e : L.domRestrict (jointMap A) = cylinder A ∘ cylHalf A ∘ i := by
      funext v
      have hv : lower (i v) = v.val := Prod.ext rfl (Subtype.ext (neg_neg _))
      exact (congrArg (jointMap A) hv.symm).trans (lower_eq A (i v))
    rw [e]
    exact hc.comp ((cylHalf_open he).continuous.comp ci)
  · let i : H → Base p q × Tick := fun v =>
      (v.val.1,⟨v.val.2.val,v.property,v.val.2.property.2⟩)
    have ci : Continuous i := by unfold i;fun_prop
    have e : H.domRestrict (jointMap A) = block A ∘ diskHalf ∘ i := by
      funext v
      exact higher_eq A (i v)
    rw [e]
    exact hb.comp ((diskHalf_open p q).continuous.comp ci)

lemma joint_cyl (hm : Meet A) {z : Joint p q} {v : M × unitInterval}
    (h : jointMap A z = cylinder A v) : ∃ w, lower w = z := by
  rcases halves z with h'|⟨w,rfl⟩
  · exact h'
  rw [higher_eq] at h
  obtain ⟨u,_,hu⟩ := (hm _ _).mp h.symm
  have hn : ‖(collarDisk (w.1.1,w.2)).val‖ = 1 :=
    (congrArg (fun a : D p × D q => ‖a.1.val‖) hu).trans
      (mem_sphere_zero_iff_norm.mp u.1.property)
  rw [collar_norm] at hn
  change 1-w.2.val = 1 at hn
  exact ⟨w,Prod.ext rfl (Subtype.ext (show -w.2.val = w.2.val by linarith))⟩

lemma joint_block (hm : Meet A) {z : Joint p q} {v : D p × D q}
    (h : jointMap A z = block A v) : ∃ w, higher w = z := by
  rcases halves z with ⟨w,rfl⟩|h'
  · rw [lower_eq] at h
    obtain ⟨u,hu,_⟩ := (hm _ _).mp h
    have hn : 1-w.2.val = 1 := congrArg (fun a : M × unitInterval => a.2.val) hu
    exact ⟨w,Prod.ext rfl (Subtype.ext (show w.2.val = -w.2.val by linarith))⟩
  · exact h'

lemma preimage_half [TopologicalSpace X] [TopologicalSpace Y] {Z W : Type}
    [TopologicalSpace W] {j : X → Z} {k : W → Y} {i : W → X} {l : Y → Z}
    (hl : Function.Injective l) (hk : IsOpenEmbedding k) (hi : Continuous i)
    (h : ∀ w, j (i w) = l (k w)) (lift : ∀ {x y}, j x = l y → ∃ w, i w = x)
    {U : Set X} (hu : IsOpen U) : IsOpen (l ⁻¹' (j '' U)) := by
  have eq : l ⁻¹' (j '' U) = k '' (i ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨w,rfl⟩ := lift he
      exact ⟨w,hx,hl ((h w).symm.trans he)⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨_,hw,h w⟩
  rw [eq]
  exact hk.isOpenMap _ (hu.preimage hi)

lemma joint_open (hc : IsClosedEmbedding (cylinder A)) (hb : IsClosedEmbedding (block A))
    (hm : Meet A) (he : IsClosed (exterior A)) : IsOpenEmbedding (jointMap A) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (joint_cont hc.continuous hb.continuous he) (joint_inj hc.injective hb.injective hm)
  intro U hu
  have h1 := preimage_half hc.injective (cylHalf_open he)
    (show Continuous (@lower p q) by unfold lower;fun_prop) (lower_eq A) (joint_cyl hm) hu
  have h2 := preimage_half hb.injective (diskHalf_open p q)
    (show Continuous (@higher p q) by unfold higher;fun_prop) (higher_eq A) (joint_block hm) hu
  rw [← isClosed_compl_iff]
  have eq (T : Set (Trace A)) : T = cylinder A '' (cylinder A ⁻¹' T) ∪ block A '' (block A ⁻¹' T) := by
    ext b
    rw [image_preimage_eq_inter_range,image_preimage_eq_inter_range,← inter_union_distrib_left]
    exact ⟨fun h => ⟨h,legs A b⟩,fun h => h.1⟩
  rw [eq (jointMap A '' U)ᶜ]
  exact (hc.isClosedMap _ h1.isClosed_compl).union (hb.isClosedMap _ h2.isClosed_compl)

lemma joint_inside (hc : Function.Injective (cylinder A)) (hb : Function.Injective (block A))
    (hm : Meet A) (v : Joint p q) : jointMap A v ∉ boundarySet A := by
  by_cases h0 : v.2.val = 0
  · have h := joint_spec A v
    rw [h0] at h
    rw [wall_zero h]
    exact seam_face hc hb hm v.1.2.property
  rcases halves v with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [lower_eq]
    have ht := w.2.property.2
    change -w.2.val ≠ 0 at h0
    have hn : (cylHalf A w).2 ≠ 1 := by
      intro e
      have : 1-w.2.val = 1 := congrArg Subtype.val e
      exact h0 (by linarith)
    rw [safe_face hc hm (show Safe A (cylHalf A w) from fun h => (hn h).elim)]
    rintro (h|h|h)
    · have : 1-w.2.val = 0 := congrArg Subtype.val h
      linarith
    · exact hn h
    · exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
        (A.inside (mem_range_self (foot w.1))) h
  · rw [higher_eq]
    change w.2.val ≠ 0 at h0
    have ht : ‖(diskHalf w).1.val‖ < 1 := (collar_norm (w.1.1,w.2)).trans_lt
      (sub_lt_self _ (lt_of_le_of_ne w.2.property.1 h0.symm))
    rw [handle_face hb hm ht]
    exact w.1.2.property.ne

set_option maxHeartbeats 700000 in
theorem joint_chart (hc : IsClosedEmbedding (cylinder A)) (hb : IsClosedEmbedding (block A))
    (hm : Meet A) (ha : Attaches A) (he : IsClosed (exterior A))
    (hcont : ContinuousPlots (tracePlots A G)) (z : Foot p q) (hz : ‖z.2.val‖ < 1) :
    atPoint M.dim (tracePlots A G) (boundarySet A) (cylinder A (A.a z,1)) := by
  let a : Joint p q := ((z.1,⟨z.2.val,hz⟩),⟨0,neg_one_lt_zero,zero_lt_one⟩)
  have eq : jointMap A a = cylinder A (A.a z,1) := wall_zero (joint_spec A a)
  rw [← eq]
  let i := Prod.map (id : Base p q → Base p q) (positiveHeight ∘ (Subtype.val : Span → ℝ))
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap
    (positive_open.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hf : Flat (ambient Subtype.val) a.1.2 (V (q+1)) :=
    (flat_id a.1.2.val).pull (ball_val q) (fun _ _ _ _ => Iff.rfl)
  refine height_chart hcont (joint_open hc hb hm he) a hi
    (by simp [Module.finrank_prod,V,A.dim]) ((flat_sphere a.1.1).prod hf) ?_ ?_
  · intro y
    exact iff_of_false (joint_inside hc.injective hb.injective hm y) (Real.exp_pos _).ne'
  · intro d s g x cg
    have cu : ContinuousAt (fun y => (g y).2.val) x := continuous_subtype_val.continuousAt.comp cg.snd
    apply (joint_test (x := x) hc.injective hb.injective hm ha
      (z := fun y => foot (g y).1) (u := fun y => (g y).2.val) (f := jointMap A ∘ g)
      (g x).1.2.property (fun y => abs_lt.mpr (g y).2.property) cu
      (fun y => joint_spec A (g y))).trans
    change Plot (fun y => ((g y).1.1.val,(g y).1.2.val,(g y).2.val)) x ↔
      (Plot (fun y => (g y).1.1.val) x ∧ Plot (fun y => (g y).1.2.val) x) ∧
        Plot (fun y => Real.exp (g y).2.val) x
    simp only [plot_pair,exp_plot,and_assoc]

set_option maxHeartbeats 850000 in
/-- The local models cover both quotient legs. The only use of closedness
of the exterior is the openness of the interior attaching footprint. -/
theorem cover : coverType := by
  intro M p q A G hfree hint hc hb _ hm he patch hu hi ho ha _ b
  have hcont : ContinuousPlots (tracePlots A G) :=
    fun h => trace_cont hc.continuous hb.continuous patch hu h
  have seam (z : Foot p q) :
      atPoint M.dim (tracePlots A G) (boundarySet A) (cylinder A (A.a z,1)) := by
    rcases z.2.property.eq_or_lt with hz|hz
    · let w : S q := ⟨z.2.val,mem_sphere_zero_iff_norm.mpr hz⟩
      exact rim_chart hc.injective hb.injective hm ha hu hi hfree hint ho patch hcont (z.1,w)
    · exact joint_chart hc hb hm ha he hcont z hz
  rcases legs A b with ⟨v,rfl⟩|⟨v,rfl⟩
  · by_cases hs : Safe A v
    · exact cylinder_chart hc hb hm hcont v hs
    · unfold Safe at hs
      push Not at hs
      obtain ⟨ht,z,hz⟩ := hs
      rw [show v = (A.a z,1) from Prod.ext hz.symm ht]
      exact seam z
  · rcases v.1.property.eq_or_lt with hx|hx
    · let u : S p := ⟨v.1.val,mem_sphere_zero_iff_norm.mpr hx⟩
      have eq : cylinder A (A.a (u,v.2),1) = block A v := (hm _ _).mpr ⟨(u,v.2),rfl,rfl⟩
      rw [← eq]
      exact seam _
    · let a : Ball p := ⟨v.1.val,hx⟩
      rcases v.2.property.eq_or_lt with hy|hy
      · exact handle_outer hc hb hm hcont a ⟨v.2.val,mem_sphere_zero_iff_norm.mpr hy⟩
      · exact handle_interior hc hb hm hcont (a,⟨v.2.val,hy⟩)

end IndexGeometry.TOP08.TraceCharts
