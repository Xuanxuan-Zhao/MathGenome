import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenIsolatedKink
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter JointTopology.Kink JointTopology.DoubleData IndexGeometry.GEO12
namespace IndexGeometry.TOP08.EvenIsolatedKink
open MiddleSpec NormalMapSpec TOP05.BordismSpec
set_option maxHeartbeats 1600000

variable {k n : ℕ} {P M : Manifold} {i : Fin n}

def Cross (P M : Manifold) (u : Fin n → P → M) (p q : Fin n × P) : Prop :=
  ∀ a : V M.dim, ∃ v w : V P.dim,
    @id (V M.dim) (mfderiv P.model M.model (u p.1) p.2 v) -
    @id (V M.dim) (mfderiv P.model M.model (u q.1) q.2 w) = a

variable {u v : Fin n → P → M}

theorem Cross.symm {p q : Fin n × P} (h : Cross P M u p q) : Cross P M u q p := by
  intro a
  obtain ⟨x,y,e⟩ := h (-a)
  exact ⟨y,x,by rw [← neg_sub,e,neg_neg]⟩

theorem Cross.local_eq {p q : Fin n × P} (h : Cross P M u p q)
    (hp : v p.1 =ᶠ[𝓝 p.2] u p.1) (hq : v q.1 =ᶠ[𝓝 q.2] u q.1) : Cross P M v p q := by
  intro a
  obtain ⟨x,y,e⟩ := h a
  refine ⟨x,y,?_⟩
  rw [hp.mfderiv_eq,hq.mfderiv_eq]
  exact e

/-- Outside the ball, use equality of germs. Inside it only the new ordered pair and its reverse can occur. -/
theorem preserve (hu : Position P M u) (L : Patch k P M u i)
    (hv : ∀ j, Immersion P M (v j) ∧ ∀ x, v j x ∈ M.model.interior M)
    (rest : ∀ j, j ≠ i → v j = u j)
    (locality : ∀ p, v i p ∉ L.c '' Metric.ball 0 L.radius → v i =ᶠ[𝓝 p] u i)
    (support : ∀ p, v i p ∈ L.c '' Metric.ball 0 L.radius → u i p ∈ L.c '' Metric.ball 0 L.radius)
    (x y : P) (diff : u i x ≠ u i y)
    (pairs : ∀ p q, DoublePair (v i) p q → DoublePair (u i) p q ∨
      (p = x ∧ q = y) ∨ (p = y ∧ q = x))
    (cross : Cross P M v (i,x) (i,y)) : Position P M v := by
  let W := L.c '' Metric.ball 0 L.radius
  have germ (p : Fin n × P) (h : v p.1 p.2 ∉ W) : v p.1 =ᶠ[𝓝 p.2] u p.1 := by
    by_cases e : p.1 = i
    · rw [e] at h ⊢
      exact locality _ h
    · rw [rest _ e]
  have two (p q : Fin n × P) (hp : v p.1 p.2 ∈ W)
      (ne : p ≠ q) (eq : v p.1 p.2 = v q.1 q.2) :
      (p = (i,x) ∧ q = (i,y)) ∨ (p = (i,y) ∧ q = (i,x)) := by
    have only (r : Fin n × P) (hr : v r.1 r.2 ∈ W) : r.1 = i := by
      by_contra h
      rw [rest _ h] at hr
      exact L.away _ h _ hr
    have a := only p hp
    have b := only q (eq ▸ hp)
    obtain ⟨j,p⟩ := p
    obtain ⟨l,q⟩ := q
    change j = i at a
    change l = i at b
    subst j l
    change v i p = v i q at eq
    rcases pairs p q ⟨fun h => ne (by rw [h]),eq⟩ with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · by_cases h : u i p ∈ W
      · obtain ⟨z,hz,ez⟩ := h
        exact False.elim (old.1 (((L.sheet z hz p).mp ez.symm).2.trans
          ((L.sheet z hz q).mp (old.2.symm.trans ez.symm)).2.symm))
      · exact False.elim (h (support _ hp))
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  refine ⟨hv,?_,?_⟩
  · intro z inj eq
    change Cross P M v (z 0) (z 1)
    by_cases h : v (z 0).1 (z 0).2 ∈ W
    · rcases two _ _ h (inj.ne (by decide : (0 : Fin 2) ≠ 1)) (eq 0 1) with
        ⟨a,b⟩ | ⟨a,b⟩
      · rw [a,b]; exact cross
      · rw [a,b]; exact cross.symm
    have g (j) := germ (z j) (by rw [eq j 0]; exact h)
    apply Cross.local_eq _ (g 0) (g 1)
    exact hu.2.1 z inj (fun j l => (g j).eq_of_nhds.symm.trans
      ((eq j l).trans (g l).eq_of_nhds))
  · intro z inj eq
    by_cases h : v (z 0).1 (z 0).2 ∈ W
    · have a := two _ _ h (inj.ne (by decide : (0 : Fin 3) ≠ 1)) (eq 0 1)
      have b := two _ _ h (inj.ne (by decide : (0 : Fin 3) ≠ 2)) (eq 0 2)
      have c := inj.ne (by decide : (1 : Fin 3) ≠ 2)
      have d : (i,x) ≠ (i,y) := fun e => diff (congrArg (u i) (congrArg Prod.snd e))
      grind
    have g (j) := germ (z j) (by rw [eq j 0]; exact h)
    exact hu.2.2 z inj (fun j l => (g j).eq_of_nhds.symm.trans
      ((eq j l).trans (g l).eq_of_nhds))

theorem spanning (G : X k → Y k) (x y : X k)
    (det : (joinFrames (frame G x) (frame G y)).det ≠ 0) (a : Y k) :
    ∃ v w, fderiv ℝ G x v - fderiv ℝ G y w = a := by
  let A := joinFrames (frame G x) (frame G y)
  have unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr det)
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit (Sum.elim a.1 a.2)
  let b (j : Fin k) : X k := Pi.single j 1
  refine ⟨∑ j, z (.inl j) • b j, -(∑ j, z (.inr j) • b j),?_⟩
  rw [map_neg,sub_neg_eq_add,map_sum,map_sum]
  simp only [map_smul]
  ext j
  · have h := congrFun hz (.inl j)
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,A,joinFrames,frame] at h
    simpa [Prod.fst_sum,Finset.sum_apply,b,mul_comm] using h
  · have h := congrFun hz (.inr j)
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,A,joinFrames,frame] at h
    simpa [Prod.snd_sum,Finset.sum_apply,b,mul_comm] using h

variable (L : Patch k P M u i)

theorem Patch.ambientDiff : L.c.MDifferentiable 𝓘(ℝ, Y k) M.model :=
  ⟨fun z hz => ((L.cs z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
   fun p hp => ((L.ci p hp).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩

theorem Patch.sourceDiff : L.e.MDifferentiable 𝓘(ℝ, X k) P.model :=
  ⟨fun z hz => ((L.es z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
   fun p hp => ((L.ei p hp).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩

/-- Pull spanning back through the common rescaled target differential at the double value. -/
theorem Patch.crossing (d : ℝ) (hd : 0 < d) (x y : X k)
    (hx : d • x ∈ L.e.source) (hy : d • y ∈ L.e.source)
    (hv : Immersion P M (v i))
    (hc : v i (L.e (d • x)) ∈ L.c.target)
    (he : v i (L.e (d • x)) = v i (L.e (d • y)))
    (det : (joinFrames (frame (written L.e L.c d (v i)) x)
      (frame (written L.e L.c d (v i)) y)).det ≠ 0) :
    Cross P M v (i,L.e (d • x)) (i,L.e (d • y)) := by
  let U := fun t : X k => L.e (d • t)
  let G := written L.e L.c d (v i)
  let B : M → Y k := fun p => d⁻¹ • L.c.symm p
  let T (p : M) : V M.dim →L[ℝ] Y k := mfderiv M.model 𝓘(ℝ,Y k) B p
  have inj : Function.Injective (T (v i (U x))) := by
    let D : Y k →L[ℝ] Y k := d⁻¹ • ContinuousLinearMap.id ℝ _
    change Function.Injective (mfderiv M.model 𝓘(ℝ,Y k) (D ∘ L.c.symm) (v i (U x)))
    rw [mfderiv_comp _ D.mdifferentiableAt (L.ambientDiff.mdifferentiableAt_symm hc),
      mfderiv_eq_fderiv,D.fderiv]
    have di : Function.Injective D := fun _ _ h =>
      smul_right_injective _ (inv_ne_zero hd.ne') h
    exact di.comp (L.ambientDiff.symm.mfderiv hc).injective
  have rule (t : X k) (ht : d • t ∈ L.e.source) (ct : v i (U t) ∈ L.c.target)
      (w : X k) : fderiv ℝ G t w = T (v i (U t))
      (mfderiv P.model M.model (v i) (U t) (mfderiv 𝓘(ℝ,X k) P.model U t w)) := by
    have du : MDifferentiableAt 𝓘(ℝ,X k) P.model U t :=
      (L.sourceDiff.mdifferentiableAt ht).comp t
        (d • ContinuousLinearMap.id ℝ (X k)).mdifferentiableAt
    have db : MDifferentiableAt M.model 𝓘(ℝ,Y k) B (v i (U t)) :=
      (d⁻¹ • ContinuousLinearMap.id ℝ (Y k)).mdifferentiableAt.comp _
        (L.ambientDiff.mdifferentiableAt_symm ct)
    have dv := (hv.1 (U t)).mdifferentiableAt (by simp)
    have e := mfderiv_comp_apply t db (dv.comp t du) w
    rw [mfderiv_eq_fderiv] at e
    exact e.trans (congrArg (T (v i (U t))) (mfderiv_comp_apply t dv du w))
  intro a
  obtain ⟨r,s,h⟩ := spanning G x y det (T (v i (U x)) a)
  change v i (U x) = v i (U y) at he
  rw [rule x hx hc,rule y hy (he ▸ hc)] at h
  have eq := congrArg T he
  rw [← eq] at h
  refine ⟨mfderiv 𝓘(ℝ,X k) P.model U x r, mfderiv 𝓘(ℝ,X k) P.model U y s, inj ?_⟩
  rw [map_sub]
  exact h

section Charts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def Good (M : Manifold) (c : OpenPartialHomeomorph E M) : Prop :=
  (∀ z ∈ c.source, ContMDiffAt 𝓘(ℝ,E) M.model ∞ c z) ∧
  (∀ p ∈ c.target, ContMDiffAt M.model 𝓘(ℝ,E) ∞ c.symm p)

theorem Good.diff {c : OpenPartialHomeomorph E M} (h : Good M c) :
    c.MDifferentiable 𝓘(ℝ,E) M.model :=
  ⟨fun z hz => ((h.1 z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
   fun p hp => ((h.2 p hp).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩

theorem coordinates (p : M) (hp : p ∈ M.model.interior M)
    (l : E ≃L[ℝ] V M.dim) :
    ∃ c : OpenPartialHomeomorph E M, Good M c ∧ p ∈ c.target ∧ c.target ⊆ M.model.interior M := by
  let e := extChartAt M.model p
  let t := interior e.target
  let s := e.source ∩ e ⁻¹' t
  let a : OpenPartialHomeomorph M (V M.dim) :=
    { toFun := e
      invFun := e.symm
      source := s
      target := t
      map_source' := fun _ h => h.2
      map_target' := fun y hy => ⟨e.map_target (interior_subset hy), by
        change e (e.symm y) ∈ t
        rwa [e.right_inv (interior_subset hy)]⟩
      left_inv' := fun _ h => e.left_inv h.1
      right_inv' := fun _ h => e.right_inv (interior_subset h)
      open_source := isOpen_extChartAt_preimage' (I := M.model) p (s := t) isOpen_interior
      open_target := isOpen_interior
      continuousOn_toFun := (continuousOn_extChartAt p).mono inter_subset_left
      continuousOn_invFun := (continuousOn_extChartAt_symm p).mono interior_subset }
  let c := l.toHomeomorph.toOpenPartialHomeomorph.trans a.symm
  have target : c.target = s := by
    ext x
    change x ∈ s ∩ (a ⁻¹' univ) ↔ x ∈ s
    simp
  refine ⟨c,⟨?_,?_⟩,target.symm ▸ (show p ∈ s from
    ⟨mem_extChartAt_source _,M.model.isInteriorPoint_iff.mp hp⟩),?_⟩
  · intro z hz
    have h : l z ∈ t := hz.2
    exact ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) p (l z)
      (interior_subset h)).contMDiffAt (mem_interior_iff_mem_nhds.mp h)).comp z
        (contMDiffAt_iff_contDiffAt.mpr l.contDiff.contDiffAt)
  · intro x hx
    rw [target] at hx
    have h : ContMDiffAt M.model 𝓘(ℝ,V M.dim) ∞ e x :=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hx.1)
    exact (contMDiffAt_iff_contDiffAt.mpr l.symm.contDiff.contDiffAt).comp x h
  · rw [target]
    intro x hx
    exact (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ p) (by simpa only [e,extChartAt_source] using hx.1)).mpr hx.2

def innerSpace (M : Manifold) : TopologicalSpace.Opens M :=
  ⟨M.model.interior M, M.model.isOpen_interior (n := ∞) (by simp)⟩

variable (h : Nonempty (innerSpace M))

def liftChart (c : OpenPartialHomeomorph E M) :
    OpenPartialHomeomorph E (innerSpace M) := (c.symm.subtypeRestr h).symm

omit [NormedSpace ℝ E] in
theorem lift_source (c : OpenPartialHomeomorph E M) {z : E} (hz : z ∈ c.source)
    (hi : c z ∈ M.model.interior M) : z ∈ (liftChart h c).source := by
  change z ∈ (c.symm.subtypeRestr h).target
  rw [OpenPartialHomeomorph.subtypeRestr_def,OpenPartialHomeomorph.trans_target,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  exact ⟨hz,hi⟩

omit [NormedSpace ℝ E] in
theorem lift_target (c : OpenPartialHomeomorph E M) (p : innerSpace M) :
    p ∈ (liftChart h c).target ↔ p.val ∈ c.target := by
  change p ∈ (c.symm.subtypeRestr h).source ↔ _
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  rfl

omit [NormedSpace ℝ E] in
theorem lift_eq (c : OpenPartialHomeomorph E M) {z : E} (hz : z ∈ (liftChart h c).source) :
    (liftChart h c z).val = c z := by
  have a := (lift_target h c _).mp ((liftChart h c).map_source hz)
  have b : c.symm (liftChart h c z).val = z := (liftChart h c).left_inv hz
  exact (c.right_inv a).symm.trans (congrArg c b)
end Charts

def sourceAtlas (l : X k ≃L[ℝ] V P.dim) (closed : GEO12.Closed P) :
    SmoothAtlas (X k) P where
  charts := {c | Good P c}
  cover p := by
    obtain ⟨c,hc,hp,_⟩ := coordinates p
      (by rw [← P.model.compl_boundary,closed.2]; simp) l
    exact ⟨c,hc,hp⟩
  transition e he c hc x hx hy :=
    contMDiffAt_iff_contDiffAt.mp (((show Good P c from hc).2 _ hy).comp x
      ((show Good P e from he).1 x hx))

def targetAtlas (l : Y k ≃L[ℝ] V M.dim) (h : Nonempty (innerSpace M)) :
    SmoothAtlas (Y k) (innerSpace M) where
  charts := liftChart h '' {c | Good M c}
  cover p := by
    obtain ⟨c,hc,hp,_⟩ := coordinates p.val p.property l
    exact ⟨_,⟨c,hc,rfl⟩,(lift_target h c p).mpr hp⟩
  transition := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨c,hc,rfl⟩ x hx hy
    have t := (lift_target h c _).mp hy
    rw [lift_eq h e hx] at t
    have hx' : x ∈ e.source := e.symm.subtypeRestr_target_subset h hx
    apply (contMDiffAt_iff_contDiffAt.mp (((show Good M c from hc).2 _ t).comp x
      ((show Good M e from he).1 _ hx'))).congr_of_eventuallyEq
    filter_upwards [(liftChart h e).open_source.mem_nhds hx] with y hy
    exact congrArg c.symm (lift_eq h e hy)

section Regular
variable {E F H J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace J]
  {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [ChartedSpace H A] [ChartedSpace J B]
def Reg (I : ModelWithCorners ℝ E H) (K : ModelWithCorners ℝ F J) (f : A → B) (x : A) :=
  ContMDiffAt I K ∞ f x ∧ Function.Injective (mfderiv I K f x)

variable {I : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ F J} {f : A → B} {x : A}

theorem Reg.comp {D G C : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace G] [TopologicalSpace C] [ChartedSpace G C]
    {T : ModelWithCorners ℝ D G} {g : B → C}
    (hg : Reg K T g (f x)) (hf : Reg I K f x) : Reg I T (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1,?_⟩
  rw [mfderiv_comp x (hg.1.mdifferentiableAt (by simp)) (hf.1.mdifferentiableAt (by simp))]
  exact hg.2.comp hf.2

theorem Reg.congr {g : A → B} (hf : Reg I K f x) (h : g =ᶠ[𝓝 x] f) :
    Reg I K g x := by
  refine ⟨hf.1.congr_of_eventuallyEq h,?_⟩
  rw [h.mfderiv_eq]
  exact hf.2

theorem reg_flat {g : E → F} {y : E} (hg : ContDiffAt ℝ ∞ g y)
    (hi : Function.Injective (fderiv ℝ g y)) : Reg 𝓘(ℝ,E) 𝓘(ℝ,F) g y := by
  refine ⟨contMDiffAt_iff_contDiffAt.mpr hg,?_⟩
  rw [mfderiv_eq_fderiv]
  exact hi

theorem reg_scale (d : ℝ) (hd : d ≠ 0) (y : E) :
    Reg 𝓘(ℝ,E) 𝓘(ℝ,E) (fun z => d • z) y := by
  let D := d • ContinuousLinearMap.id ℝ E
  change Reg _ _ D y
  apply reg_flat D.contDiff.contDiffAt
  rw [D.fderiv]
  exact smul_right_injective _ hd

theorem Good.forward {c : OpenPartialHomeomorph E M} (hc : Good M c)
    {z : E} (hz : z ∈ c.source) : Reg 𝓘(ℝ,E) M.model c z :=
  ⟨hc.1 _ hz,(hc.diff.mfderiv hz).injective⟩

theorem Good.inverse {c : OpenPartialHomeomorph E M} (hc : Good M c)
    {p : M} (hp : p ∈ c.target) : Reg M.model 𝓘(ℝ,E) c.symm p :=
  ⟨hc.2 _ hp,(hc.diff.symm.mfderiv hp).injective⟩
end Regular

variable {l : X k ≃L[ℝ] V P.dim} {m : Y k ≃L[ℝ] V M.dim}
  {closed : GEO12.Closed P} {h : Nonempty (innerSpace M)}

theorem toCharts (l : X k ≃L[ℝ] V P.dim) (m : Y k ≃L[ℝ] V M.dim)
    (closed : GEO12.Closed P) (h : Nonempty (innerSpace M))
    (g : P → innerSpace M) (hg : Immersion P M (fun p => (g p).val)) :
    immerses (sourceAtlas l closed) (targetAtlas m h) g := by
  intro p
  obtain ⟨e,he,hp⟩ := (sourceAtlas l closed).cover p
  obtain ⟨c,hc,hq,_⟩ := coordinates (g p).val (g p).property m
  have a : Good P e := he
  have b : Reg P.model M.model (fun p => (g p).val) p := ⟨hg.1 p,hg.2 p⟩
  have r := (hc.inverse hq).comp (f := fun p => (g p).val) b
  have r' : Reg P.model 𝓘(ℝ,Y k) (c.symm ∘ fun p => (g p).val) (e (e.symm p)) := by
    rwa [e.right_inv hp]
  have t := r'.comp (a.forward (e.map_target hp))
  refine ⟨e,he,_,⟨c,hc,rfl⟩,1,e.symm p,one_pos,by simpa using e.map_target hp,
    by simp [e.right_inv hp],?_,?_⟩
  · have co := (hg.1.continuous.continuousAt.comp (e.continuousAt (e.map_target hp)))
    filter_upwards [co (c.open_target.mem_nhds (by simpa [Function.comp,e.right_inv hp] using hq))]
      with y hy
    rw [one_smul]
    exact (lift_target h c _).mpr hy
  · have R : Reg 𝓘(ℝ,X k) 𝓘(ℝ,Y k) (written e (liftChart h c) 1 g) (e.symm p) := by
      apply t.congr
      filter_upwards with y
      simp only [written,inv_one,one_smul]
      rfl
    refine ⟨contMDiffAt_iff_contDiffAt.mp R.1,?_⟩
    have j := R.2
    rw [mfderiv_eq_fderiv] at j
    exact j

theorem fromCharts {g : P → innerSpace M}
    (hg : immerses (sourceAtlas l closed) (targetAtlas m h) g) :
    Immersion P M (fun p => (g p).val) := by
  suffices ∀ p, Reg P.model M.model (fun p => (g p).val) p from
    ⟨fun p => (this p).1,fun p => (this p).2⟩
  intro p
  obtain ⟨e,he,_,⟨c,hc,rfl⟩,d,x,hd,hx,rfl,near,sm,inj⟩ := hg p
  have a : Good P e := he
  have b : Good M c := hc
  let G := written e (liftChart h c) d g
  let U : P → X k := fun q => d⁻¹ • e.symm q
  have ru : Reg P.model 𝓘(ℝ,X k) U (e (d • x)) :=
    (reg_scale _ (inv_ne_zero hd.ne') _).comp (a.inverse (e.map_source hx))
  have ux : U (e (d • x)) = x := by simp [U,e.left_inv hx,inv_smul_smul₀ hd.ne']
  have rg : Reg 𝓘(ℝ,X k) 𝓘(ℝ,Y k) G (U (e (d • x))) := by
    rw [ux]
    exact reg_flat sm inj
  have scale (y : X k) : d • G y = c.symm (g (e (d • y))).val :=
    smul_inv_smul₀ hd.ne' _
  have cs : d • G (U (e (d • x))) ∈ c.source := by
    rw [ux,scale]
    exact c.map_target ((lift_target h c _).mp near.self_of_nhds)
  have r := (b.forward cs).comp (reg_scale d hd.ne' _)
  apply ((r.comp rg).comp ru).congr
  filter_upwards [e.open_target.mem_nhds (e.map_source hx),
    ru.1.continuousAt (show ∀ᶠ y in 𝓝 (U (e (d • x))), g (e (d • y)) ∈ (liftChart h c).target
      by rwa [ux])] with q hq hq'
  have uq : e (d • U q) = q := by simp [U,smul_inv_smul₀ hd.ne',e.right_inv hq]
  change g (e (d • U q)) ∈ (liftChart h c).target at hq'
  rw [uq] at hq'
  change (g q).val = c (d • G (U q))
  rw [scale,uq,c.right_inv ((lift_target h c _).mp hq')]

open scoped unitInterval

theorem lift_image (h : Nonempty (innerSpace M)) (c : OpenPartialHomeomorph (Y k) M)
    {W : Set (Y k)} (hw : W ⊆ (liftChart h c).source) (p : innerSpace M) :
    p ∈ liftChart h c '' W ↔ p.val ∈ c '' W := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(lift_eq h c (hw hz)).symm⟩
  · rintro ⟨z,hz,eq⟩
    exact ⟨z,hz,Subtype.ext ((lift_eq h c (hw hz)).trans eq)⟩

variable {Z : TopCat.{0}} {f : C(M,Z)}

/-- Use the given sign in the fixed charts, then project the updated core and its homotopy back into M. -/
theorem insertKink [NeZero k] (kink : EvenFrameSpec.kink) (update : EvenFrameSpec.update)
    (hk : 4 ≤ k) (he : Even k) (l : X k ≃L[ℝ] V P.dim) (m : Y k ≃L[ℝ] V M.dim)
    (closed : GEO12.Closed P) (a : Fin n → Core P M Z f)
    (hu : Position P M (fun j => (a j).u))
    (Q : Patch k P M (fun j => (a j).u) i) (s : ℝ) (hs : s ∈ ({-1,1} : Set ℝ)) :
    Nonempty (Patch.Result a Q s) := by
  let W := Metric.ball (0 : Y k) Q.radius
  have wz : (0 : Y k) ∈ W := Metric.mem_ball_self Q.pos
  let h : Nonempty (innerSpace M) := ⟨⟨Q.c 0,Q.inside (Q.c.map_source (Q.domain wz))⟩⟩
  let π : C(innerSpace M,M) := ⟨Subtype.val,continuous_subtype_val⟩
  let A := sourceAtlas l closed
  let B := targetAtlas m h
  let c := liftChart h Q.c
  let old : Core P (innerSpace M) Z (f.comp π) :=
    { u := ⟨fun p => ⟨(a i).u p,(hu.1 i).2 p⟩,(a i).u.continuous.subtype_mk _⟩
      disk := (a i).disk
      centre := (a i).centre
      rim := (a i).rim }
  have hc : c ∈ B.charts := ⟨Q.c,⟨Q.cs,Q.ci⟩,rfl⟩
  have ws : W ⊆ c.source := fun z hz =>
    lift_source h Q.c (Q.domain hz) (Q.inside (Q.c.map_source (Q.domain hz)))
  have sheet (z) (hz : z ∈ W) (p : P) :
      old.u p = c z ↔ z.2 = 0 ∧ p = Q.e z.1 := by
    rw [Subtype.ext_iff,lift_eq h Q.c (ws hz)]
    exact Q.sheet _ hz _
  obtain ⟨_,_,d,hd,g,hg,locd,out,ne,pair,pairs,det,_,changeN⟩ :=
    kink hk he A B old.u (toCharts l m closed h old.u (hu.1 i).1) Q.e
      (show Good P Q.e from ⟨Q.es,Q.ei⟩) c hc W Metric.isOpen_ball wz ws Q.slice sheet s hs
  let U (x : X k) := Q.e (d • x)
  have oldIn (x) (hx : x ∈ disk k) : old.u (U x) ∈ c '' W :=
    ⟨_,(locd x hx).2.2.1,((sheet _ (locd x hx).2.2.1 _).mpr ⟨rfl,rfl⟩).symm⟩
  have patch (p : P) : g =ᶠ[𝓝 p] old.u ∨ old.u p ∈ c '' W ∧ g p ∈ c '' W := by
    by_cases hp : p ∈ U '' disk k
    · obtain ⟨x,hx,rfl⟩ := hp
      exact .inr ⟨oldIn x hx,(locd x hx).2.1⟩
    · exact .inl (out _ hp)
  obtain ⟨b,H,D,eq,away,inside,start,finish,centre,rim⟩ :=
    update old g A B hg c W Metric.isOpen_ball (convex_ball _ _) ws patch
  obtain rfl : b.u.toFun = g := funext eq
  let b' : Core P M Z f := ⟨π.comp b.u,b.disk,b.centre,b.rim⟩
  let H' : (a i).u.Homotopy b'.u := (ContinuousMap.Homotopy.refl π).comp H
  have im := lift_image h Q.c ws
  have outside (p : P) (hp : p ∉ U '' disk k) : b'.u =ᶠ[𝓝 p] (a i).u :=
    (out p hp).mono fun _ e => congrArg Subtype.val e
  have chart (x) (hx : x ∈ disk k) : d • x ∈ Q.e.source ∧ b'.u (U x) ∈ Q.c '' W ∧
      (d • x, (0 : X k)) ∈ W ∧
      (written Q.e Q.c d (a i).u =ᶠ[𝓝 x] fun y => (y,0)) ∧
      (36 < radiusSq x → b'.u =ᶠ[𝓝 (U x)] (a i).u) := by
    obtain ⟨h1,h2,h3,h4,h5⟩ := locd x hx
    exact ⟨h1,(im _).mp h2,h3,h4,fun r => (h5 r).mono fun _ e => congrArg Subtype.val e⟩
  refine ⟨⟨b',H',D,start,finish,centre,rim,?_,?_,?_,d,hd,chart,outside,changeN⟩⟩
  · exact fun t p hp => congrArg Subtype.val (away t p (fun r => hp ((im _).mp r)))
  · exact fun t p hp => (im _).mp (inside t p ((im _).mpr hp))
  let v : Fin n → P → M := fun j => (Function.update a i b' j).u
  have vi : v i = b'.u := by simp [v]
  have rest (j) (hj : j ≠ i) : v j = (a j).u := by simp [v,hj]
  have hv (j) : Immersion P M (v j) ∧ ∀ x, v j x ∈ M.model.interior M := by
    by_cases hj : j = i
    · rw [hj,vi]
      exact ⟨fromCharts hg,fun p => (b.u p).property⟩
    rw [rest _ hj]
    exact hu.1 j
  have ax (t : ℝ) (ht : t^2 = 1) : axis k t ∈ disk k := by
    simp [disk,radiusSq,axis,ite_pow,ht]
  have plus := ax 1 (by norm_num)
  have minus := ax (-1) (by norm_num)
  refine preserve (v := v) hu Q hv rest ?_ ?_ (U (axis k 1)) (U (axis k (-1)))
    (fun e => ne (Subtype.ext e)) ?_ ?_
  · rw [vi]
    intro p hp
    apply outside
    rintro ⟨x,hx,rfl⟩
    exact hp (chart x hx).2.1
  · rw [vi]
    intro p hp
    by_cases e : p ∈ U '' disk k
    · obtain ⟨x,hx,rfl⟩ := e
      exact (im _).mp (oldIn x hx)
    rwa [← (outside p e).eq_of_nhds]
  · rw [vi]
    intro p q hq
    exact ((pairs p q).mp ⟨hq.1,Subtype.ext hq.2⟩).imp_left
      (fun t => ⟨t.1,congrArg Subtype.val t.2⟩)
  · apply Q.crossing d hd _ _ (chart _ plus).1 (chart _ minus).1 (hv i).1
    · rw [vi]
      obtain ⟨z,hz,ez⟩ := (chart _ plus).2.1
      exact ez ▸ Q.c.map_source (Q.domain hz)
    · rw [vi]
      exact congrArg Subtype.val pair.2
    · rw [vi]
      exact det

theorem complement (D : X k →L[ℝ] Y k) (hi : Function.Injective D) :
    ∃ C : X k →L[ℝ] Y k, Function.Surjective (D.coprod C) := by
  obtain ⟨U,hU⟩ := D.toLinearMap.range.exists_isCompl
  have dim := Submodule.finrank_add_eq_of_isCompl hU
  rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hi,Module.finrank_prod] at dim
  let e : X k ≃ₗ[ℝ] U := LinearEquiv.ofFinrankEq _ _ (Nat.add_left_cancel dim.symm)
  refine ⟨(U.subtype.comp e.toLinearMap).toContinuousLinearMap,fun z => ?_⟩
  obtain ⟨_,⟨x,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (show z ∈ D.toLinearMap.range ⊔ U by rw [hU.sup_eq_top]; trivial)
  obtain ⟨w,hw⟩ := e.surjective ⟨y,hy⟩
  refine ⟨(x,w),?_⟩
  change D x + (e w).val = _
  rw [hw]
  rfl

theorem invertible (D : Y k →L[ℝ] Y k) (hs : Function.Surjective D) :
    D.IsInvertible :=
  ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mpr hs,hs⟩).toContinuousLinearEquiv,
    rfl⟩

theorem localInverse (F : Y k → Y k)
    (smooth : ∀ᶠ z in 𝓝 (0 : Y k), ContDiffAt ℝ ∞ F z)
    (onto : Function.Surjective (fderiv ℝ F 0)) :
    ∃ a : OpenPartialHomeomorph (Y k) (Y k), (a : Y k → Y k) = F ∧ 0 ∈ a.source ∧
      (∀ z ∈ a.source, ContDiffAt ℝ ∞ a z) ∧
      ∀ z ∈ a.target, ContDiffAt ℝ ∞ a.symm z := by
  have s := smooth.self_of_nhds
  have inv := invertible _ onto
  obtain ⟨D,hD⟩ := inv
  have hd : HasFDerivAt F (D : Y k →L[ℝ] Y k) 0 := hD.symm ▸
    (s.differentiableAt (by simp)).hasFDerivAt
  let b := s.toOpenPartialHomeomorph F hd (by simp)
  have good := smooth.and ((s.continuousAt_fderiv (by simp)).eventually
    (invertible _ onto).eventually_nhds)
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp good
  let a := b.restrOpen U ho
  refine ⟨a,rfl,⟨s.mem_toOpenPartialHomeomorph_source hd (by simp),hz⟩,
    fun z h => (hU h.2).1,?_⟩
  intro z h
  obtain ⟨hs,L,hL⟩ := hU (a.map_target h).2
  apply a.contDiffAt_symm (f₀' := L) h _ hs
  rw [hL]
  exact (hs.differentiableAt (by simp)).hasFDerivAt

theorem centered (l : X k ≃L[ℝ] V P.dim) (closed : GEO12.Closed P) (p : P) :
    ∃ e : OpenPartialHomeomorph (X k) P, Good P e ∧ 0 ∈ e.source ∧ e 0 = p := by
  obtain ⟨a,ha,hp⟩ := (sourceAtlas l closed).cover p
  change Good P a at ha
  let t := Homeomorph.addLeft (a.symm p)
  let e := t.toOpenPartialHomeomorph.trans a
  have eq : t 0 = a.symm p := add_zero _
  refine ⟨e,⟨?_,?_⟩,⟨mem_univ _,show t 0 ∈ a.source by rw [eq]; exact a.map_target hp⟩,?_⟩
  · intro z hz
    have ht : ContDiffAt ℝ ∞ t z := contDiffAt_const.add contDiffAt_id
    exact (ha.1 (t z) hz.2).comp z (contMDiffAt_iff_contDiffAt.mpr ht)
  · intro q hq
    have ht : ContDiffAt ℝ ∞ t.symm (a.symm q) := contDiffAt_const.add contDiffAt_id
    exact (contMDiffAt_iff_contDiffAt.mpr ht).comp q (ha.2 q hq.1)
  · change a (t 0) = p
    rw [eq,a.right_inv hp]

theorem expression {g : P → M} (hg : Immersion P M g)
    {e : OpenPartialHomeomorph (X k) P} (he : Good P e) (hz : 0 ∈ e.source)
    {c : OpenPartialHomeomorph (Y k) M} (hc : Good M c) (ht : g (e 0) ∈ c.target) :
    let F := c.symm ∘ g ∘ e
    (∀ᶠ x in 𝓝 (0 : X k), ContDiffAt ℝ ∞ F x ∧ g (e x) ∈ c.target) ∧
    Function.Injective (fderiv ℝ F 0) ∧
    ∀ w : X k, fderiv ℝ F 0 w = mfderiv M.model 𝓘(ℝ,Y k) c.symm (g (e 0))
      (mfderiv P.model M.model g (e 0) (mfderiv 𝓘(ℝ,X k) P.model e 0 w)) := by
  intro F
  have r (x : X k) (hx : x ∈ e.source) (h : g (e x) ∈ c.target) :
      Reg 𝓘(ℝ,X k) 𝓘(ℝ,Y k) F x :=
    (hc.inverse h).comp (f := g ∘ e)
      ((show Reg P.model M.model g (e x) from ⟨hg.1 _,hg.2 _⟩).comp (he.forward hx))
  refine ⟨?_,?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds hz,
      (he.1 _ hz).continuousAt.eventually
        (hg.1.continuous.continuousAt.eventually (c.open_target.eventually_mem ht))]
      with x hx h
    exact ⟨contMDiffAt_iff_contDiffAt.mp (r x hx h).1,h⟩
  · have t := (r 0 hz ht).2
    rw [mfderiv_eq_fderiv] at t
    exact t
  · intro w
    have de := he.diff.mdifferentiableAt hz
    have dg := (hg.1 (e 0)).mdifferentiableAt (by simp)
    have dc := hc.diff.mdifferentiableAt_symm ht
    have t := mfderiv_comp_apply (0 : X k) dc (dg.comp _ de) w
    rw [mfderiv_eq_fderiv] at t
    exact t.trans (congrArg (mfderiv M.model 𝓘(ℝ,Y k) c.symm (g (e 0)))
      (mfderiv_comp_apply _ dg de w))

/-- Thicken the sheet by adding a fixed complement to its derivative at the origin. -/
theorem flatten (l : X k ≃L[ℝ] V P.dim) (m : Y k ≃L[ℝ] V M.dim)
    (closed : GEO12.Closed P) {g : P → M} (hg : Immersion P M g)
    (p : P) (hi : g p ∈ M.model.interior M) :
    ∃ (e : OpenPartialHomeomorph (X k) P) (c : OpenPartialHomeomorph (Y k) M),
      Good P e ∧ Good M c ∧ 0 ∈ e.source ∧ e 0 = p ∧ 0 ∈ c.source ∧
      c.target ⊆ M.model.interior M ∧ ∀ᶠ x in 𝓝 (0 : X k), g (e x) = c (x,0) := by
  obtain ⟨e,he,hz,rfl⟩ := centered l closed p
  obtain ⟨a,ha,ht,inside⟩ := coordinates _ hi m
  obtain ⟨near,inj,_⟩ := expression hg he hz ha ht
  let F := a.symm ∘ g ∘ e
  obtain ⟨C,sur⟩ := complement (fderiv ℝ F 0) inj
  let G (z : Y k) := F z.1 + C z.2
  have sm : ∀ᶠ z in 𝓝 (0 : Y k), ContDiffAt ℝ ∞ G z := by
    filter_upwards [(continuous_fst.tendsto (0 : Y k)).eventually near] with z h
    exact (h.1.comp z contDiffAt_fst).add (C.contDiff.contDiffAt.comp z contDiffAt_snd)
  have df : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    (near.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have der : HasFDerivAt G ((fderiv ℝ F 0).coprod C) 0 :=
    (df.comp (0 : Y k) (hasFDerivAt_fst)).add
      (C.hasFDerivAt.comp (0 : Y k) (hasFDerivAt_snd))
  obtain ⟨b,hb,b0,bs,bi⟩ := localInverse G sm (by rw [der.fderiv]; exact sur)
  refine ⟨e,b.trans a,he,⟨?_,?_⟩,hz,rfl,⟨b0,?_⟩,fun _ h => inside h.1,?_⟩
  · intro z h
    exact (ha.1 (b z) h.2).comp z (contMDiffAt_iff_contDiffAt.mpr (bs _ h.1))
  · intro y h
    exact (contMDiffAt_iff_contDiffAt.mpr (bi (a.symm y) h.2)).comp y (ha.2 _ h.1)
  · change b 0 ∈ a.source
    rw [hb]
    simpa [G,F] using a.map_target ht
  · filter_upwards [near] with x hx
    change g (e x) = a (b (x,0))
    rw [hb]
    simp [G,F,a.right_inv hx.2]

/-- The difference of the sheets in one target chart has invertible derivative at a transverse coincidence. -/
theorem isolated (l : X k ≃L[ℝ] V P.dim) (m : Y k ≃L[ℝ] V M.dim)
    (closed : GEO12.Closed P) (hu : Position P M u) (j : Fin n) (p q : P)
    (hne : (i,p) ≠ (j,q)) (heq : u i p = u j q) :
    ∀ᶠ z : P × P in 𝓝 (p,q), u i z.1 = u j z.2 → z = (p,q) := by
  obtain ⟨e,he,ez,rfl⟩ := centered l closed p
  obtain ⟨b,hb,bz,rfl⟩ := centered l closed q
  obtain ⟨c,hc,ht,_⟩ := coordinates _ ((hu.1 i).2 (e 0)) m
  have ht' : u j (b 0) ∈ c.target := heq ▸ ht
  let F := c.symm ∘ u i ∘ e
  let G := c.symm ∘ u j ∘ b
  obtain ⟨sf,_,df⟩ := expression (hu.1 i).1 he ez hc ht
  obtain ⟨sg,_,dg⟩ := expression (hu.1 j).1 hb bz hc ht'
  let H (z : Y k) := F z.1 - G z.2
  have sm : ∀ᶠ z in 𝓝 (0 : Y k), ContDiffAt ℝ ∞ H z := by
    filter_upwards [(continuous_fst.tendsto (0 : Y k)).eventually sf,
      (continuous_snd.tendsto (0 : Y k)).eventually sg] with z a d
    exact (a.1.comp z contDiffAt_fst).sub (d.1.comp z contDiffAt_snd)
  have dF : HasFDerivAt F (fderiv ℝ F 0) 0 :=
    (sf.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have dG : HasFDerivAt G (fderiv ℝ G 0) 0 :=
    (sg.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have der : HasFDerivAt H (((fderiv ℝ F 0).comp (ContinuousLinearMap.fst ℝ (X k) (X k))) -
      ((fderiv ℝ G 0).comp (ContinuousLinearMap.snd ℝ (X k) (X k)))) 0 :=
    (dF.comp (f := Prod.fst) (0 : Y k) hasFDerivAt_fst).sub
      (dG.comp (f := Prod.snd) (0 : Y k) hasFDerivAt_snd)
  let z : Fin 2 → Fin n × P := ![(i,e 0),(j,b 0)]
  have hz : Function.Injective z := by
    intro a d
    fin_cases a <;> fin_cases d <;> simp [z,hne,Ne.symm hne]
  have same : ∀ a d, u (z a).1 (z a).2 = u (z d).1 (z d).2 := by
    intro a d
    fin_cases a <;> fin_cases d <;> first | rfl | exact heq | exact heq.symm
  have cr : Cross P M u (i,e 0) (j,b 0) := hu.2.1 z hz same
  let T (y : M) : V M.dim →L[ℝ] Y k := mfderiv M.model 𝓘(ℝ,Y k) c.symm y
  have sur : Function.Surjective (fderiv ℝ H 0) := by
    intro w
    obtain ⟨a,ha⟩ := (hc.diff.symm.mfderiv ht).surjective w
    obtain ⟨v,r,hvr⟩ := cr a
    obtain ⟨x,hx⟩ := (he.diff.mfderiv ez).surjective v
    obtain ⟨y,hy⟩ := (hb.diff.mfderiv bz).surjective r
    refine ⟨(x,y),?_⟩
    rw [show fderiv ℝ H 0 = _ from der.fderiv]
    change fderiv ℝ F 0 x - fderiv ℝ G 0 y = w
    erw [df,dg]
    have hv : mfderiv 𝓘(ℝ,X k) P.model e 0 x = v := hx
    have hr : mfderiv 𝓘(ℝ,X k) P.model b 0 y = r := hy
    erw [hv,hr]
    change T (u i (e 0)) _ - T (u j (b 0)) _ = _
    erw [← congrArg T heq]
    have h := congrArg (T (u i (e 0))) hvr
    rw [map_sub] at h
    exact h.trans ha
  obtain ⟨a,ha,az,_⟩ := localInverse H sm sur
  let inv (z : P × P) := (e.symm z.1,b.symm z.2)
  have co : ContinuousAt inv (e 0,b 0) :=
    ((e.continuousAt_symm (e.map_source ez)).comp (f := Prod.fst) (x := (e 0,b 0)) continuousAt_fst).prodMk_nhds
      ((b.continuousAt_symm (b.map_source bz)).comp (f := Prod.snd) (x := (e 0,b 0)) continuousAt_snd)
  have zero : inv (e 0,b 0) = 0 := Prod.ext (e.left_inv ez) (b.left_inv bz)
  filter_upwards [co (a.open_source.mem_nhds (zero.symm ▸ az)),
    continuousAt_fst (e.open_target.mem_nhds (e.map_source ez)),
    continuousAt_snd (b.open_target.mem_nhds (b.map_source bz))] with t h h1 h2
  intro eq
  have it : inv t = 0 := by
    apply a.injOn h az
    rw [ha]
    simp [H,F,G,inv,e.right_inv h1,b.right_inv h2,eq,heq]
  exact Prod.ext ((e.right_inv h1).symm.trans (congrArg e (congrArg Prod.fst it)))
    ((b.right_inv h2).symm.trans (congrArg b (congrArg Prod.snd it)))

/-- In the second countable product each discrete coincidence set is countable. Avoid all first projections in one chart. -/
theorem singlePoint [NeZero k] (l : X k ≃L[ℝ] V P.dim) (m : Y k ≃L[ℝ] V M.dim)
    (closed : GEO12.Closed P) (hu : Position P M u) (p : P) (i : Fin n) :
    ∃ x : P, ∀ j y, u i x = u j y → (i,x) = (j,y) := by
  let bad (j : Fin n) := {z : P × P | (i,z.1) ≠ (j,z.2) ∧ u i z.1 = u j z.2}
  have cnt (j : Fin n) : (bad j).Countable := by
    have disc : IsDiscrete (bad j) := by
      apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
      rintro ⟨x,y⟩ h
      obtain ⟨U,hU,ho,hxy⟩ := mem_nhds_iff.mp (isolated l m closed hu j x y h.1 h.2)
      refine ⟨U,ho,Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr ⟨hxy,h⟩)⟩
      exact hU hz.1 hz.2.2
    let := isDiscrete_iff_discreteTopology.mp disc
    exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨e,_,ez,_⟩ := centered l closed p
  have small := (countable_iUnion cnt).image (fun z => e.symm z.1)
  obtain ⟨x,hgood,hx⟩ := (small.dense_compl ℝ).exists_mem_open e.open_source ⟨0,ez⟩
  refine ⟨e x,fun j y h => ?_⟩
  by_contra ne
  exact hgood ⟨(e x,y),mem_iUnion.mpr ⟨j,ne,h⟩,e.left_inv hx⟩

/-- Shrink the ball away from the compact images of the other sheets and of the exterior of the chosen source neighborhood. -/
theorem patchExists [NeZero k] (l : X k ≃L[ℝ] V P.dim) (m : Y k ≃L[ℝ] V M.dim)
    (closed : GEO12.Closed P) (hu : Position P M u) (p : P) (i : Fin n) :
    Nonempty (Patch k P M u i) := by
  let : CompactSpace P := closed.1
  obtain ⟨x,unique⟩ := singlePoint l m closed hu p i
  obtain ⟨e,c,he,hc,ez,rfl,cz,inside,flat⟩ :=
    flatten l m closed (hu.1 i).1 x ((hu.1 i).2 x)
  have origin : u i (e 0) = c 0 := flat.self_of_nhds
  have near : ∀ᶠ x in 𝓝 (0 : X k), x ∈ e.source ∧ (x,(0 : X k)) ∈ c.source ∧
      u i (e x) = c (x,0) :=
    (e.open_source.eventually_mem ez).and
      (((continuousAt_id.prodMk_nhds continuousAt_const).eventually
        (c.open_source.eventually_mem cz)).and flat)
  have localSheet : ∀ᶠ y in 𝓝 (e 0), (e.symm y,(0 : X k)) ∈ c.source ∧
      u i y = c (e.symm y,0) ∧ e (e.symm y) = y := by
    have t := e.continuousAt_symm (e.map_source ez)
    rw [ContinuousAt,e.left_inv ez] at t
    filter_upwards [t.eventually near,e.open_target.mem_nhds (e.map_source ez)] with y h hy
    exact ⟨h.2.1,(congrArg (u i) (e.right_inv hy)).symm.trans h.2.2,e.right_inv hy⟩
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp localSheet
  have avoid : ∀ᶠ z in 𝓝 (0 : Y k), ∀ j y, u j y = c z → j = i ∧ y ∈ U := by
    apply eventually_all.mpr
    intro j
    let K := {y : P | j = i ∧ y ∈ U}
    have op : IsOpen K := by
      by_cases hj : j = i
      · simpa [K,hj] using ho
      · simp [K,hj]
    have cl := (op.isClosed_compl.isCompact.image (hu.1 j).1.1.continuous).isClosed
    have no : c 0 ∉ u j '' Kᶜ := by
      rintro ⟨y,hy,eq⟩
      have eq' := unique j y (origin.trans eq.symm)
      exact hy ⟨(congrArg Prod.fst eq').symm,(show e 0 = y from congrArg Prod.snd eq') ▸ h0⟩
    filter_upwards [(c.continuousAt cz).eventually (cl.isOpen_compl.eventually_mem no)]
      with z hz
    intro y eq
    exact not_not.mp (fun h => hz ⟨y,h,eq⟩)
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp ((c.open_source.eventually_mem cz).and
    (((continuous_fst.tendsto (0 : Y k)).eventually near).and avoid))
  refine ⟨⟨e,c,he.1,he.2,hc.1,hc.2,inside,r,hr,fun _ h => (ball h).1,
    fun _ h => (ball h).2.1.1,?_,?_⟩⟩
  · intro z hz y
    constructor
    · intro eq
      obtain ⟨h1,h2,h3⟩ := hU ((ball hz).2.2 i y eq).2
      have hz' := c.injOn (ball hz).1 h1 (eq.symm.trans h2)
      rw [hz']
      exact ⟨rfl,h3.symm⟩
    · rintro ⟨h,rfl⟩
      exact (ball hz).2.1.2.2.trans (congrArg c (Prod.ext rfl h.symm))
  · rintro j hj y ⟨z,hz,eq⟩
    exact hj ((ball hz).2.2 j y eq.symm).1

theorem realize : realizeType := by
  intro kink update k hk he Z A R S n a hu i
  let : NeZero k := ⟨by omega⟩
  let l : X k ≃L[ℝ] V S.P.dim :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [X,V,S.dim])).toContinuousLinearEquiv
  let m : Y k ≃L[ℝ] V R.M.dim :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Y,X,V,R.dim,Module.finrank_prod,two_mul])).toContinuousLinearEquiv
  have ex : Pi.single (0 : Fin (k+1)) (1 : ℝ) ∈ range S.e := by
    rw [S.image]
    simp [Pi.single_apply]
  obtain ⟨p,_⟩ := ex
  obtain ⟨Q⟩ := patchExists l m S.closed hu p i
  exact ⟨Q,insertKink kink update hk he l m S.closed a hu Q⟩

end IndexGeometry.TOP08.EvenIsolatedKink
