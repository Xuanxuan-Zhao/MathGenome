import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_A5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairInterpolation

noncomputable section
open Classical Filter Topology Set SmoothManifolds.ModelData
open scoped ContDiff unitInterval
namespace IndexGeometry.TOP08.Comparison
open Structures Geometry Refinement PolyMetric Admissibility
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

section Paths
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {B C : Set X}
  {f g h : Y → X}

def Travel (B C : Set X) (f g : Y → X) : Prop :=
  ∃ H : I × Y → X, Continuous H ∧ (∀ y, H (0,y) = f y) ∧ (∀ y, H (1,y) = g y) ∧
    ∀ t y, (H (t,y) ∈ B ↔ f y ∈ B) ∧ (f y ∈ C → H (t,y) = f y)

lemma Travel.refl (hf : Continuous f) : Travel B C f f :=
  ⟨fun z => f z.2, hf.comp continuous_snd,fun _ => rfl,fun _ => rfl,
    fun _ _ => ⟨Iff.rfl,fun _ => rfl⟩⟩

lemma Travel.trans (u : Travel B C f g) (v : Travel B C g h) : Travel B C f h := by
  obtain ⟨H,c,a,b,p⟩ := u
  obtain ⟨G,d,e,i,q⟩ := v
  let F : C(Y,X) := ⟨f,by rw [← funext a]; exact c.comp (continuous_const.prodMk continuous_id)⟩
  let J : C(Y,X) := ⟨g,by rw [← funext b]; exact c.comp (continuous_const.prodMk continuous_id)⟩
  let K : C(Y,X) := ⟨h,by rw [← funext i]; exact d.comp (continuous_const.prodMk continuous_id)⟩
  let P := fun k : C(Y,X) => ∀ y, (k y ∈ B ↔ f y ∈ B) ∧ (f y ∈ C → k y = f y)
  let A : ContinuousMap.HomotopyWith F J P := ⟨⟨⟨H,c⟩,a,b⟩,p⟩
  let D : ContinuousMap.HomotopyWith J K P := ⟨⟨⟨G,d⟩,e,i⟩,by
    intro t y
    have r := p 1 y
    rw [b] at r
    exact ⟨(q t y).1.trans r.1,fun m => ((q t y).2 (by rwa [r.2 m])).trans (r.2 m)⟩⟩
  let T := A.trans D
  exact ⟨T,T.continuous_toFun,T.map_zero_left,T.map_one_left,T.prop'⟩
end Paths

section Iteration
variable {E G F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MetricSpace X] [CompactSpace X]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ F]
  {A : Set (Patch X F)} {a : Patch X F} {B C : Set X} {Q : Set F}
  {K L : Mesh E} {J : Mesh G} {f : E → X} {g : G → X} {P : Set E} {R : Set G}
  {j : E → G} {ε δ : ℝ}

def Route (B C : Set X) (P : Set E) (f h : E → X) (ε : ℝ) :=
  Travel B C (P.domRestrict f) (P.domRestrict h) ∧ ∀ x ∈ P, dist (f x) (h x) < ε

structure Work (A : Set (Patch X F)) (B C : Set X) where
  chart : Patch X F
  mem : chart ∈ A
  safe : ∀ y ∈ chart.dom, y ∉ C
  control : ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧ ∀ x ∈ chart.dom, ∀ y ∈ chart.dom,
    dist (chart.coord x) (chart.coord y) < s → dist x y < r
  height : F →L[ℝ] ℝ
  V : Set F
  box : Set F
  win : Window chart B height V box

def Work.core (w : Work A B C) := interior (region w.chart w.box)

lemma step_route {H : ℝ → E → X} (s : Step A a B Q K L f H δ)
    (safe : ∀ y ∈ a.dom, y ∉ C) (he : 0 < ε)
    (ctrl : ∀ x ∈ a.dom, ∀ y ∈ a.dom, dist (a.coord x) (a.coord y) < δ → dist x y < ε) :
    Route B C (space K) f (H 1) ε := by
  obtain ⟨D,_,sub,small⟩ := s.small
  constructor
  · refine ⟨fun z => H z.1.val z.2.val, s.cont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun z => ⟨z.1.property,z.2.property⟩),
      fun x => s.start x.property, fun _ => rfl,fun t x => ⟨(s.slices t t.property).2.2 _ x.property,?_⟩⟩
    intro h
    obtain ⟨u,_,ch⟩ := small t t.property
    exact (ch.1 _ ⟨x.property,fun m => safe _ (sub m).2 h⟩).2
  · intro x hx
    obtain ⟨u,sm,ch⟩ := small 1 (right_mem_Icc.mpr zero_le_one)
    by_cases m : x ∈ D
    · apply ctrl _ (sub m).2 _ (ch.2 _ m).1
      rw [(ch.2 _ m).2, dist_self_add_right]
      exact sm.2.1 x (s.sub.1.symm ▸ hx)
    · rwa [(ch.1 _ ⟨hx,m⟩).2,dist_self]


lemma Route.join {h i : E → X} (p : Route B C P f h (ε/2)) (q : Route B C P h i (ε/2)) :
    Route B C P f i ε := by
  refine ⟨p.1.trans q.1,fun x hx => ?_⟩
  exact (dist_triangle _ (h x) _).trans_lt ((add_lt_add (p.2 x hx) (q.2 x hx)).trans_eq
    (add_halves ε))

lemma poly_full (h : Full K P) : Poly P :=
  ⟨_,K.fin.subset (fun _ m => m.1),h.1⟩

lemma next_boundary {H : ℝ → E → X} (s : Step A a B Q K L f H δ) :
    Poly (space L ∩ H 1 ⁻¹' B) := by
  rw [s.sub.1,show space K ∩ H 1 ⁻¹' B = space K ∩ f ⁻¹' B by
    ext x
    exact and_congr_right (fun hx => (s.slices 1 (right_mem_Icc.mpr zero_le_one)).2.2 x hx)]
  exact poly_full s.boundary

open Metric in
lemma iterate (hA : ChartFamily A) (T : Finset (Work A B C))
    (hf : Admissible A K f) (hg : Admissible A J g)
    (sf : SurjOn f (space K) univ) (sg : SurjOn g (space J) univ)
    (bf : Poly (space K ∩ f ⁻¹' B)) (bg : Poly (space J ∩ g ⁻¹' B))
    (p : P ⊆ space K) (r : R ⊆ space J) (old : Joined P R f g j)
    (cov : (⋃ w ∈ T, w.core)ᶜ ⊆ interior (f '' P)) (he : 0 < ε) :
    ∃ u v k, Route B C (space K) f u ε ∧ Route B C (space J) g v ε ∧
      Joined (space K) (space J) u v k ∧ EqOn k j P := by
  induction T using Finset.induction_on generalizing K J f g P R j ε with
  | empty =>
    have all : ∀ y, y ∈ f '' P := fun y => interior_subset (cov (by simp))
    have ep : P = space K := by
      refine p.antisymm fun x hx => ?_
      obtain ⟨z,hz,e⟩ := all (f x)
      exact inj hf.1 (p hz) hx e ▸ hz
    have er : R = space J := by
      refine r.antisymm fun y hy => ?_
      obtain ⟨z,hz,e⟩ := all (g y)
      have m := old.2.1.mapsTo hz
      exact inj hg.1 (r m) hy ((old.2.2 hz).symm.trans e) ▸ m
    subst P R
    exact ⟨f,g,j,⟨Travel.refl hf.1.continuous,fun _ _ => by rwa [dist_self]⟩,
      ⟨Travel.refl hg.1.continuous,fun _ _ => by rwa [dist_self]⟩,old,fun _ _ => rfl⟩
  | @insert w T _ ih =>
    let S := (⋃ b ∈ insert w T, b.core)ᶜ
    have cs : IsCompact S :=
      (isOpen_biUnion (fun _ _ => isOpen_interior)).isClosed_compl.isCompact
    obtain ⟨d,hd,sub⟩ := cs.exists_thickening_subset_open isOpen_interior cov
    obtain ⟨δ,hδ,ctrl⟩ := w.control _ (lt_min (half_pos he) (half_pos hd))
    obtain ⟨L,N,H,I',k,s,t,_,agree,hk,_,_,_⟩ := pairInterpolation E G F X A hA w.chart w.mem B
      w.height w.V w.box w.win K J f g hf hg sf sg bf bg P R j p r old δ hδ
    have a1 := s.slices 1 (right_mem_Icc.mpr zero_le_one)
    have a2 := t.slices 1 (right_mem_Icc.mpr zero_le_one)
    have m := step_route s w.safe (lt_min (half_pos he) (half_pos hd)) ctrl
    have n := step_route t w.safe (lt_min (half_pos he) (half_pos hd)) ctrl
    have pc : (⋃ b ∈ T, b.core)ᶜ ⊆ interior (H 1 '' (P ∪ tiles K (H 1) w.chart w.box)) := by
      intro y hy
      by_cases h : y ∈ w.core
      · refine interior_mono ?_ h
        intro z hz
        obtain ⟨x,hx,rfl⟩ := a1.2.1 (mem_univ z)
        exact ⟨x,.inr ⟨hx,hz⟩,rfl⟩
      have ys : y ∈ S := by simpa [S,h] using hy
      refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds y (half_pos hd)) ?_)
      intro z hz
      obtain ⟨x,hx,rfl⟩ := a1.2.1 (mem_univ z)
      have near : f x ∈ thickening d S := mem_thickening_iff.mpr ⟨y,ys,
        (dist_triangle _ (H 1 x) _).trans_lt ((add_lt_add
          (lt_of_lt_of_le (m.2 x hx) (min_le_right _ _)) (mem_ball.mp hz)).trans_eq (add_halves d))⟩
      obtain ⟨z,hz,ez⟩ := interior_subset (sub near)
      exact ⟨x,.inl (inj hf.1 (p hz) hx ez ▸ hz),rfl⟩
    obtain ⟨u,v,i,mu,nv,joined,ei⟩ := ih a1.1 a2.1 (by rw [s.sub.1]; exact a1.2.1)
      (by rw [t.sub.1]; exact a2.2.1) (next_boundary s) (next_boundary t)
      (by rw [s.sub.1]; exact union_subset p inter_subset_left)
      (by rw [t.sub.1]; exact union_subset r inter_subset_left) hk pc (half_pos he)
    rw [s.sub.1] at mu joined
    rw [t.sub.1] at nv joined
    exact ⟨u,v,i,Route.join ⟨m.1,fun x hx => (m.2 x hx).trans_le (min_le_left _ _)⟩ mu,
      Route.join ⟨n.1,fun x hx => (n.2 x hx).trans_le (min_le_left _ _)⟩ nv,joined,fun x hx => (ei (.inl hx)).trans (agree hx)⟩
end Iteration

section Charts
variable {M : Space}
abbrev Model (M : Space) := ModelSpace M.dim M.kind
abbrev Chart (M : Space) := ModelChart M.dim M.kind M
def charts (M : Space) : Set (Patch M (Euclidean M.dim)) :=
  {a | IsOpen a.dom ∧ ∃ c ∈ atlas (Model M) M, a.dom ⊆ c.source ∧
    a.coord = fun y => (c y).val}

lemma transition {c d : Chart M} (hc : c ∈ atlas (Model M) M) (hd : d ∈ atlas (Model M) M)
    {x : M} (h : x ∈ c.source) (i : x ∈ d.source) :
    ∃ g : Euclidean M.dim → Euclidean M.dim,
      (∀ᶠ y in 𝓝 (c x).val, ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ y in 𝓝 x, (d y).val = g (c y).val := by
  have t := (M.presentation.smoothStructure.property.1.2 c (M.compatible hc) d (M.compatible hd)).1
  obtain ⟨U,o,m,g,a,b⟩ := t (c x) ⟨c.map_source h,by simpa [c.left_inv h] using i⟩
  refine ⟨g, Filter.mem_of_superset (o.mem_nhds m) <| fun y hy => a.contDiffAt (o.mem_nhds hy),?_⟩
  filter_upwards [c.open_source.mem_nhds h,d.open_source.mem_nhds i,
    (continuous_subtype_val.continuousAt.comp (c.continuousAt h)).preimage_mem_nhds
      (o.mem_nhds m)] with y hy iy uy
  simpa [c.left_inv hy] using (b (c y) ⟨c.map_source hy,by simpa [c.left_inv hy] using iy⟩ uy).symm

lemma chart_family (M : Space) : ChartFamily (charts M) := by
  refine ⟨fun x => ?_,?_,?_⟩
  · let c := chartAt (Model M) x
    exact ⟨⟨c.source,fun y => (c y).val⟩,⟨c.open_source,c,chart_mem_atlas _ _,Subset.rfl,rfl⟩,
      mem_chart_source _ _⟩
  · rintro ⟨U,p⟩ ⟨o,c,hc,s,e⟩
    change p = _ at e
    subst p
    let i : U → c.source := fun y => ⟨y,s y.property⟩
    have hi : IsEmbedding i := .of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val IsEmbedding.subtypeVal
    exact ⟨o,IsEmbedding.subtypeVal.comp (c.toPartialHomeomorph.isEmbedding_restrict.comp hi)⟩
  · rintro ⟨U,p⟩ ⟨_,c,hc,s,e⟩ ⟨V,q⟩ ⟨_,d,hd,r,a⟩ x ⟨hx,ix⟩
    change p = _ at e
    change q = _ at a
    subst p q
    have h := s hx
    have i := r ix
    obtain ⟨g,cg,eg⟩ := transition hc hd h i
    obtain ⟨b,cb,eb⟩ := transition hd hc i h
    refine ⟨g,cg,?_,eg⟩
    have ex := eg.self_of_nhds
    have dg := (cg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have db := (cb.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [ex] at db
    have eq : (b ∘ g) =ᶠ[𝓝[range M.model] (c x).val] id := by
      have hm := c.map_extend_nhds («I» := M.model) h
      rw [OpenPartialHomeomorph.extend_coe,Function.comp_apply,M.inclusion] at hm
      rw [← hm, Filter.EventuallyEq, eventually_map]
      filter_upwards [eg,eb] with y ey by'
      simp only [Function.comp_apply,M.inclusion,id_eq,← ey,← by']
    have m : (c x).val ∈ range M.model := ⟨_,M.inclusion (c x)⟩
    have de := (M.model.uniqueDiffOn _ m).eq
      ((db.comp _ dg).hasFDerivWithinAt.congr_of_eventuallyEq eq.symm (eq.eq_of_nhdsWithin m).symm)
      (hasFDerivAt_id _).hasFDerivWithinAt
    have injg : Function.Injective (fderiv ℝ g (c x).val) := by
      intro u v huv
      have inv (z : Euclidean M.dim) := DFunLike.congr_fun de z
      exact (inv u).symm.trans ((congrArg (fderiv ℝ b (g (c x).val)) huv).trans (inv v))
    exact ⟨injg,(LinearMap.injective_iff_surjective (f := (fderiv ℝ g (c x).val).toLinearMap)).mp injg⟩


open Metric
lemma model_box (n : ℕ) (k : SmoothManifolds.ModelKind) :
    ∃ l : Euclidean n →L[ℝ] ℝ, modelSet n k = {v | 0 ≤ l v} ∧
      (∀ v ∈ modelSet n k, v ∉ interior (modelSet n k) ↔ l ≠ 0 ∧ l v = 0) ∧
      ∀ v ∈ modelSet n k, ∀ r : ℝ, 0 < r → Poly (closedBall v r ∩ modelSet n k) := by
  by_cases e : modelSet n k = univ
  · refine ⟨0,by simp [e],by simp [e],?_⟩
    intro v _ r hr
    rw [e,inter_univ,closedBall_pi v hr.le]
    simp_rw [Real.closedBall_eq_Icc]
    exact box_poly _ _ (fun i => by linarith)
  cases k with
  | euclidean => exact (e rfl).elim
  | halfSpace =>
    cases n with
    | zero => exact (e rfl).elim
    | succ n =>
      let j := Fin.last n
      let l : Euclidean (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have ne : l ≠ 0 := by
        intro h
        have a := DFunLike.congr_fun h (fun _ => 1)
        exact one_ne_zero (α := ℝ) a
      refine ⟨l,rfl,?_,?_⟩
      · intro v hv
        change 0 ≤ v j at hv
        change v ∉ interior {y : Euclidean (n+1) | 0 ≤ y j} ↔ l ≠ 0 ∧ v j = 0
        refine ⟨fun a => ⟨ne,le_antisymm (le_of_not_gt fun h => a
          (interior_maximal (fun y hy => le_of_lt hy)
            (isOpen_lt continuous_const (continuous_apply j)) h)) hv⟩,?_⟩
        rintro ⟨_,eq⟩ m
        have b : Ici (0 : ℝ) ∈ 𝓝 (v j) :=
          mem_of_superset ((isOpenMap_eval j).image_mem_nhds (mem_interior_iff_mem_nhds.mp m))
            (by rintro _ ⟨y,hy,rfl⟩; exact hy)
        rw [← mem_interior_iff_mem_nhds,interior_Ici,eq] at b
        exact (lt_irrefl (0 : ℝ) b)
      · intro v hv r hr
        change 0 ≤ v j at hv
        let lo := fun i => if i = j then max 0 (v i - r) else v i - r
        have ep : closedBall v r ∩ modelSet (n+1) .halfSpace =
            univ.pi (fun i => Icc (lo i) (v i + r)) := by
          rw [closedBall_pi v hr.le]
          simp_rw [Real.closedBall_eq_Icc]
          ext x
          simp only [mem_inter_iff,mem_univ_pi,mem_Icc,modelSet,halfSpaceSet,mem_ofPred_eq]
          constructor
          · rintro ⟨a,b⟩ i
            refine ⟨?_,(a i).2⟩
            by_cases m : i = j
            · subst i; simpa [lo] using (show 0 ≤ x j ∧ v j - r ≤ x j from ⟨b,(a j).1⟩)
            · simpa [lo,m] using (a i).1
          · intro a
            refine ⟨fun i => ⟨?_,(a i).2⟩,?_⟩
            · exact le_trans (by unfold lo; split <;> simp) (a i).1
            · have h := (a j).1
              simp [lo] at h
              exact h.1
        rw [ep]
        apply box_poly
        intro i
        dsimp [lo]
        split
        · subst i; exact max_le (by linarith) (by linarith)
        · linarith

local instance met (M : Space) [TopologicalSpace.MetrizableSpace M] : MetricSpace M :=
  TopologicalSpace.metrizableSpaceMetric M

lemma work_at [CompactSpace M] [TopologicalSpace.MetrizableSpace M] {C : Set M}
    (hc : IsClosed C) (x : M) (hx : x ∉ C) :
    ∃ w : Work (charts M) (M.model.boundary M) C, x ∈ w.core := by
  let c := chartAt (Model M) x
  obtain ⟨D,cd,xd,sd⟩ := exists_compact_subset (c.open_source.inter hc.isOpen_compl)
    (show x ∈ c.source ∩ Cᶜ from ⟨mem_chart_source _ _,hx⟩)
  let a : Patch M (Euclidean M.dim) := ⟨interior D,fun y => (c y).val⟩
  have ds : D ⊆ c.source := sd.trans inter_subset_left
  have s : interior D ⊆ c.source := interior_subset.trans ds
  have ha : a ∈ charts M := ⟨isOpen_interior,c,chart_mem_atlas _ _,s,rfl⟩
  obtain ⟨l,el,edge,box⟩ := model_box M.dim M.kind
  obtain ⟨V,o,e⟩ := isOpen_induced_iff.mp (c.isOpen_image_of_subset_source isOpen_interior s)
  have im : a.coord '' a.dom = V ∩ modelSet M.dim M.kind := by
    change (Subtype.val ∘ c) '' interior D = _
    rw [image_comp,← e,image_preimage_eq_inter_range,Subtype.range_val]
  have m : a.coord x ∈ V ∩ modelSet M.dim M.kind := im ▸ mem_image_of_mem a.coord xd
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds m.1)
  let Q := closedBall (a.coord x) (r/2) ∩ modelSet M.dim M.kind
  have win : Window a (M.model.boundary M) l V Q := by
    refine ⟨o,by rw [im,el],?_,box _ m.2 _ (half_pos hr),?_⟩
    · intro y hy
      have cy := s hy
      have er : range M.model = modelSet M.dim M.kind := by
        rw [show (⇑M.model) = Subtype.val from funext M.inclusion,Subtype.range_val]
      change M.model.IsBoundaryPoint y ↔ _
      rw [M.model.isBoundaryPoint_iff_not_isInteriorPoint,
        M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
          (chart_mem_atlas (Model M) x) cy,← edge _ (c y).property]
      exact not_congr ⟨fun h => by
        have z := c.interior_extend_target_subset_interior_range h
        rwa [OpenPartialHomeomorph.extend_coe,Function.comp_apply,M.inclusion,er] at z,
        fun h => by
          have z : M.model (c y) ∈ interior (range M.model) := by rw [M.inclusion,er]; exact h
          exact c.mem_interior_extend_target (c.map_source cy) z⟩
    · rw [im]
      exact inter_subset_inter ((closedBall_subset_ball (half_lt_self hr)).trans sub) Subset.rfl
  have ctrl : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ a.dom, ∀ z ∈ a.dom,
      dist (a.coord y) (a.coord z) < δ → dist y z < ε := by
    have k := cd.image_of_continuousOn (show ContinuousOn (c.extend M.model) D from
      c.continuousOn_extend.mono (by rwa [c.extend_source]))
    have t := k.uniformContinuousOn_of_continuous ((c.continuousOn_extend_symm («I» := M.model)).mono (by
      rw [c.extend_target_eq_image_source]; exact image_mono ds))
    intro ε he
    obtain ⟨δ,hδ,d⟩ := Metric.uniformContinuousOn_iff.mp t ε he
    refine ⟨δ,hδ,fun y hy z hz h => ?_⟩
    have b := d _ (mem_image_of_mem _ (interior_subset hy)) _
      (mem_image_of_mem _ (interior_subset hz)) (by
        simp only [OpenPartialHomeomorph.extend_coe,Function.comp_apply,M.inclusion]; exact h)
    rwa [c.extend_left_inv (s hy),c.extend_left_inv (s hz)] at b
  refine ⟨⟨a,ha,fun y hy => (sd (interior_subset hy)).2,ctrl,l,V,Q,win⟩,?_⟩
  change x ∈ interior (region a Q)
  have ca := coord_cont (chart_family M) ha (show x ∈ a.dom from xd)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [isOpen_interior.mem_nhds xd,ca.preimage_mem_nhds
    (closedBall_mem_nhds (a.coord x) (half_pos hr))] with y hy by'
  exact ⟨hy,by',(c y).property⟩
end Charts

section Coordinates
variable {V W : Type} {K : Structures.Complex V} {S s : Finset V}
def restrictLin (S : Finset V) : (V → ℝ) →ₗ[ℝ] (↥S → ℝ) where
  toFun := coords S
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def pad (S : Finset V) : (↥S → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x i := if h : i ∈ S then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' r x := by ext i; by_cases h : i ∈ S <;> simp [h]

lemma pad_coords {x : V → ℝ} (hx : x ∈ faceSet S) : pad S (coords S x) = x := by
  ext i
  by_cases h : i ∈ S
  · simp [pad,h,coords]
  · simp [pad,h,hx.2.1 i h]

lemma coords_pad (x : ↥S → ℝ) : coords S (pad S x) = x := by
  ext i; simp [coords,pad,i.property]

lemma pad_inj (S : Finset V) : Function.Injective (pad S) :=
  Function.LeftInverse.injective (fun x => coords_pad x : Function.LeftInverse (coords S) (pad S))

lemma face_hull (s : Finset V) :
    faceSet s = convexHull ℝ ((fun i => Pi.single i (1 : ℝ)) '' (s : Set V)) := by
  apply Subset.antisymm
  · intro x hx
    have h := s.centerMass_mem_convexHull (fun i _ => hx.1 i)
      (show 0 < ∑ i ∈ s, x i by rw [hx.2.2]; exact zero_lt_one)
      (z := fun i => (Pi.single i (1 : ℝ) : V → ℝ)) (s := (fun i => Pi.single i (1 : ℝ)) '' (s : Set V)) (fun i hi => ⟨i,hi,rfl⟩)
    convert h using 1
    ext i
    by_cases hi : i ∈ s
    · simp [Finset.centerMass,hx.2.2,Finset.sum_apply,Pi.single_apply,hi]
    · simp [Finset.centerMass,hx.2.2,Finset.sum_apply,Pi.single_apply,hi,hx.2.1 i hi]
  · apply convexHull_min
    · rintro _ ⟨i,hi,rfl⟩
      refine ⟨fun j => ?_,fun j hj => ?_,?_⟩
      · simp [Pi.single_apply]; split <;> simp
      · simp [show j ≠ i from fun e => hj (e.symm ▸ hi)]
      · simp [Pi.single_apply,show i ∈ s from hi]
    · exact convex_face s


lemma proj_poly (K : Structures.Complex V) (fin : K.faces.Finite) (S : Finset V) :
    Poly (coords S '' realization K) ∧
    ∃ L : Mesh (↥S → ℝ), space L = range (R (K := K) S) ∧
      ∀ t ∈ L.faces, ∃ s ∈ K.faces, hull t ⊆ coords S '' faceSet s := by
  let v : V → ↥S → ℝ := fun i => coords S (Pi.single i 1)
  have eq (s : Finset V) : coords S '' faceSet s = hull (s.image v) := by
    rw [face_hull]
    change (restrictLin S).toAffineMap '' _ = _
    rw [AffineMap.image_convexHull,image_image,hull,Finset.coe_image]
    rfl
  have union : (⋃ s ∈ K.faces, coords S '' faceSet s) = coords S '' realization K := by
    simp only [realization,image_iUnion]
  have poly : Poly (coords S '' realization K) := by
    refine ⟨_,fin.image (fun s => s.image v),?_⟩
    rw [biUnion_image,← union]; simp_rw [eq]
  have sub (s : Finset V) (hs : s ∈ K.faces) : coords S '' faceSet s ⊆ coords S '' realization K :=
    image_mono (subset_biUnion_of_mem hs)
  obtain ⟨L,e,h⟩ := common _ _ _ (show Family (coords S '' realization K)
      ((fun s => coords S '' faceSet s) '' K.faces) from
    ⟨poly,fin.image _,by
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨by dsimp only; rw [eq]; exact poly_hull _,sub s hs⟩⟩)
  refine ⟨poly,L,?_,fun t ht => cover_face ht (fun s hs => (h _ ⟨s,hs,rfl⟩).1)
    (union.trans e.symm) ⟨∅,K.empty⟩⟩
  rw [e]
  exact image_eq_range _ _

def readFace (S s : Finset V) : (↥S → ℝ) →L[ℝ] (↥s → ℝ) :=
  ((restrictLin s).comp (pad S)).toContinuousLinearMap

lemma read_eq (hs : s ⊆ S) {x : V → ℝ} (hx : x ∈ faceSet s) :
    readFace S s (coords S x) = coords s x := by
  change coords s (pad S _) = _
  rw [pad_coords (face_mono hs hx)]

lemma tangent {D : Set (↥S → ℝ)} (hs : s ⊆ S) (sub : D ⊆ coords S '' faceSet s)
    {x : ↥S → ℝ} (hx : x ∈ D) (v : ↥S → ℝ) (hv : v ∈ directions D) :
    (∑ i, readFace S s v i) = 0 ∧ restrictLin S (pad s (readFace S s v)) = v := by
  have aux : ∀ w ∈ D, (∑ i, readFace S s w i) = 1 ∧ restrictLin S (pad s (readFace S s w)) = w := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := sub hw
    rw [read_eq hs hy,pad_coords hy]
    exact ⟨sum_coords hy,rfl⟩
  rw [directions,direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ hx] at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y,hy,rfl⟩ := hw
    simp only [vsub_eq_sub,map_sub,Pi.sub_apply,Finset.sum_sub_distrib,(aux _ hy).1,
      (aux _ hx).1,(aux _ hy).2,(aux _ hx).2,sub_self,and_self]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add,Pi.add_apply,zero_add,and_self,Finset.sum_add_distrib,ha.1,hb.1,ha.2,hb.2]
  | smul a w _ h => simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_zero,and_self,← Finset.mul_sum,h.1,h.2]

variable {M : Space} {L : Mesh (↥S → ℝ)} {f : Triangulation K M}
structure Encoding (f : Triangulation K M) (S : Finset V) (L : Mesh (↥S → ℝ))
    (u : (↥S → ℝ) → M) : Prop where
  labels : ∀ s ∈ K.faces, s ⊆ S
  emb : IsEmbedding (R (K := K) S)
  carrier : space L = range (R (K := K) S)
  eq : ∀ x, u (R S x) = f x
  adm : Admissible (charts M) L u
  bd : Poly (space L ∩ u ⁻¹' M.model.boundary M)

lemma face_smooth (sm : SmoothTriangulation (patches M.presentation.smoothStructure.val) K f)
    {u : (↥S → ℝ) → M} (eq : ∀ x, u (R S x) = f x)
    {a : Patch M (Euclidean M.dim)} (ha : a ∈ patches M.presentation.smoothStructure.val)
    (h : s ∈ K.faces) (hs : s ⊆ S) {D : Set (↥S → ℝ)} (sub : D ⊆ coords S '' faceSet s)
    {x : ↥S → ℝ} (hx : x ∈ D) (m : u x ∈ a.dom) :
    ∃ b, ExtensionAt D (a.coord ∘ u) x b ∧ InjOn (fderiv ℝ b x) (directions D) := by
  obtain ⟨y,hy,rfl⟩ := sub hx
  let z : ↥(realization K) := ⟨y,mem_iUnion₂.mpr ⟨s,h,hy⟩⟩
  obtain ⟨U,o,n,g,d,i,e⟩ := sm s h a ha z hy (by rw [← eq]; exact m)
  let p := readFace S s
  have nh : p ⁻¹' U ∈ 𝓝 (coords S y) :=
    p.continuous.continuousAt.preimage_mem_nhds (o.mem_nhds (by rw [show p _ = _ from read_eq hs hy]; exact n))
  refine ⟨g ∘ p,⟨?_,?_⟩,?_⟩
  · filter_upwards [nh] with w hw
    exact (d.contDiffAt (o.mem_nhds hw)).comp _ p.contDiff.contDiffAt
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds nh] with w hw nw
    obtain ⟨v,hv,rfl⟩ := sub hw
    let t : ↥(realization K) := ⟨v,mem_iUnion₂.mpr ⟨s,h,hv⟩⟩
    change readFace S s _ ∈ U at nw
    rw [read_eq hs hv] at nw
    change a.coord (u (R S t)) = g (readFace S s (coords S v))
    rw [eq,read_eq hs hv]
    exact (e t hv nw).2.symm
  · have dg := (d.contDiffAt (o.mem_nhds (mem_of_mem_nhds (s := p ⁻¹' U) nh : p (coords S y) ∈ U))).differentiableAt
      (by simp)
    rw [fderiv_comp _ dg p.differentiableAt,p.fderiv]
    intro v hv w hw h
    have tv := tangent hs sub hx v hv
    have tw := tangent hs sub hx w hw
    change fderiv ℝ g (readFace S s (coords S y)) (p v) = _ at h
    simp only [ContinuousLinearMap.comp_apply, p,read_eq hs hy] at h
    have et := i tv.1 tw.1 h
    rw [← tv.2,et,tw.2]


lemma encode [Nonempty M] [CompactSpace M] (fin : K.faces.Finite)
    (sm : SmoothTriangulation (patches M.presentation.smoothStructure.val) K f) :
    ∃ S L u, Encoding f S L u := by
  let : CompactSpace ↥(realization K) := f.symm.compactSpace
  let : Nonempty ↥(realization K) := Nonempty.map f.symm inferInstance
  obtain ⟨S,hS,emb⟩ := finite_coordinates fin
  obtain ⟨_,L,e,sub⟩ := proj_poly K fin S
  let u := f ∘ Function.invFun (R (K := K) S)
  have eq (x : ↥(realization K)) : u (R S x) = f x :=
    congrArg f (Function.leftInverse_invFun emb.injective x)
  have eu : IsEmbedding ((space L).domRestrict u) := by
    rw [e]
    exact (emb.toHomeomorph.symm.trans f).isEmbedding
  obtain ⟨_,bi,J,hJ,bJ⟩ := smooth_admissible V K fin M inferInstance f sm
  refine ⟨S,L,u,hS,emb,e,eq,⟨eu,?_⟩,?_⟩
  · rintro ⟨U,p⟩ ⟨_,c,hc,sc,ep⟩
    change p = _ at ep
    subst p
    let a : Patch M (Euclidean M.dim) := ⟨c.source,fun y => (c y).val⟩
    have ha : a ∈ patches M.presentation.smoothStructure.val := ⟨c,M.compatible hc,rfl⟩
    constructor
    · rw [e]
      rintro _ ⟨x,rfl⟩ hx
      obtain ⟨D,hd,b,B,hb,hB,db⟩ := bi S hS a ha x (by rw [← eq]; exact sc hx)
      rw [emb.isInducing.nhds_eq_comap] at hd
      obtain ⟨W,hw,sw⟩ := mem_comap.mp hd
      refine ⟨W,hw,b,B,hb,hB,?_⟩
      rintro _ ⟨⟨y,rfl⟩,hy⟩ _ ⟨⟨z,rfl⟩,hz⟩
      simp only [Function.comp_apply,eq]
      exact db y (sw hy) z (sw hz)
    · intro t ht x hx mx
      obtain ⟨s,hs,st⟩ := sub t ht
      exact face_smooth sm eq ha hs (hS s hs) st hx (sc mx)
  · have eb : space L ∩ u ⁻¹' M.model.boundary M = coords S '' realization J := by
      rw [e]
      ext y
      constructor
      · rintro ⟨⟨x,rfl⟩,hx⟩
        exact ⟨x.val,(bJ x).mpr (by rw [← eq]; exact hx),rfl⟩
      · rintro ⟨x,hx,rfl⟩
        have m : x ∈ realization K := by
          obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨s,hJ hs,h⟩
        let z : ↥(realization K) := ⟨x,m⟩
        exact ⟨⟨z,rfl⟩,show u (R S z) ∈ M.model.boundary M by rw [eq]; exact (bJ z).mp hx⟩
    rw [eb]
    exact (proj_poly J (fin.subset hJ) S).1

variable {u : (↥S → ℝ) → M}
lemma Encoding.mem (a : Encoding f S L u) (x : ↥(realization K)) : R S x ∈ space L :=
  a.carrier.symm ▸ mem_range_self x

lemma Encoding.surj (a : Encoding f S L u) : SurjOn u (space L) univ := by
  intro y _
  exact ⟨_,a.mem (f.symm y),(a.eq _).trans (f.apply_symm_apply _)⟩

lemma Encoding.pad_eq (a : Encoding f S L u) (x : ↥(realization K)) : pad S (R S x) = x.val := by
  obtain ⟨s,h,m⟩ := mem_iUnion₂.mp x.property
  exact pad_coords (face_mono (a.labels s h) m)

lemma Encoding.real (a : Encoding f S L u) : pad S '' space L = realization K := by
  rw [a.carrier]
  ext x
  exact ⟨by rintro ⟨_,⟨z,rfl⟩,rfl⟩; rw [a.pad_eq]; exact z.property,
    fun hx => ⟨R S ⟨x,hx⟩,mem_range_self _,a.pad_eq ⟨x,hx⟩⟩⟩


variable {J : Structures.Complex W} {g : Triangulation J M}
  {T : Finset W} {N : Mesh (↥T → ℝ)} {v : (↥T → ℝ) → M}

lemma initial (a : Encoding f S L u) (b : Encoding g T N v) {D : Set M}
    (ag : Specs.IndexGeometry.TOP08.Comparison.Agreement f g D) :
    ∃ P R' j, P ⊆ space L ∧ R' ⊆ space N ∧ Joined P R' u v j ∧ u '' P = D := by
  let P := space L ∩ u ⁻¹' D
  let j := fun x => R T (g.symm (u x))
  have eq (x) : u x = v (j x) := ((b.eq _).trans (g.apply_symm_apply _)).symm
  refine ⟨P,j '' P,j,inter_subset_left,image_subset_iff.mpr (fun _ _ => b.mem _),
    ⟨?_,⟨mapsTo_image _ _,?_,fun _ h => h⟩,fun x _ => eq x⟩,?_⟩
  · obtain ⟨F,hF,union,p⟩ := ag
    let proj := fun s : Finset (V → ℝ) => s.image (coords S)
    have e (s : Finset (V → ℝ)) :
        hull (proj s) = coords S '' convexHull ℝ (s : Set (V → ℝ)) := by
      exact (show (restrictLin S).toAffineMap '' convexHull ℝ (s : Set (V → ℝ)) =
        hull (proj s) by rw [AffineMap.image_convexHull,hull]; simp only [proj,Finset.coe_image]; rfl).symm
    refine ⟨_,hF.image proj,?_,?_⟩
    · rw [biUnion_image]
      simp_rw [e,← image_iUnion,union]
      ext x
      constructor
      · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
        exact ⟨a.mem z,show u (R S z) ∈ D by rwa [a.eq]⟩
      · rintro ⟨hx,h⟩
        rw [a.carrier] at hx
        obtain ⟨z,rfl⟩ := hx
        exact ⟨z.val,⟨z,show f z ∈ D by rw [← a.eq]; exact h,rfl⟩,rfl⟩
    · rintro _ ⟨s,hs,rfl⟩
      obtain ⟨m,hm⟩ := p s hs
      refine ⟨(restrictLin T).toAffineMap.comp (m.comp (pad S).toAffineMap),?_⟩
      rw [e]
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,_,rfl⟩ := (show x ∈ Subtype.val '' (f ⁻¹' D) from
        union ▸ mem_iUnion₂.mpr ⟨s,hs,hx⟩)
      change coords T (g.symm (u (R S z))).val = coords T (m (pad S (R S z)))
      rw [a.pad_eq,hm z hx,a.eq]
  · intro x hx y hy h
    exact inj a.adm.1 hx.1 hy.1 ((eq x).trans ((congrArg v h).trans (eq y).symm))
  · refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := a.surj (mem_univ y)
    exact ⟨x,⟨hx,hy⟩,rfl⟩

lemma meshMeet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Mesh E)
    {r t : Finset E} (hr : r ∈ H.faces) (ht : t ∈ H.faces) :
    hull r ∩ hull t = convexHull ℝ ((r : Set E) ∩ (t : Set E)) := by
  rw [H.meet r hr t ht,hull,Finset.coe_inter]

lemma lift_PL (a : Encoding f S L u) (b : Encoding g T N v)
    {k : (↥S → ℝ) → (↥T → ℝ)} (pl : Piecewise (space L) k)
    (h : ↥(realization K) → ↥(realization J)) (e : ∀ x, R T (h x) = k (R S x)) :
    PLOn univ Subtype.val (fun x => (h x).val) := by
  obtain ⟨H,sub,aff⟩ := on_subdivision L pl
  let t := fun s : Finset (↥S → ℝ) => s.image (pad S)
  have et (s) : (t s : Set (V → ℝ)) = pad S '' (s : Set (↥S → ℝ)) := Finset.coe_image
  have eh (s) : convexHull ℝ (t s : Set (V → ℝ)) = pad S '' hull s := by
    rw [et]
    exact ((pad S).toAffineMap.image_convexHull _).symm
  have : Finite ↥(t '' H.faces) := (H.fin.image t).to_subtype
  refine ⟨t '' H.faces,?_,?_,locallyFinite_of_finite _,?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    change AffineIndepOn ℝ id (t s : Set (V → ℝ))
    rw [et]
    let d := Equiv.Set.image (pad S) (s : Set (↥S → ℝ)) (pad_inj S)
    have hi := ((H.indep s hs).map' (pad S).toAffineMap (pad_inj S)).comp_embedding d.symm.toEmbedding
    have eq : (⇑(pad S).toAffineMap ∘ (fun x : ↥s => x.val)) ∘ d.symm.toEmbedding =
        (fun x : ↥(pad S '' (s : Set (↥S → ℝ))) => x.val) :=
      funext fun x => congrArg Subtype.val (d.apply_symm_apply x)
    rw [eq] at hi
    exact hi
  · rw [biUnion_image,image_univ,Subtype.range_val,← a.real,← sub.1,space]
    simp_rw [eh,image_iUnion]
  · rintro _ ⟨s,hs,rfl⟩ _ ⟨r,hr,rfl⟩
    rw [eh,eh,et,et,← Set.image_inter (pad_inj S),← Set.image_inter (pad_inj S),
      meshMeet H hs hr]
    exact (pad S).toAffineMap.image_convexHull ((s : Set (↥S → ℝ)) ∩ (r : Set (↥S → ℝ)))
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨l,hl⟩ := aff s hs
    refine ⟨(pad T).toAffineMap.comp (l.comp (restrictLin S).toAffineMap),?_⟩
    intro x _ hx
    rw [eh,← a.pad_eq x] at hx
    have m := (pad_inj S).mem_set_image.mp hx
    change pad T (l (R S x)) = _
    rw [← hl m,← e,b.pad_eq]

def Encoding.homeo (a : Encoding f S L u) : ↥(realization K) ≃ₜ ↥(space L) :=
  a.emb.toHomeomorph.trans (Homeomorph.setCongr a.carrier.symm)

lemma lift_homeo (a : Encoding f S L u) (b : Encoding g T N v)
    {k : (↥S → ℝ) → (↥T → ℝ)} (pl : Piecewise (space L) k) (bij : BijOn k (space L) (space N)) :
    ∃ h : PLHomeomorphism K J, ∀ x, R T (h.val x) = k (R S x) := by
  have : CompactSpace ↥(space L) := isCompact_iff_compactSpace.mp (poly_space L).compact
  obtain ⟨H,sub,aff⟩ := on_subdivision L pl
  have ct : ContinuousOn k (space L) := sub.1 ▸ Interpolation.AffinePieces.continuous aff
  have c : Continuous (bij.equiv k) :=
    (continuousOn_iff_continuous_domRestrict.mp ct).subtype_mk _
  let h := a.homeo.trans (c.homeoOfEquivCompactToT2.trans b.homeo.symm)
  have eq (x) : R T (h x) = k (R S x) :=
    congrArg Subtype.val (b.homeo.apply_symm_apply (bij.equiv k (a.homeo x)))
  refine ⟨⟨h,lift_PL a b pl h eq,lift_PL b a (inverse_pl pl bij) h.symm ?_⟩,eq⟩
  intro y
  obtain ⟨x,rfl⟩ := h.surjective y
  rw [h.symm_apply_apply,eq,bij.injOn.leftInvOn_invFunOn (a.mem x)]
end Coordinates

section Finish
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {B C : Set X} {f g h : Y → X}

lemma Travel.pull (u : Travel B C f g) {p : Z → Y} (c : Continuous p) :
    Travel B C (f ∘ p) (g ∘ p) := by
  obtain ⟨H,d,a,b,q⟩ := u
  exact ⟨_,d.comp (continuous_fst.prodMk (c.comp continuous_snd)),fun z => a (p z),
    fun z => b (p z),fun t z => q t (p z)⟩

lemma meet_paths (p : Travel B C f h) (q : Travel B C g h)
    (fix : ∀ x, f x ∈ C → g x = f x) :
    (∀ x, g x ∈ B ↔ f x ∈ B) ∧
    ∃ H : I × Y → X, Continuous H ∧ (∀ x, H (0,x) = g x) ∧ (∀ x, H (1,x) = f x) ∧
      (∀ t x, f x ∈ B → H (t,x) ∈ B) ∧ ∀ t x, f x ∈ C → H (t,x) = f x := by
  obtain ⟨A,c,a,b,r⟩ := p
  obtain ⟨D,d,e,i,s⟩ := q
  have bd (x) : g x ∈ B ↔ f x ∈ B := by
    have m := (s 1 x).1.symm
    have n := (r 1 x).1
    rw [i] at m
    rw [b] at n
    exact m.trans n
  let F : C(Y,X) := ⟨f,by rw [← funext a]; exact c.comp (continuous_const.prodMk continuous_id)⟩
  let J : C(Y,X) := ⟨g,by rw [← funext e]; exact d.comp (continuous_const.prodMk continuous_id)⟩
  let K : C(Y,X) := ⟨h,by rw [← funext b]; exact c.comp (continuous_const.prodMk continuous_id)⟩
  let P := fun k : C(Y,X) => ∀ y, (k y ∈ B ↔ f y ∈ B) ∧ (f y ∈ C → k y = f y)
  let U : ContinuousMap.HomotopyWith F K P := ⟨⟨⟨A,c⟩,a,b⟩,r⟩
  let V : ContinuousMap.HomotopyWith J K P := ⟨⟨⟨D,d⟩,e,i⟩,by
    intro t y
    exact ⟨(s t y).1.trans (bd y),fun m =>
      ((s t y).2 (by rwa [fix y m])).trans (fix y m)⟩⟩
  let H := V.trans U.symm
  exact ⟨bd,H,H.continuous_toFun,H.map_zero_left,H.map_one_left,fun t y => (H.prop' t y).1.mpr,
    fun t y => (H.prop' t y).2⟩

lemma empty_pl {V W : Type} {K : Structures.Complex V} [IsEmpty ↥(realization K)]
    (q : ↥(realization K) → W → ℝ) : PLOn univ Subtype.val q := by
  refine ⟨∅,by simp,?_,locallyFinite_of_finite _,by simp,by simp⟩
  ext x
  simp
  exact fun h => isEmptyElim (⟨x,h⟩ : ↥(realization K))

lemma diagonal {X : Type} [MetricSpace X] [CompactSpace X] {U : Set (X × X)}
    (o : IsOpen U) (m : ∀ x, (x,x) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, dist x y < ε → (x,y) ∈ U := by
  obtain ⟨ε,hε,s⟩ := (isCompact_range (show Continuous (fun x : X => (x,x)) from
    continuous_id.prodMk continuous_id)).exists_thickening_subset_open o (range_subset_iff.mpr m)
  refine ⟨ε,hε,fun x y h => s (Metric.mem_thickening_iff.mpr ⟨(y,y),⟨y,rfl⟩,?_⟩)⟩
  simpa [Prod.dist_eq,hε] using h
end Finish
end IndexGeometry.TOP08.Comparison

namespace IndexGeometry.TOP08
open Structures Geometry Refinement PolyMetric Admissibility Comparison
set_option maxHeartbeats 2000000

theorem commonChartComparison : Specs.IndexGeometry.TOP08.Comparison.comparison := by
  intro V W K J fin fj M cm f g sm sg C D hc cd ag U o m
  cases isEmpty_or_nonempty M with
  | inl empty =>
    have : IsEmpty ↥(realization K) := Function.isEmpty f
    have : IsEmpty ↥(realization J) := Function.isEmpty g
    let h := f.trans g.symm
    exact ⟨⟨h,empty_pl _,empty_pl _⟩,isEmptyElim,isEmptyElim,isEmptyElim,
      fun z => f z.2,f.continuous.comp continuous_snd,isEmptyElim,isEmptyElim,
      fun _ => isEmptyElim,fun _ => isEmptyElim⟩
  | inr ne =>
    obtain ⟨S,L,u,a⟩ := encode fin sm
    obtain ⟨T,N,v,b⟩ := encode fj sg
    have : TopologicalSpace.MetrizableSpace M := (a.emb.comp f.symm.isEmbedding).metrizableSpace
    let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
    obtain ⟨ε,he,near⟩ := Comparison.diagonal
      (o.preimage (g.symm.continuous.prodMap g.symm.continuous)) (fun x => m (g.symm x))
    obtain ⟨P,R',j,p,r,old,eD⟩ := initial a b ag
    let Wk := Work (charts M) (M.model.boundary M) C
    obtain ⟨A,cover⟩ := isOpen_interior.isClosed_compl.isCompact.elim_finite_subcover
      (s := (interior D)ᶜ) (fun w : Wk => w.core) (fun _ => isOpen_interior)
      (by
        intro x hx
        obtain ⟨w,hw⟩ := work_at hc x (fun h => hx (cd h))
        exact mem_iUnion.mpr ⟨w,hw⟩)
    have cov : (⋃ w ∈ A, w.core)ᶜ ⊆ interior (u '' P) := by
      rw [eD]
      exact fun x hx => by_contra fun h => hx (cover h)
    obtain ⟨u',v',k,mu,mv,joined,agree⟩ := iterate (chart_family M) A a.adm b.adm
      a.surj b.surj a.bd b.bd p r old cov (half_pos he)
    obtain ⟨h,eh⟩ := lift_homeo a b joined.1 joined.2.1
    have same (x) : u' (R S x) = v' (R T (h.val x)) := by
      rw [eh]; exact joined.2.2 (a.mem x)
    have fixed (x) (hx : f x ∈ C) : g (h.val x) = f x := by
      have y : f x ∈ u '' P := eD.symm ▸ interior_subset (cd hx)
      obtain ⟨z,hz,ez⟩ := y
      have hx' : R S x ∈ P := inj a.adm.1 (p hz) (a.mem x) (ez.trans (a.eq x).symm) ▸ hz
      rw [← b.eq,eh,agree hx',← a.eq x]
      exact (old.2.2 hx').symm
    have path₁ := mu.1.pull a.homeo.continuous
    have path₂ := mv.1.pull (b.homeo.continuous.comp h.val.continuous)
    change Travel _ _ (fun x => u (R S x)) (fun x => u' (R S x)) at path₁
    change Travel _ _ (fun x => v (R T (h.val x))) (fun x => v' (R T (h.val x))) at path₂
    simp only [a.eq,same] at path₁
    simp only [b.eq] at path₂
    obtain ⟨bd,hom⟩ := meet_paths path₁ path₂ fixed
    refine ⟨h,bd,?_,fun x hx => g.injective ((fixed x hx).trans (g.apply_symm_apply _).symm),hom⟩
    intro x
    have d := mu.2 _ (a.mem x)
    have e := mv.2 _ (b.mem (h.val x))
    rw [a.eq,same] at d
    rw [b.eq,dist_comm] at e
    have close := near (f x) (g (h.val x)) ((dist_triangle _ _ _).trans_lt
      ((add_lt_add d e).trans_eq (add_halves ε)))
    change (g.symm (f x),g.symm (g (h.val x))) ∈ U at close
    rwa [g.symm_apply_apply] at close
end IndexGeometry.TOP08


namespace IndexGeometry.TOP08.Comparison
open Structures Geometry

/-- The absolute case has no agreement hypothesis to discharge. -/
lemma empty_agreement {V W : Type} {K : Structures.Complex V} {J : Structures.Complex W}
    {M : Space} (f : Triangulation K M) (g : Triangulation J M) :
    Specs.IndexGeometry.TOP08.Comparison.Agreement f g ∅ :=
  ⟨∅,finite_empty,by simp,by simp⟩

end IndexGeometry.TOP08.Comparison

