import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftVerticalExpansion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftProductTransport

noncomputable section
open scoped Manifold ContDiff Topology
open Set JointExpansions.AN19
namespace IndexGeometry.GEO12.LiftLocalization.Results.Vertical
open Psi LiftApproximation LiftBundleGeometry Active ProductTransport
open BundleCalculus LocalCalculus
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] complexMul

open LiftBundleGeometry.Results in
lemma bump {M : Manifold} (hM : Closed M) {K U : Set M} (hc : IsCompact K)
    (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ f : M → ℝ, ScalarOn M univ f ∧ tsupport f ⊆ U ∧ ∀ x ∈ K, f x = 1 := by
  let := hM.1
  obtain ⟨W,hW,hw,hcl⟩ := normal_exists_closure_subset hc.isClosed ho hs
  obtain ⟨f,hf,hz,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior M.model
    (n := ⊤) hc.isClosed (t := W) (by rwa [hW.interior_eq])
  exact ⟨f,f.contMDiff.contMDiffOn,(closure_mono (show Function.support f ⊆ W from
    fun x hx => Classical.byContradiction fun hn => hx (hz x hn))).trans hcl,
    fun _ hx => subset_of_mem_nhdsSet hf hx⟩

variable {d : BundleData}
structure Passive (d : BundleData) (D : Presentation d.E d.E') where
  a : Fin d.P.n
  b : D.atlas.Index
  f : d.X → ℝ
  smooth : ScalarOn d.X univ f
  sub : ∀ x ∈ tsupport f, x ∈ d.P.U a ∧ D.base x ∈ (D.atlas.chart b).source
  v : TestSpace (patch D.atlas b)
  supp : ∀ z ∈ tsupport v, backPoint D b z ∈ d.P.U a
  one : ∀ x ∈ tsupport f, v (D.atlas.chart b (D.base x)) = 1

lemma passive (D : Presentation d.E d.E') :
    ∃ n, ∃ p : Fin n → Passive d D, ∀ x, ∑ k, (p k).f x = 1 := by
  classical
  let := d.hX.1
  let U := fun r : Fin d.P.n × D.atlas.Index =>
    d.P.U r.1 ∩ D.base ⁻¹' (D.atlas.chart r.2).source
  obtain ⟨J⟩ := LiftBundleGeometry.Results.refinement d.hX U
    (fun r => (d.P.opened _).inter ((D.atlas.chart _).open_source.preimage D.base.continuous))
    (by
      intro x _
      obtain ⟨a,ha⟩ := LiftBundleGeometry.Results.covers d.P x
      obtain ⟨b,hb⟩ := D.atlas.cover (D.base x)
      exact mem_iUnion.mpr ⟨(a,b),d.P.supp a ha,hb⟩)
  have H (k : Fin J.n) : ∃ p : Passive d D, p.f = J.cut k := by
    let a := (J.idx k).1
    let b := (J.idx k).2
    let e := D.atlas.chart b
    let V : TopologicalSpace.Opens (E d.X.dim) :=
      ⟨e.target ∩ (backPoint D b) ⁻¹' d.P.U a,
        e.symm.isOpen_inter_preimage ((d.P.opened a).preimage D.base.symm.continuous)⟩
    let K := (fun x => e (D.base x)) '' tsupport (J.cut k)
    have hc : IsCompact K := (isClosed_tsupport _).isCompact.image_of_continuousOn
      (e.continuousOn.comp D.base.continuous.continuousOn fun x hx => (J.sub k hx).2)
    have hs : K ⊆ V := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨e.map_source (J.sub k hx).2,show backPoint D b (e (D.base x)) ∈ d.P.U a by
        rw [back_chart D b (J.sub k hx).2]; exact (J.sub k hx).1⟩
    obtain ⟨v,hv⟩ := ProperAction.compact_cutoff (U := V) hc hs
    exact ⟨⟨a,b,J.cut k,J.smooth k,fun _ h => J.sub k h,
      ⟨v,v.contDiff,v.hasCompactSupport,fun _ h => (v.tsupport_subset h).1⟩,
      fun _ h => (v.tsupport_subset h).2,fun x h => (hv _ ⟨x,h,rfl⟩).self_of_nhds⟩,rfl⟩
  choose p hp using H
  exact ⟨J.n,p,fun x => by simp only [hp,J.unity]⟩

variable {D : Presentation d.E d.E'} (p : Passive d D) (C : Presentation d.V d.V')
abbrev enter (p : Passive d D) := d.Z.enter p.a ∘ Prod.swap
abbrev box (i : C.atlas.Index) := rectangle C D (univ ×ˢ d.P.U p.a) i p.b
abbrev region (i : C.atlas.Index) := enter p '' box p C i

lemma region_open (i : C.atlas.Index) : IsOpen (region p C i) := by
  obtain ⟨e,hs,_,he,_⟩ := LiftBundleGeometry.Results.charts d.Z p.a
  have ho := rectangle_open C D (isOpen_univ.prod (d.P.opened p.a)) i p.b
  rw [region,enter,image_comp,← he]
  apply e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
  · exact (Homeomorph.prodComm d.F d.X).isOpenMap _ ho
  · change _ ⊆ e.source
    rw [hs]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hz.1.2,trivial⟩

lemma compact_box (i : C.atlas.Index) (u : TestSpace (patch C.atlas i)) :
    ∃ K : Set d.M, IsCompact K ∧ K ⊆ region p C i ∧
      ∀ x ∈ tsupport p.f, ∀ y, C.base y ∈ (C.atlas.chart i).source →
        C.atlas.chart i (C.base y) ∈ tsupport u → d.Z.enter p.a (x,y) ∈ K := by
  let := d.hX.1
  let L := backPoint C i '' tsupport u
  have hc : IsCompact L := u.hasCompactSupport.image_of_continuousOn
    (C.base.symm.continuous.comp_continuousOn
      ((C.atlas.chart i).continuousOn_symm.mono u.tsupport_subset))
  refine ⟨d.Z.enter p.a '' (tsupport p.f ×ˢ L),
    ((isClosed_tsupport _).isCompact.prod hc).image_of_continuousOn
      ((LiftBundleGeometry.Results.enter_smooth d.Z p.a).continuousOn.mono
        fun z hz => ⟨(p.sub _ hz.1).1,trivial⟩),?_,?_⟩
  · rintro _ ⟨⟨x,y⟩,⟨hx,z,hz,rfl⟩,rfl⟩
    exact ⟨(_,x),⟨⟨trivial,(p.sub _ hx).1⟩,back_mem C i (u.tsupport_subset hz),
      (p.sub _ hx).2⟩,rfl⟩
  exact fun x hx y hy hu => ⟨(x,y),⟨hx,_,hu,back_chart C i hy⟩,rfl⟩


lemma smooth_factor (i : C.atlas.Index) (r : d.M → ℝ) (hr : ScalarOn d.M univ r)
    (hs : tsupport r ⊆ region p C i) (U : Set d.M) (w : d.M → ℂ)
    (z : d.X × d.F → ℂ)
    (hz : ContMDiffOn (d.X.model.prod d.F.model) 𝓘(ℝ, ℂ) ∞ z
      {t | t.swap ∈ box p C i ∧ d.Z.enter p.a t ∈ U})
    (he : ∀ x ∈ d.P.U p.a, ∀ y, w (d.Z.enter p.a (x,y)) =
      (r (d.Z.enter p.a (x,y)) : ℂ) * z (x,y))
    (h0 : ∀ m ∉ d.Z.region p.a, w m = 0) : ScalarOn d.M U w := by
  have hh (m) (hm : m ∈ region p C i) :
      m ∈ d.Z.region p.a ∧ (d.Z.leave p.a m).swap ∈ box p C i := by
    obtain ⟨⟨y,x⟩,h,rfl⟩ := hm
    change d.Z.enter p.a (x,y) ∈ _ ∧ (d.Z.leave p.a (d.Z.enter p.a (x,y))).swap ∈ _
    obtain ⟨e,hs,_,h₁,h₂⟩ := LiftBundleGeometry.Results.charts d.Z p.a
    have eq : d.Z.leave p.a (d.Z.enter p.a (x,y)) = (x,y) := by
      rw [← h₁,← h₂]
      exact e.left_inv (by rw [hs]; exact ⟨h.1.2,trivial⟩)
    rw [eq]
    exact ⟨show d.Z.base (d.Z.enter p.a (x,y)) ∈ d.P.U p.a by rw [LiftBundleGeometry.Results.enter_base _ _ _ h.1.2]; exact h.1.2,h⟩
  have eq (m) (hm : m ∈ d.Z.region p.a) : w m = (r m : ℂ) * z (d.Z.leave p.a m) := by
    have h := he (d.Z.base m) hm (d.Z.read p.a m)
    change w (d.Z.enter p.a (d.Z.leave p.a m)) =
      (r (d.Z.enter p.a (d.Z.leave p.a m)) : ℂ) * z (d.Z.leave p.a m) at h
    rwa [LiftBundleGeometry.Results.enter_leave _ _ _ hm] at h
  apply contMDiffOn_of_locally_contMDiffOn
  intro m _
  by_cases h : m ∈ tsupport r
  · refine ⟨region p C i,Vertical.region_open p C i,hs h,?_⟩
    have hz' : ScalarOn d.M (U ∩ region p C i) (z ∘ d.Z.leave p.a) :=
      hz.comp ((LiftBundleGeometry.Results.leave_smooth d.Z p.a).mono (fun x hx => (hh x hx.2).1))
        (fun x hx => ⟨(hh x hx.2).2,by rw [LiftBundleGeometry.Results.enter_leave _ _ _ (hh x hx.2).1]; exact hx.1⟩)
    exact ((Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn
      (hr.mono (subset_univ _))).mul hz').congr fun x hx => eq _ (hh x hx.2).1
  refine ⟨_,(isClosed_tsupport r).isOpen_compl,h,contMDiffOn_const (c := (0:ℂ)) |>.congr ?_⟩
  intro x hx
  by_cases h' : x ∈ d.Z.region p.a
  · rw [eq x h',image_eq_zero_of_notMem_tsupport (show x ∉ tsupport r from hx.2)]
    simp
  exact h0 x h'

abbrev line (M : Manifold) := trivialBundle M 1
abbrev q (p : Passive d D) (x : d.X) := d.P.sec p.a x

lemma right_map (g : ProductFrames d) (j : C.atlas.Index) (k : Fin d.E.rank)
    (l : Fin d.V.rank) (η : TestSpace (patch C.atlas j)) :
    ∃ A : Spatial.Map d.D.total (line d.M), ∀ x ∈ tsupport p.f, ∀ y,
      C.base y ∈ (C.atlas.chart j).source → C.atlas.chart j (C.base y) ∈ tsupport η →
      ∀ u, A.val (d.Z.pair (q p x) y) u 0 =
        d.D.frame (D.center p.b) (C.center j) (q p x) y u k l := by
  obtain ⟨K,hc,hs,hk⟩ := compact_box p C j η
  obtain ⟨r,hr,hs',he⟩ := bump g.closed hc (region_open p C j) hs
  obtain ⟨w,h0,hw⟩ := extend_product d p.a
    (W := fun m => d.D.total.fiber m →ₗ[ℂ] (Fin 1 → ℂ)) (fun x _ y =>
      LinearMap.pi fun _ => (r (d.Z.pair (q p x) y) : ℂ) •
        (LinearMap.proj l).comp ((LinearMap.proj k).comp
          (d.D.frame (D.center p.b) (C.center j) (q p x) y).toLinearMap))
  refine ⟨⟨w,?_⟩,?_⟩
  · intro a c u t
    refine smooth_factor p C j r hr hs' _ _
      (fun z => d.D.frame (D.center p.b) (C.center j) (q p z.1) z.2
        ((d.D.total.coord c _).symm u) k l) ?_ ?_ ?_
    · exact ((g.src p.a (D.center p.b) (C.center j) c).1 u k l).mono
        fun z hz => ⟨hz.1.1.2,(D.domain _ _ hz.1.2.2).1.2,(C.domain _ _ hz.1.2.1).1.2,hz.2.2⟩
    · intro x hx y
      rw [hw x hx y]
      rfl
    · intro m hm
      rw [h0 m hm]
      rfl
  intro x hx y hy hη u
  change w (d.Z.enter p.a (x,y)) u 0 = _
  rw [hw x (p.sub x hx).1 y]
  change (r (d.Z.enter p.a (x,y)) : ℂ) * _ = _
  rw [he _ (hk x hx y hy hη),Complex.ofReal_one,one_mul]
  rfl


def unitMatrix {n m : ℕ} (k : Fin n) (l : Fin m) (v : ℂ) : Fin n → Fin m → ℂ :=
  Pi.single k (Pi.single l v)

def injectEntry {n m : ℕ} (k : Fin n) (l : Fin m) :
    (Fin 1 → ℂ) →ₗ[ℂ] (Fin n → Fin m → ℂ) :=
  (LinearMap.single ℂ _ k).comp ((LinearMap.single ℂ _ l).comp (LinearMap.proj 0))

lemma left_map (g : ProductFrames d) (i : C.atlas.Index) (k : Fin d.E.rank)
    (l : Fin d.V'.rank) (r : d.M → ℝ) (hr : ScalarOn d.M univ r)
    (hs : tsupport r ⊆ region p C i) :
    ∃ L : Spatial.Map (line d.M) d.W.total,
      (∀ m ∉ d.Z.region p.a, L.val m = 0) ∧
      ∀ x ∈ d.P.U p.a, ∀ y u, L.val (d.Z.enter p.a (x,y)) u =
        (r (d.Z.enter p.a (x,y)) : ℂ) •
          (d.W.frame (D.center p.b) (C.center i) (q p x) y).symm (unitMatrix k l (u 0)) := by
  obtain ⟨w,h0,hw⟩ := extend_product d p.a
    (W := fun m => (Fin 1 → ℂ) →ₗ[ℂ] d.W.total.fiber m) (fun x _ y =>
      (r (d.Z.enter p.a (x,y)) : ℂ) •
        (d.W.frame (D.center p.b) (C.center i) (q p x) y).symm.toLinearMap.comp (injectEntry k l))
  refine ⟨⟨w,?_⟩,h0,?_⟩
  · intro c a u t
    refine smooth_factor p C i r hr hs _ _
      (fun z => d.W.total.coord c _ ((d.W.frame (D.center p.b) (C.center i)
        (q p z.1) z.2).symm (injectEntry k l u)) t) ?_ ?_ ?_
    · exact ((g.ver p.a (D.center p.b) (C.center i) c).2 (injectEntry k l u) t).mono
        fun z hz => ⟨hz.1.1.2,(D.domain _ _ hz.1.2.2).1.2,(C.domain _ _ hz.1.2.1).2,hz.2.1⟩
    · intro x hx y
      rw [hw x hx y]
      change d.W.total.coord c _ ((r (d.Z.enter p.a (x,y)) : ℂ) • (d.W.frame (D.center p.b) (C.center i) (q p x) y).symm (injectEntry k l u)) t = _
      rw [map_smul]
      rfl
    · intro m hm
      rw [h0 m hm,LinearMap.zero_apply,map_zero]
      rfl
  intro x hx y u
  change w _ u = _
  rw [hw x hx y]
  rfl


abbrev Query (d : BundleData) (m : d.M) :=
  d.D.total.sections ⊕ (Cotangent d.M m × d.D.total.fiber m)
abbrev Entry (d : BundleData) := Term d.D.total d.W.total
def observe (t : Entry d) (m : d.M) : Query d m → d.W.total.fiber m
  | .inl s => value t s m
  | .inr (ξ,u) => t.change.sym t.limit m ξ u

structure Pack (d : BundleData) (rapid : Prop) where
  I : Type
  [fin : Fintype I]
  t : I → Entry d
  smooth : rapid → ∀ i, JointExpansions.AN19.Smoothing univ (t i).piece.a

attribute [instance] Pack.fin

variable {rapid : Prop}
def Pack.read (P : Pack d rapid) (m : d.M) (u : Query d m) :=
  ∑ i, observe (d := d) (P.t i) m u

def Pack.empty : Pack d rapid := ⟨Empty,fun i => i.elim,fun _ i => i.elim⟩
@[simp] lemma Pack.empty_read (m : d.M) (u : Query d m) :
    (Pack.empty (rapid := rapid)).read m u = 0 := by
  simp [Pack.read,Pack.empty]

variable {ι : Type} [Fintype ι]
def Pack.sum (P : ι → Pack d rapid) : Pack d rapid :=
  ⟨Σ i, (P i).I,fun a => (P a.1).t a.2,fun h a => (P a.1).smooth h a.2⟩

lemma Pack.sum_read (P : ι → Pack d rapid) (m : d.M) (u : Query d m) :
    (Pack.sum P).read m u = ∑ i, (P i).read m u := by
  unfold Pack.read Pack.sum
  exact Fintype.sum_sigma _

variable {C} {i : C.atlas.Index} (c : Coefficient C i)
abbrev coordY (C : Presentation d.V d.V') (i : C.atlas.Index) (y : d.F) :=
  C.atlas.chart i (C.base y)
abbrev coordX (p : Passive d D) (x : d.X) := D.atlas.chart p.b (D.base x)

def rowInput (p : Passive d D) (k : Fin d.E.rank) (x : d.X) (s : d.D.total.sections) :=
  (vertical_input d s (q p x) (D.center p.b) k).choose

def coeff (c : Coefficient C i) (k : Fin d.E.rank) (x : d.X) (y : d.F) :
    Query d (d.Z.enter p.a (x,y)) → ℂ
  | .inl s => c.read d.hF (rowInput p k x s) (coordY C i y)
  | .inr (ξ,u) => c.principal y (VerticalCov d.Z (q p x) y ξ)
      (d.D.rows (D.center p.b) (q p x) y u k)


variable {K : Set d.M}
abbrev Placed (p : Passive d D) (c : Coefficient C i) (g : ProductFrames d) (K : Set d.M) :=
  Realization C D (univ ×ˢ d.P.U p.a) (enter p) i c.j p.b g.vertical K 1 1

lemma within (g : ProductFrames d) (R : Placed p c g K) :
    R.axes.coord.symm '' (tsupport c.η ×ˢ tsupport (whole p.v)) ⊆
      patch R.atlas.atlas R.inIdx := by
  apply R.withinPatch c.η p.v
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  exact ⟨(backPoint C c.j z,backPoint D p.b t),
    ⟨⟨trivial,p.supp t ht⟩,back_mem C c.j (c.η.tsupport_subset hz),
       back_mem D p.b (p.v.tsupport_subset ht)⟩,
    Prod.ext (chart_back C c.j (c.η.tsupport_subset hz))
      (chart_back D p.b (p.v.tsupport_subset ht))⟩


variable {g : ProductFrames d} (R : Placed p c g K)
    (A : Spatial.Map d.D.total (line d.M)) (L : Spatial.Map (line d.M) d.W.total)
    (h : Fin R.count)
def place : Placement c d.D.total d.W.total (line R.N) (line R.N) d.X.dim where
  closed := R.closed
  axes := R.axes
  atlas := R.atlas
  cuts := R.cuts
  k := R.slot h
  j := R.inIdx
  diagonal e := (R.diagonal e).trans (R.index h).symm
  passive := whole p.v
  withinPatch := within p c g R
  input := (0 : Fin 1)
  output := (0 : Fin 1)
  change := Spatial.factors R.change A L
  compatible := Spatial.factors_compatible g.closed R.change R.compatible A L

def Right (k : Fin d.E.rank) := ∀ x ∈ tsupport p.f, ∀ y,
  C.base y ∈ (C.atlas.chart c.j).source → coordY C c.j y ∈ tsupport c.η →
  ∀ u, A.val (d.Z.pair (q p x) y) u 0 =
    d.D.frame (D.center p.b) (C.center c.j) (q p x) y u k c.b

lemma slice {k : Fin d.E.rank} (ha : Right p c A k)
    {x : d.X} (hx : x ∈ tsupport p.f) (s : d.D.total.sections) (z : E d.F.dim) :
    testValue (place p c R A L h).term s (R.axes.coord.symm (z,coordX p x)) =
      c.η z * chartComponent C d.V c.j (rowInput p k x s) c.b z := by
  let T := (place p c R A L h).term
  let y := backPoint C c.j z
  let m := d.Z.enter p.a (x,y)
  let t := R.axes.coord.symm (z,coordX p x)
  change tensorTest R.axes c.η (whole p.v) (within p c g R) t *
    (T.change.before s).val (backPoint R.atlas R.inIdx t) 0 = _
  unfold t
  rw [tensorTest_slice,show whole p.v (coordX p x) = 1 from p.one x hx,mul_one]
  by_cases hz : z ∈ tsupport c.η
  · have hy := back_mem C c.j (c.η.tsupport_subset hz)
    have eq : coordY C c.j y = z := chart_back C c.j (c.η.tsupport_subset hz)
    have hb : (y,x) ∈ box p C c.j := ⟨⟨trivial,(p.sub x hx).1⟩,hy,(p.sub x hx).2⟩
    obtain ⟨hs,hc⟩ := R.charts c.j R.inIdx (Or.inr ⟨rfl,rfl⟩)
    have hm := (hs m).mpr ⟨(y,x),hb,rfl⟩
    have he : backPoint R.atlas R.inIdx t = R.change.e m := by
      have he' : pairCoord C D c.j p.b (y,x) = (z,coordX p x) := Prod.ext eq rfl
      unfold t
      rw [← he',← (hc (y,x) hb).1]
      exact back_chart _ _ hm
    rw [he]
    have eh : (T.change.before s).val (R.change.e m) = A.val m (s.val m) :=
      (T.change.input s m).trans (R.right _ _)
    rw [eh]
    have hr := ha x hx y hy (by rwa [eq]) (s.val m)
    have hv : (rowInput p k x s).val y = d.D.rows (D.center p.b) (q p x) y (s.val m) k :=
      (vertical_input d s (q p x) (D.center p.b) k).choose_spec y
    refine (congrArg (fun a => c.η z * a) hr).trans ?_
    change _ = c.η z * d.V.coord (C.center c.j) y ((rowInput p k x s).val y) c.b
    rw [hv]
    rfl
  simp [image_eq_zero_of_notMem_tsupport hz]


lemma value_at (t : Entry d) (m : d.M) (s : d.D.total.sections)
    (hm : t.piece.C.base (t.change.e m) ∈
      (t.piece.C.atlas.chart (t.piece.W.idx t.piece.k)).source)
    (z : E t.N.dim)
    (hz : t.piece.C.atlas.chart (t.piece.W.idx t.piece.k)
      (t.piece.C.base (t.change.e m)) = z)
    (u : Tests t.piece.p)
    (hu : ∀ w, u w = testValue t s (t.piece.axes.coord.symm (w,t.piece.axes.passive z))) :
    value t s m = t.change.left m
      ((t.R.coord (t.piece.C.center (t.piece.W.idx t.piece.k)) (t.change.e m)).symm
        (fun l => if l = t.piece.r then
          t.piece.W.outCut t.piece.k z * Op t.piece.a u (t.piece.axes.active z) else 0)) := by
  classical
  have ht : ∃ v : Tests t.piece.p, ∀ w, v w =
      testValue t s (t.piece.axes.coord.symm (w,t.piece.axes.passive z)) := ⟨u,hu⟩
  have eq : (ht.choose : E t.piece.p → ℂ) = u :=
    funext fun w => (ht.choose_spec w).trans (hu w).symm
  unfold value
  dsimp only
  rw [ite_eq_left hm,hz,dite_eq_left ht,Op,eq]
  rfl

lemma axes_eq {n a b} (U : ProductChart n a b) (z : E a) (t : E b) :
    U.active (U.coord.symm (z,t)) = z ∧ U.passive (U.coord.symm (z,t)) = t := by
  have h := (U.components (U.coord.symm (z,t))).symm.trans (U.coord.apply_symm_apply _)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

def weight (m : d.M) := liftCut R.atlas.atlas (R.cuts.idx (R.slot h))
  (R.cuts.outCut (R.slot h)) (R.atlas.base (R.change.e m))


lemma observe_place {k : Fin d.E.rank} (ha : Right p c A k)
    {x : d.X} (hx : x ∈ tsupport p.f) {y : d.F}
    (hy : C.base y ∈ (C.atlas.chart i).source)
    (u : Query d (d.Z.enter p.a (x,y))) :
    observe (d := d) (place p c R A L h).term (d.Z.enter p.a (x,y)) u =
      weight p c R h (d.Z.enter p.a (x,y)) •
        L.val (d.Z.enter p.a (x,y)) (fun _ => coeff p c k x y u) := by
  let m := d.Z.enter p.a (x,y)
  let z := R.axes.coord.symm (coordY C i y,coordX p x)
  let t := (place p c R A L h).term
  let j := R.cuts.idx (R.slot h)
  let n := R.change.e m
  have hb : (y,x) ∈ box p C i := ⟨⟨trivial,(p.sub x hx).1⟩,hy,(p.sub x hx).2⟩
  obtain ⟨hs,hc⟩ := R.charts i j (Or.inl ⟨rfl,R.index h⟩)
  have hm := (hs m).mpr ⟨(y,x),hb,rfl⟩
  have hz : R.atlas.atlas.chart j (R.atlas.base n) = z := (hc (y,x) hb).1
  obtain ⟨hz₁,hz₂⟩ := axes_eq R.axes (coordY C i y) (coordX p x)
  have hw : weight p c R h m = R.cuts.outCut (R.slot h) z := by
    unfold weight liftCut
    rw [indicator_of_mem hm,hz]
  have hl (v : Fin 1 → ℂ) : t.change.left m v = L.val m v :=
    congrArg (L.val m) (R.left m v)
  change observe (d := d) t m u = weight p c R h m • L.val m _
  rw [hw,← map_smul]
  cases u with
  | inl s =>
    let v := whole (input d.hF C c.j c.η c.b (rowInput p k x s))
    have hv (w : E d.F.dim) : v w =
        testValue t s (R.axes.coord.symm (w,R.axes.passive z)) := by
      unfold z
      rw [hz₂]
      exact (slice p c R A L h ha hx s w).symm
    rw [observe,value_at t m s hm z hz v hv,hl]
    apply congrArg (L.val m)
    funext l
    have e : l = (0 : Fin 1) := Subsingleton.elim _ _
    subst l
    change (if (0 : Fin 1) = 0 then R.cuts.outCut (R.slot h) z *
      Op c.d v (R.axes.active z) else 0) = _
    rw [ite_eq_left rfl,show R.axes.active z = coordY C i y from hz₁]
    rfl
  | inr a =>
    obtain ⟨ξ,v⟩ := a
    let ξ' := ξ.comp (mfderiv d.M.model R.N.model R.change.e m).inverse.toLinearMap
    let w := WithLp.toLp 2 fun l => ξ' (chartBasis (R.atlas.center j) n l)
    have hw' : R.axes.active w = WithLp.toLp 2
        (fun l => VerticalCov d.Z (q p x) y ξ (chartBasis (C.center i) y l)) :=
      (hc (y,x) hb).2 ξ
    have hr : t.change.right m v = A.val m v := R.right m _
    change t.change.left m (t.limit n ξ' (t.change.right m v)) = _
    rw [hr,hl]
    apply congrArg (L.val m)
    funext l
    have e : l = (0 : Fin 1) := Subsingleton.elim _ _
    subst l
    have hs' := (entryMap_spec t.piece (liftSymbol R.axes.toAxes (LiftApproximation.normalized c.e))).2
      n hm ξ' (A.val m v) (0 : Fin 1)
    refine hs'.trans ?_
    change (if (0 : Fin 1) = 0 then R.cuts.outCut (R.slot h) (R.atlas.atlas.chart j (R.atlas.base n)) *
      LiftApproximation.normalized c.e (R.axes.active (R.atlas.atlas.chart j (R.atlas.base n)),R.axes.active w) *
      tensorTest R.axes c.η (whole p.v) (within p c g R) (R.atlas.atlas.chart j (R.atlas.base n)) *
      A.val m v 0 else 0) = _
    rw [ite_eq_left rfl,hz,hw']
    unfold z
    rw [hz₁,tensorTest_slice,show whole p.v (coordX p x) = 1 from p.one x hx,mul_one]
    change _ = _ * (LiftApproximation.normalized c.e (_,_) * c.η (coordY C i y) *
      d.V.coord (C.center i) y (d.D.rows (D.center p.b) (q p x) y v k) c.b)
    rcases c.kind with ⟨_,he⟩ | ⟨hj,_⟩
    · simp [he,LiftApproximation.normalized]
    by_cases hu : coordY C i y ∈ tsupport c.η
    · have hh := ha x hx y (hj.symm ▸ hy) (by rw [congrArg (fun a => coordY C a y) hj]; exact hu) v
      rw [hj] at hh
      simp only [mul_assoc]
      exact congrArg (fun a => R.cuts.outCut (R.slot h) z * (LiftApproximation.normalized c.e (coordY C i y,WithLp.toLp 2 (fun l => VerticalCov d.Z (q p x) y ξ (chartBasis (C.center i) y l))) * (c.η (coordY C i y) * a))) hh
    simp [image_eq_zero_of_notMem_tsupport hu]


lemma observe_zero {m : d.M} (hl : L.val m = 0) (u : Query d m) :
    observe (d := d) (place p c R A L h).term m u = 0 := by
  let t := (place p c R A L h).term
  have he (v) : t.change.left m v = 0 := by
    change L.val m (R.change.left m v) = _
    rw [hl]; rfl
  change observe (d := d) t m u = _
  cases u with
  | inr a => exact he _
  | inl s =>
    rw [observe]
    unfold value
    dsimp only
    split
    · split
      · exact he _
      · rfl
    rfl

lemma coeff_zero (k : Fin d.E.rank) (x : d.X) (y : d.F)
    (u : Query d (d.Z.enter p.a (x,y))) (he : ∀ z, c.η z = 0) :
    coeff p c k x y u = 0 := by
  cases u with
  | inl s => simp [coeff,Coefficient.read,he,JointExpansions.AN19.fourier,inverseFourier]
  | inr a => simp [coeff,Coefficient.principal,he]


lemma coefficient_pack (g : ProductFrames d) (k : Fin d.E.rank)
    (hr : rapid → JointExpansions.AN19.Smoothing univ c.d)
    (hc : IsCompact K) (hs : K ⊆ region p C i)
    (hL : ∀ m, L.val m ≠ 0 → m ∈ K) :
    ∃ P : Pack d rapid,
      (∀ m, L.val m = 0 → ∀ u, P.read m u = 0) ∧
      ∀ x ∈ tsupport p.f, ∀ y, C.base y ∈ (C.atlas.chart i).source →
        ∀ u, P.read (d.Z.enter p.a (x,y)) u =
          L.val (d.Z.enter p.a (x,y)) (fun _ => coeff p c k x y u) := by
  classical
  by_cases hn : (box p C i).Nonempty
  case neg =>
    refine ⟨.empty,fun _ _ _ => by simp,?_⟩
    intro x hx y hy
    exact (hn ⟨(y,x),⟨trivial,(p.sub x hx).1⟩,hy,(p.sub x hx).2⟩).elim
  by_cases hz : ∀ z, c.η z = 0
  · refine ⟨.empty,fun _ _ _ => by simp,?_⟩
    intro x hx y hy u
    rw [Pack.empty_read,coeff_zero p c k x y u hz]
    exact (map_zero (L.val _)).symm
  push Not at hz
  obtain ⟨z,hz⟩ := hz
  have hj : (box p C c.j).Nonempty := by
    obtain ⟨⟨y,x⟩,h⟩ := hn
    exact ⟨(backPoint C c.j z,x),h.1,back_mem C c.j (c.η.tsupport_subset
      (subset_tsupport _ hz)),h.2.2⟩
  obtain ⟨R⟩ := ProductTransport.Results.vertical d g p.a C D i c.j p.b hn hj K hc hs 1 1
  obtain ⟨A,ha⟩ := right_map p C g c.j k c.b c.η
  let P : Pack d rapid := ⟨Fin R.count,fun l => (place p c R A L l).term,fun h _ => hr h⟩
  have h0 (m) (hm : L.val m = 0) (u) : P.read m u = 0 :=
    Finset.sum_eq_zero fun l _ => observe_zero p c R A L l hm u
  refine ⟨P,h0,?_⟩
  intro x hx y hy u
  let m := d.Z.enter p.a (x,y)
  by_cases hl : L.val m = 0
  · rw [h0 _ hl,hl]; rfl
  have he : ∑ l, weight p c R l m = 1 := R.unity m (hL m hl)
  refine (Finset.sum_congr rfl (fun l _ =>
    observe_place p c R A L l (k := k) ha hx hy u)).trans ?_
  rw [← Finset.sum_smul,he,one_smul]

def target (F : d.D.total.sections → ∀ m, d.W.total.fiber m)
    (w : Symbol d.D.total d.W.total) (m : d.M) : Query d m → d.W.total.fiber m
  | .inl s => F s m
  | .inr (ξ,v) => w m ξ v

structure Data (d : BundleData) (rapid : Prop) where
  B : Action d.V d.V'
  β : Symbol d.V d.V'
  F : d.D.total.sections → ∀ m, d.W.total.fiber m
  w : Symbol d.D.total d.W.total
  op : (PrincipalSymbol 1 B β ∧ ¬ rapid) ∨ (Psi.Smoothing B ∧ β = 0)
  act : ∀ s q a k, ∃ v : d.V.sections,
    (∀ y, v.val y = d.D.rows a q y (s.val _) k) ∧
    ∀ y, (B v).val y = d.W.rows a q y (F s _) k
  sym : ∀ q y a k ξ v, d.W.rows a q y (w _ ξ v) k =
    zeroAxis β y (VerticalCov d.Z q y ξ) (d.D.rows a q y v k)


variable (b : Data d rapid)
lemma row_pack (g : ProductFrames d) (k : Fin d.E.rank) (l : Fin d.V'.rank)
    (χ : TestSpace (patch C.atlas i))
    (row : Row (C := C) d.hF b.B b.β rapid i l χ)
    (hc : IsCompact K) (hs : K ⊆ region p C i)
    (hL : ∀ m, L.val m ≠ 0 → m ∈ K) :
    ∃ P : Pack d rapid,
      (∀ m, L.val m = 0 → ∀ u, P.read m u = 0) ∧
      ∀ x ∈ tsupport p.f, ∀ y, C.base y ∈ (C.atlas.chart i).source →
        ∀ u, P.read (d.Z.enter p.a (x,y)) u =
          L.val (d.Z.enter p.a (x,y)) (fun _ => χ (coordY C i y) *
            d.W.frame (D.center p.b) (C.center i) (q p x) y
              (target b.F b.w _ u) k l) := by
  obtain ⟨ι,I,c,hr,hv,hw⟩ := row
  choose P h0 he using fun a => coefficient_pack p (c a) L g k (fun h => hr h a) hc hs hL
  refine ⟨Pack.sum P,fun m hm u => by
    rw [Pack.sum_read]; exact Finset.sum_eq_zero fun a _ => h0 a m hm u,?_⟩
  intro x hx y hy u
  rw [Pack.sum_read]
  simp only [fun a => he a x hx y hy u,← map_sum]
  apply congrArg (L.val _)
  funext r
  change (∑ a, (fun _ : Fin 1 => coeff p (c a) k x y u)) r = _
  rw [Finset.sum_apply]
  cases u with
  | inl s =>
    obtain ⟨v,hv₁,hv₂⟩ := b.act s (q p x) (D.center p.b) k
    have eq : rowInput p k x s = v := Subtype.ext (funext fun y =>
      ((vertical_input d s (q p x) (D.center p.b) k).choose_spec y).trans (hv₁ y).symm)
    simp only [coeff,eq]
    rw [← hv v _ ((C.atlas.chart i).map_source hy)]
    have e := congrArg (fun z => d.V'.coord (C.center i) z ((b.B v).val z) l)
      (back_chart C i hy)
    exact congrArg (χ (coordY C i y) * ·) (e.trans
      (congrArg (fun a => d.V'.coord (C.center i) y a l) (hv₂ y)))
  | inr a =>
    obtain ⟨ξ,v⟩ := a
    simp only [coeff]
    rw [← hw y hy]
    exact congrArg (χ (coordY C i y) * ·) (congrArg
      (fun a => d.V'.coord (C.center i) y a l)
        (b.sym (q p x) y (D.center p.b) k ξ v).symm)


lemma in_region {x : d.X} (hx : x ∈ d.P.U p.a) {y : d.F}
    (hm : d.Z.enter p.a (x,y) ∈ region p C i) :
    C.base y ∈ (C.atlas.chart i).source := by
  obtain ⟨⟨v,u⟩,hu,h⟩ := hm
  change d.Z.enter p.a (u,v) = d.Z.enter p.a (x,y) at h
  have h' := congrArg d.Z.base h
  rw [LiftBundleGeometry.Results.enter_base _ _ _ hu.1.2,
    LiftBundleGeometry.Results.enter_base _ _ _ hx] at h'
  change u = x at h'
  subst u
  have e : v = y := d.Z.inj _ h
  subst v
  exact hu.2.1

lemma matrix_sum {n m : ℕ} (z : Fin n → Fin m → ℂ) (a : ℂ) :
    ∑ k, ∑ l, unitMatrix k l (a * z k l) = a • z := by
  classical
  funext k l
  simp [Finset.sum_apply,unitMatrix,Pi.single_apply,ite_apply]


lemma patch_pack (g : ProductFrames d) (χ : TestSpace (patch C.atlas i))
    (row : ∀ l, Row (C := C) d.hF b.B b.β rapid i l χ) :
    ∃ P : Pack d rapid, ∀ m u, P.read m u = (p.f (d.Z.base m) : ℂ) •
      liftCut C.atlas i χ (C.base (d.Z.read p.a m)) • target b.F b.w m u := by
  classical
  let := g.closed.1
  obtain ⟨K,hc,hs,hk⟩ := compact_box p C i χ
  obtain ⟨f,hf,hs',he⟩ := bump g.closed hc (region_open p C i) hs
  let r := fun m => f m * p.f (d.Z.base m)
  have hr : ScalarOn d.M univ r := hf.mul (p.smooth.comp
    d.Z.baseSmooth.contMDiffOn (fun _ _ => trivial))
  have hsub : tsupport r ⊆ region p C i :=
    (tsupport_mul_subset_left (f := f) (g := p.f ∘ d.Z.base)).trans hs'
  choose L h0 hL using fun k l => left_map p C g i k l r hr hsub
  have hz (k l m) (hm : r m = 0) : (L k l).val m = 0 := by
    by_cases h : m ∈ d.Z.region p.a
    · suffices ∀ x ∈ d.P.U p.a, ∀ y, r (d.Z.enter p.a (x,y)) = 0 →
          (L k l).val (d.Z.enter p.a (x,y)) = 0 by
        have eq := this (d.Z.base m) h (d.Z.read p.a m)
        rw [show d.Z.enter p.a (d.Z.base m,d.Z.read p.a m) = m from
          LiftBundleGeometry.Results.enter_leave _ _ m h] at eq
        exact eq hm
      intro x hx y hy
      apply LinearMap.ext
      intro u
      rw [hL k l x hx y u,hy,Complex.ofReal_zero,zero_smul]
      rfl
    exact h0 k l m h
  have hn (k l m) (hm : (L k l).val m ≠ 0) : m ∈ tsupport r :=
    subset_tsupport _ (fun h => hm (hz k l m h))
  choose P hp hv using fun k l => row_pack p (L k l) b g k l χ (row l)
    (isClosed_tsupport r).isCompact hsub (hn k l)

  let Q := Pack.sum fun k => Pack.sum (P k)
  have zero (m) (hm : r m = 0) (u) : Q.read m u = 0 := by
    unfold Q
    simp only [Pack.sum_read]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
      hp k l m (hz k l m hm) u
  refine ⟨Q,?_⟩
  intro m
  by_cases hm : d.Z.base m ∈ tsupport p.f
  case neg =>
    intro u
    have eq := image_eq_zero_of_notMem_tsupport hm
    rw [zero m (by simp [r,eq]),eq,Complex.ofReal_zero,zero_smul]
  have hin (x : d.X) (hx : x ∈ tsupport p.f) (y : d.F)
      (u : Query d (d.Z.enter p.a (x,y))) :
      Q.read (d.Z.enter p.a (x,y)) u = (p.f x : ℂ) •
        liftCut C.atlas i χ (C.base y) • target b.F b.w _ u := by
    by_cases hy : C.base y ∈ (C.atlas.chart i).source
    case neg =>
      have ho : d.Z.enter p.a (x,y) ∉ tsupport r :=
        fun h => hy (in_region p (p.sub x hx).1 (hsub h))
      rw [zero _ (image_eq_zero_of_notMem_tsupport ho),liftCut,indicator_of_notMem hy,
        zero_smul,smul_zero]
    let z := d.Z.enter p.a (x,y)
    let E := d.W.frame (D.center p.b) (C.center i) (q p x) y
    have eq : Q.read z u =
        (r z : ℂ) • E.symm (χ (coordY C i y) • E (target b.F b.w z u)) := by
      unfold Q
      rw [← matrix_sum]
      simp only [Pack.sum_read,map_sum,Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      exact (hv k l x hx y hy u).trans (hL k l x (p.sub x hx).1 y _)
    rw [eq,map_smul,E.symm_apply_apply,liftCut,indicator_of_mem hy]
    by_cases hu : coordY C i y ∈ tsupport χ
    · have heq : r z = p.f x := by
        unfold r z
        rw [he _ (hk x hx y hy hu),one_mul,LiftBundleGeometry.Results.enter_base _ _ _ (p.sub x hx).1]
      rw [heq]
    have hn' := image_eq_zero_of_notMem_tsupport hu
    change _ • (χ (coordY C i y) • _) = _ • (χ (coordY C i y) • _)
    rw [hn',zero_smul,smul_zero,smul_zero]
  have h := hin _ hm (d.Z.read p.a m)
  rw [show d.Z.enter p.a (d.Z.base m,d.Z.read p.a m) = m from
    LiftBundleGeometry.Results.enter_leave _ _ _ (p.sub _ hm).1] at h
  exact h

lemma total_pack (g : ProductFrames d) (diag : LiftApproximation.Spec.diagonalEntry)
    (sep : LiftApproximation.Spec.separateEntries) (rect : LiftApproximation.Spec.smoothRectangle) :
    ∃ P : Pack d rapid, ∀ m u, P.read m u = target b.F b.w m u := by
  obtain ⟨D,_⟩ := d.pa
  obtain ⟨n,p,hp⟩ := passive (d := d) D
  obtain ⟨C,J,hJ⟩ := finite_rows d.hF sep diag rect b.op
  choose P hP using fun a j => patch_pack (p a) b g (J.cut j) (hJ j)
  refine ⟨Pack.sum (fun a => Pack.sum (P a)),?_⟩
  intro m u
  have he (a) : (Pack.sum (P a)).read m u =
      ((p a).f (d.Z.base m) : ℂ) • target b.F b.w m u := by
    rw [Pack.sum_read]
    simp only [fun j => hP a j m u,← Finset.smul_sum,← Finset.sum_smul]
    rw [show ∑ j, liftCut C.atlas (J.idx j) (J.cut j)
      (C.base (d.Z.read (p a).a m)) = 1 from J.unity _,one_smul]
  rw [Pack.sum_read]
  simp only [he,← Finset.sum_smul,← Complex.ofReal_sum,hp,Complex.ofReal_one,one_smul]

lemma build (g : ProductFrames d) (slices : LiftApproximation.Spec.slices)
    (diag : LiftApproximation.Spec.diagonalEntry) (sep : LiftApproximation.Spec.separateEntries)
    (rect : LiftApproximation.Spec.smoothRectangle) (pa : LiftApproximation.Spec.partialActions) :
    ∃ W : Action d.D.total d.W.total, LocalExpansion W b.w rapid ∧
      ∀ s q, VerticalFormula d b.B s (W s) q := by
  obtain ⟨P,hP⟩ := total_pack b g diag sep rect
  have hs : b.w = ∑ i, (P.t i).change.sym (P.t i).limit := by
    funext m ξ
    apply LinearMap.ext
    intro v
    simp only [Finset.sum_apply,LinearMap.sum_apply]
    exact (hP m (.inr (ξ,v))).symm
  obtain ⟨W,hw,he⟩ := assemble_values slices pa P.t b.F b.w rapid P.smooth
    (fun s m => (hP m (.inl s)).symm) hs
  refine ⟨W,he,?_⟩
  intro s q a k
  obtain ⟨v,hv,he'⟩ := b.act s q a k
  exact ⟨v,hv,fun y => by rw [hw]; exact he' y⟩

end IndexGeometry.GEO12.LiftLocalization.Results.Vertical

namespace IndexGeometry.GEO12.LiftLocalization.Results
open Psi LiftApproximation LiftBundleGeometry

theorem verticalExpansion : LiftLocalization.Spec.verticalExpansion := by
  intro _ slices diag sep rect pa d g
  constructor
  · choose F hF using vertical_output d d.B d.equiv
    obtain ⟨w,hw⟩ := vertical_symbol d (Equivariance.covariance d)
    let b : Vertical.Data d False := ⟨d.B,d.β,F,w,Or.inl ⟨d.pb,id⟩,hF,hw⟩
    obtain ⟨W,hW,h⟩ := Vertical.build b g slices diag sep rect pa
    exact ⟨W,w,h,hw,hW⟩
  intro B hb eq
  choose F hF using vertical_output d B eq
  have hz : ∀ q y a k (ξ : Cotangent d.M (d.Z.pair q y)) v,
      d.W.rows a q y ((0 : Symbol d.D.total d.W.total) _ ξ v) k =
        zeroAxis (0 : Symbol d.V d.V') y (VerticalCov d.Z q y ξ)
          (d.D.rows a q y v k) := by
    intro q y a k ξ v
    simp [zeroAxis]
  let b : Vertical.Data d True := ⟨B,0,F,0,Or.inr ⟨hb,rfl⟩,hF,hz⟩
  exact Vertical.build b g slices diag sep rect pa

end IndexGeometry.GEO12.LiftLocalization.Results

