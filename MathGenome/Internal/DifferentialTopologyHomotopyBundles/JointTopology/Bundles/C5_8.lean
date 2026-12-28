import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGauge
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PrincipalDifferential
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BParallel

namespace JointTopology.Bundles.Gauge
open SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
open Specs.Geo0702.Holonomy.PrincipalDifferential
open GaugeData FormData ConnectionCharts BParallel
open private same_fiber from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
open private smooth_divide_along divide act_divide from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
noncomputable section
universe u
set_option maxHeartbeats 600000
variable {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
  [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  {B : SmoothPrincipalBundle S L H P}

private theorem cancelAct {p : P} {g h : G}
    (e : B.action.act p g = B.action.act p h) : g = h :=
  (same_fiber B.toPrincipalBundle p _ (B.proj_act p h).symm).unique e rfl

private def coeff (f : gaugeGroup B) (p : P) :=
  divide B.toPrincipalBundle ⟨(p, f.val p), (f.property.2.2.1 p).symm⟩

private theorem coeffSm (f : gaugeGroup B) : IsSmooth B.totalManifold L (coeff f) :=
  smooth_divide_along B id f.val
    (manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1)
    f.property.1 (fun p => (f.property.2.2.1 p).symm)

private theorem actCoeff (f : gaugeGroup B) (p : P) :
    B.action.act p (coeff f p) = f.val p :=
  act_divide B.toPrincipalBundle ⟨(p, f.val p), (f.property.2.2.1 p).symm⟩

private theorem conjugate (f : gaugeGroup B) (p : P) (g : G) :
    coeff f (B.action.act p g) = g⁻¹ * coeff f p * g := by
  apply cancelAct (B := B) (p := B.action.act p g)
  rw [actCoeff, f.property.2.2.2, ← actCoeff f p, B.action.act_mul, B.action.act_mul]
  simp [← mul_assoc]

private def sectionFn (f : gaugeGroup B) (x : M) :=
  adMk B (frame B x) (coeff f (frame B x).val)

private theorem sectionEq (f : gaugeGroup B) (x : M) (p : Mark B x) :
    sectionFn f x = adMk B p (coeff f p.val) := by
  let q := frame B x
  obtain ⟨g,hg,_⟩ := same_fiber B.toPrincipalBundle q.val p.val
    (q.property.trans p.property.symm)
  refine Subtype.ext (Quotient.sound ⟨g,hg.symm,?_⟩)
  change coeff f p.val = conjugation G g⁻¹ (coeff f q.val)
  rw [← hg, conjugate]
  simp [conjugation]

private def rep (s : SmoothAdSection B) (p : P) :=
  (frameEquiv B (x := B.proj p) ⟨p,rfl⟩).symm (s.val (B.proj p))

private theorem repEq (s : SmoothAdSection B) (x : M) (p : Mark B x) :
    adMk B p (rep s p.val) = s.val x := by
  rcases p with ⟨p,rfl⟩
  exact (frameEquiv B (x := B.proj p) ⟨p,rfl⟩).apply_symm_apply _

private theorem repConj (s : SmoothAdSection B) (p : P) (g : G) :
    rep s (B.action.act p g) = g⁻¹ * rep s p * g := by
  let q : Mark B (B.proj p) := ⟨_,B.proj_act p g⟩
  apply (frameEquiv B q).injective
  change adMk B q (rep s q.val) = adMk B q _
  rw [repEq, ← repEq s _ ⟨p,rfl⟩]
  refine Subtype.ext (Quotient.sound ⟨g,rfl,?_⟩)
  change g⁻¹ * rep s p * g = conjugation G g⁻¹ (rep s p)
  simp [conjugation]

private def toSection (f : gaugeGroup B) : SmoothAdSection B := by
  refine ⟨sectionFn f, ?_⟩
  have h : (fun p => (frameEquiv B (x := B.proj p) ⟨p,rfl⟩).symm
      (sectionFn f (B.proj p))) = coeff f := by
    funext p
    exact (frameEquiv B (x := B.proj p) ⟨p,rfl⟩).symm_apply_eq.mpr
      (sectionEq f _ ⟨p,rfl⟩)
  rw [h]
  exact coeffSm f

private def fromSection (s : SmoothAdSection B) : gaugeGroup B := by
  have hi : IsSmooth B.totalManifold B.totalManifold id :=
    manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1
  have hs : IsSmooth B.totalManifold L (rep s) := s.property
  refine ⟨⟨fun p => B.action.act p (rep s p), fun p => B.action.act p (rep s p)⁻¹,
    ?_, ?_⟩, smoothChangeOfSection B id hi _ hs,
    smoothChangeOfSection B id hi _ (smooth_comp hs H.inversion_smooth),
    fun p => B.proj_act _ _, ?_⟩
  · intro p
    simp [repConj, B.action.act_mul, B.action.act_one]
  · intro p
    simp [repConj, B.action.act_mul, B.action.act_one]
  · intro p g
    change B.action.act (B.action.act p g) (rep s _) = B.action.act (B.action.act p _) g
    rw [repConj, B.action.act_mul, B.action.act_mul]
    simp [← mul_assoc]

private def correspondence (B : SmoothPrincipalBundle S L H P) :
    gaugeGroup B ≃ SmoothAdSection B where
  toFun := toSection
  invFun := fromSection
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro p
    change B.action.act p (rep (toSection f) p) = f.val p
    rw [← actCoeff f p]
    exact congrArg (B.action.act p) ((frameEquiv B (x := B.proj p) ⟨p,rfl⟩).symm_apply_eq.mpr
      (sectionEq f _ ⟨p,rfl⟩))
  right_inv s := by
    apply Subtype.ext
    funext x
    let p := frame B x
    have h : coeff (fromSection s) p.val = rep s p.val :=
      cancelAct (B := B) (actCoeff (fromSection s) p.val)
    exact (sectionEq (fromSection s) x p).trans
      ((congrArg (adMk B p) h).trans (repEq s x p))

private theorem product (f g : gaugeGroup B) (x : M) :
    (toSection (f*g)).val x = (toSection f).val x * (toSection g).val x := by
  let p := frame B x
  have eq : coeff (f*g) p.val = coeff f p.val * coeff g p.val := by
    apply cancelAct (B := B) (p := p.val)
    rw [actCoeff, ← B.action.act_mul, actCoeff]
    exact (congrArg f.val (actCoeff g p.val).symm).trans (f.property.2.2.2 _ _)
  exact (congrArg (adMk B p) eq).trans (BGauge.adMk_mul B p _ _).symm

open scoped Manifold ContDiff Topology
open Set GeoEleven

private theorem segments {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (x : M) :
    ∀ᶠ y in 𝓝 x, ∃ f : Time.{u} → M,
      ContMDiff 𝓘(ℝ,Time.{u}) 𝓘(ℝ,E) ∞ f ∧ f ⟨0⟩ = x ∧ f ⟨1⟩ = y := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hx))
  filter_upwards [c.open_source.mem_nhds hx, (c.continuousAt hx).preimage_mem_nhds
    (Metric.ball_mem_nhds (c x) hr)] with y hy hd
  let g := fun t : Time.{u} => Real.smoothTransition t.down • (c y - c x) + c x
  have hg : ContDiff ℝ ∞ g :=
    ((Real.smoothTransition.contDiff.comp
      (ContinuousLinearEquiv.ulift : Time.{u} ≃L[ℝ] ℝ).contDiff).smul
        contDiff_const).add contDiff_const
  refine ⟨c.symm ∘ g, (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := x)).comp_contMDiff
    hg.contMDiff ?_, by simp [g,c.left_inv hx,Real.smoothTransition.zero],
    by simp [g,c.left_inv hy,Real.smoothTransition.one]⟩
  intro t
  apply sub
  change dist (c y) (c x) < r at hd
  rw [dist_eq_norm] at hd
  rw [Metric.mem_ball,dist_eq_norm]
  unfold g
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)) hd

private def Step (D : Line.{u}) (S : Manifold n .euclidean M) (x y : M) :=
  ∃ f : Time.{u} → M, IsSmooth D.T S f ∧ f ⟨0⟩ = x ∧ f ⟨1⟩ = y

private theorem reachable (D : Line.{u}) (S : Manifold n .euclidean M)
    [ConnectedSpace M] (x y : M) : Relation.ReflTransGen (Step D S) x y := by
  have near (z : M) : ∀ᶠ w in 𝓝 z, Step D S z w ∧ Step D S w z := by
    let a := ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean n)
    obtain ⟨_,_,ha⟩ := GenomeAtlas.fromGenome a S
    filter_upwards [segments (E := ModelData.Euclidean n) z] with w hw
    obtain ⟨f,hf,e,k⟩ := hw
    have hs := (GenomeAtlas.smoothMaps D.matchAtlas ha f).1.mp hf
    let r := fun t : Time.{u} => (⟨1⟩ : Time.{u}) - t
    have hr : IsSmooth D.T D.T r :=
      (GenomeAtlas.smoothMaps D.matchAtlas D.matchAtlas _).1.mp
        ((contDiff_const.sub contDiff_id).contMDiff)
    refine ⟨⟨_,hs,e,k⟩,⟨_,smooth_comp hr hs,?_,?_⟩⟩
    · change f ⟨1 - 0⟩ = w
      simpa using k
    · change f ⟨1 - 1⟩ = z
      simpa using e
  let U := {z | Relation.ReflTransGen (Step D S) x z}
  have cl : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      filter_upwards [near z] with w hw
      exact fun h => hz (Relation.ReflTransGen.tail h hw.2)
    · apply isOpen_iff_mem_nhds.mpr
      intro z hz
      filter_upwards [near z] with w hw
      exact Relation.ReflTransGen.tail hz hw.1
  change y ∈ U
  rw [cl.eq_univ ⟨x,.refl⟩]
  trivial

open private test_eq test_comp test_id from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts

private def action (conn : Connection B) (f : gaugeGroup B) : Connection B :=
  (ConnectionCharts.pull B B f.val f.property.1 f.property.2.2.2 conn).choose

private theorem actionForm (conn : Connection B) (f : gaugeGroup B) :
    (action conn f).form = vectorPullback f.val f.property.1 conn.form :=
  (ConnectionCharts.pull B B f.val f.property.1 f.property.2.2.2 conn).choose_spec

private theorem connExt {conn η : Connection B} (h : conn.form = η.form) : conn = η := by
  cases conn
  cases η
  cases h
  rfl

private theorem unitLaw (conn : Connection B) : action conn 1 = conn := by
  apply connExt
  rw [actionForm]
  apply ev_ext (L := L)
  intro p v
  exact (ev_pull (L := L) (1 : gaugeGroup B).property.1 conn.form p v).trans
    (test_id (ev (L := L) conn.form) p v)

private theorem mulLaw (conn : Connection B) (f g : gaugeGroup B) :
    action conn (f*g) = action (action conn f) g := by
  apply connExt
  rw [actionForm,actionForm,actionForm]
  apply ev_ext (L := L)
  intro p v
  refine (ev_pull (L := L) (f*g).property.1 conn.form p v).trans ?_
  refine Eq.trans ?_ (ev_pull (L := L) g.property.1
    (vectorPullback f.val f.property.1 conn.form) p v).symm
  refine Eq.trans ?_ (ev_pull (L := L) f.property.1 conn.form _ _).symm
  exact test_comp (ev (L := L) conn.form) f.property.1 g.property.1 p v

private theorem localLaw (conn : Connection B) (f : gaugeGroup B)
    {U : Set M} {ho : IsOpen U} (s : LocalSection B U ho) (x : U)
    (v : TangentData.TangentSpace (openManifold S U ho) x) :
    ev (localForm B (action conn f) s) x v =
      principalAdjoint H (coeff f (s.toFun x))⁻¹ (ev (localForm B conn s) x v) +
      theta H (coeff f (s.toFun x)) (differential _ L _
        (smooth_comp s.smooth (coeffSm f)) x v) := by
  let ha := smooth_comp s.smooth (coeffSm f)
  unfold localForm
  rw [actionForm]
  refine (ev_pull (L := L) s.smooth (vectorPullback f.val f.property.1 conn.form) x v).trans ?_
  refine (ev_pull (L := L) f.property.1 conn.form _ _).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => principalAdjoint H (coeff f (s.toFun x))⁻¹ z +
    theta H (coeff f (s.toFun x)) (differential _ L _ ha x v))
    (ev_pull (L := L) s.smooth conn.form x v)).symm
  let A := ev (L := L) conn.form
  refine (test_comp A f.property.1 s.smooth x v).symm.trans ?_
  refine (test_eq A (smooth_comp s.smooth f.property.1)
    (smoothChangeOfSection B _ s.smooth _ ha) (fun y => (actCoeff f _).symm) x v).trans ?_
  have h := chart B 1 conn.form (conn_laws conn) _ _ s.smooth _ ha x v
  rw [one_smul] at h
  exact h

private theorem preserve {conn : Connection B} {f : gaugeGroup B} (e : action conn f = conn)
    {D : Line.{u}} {x : ℝ → M} {y : ℝ → P} {a b : ℝ} (h : Lift D B conn x y a b) :
    Lift D B conn x (f.val ∘ y) a b := by
  refine ⟨h.1.restrict ?_ le_rfl h.1.le le_rfl, fun t ht =>
    (f.property.2.2.1 _).trans (h.2 ht)⟩
  rintro r s _ _ ⟨k,hk,ek,hz⟩ l j _ _ rl js _
  refine ⟨_,smooth_comp hk f.property.1,fun t ht =>
    congrArg f.val (ek (Icc_subset_Icc rl js ht)),?_⟩
  intro t ht v
  refine (test_comp (ev (L := L) conn.form) f.property.1 hk ⟨t⟩ v).trans ?_
  refine (ev_pull (L := L) f.property.1 conn.form _ _).symm.trans ?_
  have eq := (actionForm conn f).symm.trans (congrArg PrincipalConnection.form e)
  refine (congrArg (fun A => ev (L := L) (S := B.totalManifold) A (k ⟨t⟩)
    (differential D.T B.totalManifold k hk ⟨t⟩ v)) eq).trans ?_
  exact hz t (Ioo_subset_Ioo rl js ht) v

private theorem free [ConnectedSpace M] {x : M} (p : Mark B x)
    (conn : Connection B) (f : basedGauge B p) (e : action conn f.val = conn) : f = 1 := by
  obtain ⟨D⟩ := line.{u}
  have fixed (z : M) : ∃ q, B.proj q = z ∧ f.val.val q = q := by
    have h := reachable D S x z
    induction h with
    | refl => exact ⟨p.val,p.property,f.property⟩
    | @tail i j _ step ih =>
      obtain ⟨q,hq,fq⟩ := ih
      obtain ⟨k,hk,k0,k1⟩ := step
      have path : PathOn D S (fun t => k ⟨t⟩) 0 1 :=
        .single zero_lt_one ⟨k,hk,fun _ _ => rfl⟩
      obtain ⟨y,hy,ey⟩ := existence B conn path q (hq.trans k0.symm)
      have h0 : (f.val.val ∘ y) 0 = y 0 := by simp [ey,fq]
      have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
      exact ⟨y 1,(hy.2 h1).trans k1, BParallel.unique (preserve e hy) hy h0 h1⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro r
  obtain ⟨q,hq,fq⟩ := fixed (B.proj r)
  obtain ⟨g,hg,_⟩ := same_fiber B.toPrincipalBundle q r hq
  change f.val.val r = r
  rw [← hg,f.val.property.2.2.2,fq]

theorem result : resultType.{u} := by
  intro n d M G P _ _ _ _ S L H B
  let c := correspondence B
  let := c.symm.group
  refine ⟨_, c.symm.mulEquiv.symm, action, ?_, actionForm, unitLaw, mulLaw, ?_, ?_⟩
  · intro a b x
    obtain ⟨f,rfl⟩ := c.surjective a
    obtain ⟨g,rfl⟩ := c.surjective b
    change (c (c.symm (c f) * c.symm (c g))).val x = _
    rw [c.symm_apply_apply,c.symm_apply_apply]
    exact product f g x
  · intro f
    refine ⟨coeff f, ⟨coeffSm f,fun p => (actCoeff f p).symm,conjugate f,sectionEq f,
      fun conn _ _ s => ⟨smooth_comp (f := s.toFun) (g := coeff f) s.smooth (coeffSm f),localLaw conn f s⟩⟩,?_⟩
    intro a ha
    funext p
    exact cancelAct (B := B) ((ha.2.1 p).symm.trans (actCoeff f p).symm)
  · intro h x p conn f e
    exact free p conn f e

end
end JointTopology.Bundles.Gauge
