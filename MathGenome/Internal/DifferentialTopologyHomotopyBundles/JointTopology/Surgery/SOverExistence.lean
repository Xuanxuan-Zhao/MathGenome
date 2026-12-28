import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SOverExistence
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLocalTargetFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_19
import Batteries.Tactic.OpenPrivate

namespace JointTopology.OverFlow
open Whitney Control AmbientTubes ControlOver TargetFlow SmoothManifolds ModelData
  FiniteRegularityData MaximalFlowData Set Filter
open scoped Topology
open private TargetFlow.makeField TargetFlow.class_inj from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11
universe u v w z a b c d
variable {n m r : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}

/-- The readout of velocities also determines which germs solve the equation.
Compare the two presentations along a maximal solution at time zero. -/
theorem writeVelocity {A : Stratum S} {Q : Presentation A}
    {Z : VectorFieldData.SmoothField Q.bundle} {ξ : ∀ x, Tangent A.smooth x}
    (h : Control.SmoothField A.smooth ξ) (rep : Represents Q Z ξ)
    (γ : ℝ → A.carrier) (s : ℝ) (hc : ContinuousAt γ s)
    (e) (he : e ∈ A.smooth.smoothStructure.val) (hx : γ s ∈ e.source)
    (v) (eq : tangentClass _ (γ s) e he hx v = ξ (γ s))
    (sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (e (γ t)).val) s)
    (der : HasDerivAt (fun t => (e (γ t)).val) v s) : Velocity Q Z γ s := by
  obtain ⟨Z',_,write⟩ := TargetFlow.makeField Q ξ h
  obtain ⟨F,hF⟩ := Flow.flow.1 _ _ Z
  have same (x : A.carrier) : Z.val x = Z'.val x := by
    have hz := (hF x).1
    have vel : Velocity Q Z (F.curve x) 0 :=
      ⟨(hF x).2.2.1.1.continuousAt ((F.interval x).isOpen.mem_nhds hz),
        (hF x).2.2.1.2 0 hz⟩
    obtain ⟨d,hd,hy⟩ := A.smooth.smoothStructure.property.1.1 (F.curve x 0)
    obtain ⟨w,ew,sw,dw⟩ := rep _ _ vel d hd hy
    have vel' := write _ _ vel.1 d hd hy w ew sw dw
    obtain ⟨c,ac,hy'⟩ := Q.atlas.smoothStructure.property.1.1 (F.curve x 0)
    have eq' := (Q.bundle.fiberCoordinates.equiv c ac _ hy').injective
      ((vel.2 c ac hy').2.unique (vel'.2 c ac hy').2)
    rwa [(hF x).2.1] at eq'
  have out := write γ s hc e he hx v eq sm der
  refine ⟨hc,fun d hd hy => ?_⟩
  rw [same]
  exact out.2 d hd hy

variable {D : Stratification S X ι} {E : Stratification R Y κ}
  {U : FullSystem.{u,w,a,b} D} {T : FullSystem.{v,z,c,d} E}
  {g : X → Y} {G : Along D E g} {ξ' : Fields D} {ξ : Fields E}
  {Q : ∀ i, Presentation (D.piece i)} {Z : ∀ i, VectorFieldData.SmoothField (Q i).bundle}
  {H : ∀ j, Presentation (E.piece j)} {W : ∀ j, VectorFieldData.SmoothField (H j).bundle}
  {i : ι} {F : CurveFamily (D.piece i).carrier}

theorem imageVelocity (ctrl : ControlledOver D E U T G ξ' ξ)
    (src : ∀ i, Represents (Q i) (Z i) (ξ' i))
    (tgt : ∀ j, Represents (H j) (W j) (ξ j))
    (γ : ℝ → (D.piece i).carrier) (s) (vel : Velocity (Q i) (Z i) γ s) :
    Velocity (H (G.star i)) (W (G.star i)) (G.restr i ∘ γ) s := by
  obtain ⟨e,he,hx⟩ := (D.piece i).smooth.smoothStructure.property.1.1 (γ s)
  obtain ⟨d,hd,hy⟩ := (E.piece (G.star i)).smooth.smoothStructure.property.1.1 (G.restr i (γ s))
  obtain ⟨v,hv,rel⟩ := ctrl.2.2.1 i (γ s) e he d hd hx hy
  obtain ⟨w,hw,sm,der⟩ := src i γ s vel e he hx
  have ew := TargetFlow.class_inj (D.piece i).smooth _ e he hx (hw.trans hv.symm)
  subst w
  obtain ⟨hc,hchart⟩ := G.smooth i (γ s)
  obtain ⟨V,ho,hm,B,hB,near⟩ := hchart e he d hd hx hy
  have cb := hB.contDiffAt (ho.mem_nhds hm)
  have db := (cb.differentiableAt (by simp)).hasFDerivAt
  have ej : chartDerivative e d (G.restr i) (γ s) = fderiv ℝ B (e (γ s)).val :=
    FiniteRegularity.coordinateDerivative_eq e _ _ hx _ ⟨B,db,near⟩
  rw [ej] at rel
  exact writeVelocity (ctrl.1.1 _) (tgt _) _ s (hc.comp vel.1) d hd hy _ rel
    ((cb.comp s sm).congr_of_eventuallyEq (near.comp_tendsto vel.1).symm)
    ((db.comp_hasDerivAt s der).congr_of_eventuallyEq (near.comp_tendsto vel.1).symm)

open NoEscape in
theorem tubeVelocity (ctrl : ControlledOver D E U T G ξ' ξ)
    (src : ∀ i, Represents (Q i) (Z i) (ξ' i)) (j : ι) (low : Lower D j) :
    ∃ V : Set M, IsOpen V ∧ (D.piece j).carrier ⊆ V ∧
      V ⊆ (allTubes D U j).tube.domain ∧
      ∀ i, Incident X (D.piece j) (D.piece i) →
      ∀ (γ : ℝ → (D.piece i).carrier) s, (γ s).val ∈ V → Velocity (Q i) (Z i) γ s →
        (G.star j = G.star i →
          HasDerivAt (rad (allTubes D U j).tube ∘ Subtype.val ∘ γ) 0 s) ∧
        ∀ p, Velocity (Q j) (Z j) (proj (allTubes D U j).tube p ∘ Subtype.val ∘ γ) s := by
  obtain ⟨V,ho,sub,hV,test⟩ := ctrl.2.2.2 j low
  refine ⟨V,ho,sub,hV,?_⟩
  intro i inc γ s hv vel
  let B := allTubes D U j
  let y := B.tube.pi ⟨(γ s).val,hV hv⟩
  obtain ⟨e,he,hx⟩ := (D.piece i).smooth.smoothStructure.property.1.1 (γ s)
  obtain ⟨d,hd,hy⟩ := (D.piece j).smooth.smoothStructure.property.1.1 y
  obtain ⟨O,op,mem,A,sA,near,L,dA,v,ev,ep,er⟩ := test i inc _ hv e he d hd hx hy
  obtain ⟨w,hw,sm,der⟩ := src i γ s vel e he hx
  have ew := TargetFlow.class_inj (D.piece i).smooth _ e he hx (hw.trans ev.symm)
  subst w
  have agree := vel.1.tendsto.eventually near
  let α := fun t => A (e (γ t)).val
  constructor
  · intro same
    rw [← er same]
    apply (dA.snd.comp_hasDerivAt s der).congr_of_eventuallyEq
    filter_upwards [agree] with t ht
    obtain ⟨ht,_,et⟩ := ht
    simp only [Function.comp_apply,rad,dite_eq_left ht,et]
  intro p
  let δ := proj B.tube p ∘ Subtype.val ∘ γ
  have hc : ContinuousAt δ s :=
    ((NoEscape.coords B.tube p).1.continuousAt (B.tube.open_domain.mem_nhds (hV hv))).tendsto.comp
      ((continuous_subtype_val.tendsto (γ s)).comp vel.1.tendsto)
  have ey : δ s = y := by simp only [δ,y,B,Function.comp_apply,proj,dite_eq_left (hV hv)]
  have transfer : ∀ q (hq : q ∈ d.source), q = y →
      tangentClass _ q d hd hq (L v).1 = ξ' j q := by
    rintro _ _ rfl
    exact ep
  have eq : (fun t => (d (δ t)).val) =ᶠ[𝓝 s] fun t => (α t).1 := by
    filter_upwards [agree] with t ht
    obtain ⟨ht,_,et⟩ := ht
    simp only [δ,α,Function.comp_apply,proj,B,dite_eq_left ht,et]
  have ca : ContDiffAt ℝ (⊤ : ℕ∞) α s := (sA.contDiffAt (op.mem_nhds mem)).comp s sm
  exact writeVelocity (ctrl.2.1 j) (src j) δ s hc d hd (ey.symm ▸ hy) _
    (transfer _ _ ey) (ca.fst.congr_of_eventuallyEq eq)
    ((dA.fst.comp_hasDerivAt s der).congr_of_eventuallyEq eq)

/-- Extension at a finite accumulation time whose limit has the correct image stratum. -/
theorem extendAt (ctrl : ControlledOver D E U T G ξ' ξ)
    (src : ∀ i, Represents (Q i) (Z i) (ξ' i))
    (hf : IsMaximalFamily (Z i) F) (x) (τ : ℝ) (s : ℕ → ℝ)
    (hi : ∀ l, s l ∈ (F.interval x).carrier) (hs : Tendsto s atTop (𝓝 τ)) (a : X)
    (lim : Tendsto (fun l => inclusion D i (F.curve x (s l))) atTop (𝓝 a))
    (image : (g a).val ∈ (E.piece (G.star i)).carrier) :
    τ ∈ (F.interval x).carrier := by
  let := S.topologicalManifold.secondCountable
  have lm : Tendsto (fun l => (F.curve x (s l)).val) atTop (𝓝 a.val) :=
    (continuous_subtype_val.tendsto a).comp lim
  by_cases ha : a.val ∈ (D.piece i).carrier
  · let p : (D.piece i).carrier := ⟨a.val,ha⟩
    have pair : Tendsto (fun l => (τ - s l,F.curve x (s l))) atTop (𝓝 (0,p)) := by
      have dt := (tendsto_const_nhds (x := τ)).sub hs
      rw [sub_self] at dt
      exact dt.prodMk_nhds (tendsto_subtype_rng.mpr lm)
    have op := (Flow.flow.2.1 _ _ _ F hf).1
    obtain ⟨l,hl⟩ := (pair.eventually (op.eventually_mem (show (0,p) ∈ flowDomain F from
      (hf p).1))).exists
    change τ - s l ∈ (F.interval (F.curve x (s l))).carrier at hl
    rw [(Flow.flow.2.2.1 _ _ _ F hf x _ (hi l)).1, mem_ofPred_eq, add_sub_cancel] at hl
    exact hl
  obtain ⟨j,hj⟩ := mem_iUnion.mp (D.cover.ge a.property)
  let p : (D.piece j).carrier := ⟨a.val,hj⟩
  have same : G.star j = G.star i := by
    by_contra h
    apply disjoint_left.mp (E.disjoint h) (G.restr j p).property
    rw [G.agrees]
    exact image
  have inc : Incident X (D.piece j) (D.piece i) := by
    refine ⟨fun e => ha (e ▸ hj),a.val,hj,a.property,?_⟩
    exact mem_closure_iff_seq_limit.mpr ⟨_,fun l => (F.curve x (s l)).property,lm⟩
  obtain ⟨V,op,sub,_,tube⟩ := tubeVelocity ctrl src j ⟨i,inc⟩
  have ct : NoEscape.Controlled (allTubes D U j).tube (Z j) V (F.interval x).carrier
      (Subtype.val ∘ F.curve x) p := by
    refine ⟨continuous_subtype_val.comp_continuousOn (hf x).2.2.1.1,?_⟩
    intro t ht hv _
    obtain ⟨rad,proj⟩ := tube i inc _ t hv (velocity hf x t ht)
    exact ⟨rad same,(proj p).2⟩
  have avoid : ∀ t ∈ (F.interval x).carrier,
      (F.curve x t).val ∉ range (Subtype.val : (D.piece j).carrier → M) := by
    rintro t _ ⟨q,eq⟩
    exact ((D.frontier j i inc).1 q.property).2 (eq.symm ▸ (F.curve x t).property)
  exact (NoEscape.noLimit _ _ _ _ _ p op (by rintro _ ⟨q,rfl⟩; exact sub q.property)
    (F.interval x).isOpen (F.interval x).ordConnected ct avoid τ s hi hs lm).elim

/-- Properness lifts compact convergent sequences. The target lifespan
is connected, so relative closedness and openness give equality. -/
theorem sameInterval (cg : Continuous g)
    (proper : ∀ K : Set Y, IsCompact K → IsCompact (g ⁻¹' K))
    (ctrl : ControlledOver D E U T G ξ' ξ)
    (src : ∀ i, Represents (Q i) (Z i) (ξ' i))
    (tgt : ∀ j, Represents (H j) (W j) (ξ j))
    (hf : IsMaximalFamily (Z i) F) (x)
    {L : CurveFamily (E.piece (G.star i)).carrier} (hl : IsMaximalFamily (W (G.star i)) L) :
    (F.interval x).carrier = (L.interval (G.restr i x)).carrier ∧
      EqOn (L.curve (G.restr i x)) (G.restr i ∘ F.curve x) (F.interval x).carrier := by
  let := S.topologicalManifold.secondCountable
  let := R.topologicalManifold.hausdorff
  let y := G.restr i x
  have sol : IntegralCurveData.IsIntegralCurveOn (W (G.star i)) (F.interval x).carrier
      (G.restr i ∘ F.curve x) := by
    have vel := fun t ht => imageVelocity ctrl src tgt _ t (velocity hf x t ht)
    exact ⟨fun t ht => (vel t ht).1.continuousWithinAt,fun t ht => (vel t ht).2⟩
  obtain ⟨sub,eq⟩ := (hl y).2.2.2 (F.interval x) _ (hf x).1
    (congrArg (G.restr i) (hf x).2.1) sol
  refine ⟨Subset.antisymm sub ?_,eq⟩
  apply (L.interval y).ordConnected.isPreconnected.subset_of_closure_inter_subset
    (F.interval x).isOpen ⟨0,(hl y).1,(hf x).1⟩
  rintro τ ⟨cl,hτ⟩
  obtain ⟨s,hs,ls⟩ := mem_closure_iff_seq_limit.mp cl
  let orbit := fun l => inclusion D i (F.curve x (s l))
  have ci : Continuous (inclusion E (G.star i)) := continuous_subtype_val.subtype_mk _
  have lim : Tendsto (g ∘ orbit) atTop (𝓝 (inclusion E (G.star i) (L.curve y τ))) := by
    have ct := (hl y).2.2.1.1.continuousAt ((L.interval y).isOpen.mem_nhds hτ)
    refine ((ci.tendsto _).comp (ct.tendsto.comp ls)).congr' (Eventually.of_forall ?_)
    intro l
    change inclusion E _ (L.curve y (s l)) = g (orbit l)
    rw [eq (hs l)]
    exact Subtype.ext (G.agrees i _)
  have mem (l : ℕ) : orbit l ∈ g ⁻¹' insert (inclusion E (G.star i) (L.curve y τ))
      (range (g ∘ orbit)) := Or.inr ⟨l,rfl⟩
  obtain ⟨a,_,φ,hφ,la⟩ := (proper _ lim.isCompact_insert_range).tendsto_subseq mem
  refine extendAt ctrl src hf x τ (s ∘ φ) (fun l => hs (φ l)) (ls.comp hφ.tendsto_atTop) a la ?_
  rw [tendsto_nhds_unique ((cg.tendsto a).comp la) (lim.comp hφ.tendsto_atTop)]
  exact (L.curve y τ).property

theorem existence : OverFlow.existenceType.{u,v,w,z,a,b,c,d} := by
  intro n m r k l M N _ _ S R X Y ι κ D E U T g G ξ' ξ P f b₀ H W Φ cg proper ctrl tgt
    target base Q
  choose Z src _write using fun i => TargetFlow.makeField (Q i) (ξ' i) (ctrl.2.1 i)
  refine ⟨Z,src,?_⟩
  intro i
  obtain ⟨L,hl,glue⟩ := target (G.star i)
  obtain ⟨F,hf⟩ := Flow.flow.1 _ _ (Z i)
  obtain ⟨op,sm⟩ := Flow.flow.2.1 _ _ _ F hf
  refine ⟨F,hf,op,sm,?_⟩
  intro x
  obtain ⟨dom,eq⟩ := sameInterval cg proper ctrl src tgt hf x hl
  have inc (p) : inclusion E (G.star i) (G.restr i p) = g (inclusion D i p) :=
    Subtype.ext (G.agrees i p)
  refine ⟨(hf x).2.1,?_⟩
  intro s
  obtain ⟨allowed,agree⟩ := glue (G.restr i x) s
  rw [inc] at allowed agree
  have iffTime := (Set.ext_iff.mp dom s).trans allowed
  refine ⟨iffTime,?_⟩
  intro hs
  have comm : g (inclusion D i (F.curve x s)) = Φ (s,g (inclusion D i x)) := by
    rw [agree ((Set.ext_iff.mp dom s).mp hs),eq hs]
    exact (inc _).symm
  obtain ⟨shift,law⟩ := Flow.flow.2.2.1 _ _ _ F hf x s hs
  have hz : s + -s ∈ (F.interval x).carrier := by simpa using (hf x).1
  refine ⟨comm,by rw [comm]; exact base _ _ (iffTime.mp hs),?_,?_,?_⟩
  · exact (Set.ext_iff.mp shift (-s)).mpr hz
  · rw [law _ hz,add_neg_cancel,(hf x).2.1]
  · exact fun t => ⟨Set.ext_iff.mp shift t,law t⟩

end JointTopology.OverFlow
