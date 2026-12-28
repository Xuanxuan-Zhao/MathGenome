import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRestrict
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFlowProduct
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary

namespace JointTopology.Control
open Whitney Whitney.BoxFlow SmoothManifolds Set
noncomputable section
universe u v w z t
variable {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
    {P : Type t} [TopologicalSpace P] {S : Manifold n k M} {X : Set M} {ι : Type v}
    {Q : Manifold m l P}
namespace Transport
variable {p : P} {U : Set P} (B : Box Q p U)

def rect : Set (ModelData.Euclidean m) := {y | ∀ j, y j ∈ B.I j}

theorem convex_rect : Convex ℝ (rect B) := by
  intro x hx y hy a b ha hb hab j
  exact (convex_iff_ordConnected.mpr (B.intervals j).2) (hx j) (hy j) ha hb hab

def toRect : U ≃ₜ rect B :=
  (B.c.homeomorphOfImageSubsetSource B.sub rfl).trans
    ((Topology.IsEmbedding.subtypeVal.homeomorphImage (B.c '' U)).trans
      (.setCongr (by rw [Set.image_image]; exact B.rect)))

variable (f : X → P)

def projection (x : OverSet f U) : rect B := toRect B (base x)

omit [TopologicalSpace M] in
theorem projection_apply (x : OverSet f U) (i : Fin m) :
    (projection B f x).val i = coord B (base x) i := rfl

theorem projection_proper (hX : IsClosed X) (hf : Continuous f)
    (hp : RestrictContracts.proper f) : RestrictContracts.proper (projection B f) := by
  intro K hK
  have hr := (SRestrict.base f U hX hf B.opened).2.2.2.2 hp
  have eq : projection B f ⁻¹' K =
      U.restrictPreimage f ⁻¹' ((toRect B).symm '' K) := by
    ext x
    change toRect B (base x) ∈ K ↔ base x ∈ (toRect B).symm '' K
    constructor
    · intro h
      exact ⟨_,h,(toRect B).symm_apply_apply _⟩
    · rintro ⟨y,hy,he⟩
      rw [← he, Homeomorph.apply_symm_apply]
      exact hy
  rw [eq]
  exact hr _ (hK.image (toRect B).symm.continuous)

def direction (j : Fin m) : ModelData.Euclidean m := fun i => if i = j then 1 else 0

omit [TopologicalSpace M] in
theorem admissible (j : Fin m) (x : OverSet f U) (s : ℝ) :
    (projection B f x).val + s • direction j ∈ rect B ↔
      coord B (base x) j + s ∈ B.I j := by
  constructor
  · intro h
    simpa [Pi.add_apply,Pi.smul_apply,direction,projection_apply] using h j
  · intro h i
    by_cases hi : i = j
    · subst i
      simpa [direction,projection_apply] using h
    · simpa [direction,hi] using (projection B f x).property i

variable (D : Stratification S X ι)

abbrev valid (j : Fin m) (s : ℝ) (x : OverSet f U) :=
  (projection B f x).val + s • direction j ∈ rect B

/-- The portion of the assembled-flow conclusions used by the product argument.
Intrinsic smoothness is tested on the original stratum, restricted to the box. -/
structure Motion (j : Fin m) where
  phi : ℝ × OverSet f U → OverSet f U
  cont : ContinuousOn phi {a | valid B f j a.1 a.2}
  move : ∀ s x, valid B f j s x →
    (projection B f (phi (s,x))).val = (projection B f x).val + s • direction j
  cancel : ∀ s x, valid B f j s x → phi (-s,phi (s,x)) = x
  stays : ∀ s x, valid B f j s x → ∀ i, x.val.val ∈ (D.piece i).carrier →
    (phi (s,x)).val.val ∈ (D.piece i).carrier
  smooth : ∀ i, let Z := {a : Times B f j // a.val.1.val.val ∈ (D.piece i).carrier}
    let x : Z → (D.piece i).carrier := fun a => ⟨a.val.val.1.val.val,a.property⟩
    let y : Z → (D.piece i).carrier := fun a => ⟨(phi a.val.val.swap).val.val,
      stays _ _ ((admissible B f j _ _).mpr a.val.property) i a.property⟩
    ∀ z : Z, ∀ c ∈ (D.piece i).smooth.smoothStructure.val,
      ∀ d ∈ (D.piece i).smooth.smoothStructure.val,
      x z ∈ c.source → y z ∈ d.source →
      Germ (fun a : Z => (a.val.val.2,(c (x a)).val)) (fun a => (d (y a)).val) z

theorem flowsOfMotions (h : BaseMap D Q f) (H : ∀ j, Nonempty (Motion B f D j)) :
    Nonempty (Flows B D f) := by
  let F := fun j => (H j).some
  let act := fun j (a : Times B f j) => (F j).phi a.val.swap
  have hv (j) (a : Times B f j) : valid B f j a.val.2 a.val.1 :=
    (admissible B f j _ _).mpr a.property
  have ct (j) : Continuous (act j) :=
    (F j).cont.comp_continuous (continuous_swap.comp continuous_subtype_val) (hv j)
  refine ⟨⟨h,act,ct,?_,?_,fun j a => (F j).stays _ _ (hv j a),?_⟩⟩
  · intro j a i
    have he := congrFun ((F j).move _ _ (hv j a)) i
    change (projection B f ((F j).phi (a.val.2,a.val.1))).val i = _
    by_cases hij : i = j
    · subst i
      simpa [direction,projection_apply] using he
    · simpa [direction,hij,projection_apply] using he
  · intro j a b hx ht
    change (F j).phi (b.val.2,b.val.1) = _
    rw [hx,ht]
    exact (F j).cancel _ _ (hv j a)
  intro j i z c hc d hd hz hw
  let Z := {a : Times B f j // a.val.1.val.val ∈ (D.piece i).carrier}
  let x : Z → (D.piece i).carrier := fun a => ⟨a.val.val.1.val.val,a.property⟩
  let y : Z → (D.piece i).carrier := fun a => ⟨(act j a.val).val.val,
    (F j).stays _ _ (hv j a.val) i a.property⟩
  have cx : Continuous x :=
    continuous_subtype_val.subtype_val.fst.subtype_val.subtype_val.subtype_mk _
  have cy : Continuous y :=
    ((ct j).comp continuous_subtype_val).subtype_val.subtype_val.subtype_mk _
  obtain ⟨e,he,xe⟩ := (D.piece i).smooth.smoothStructure.property.1.1 (x z)
  obtain ⟨g,hg,yg⟩ := (D.piece i).smooth.smoothStructure.property.1.1 (y z)
  have src := (recover _ _ c hc hz e he xe).pull cx
  have dst : Germ (fun b => (g b).val) (fun b => (d b.val).val) (y z) :=
    ((D.piece i).embedded.1 (y z)).2 g hg d hd yg hw
  have pair := same (fun a : Z => ((c (x a).val).val,a.val.val.2)) z
  exact (dst.pull cy).comp (((F j).smooth i z e he g hg xe yg).comp
    ((pair.post Prod.snd contDiff_snd).pair (src.comp (pair.post Prod.fst contDiff_fst))))

open TargetFlow FiniteRegularityData MaximalFlowData Filter Topology
open private fieldChange from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBaseLiftStep
open private class_inj from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11

variable (allU : ∀ a, a ∈ U)

def globalProjection (allU : ∀ a, a ∈ U) (x : X) : rect B :=
  projection B f ⟨x,allU _⟩

include B allU in
theorem globalLift (T : System.{u,v,w,z} D) (h : CompatibleTubeData D T Q f)
    (b : ModelData.Euclidean m) (R : ∀ i, Presentation (D.piece i)) :
    ∃ Y, Lift D T R Y (rect B) (globalProjection B f allU) b := by
  let w : ∀ a, Tangent Q a := fun a =>
    tangentClass _ a B.c B.chart (B.sub (allU a)) b
  have hw : SmoothField Q w := by
    intro e he a ha
    apply fieldChange (R := Q) B.chart (B.sub (allU a)) (v := fun _ => b)
      _ (Eventually.of_forall fun y => ⟨B.sub (allU y),rfl⟩) e he ha
    exact ⟨continuousAt_const,fun c _ _ =>
      ⟨univ,isOpen_univ,mem_univ _,fun _ => b,contDiffOn_const,Eventually.of_forall fun _ => rfl⟩⟩
  obtain ⟨ξ,hξ,push⟩ := controlledLift D T Q f h w hw
  have der (i) (x : (D.piece i).carrier) :
      ∃ e, ∃ he : e ∈ (D.piece i).smooth.smoothStructure.val, ∃ hx : x ∈ e.source,
      ∃ v L, tangentClass _ x e he hx v = ξ i x ∧
        HasCoordinateDerivative e (fun y => (globalProjection B f allU (inclusion D i y)).val)
          x L ∧ L v = b := by
    obtain ⟨e,he,hx⟩ := (D.piece i).smooth.smoothStructure.property.1.1 x
    have hy := B.sub (allU (f (inclusion D i x)))
    obtain ⟨v,hv,eq⟩ := push i x e he B.c B.chart hx hy
    refine ⟨e,he,hx,v,chartDerivative e B.c (f ∘ inclusion D i) x,hv,?_,
      class_inj Q _ B.c B.chart hy eq⟩
    exact FiniteRegularity.chartDerivative_exists ⊤ (by simp) e B.c (f ∘ inclusion D i) x
      (((h.2.2.1.2.2 i).1 x).2 e he B.c B.chart hx hy)
  obtain ⟨Y,hy,_⟩ := realizeLift D T ξ _ _ b hξ der R
  exact ⟨Y,hy⟩

theorem intrinsicFlow {A : Stratum S} (R : Presentation A) (F : CurveFamily A.carrier)
    {Z : Type*} [TopologicalSpace Z] (a : Z → ℝ × A.carrier) (ha : Continuous a)
    (z : Z) (hs : FlowSmoothAt R.atlas F (a z))
    (c d : ModelChart A.dim A.kind A.carrier)
    (hc : c ∈ A.smooth.smoothStructure.val) (hd : d ∈ A.smooth.smoothStructure.val)
    (hx : (a z).2 ∈ c.source) (hy : flow F (a z) ∈ d.source) :
    Germ (fun t => ((a t).1,(c (a t).2).val)) (fun t => (d (flow F (a t))).val) z := by
  obtain ⟨e,he,xe⟩ := R.atlas.smoothStructure.property.1.1 (a z).2
  obtain ⟨g,hg,yg⟩ := R.atlas.smoothStructure.property.1.1 (flow F (a z))
  have src : Germ (fun x => (c x).val) (fun x => (e x).val) (a z).2 :=
    (R.toAtlas _).2 c hc e he hx xe
  have mid : Germ (fun t : ℝ × A.carrier => (t.1,(e t.2).val))
      (fun t => (g (flow F t)).val) (a z) := hs.2 e he g hg xe yg
  have dst : Germ (fun x => (g x).val) (fun x => (d x).val) (flow F (a z)) :=
    (R.fromAtlas _).2 g hg d hd yg hy
  have pair := same (fun t => ((a t).1,(c (a t).2).val)) z
  have pre := (mid.pull ha).comp ((pair.post Prod.fst contDiff_fst).pair
    ((src.pull (a := fun t => (a t).2) (w := z) ha.snd).comp (pair.post Prod.snd contDiff_snd)))
  obtain ⟨V,o,v,G,dG,rep⟩ := dst
  exact Germ.comp (g := fun t => (g (flow F (a t))).val)
    ⟨V,o,v,G,dG,rep.comp_tendsto (hs.1.tendsto.comp (ha.tendsto z))⟩ pre

include B allU in
theorem globalMotion (T : System.{u,v,w,z} D) (h : CompatibleTubeData D T Q f)
    (hp : RestrictContracts.proper f) (j : Fin m) : Nonempty (Motion B f D j) := by
  let g := globalProjection B f allU
  have compat : Compatible D T g := by
    refine ⟨h.2.2.2.1,?_,h.2.2.2.2.2⟩
    intro i hi x hx
    exact congrArg (fun y => toRect B ⟨y,allU y⟩) (h.2.2.2.2.1 i hi x hx)
  have proper : RestrictContracts.proper g := by
    intro K hk
    have eq : g ⁻¹' K = Subtype.val '' (projection B f ⁻¹' K) := by
      ext x
      constructor
      · exact fun hx => ⟨⟨x,allU _⟩,hx,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact hy
    rw [eq]
    exact (projection_proper B f h.1 h.2.2.1.2.1 hp K hk).image continuous_subtype_val
  let R := fun i => (presentation (D.piece i)).some
  obtain ⟨Y,hy⟩ := globalLift B f D allU T h (direction j) R
  obtain ⟨Φ,ct,pieces,laws⟩ := assembly D T R Y _ g _ h.2.1 compat (convex_rect B) proper hy
  let φ : ℝ × OverSet f U → OverSet f U := fun a => ⟨Φ (a.1,a.2.val),allU _⟩
  have stays (s) (x : OverSet f U) (hv : valid B f j s x) (i)
      (hx : x.val.val ∈ (D.piece i).carrier) :
      (φ (s,x)).val.val ∈ (D.piece i).carrier := by
    obtain ⟨F,_,_,_,hf⟩ := pieces i
    let y : (D.piece i).carrier := ⟨x.val.val,hx⟩
    change (Φ (s,inclusion D i y)).val ∈ _
    rw [(hf y s).2 ((hf y s).1.mpr hv)]
    exact (F.curve y s).property
  refine ⟨⟨φ,?_,fun s x hv => ((laws x.val).2 s hv).1,
    fun s x hv => Subtype.ext ((laws x.val).2 s hv).2.2.1,stays,?_⟩⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (ct.comp_continuous (continuous_subtype_val.fst.prodMk
      continuous_subtype_val.snd.subtype_val) (fun a => a.property)).subtype_mk _
  intro i
  dsimp only
  intro z c hc d hd hx hy'
  obtain ⟨F,_,_,sm,hf⟩ := pieces i
  let Z := {a : Times B f j // a.val.1.val.val ∈ (D.piece i).carrier}
  let a : Z → ℝ × (D.piece i).carrier := fun t =>
    (t.val.val.2,⟨t.val.val.1.val.val,t.property⟩)
  have ca : Continuous a := continuous_subtype_val.subtype_val.snd.prodMk
    (continuous_subtype_val.subtype_val.fst.subtype_val.subtype_val.subtype_mk _)
  have dom (t : Z) : a t ∈ flowDomain F :=
    (hf (a t).2 (a t).1).1.mpr ((admissible B f j _ _).mpr t.val.property)
  let y : Z → (D.piece i).carrier := fun t =>
    ⟨(φ t.val.val.swap).val.val,stays _ _ ((admissible B f j _ _).mpr t.val.property) i t.property⟩
  have eq (t : Z) : y t = flow F (a t) :=
    Subtype.ext (congrArg (fun x : X => x.val) ((hf (a t).2 (a t).1).2 (dom t)))
  change y z ∈ d.source at hy'
  rw [eq] at hy'
  change Germ _ (fun t => (d (y t)).val) z
  simp_rw [eq]
  exact intrinsicFlow (R i) F a ca z (sm _ (dom z)) c d hc hd hx hy'

include B allU in
theorem wholeBox (T : System.{u,v,w,z} D) (h : CompatibleTubeData D T Q f)
    (hp : RestrictContracts.proper f) :
    ∃ e, IsStratifiedProduct D Q f p U e ∧
      (IsEmpty (FiberAt f p) → IsEmpty (OverSet f U)) := by
  obtain ⟨F⟩ := flowsOfMotions B f D h.2.2.1 (globalMotion B f D allU T h hp)
  obtain ⟨e,he,hempty,_⟩ := BoxFlow.product.{u,v,t,0,0} F
  exact ⟨e,he,hempty⟩


open private lowerLimit maximalLimit represent from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11

/-- A dummy constant projection isolates the control part of the lift API. -/
def trivialBase (_ : X) : (univ : Set (ModelData.Euclidean 1)) := ⟨0,trivial⟩

abbrev Trapped (T : System.{u,v,w,z} D) (R : ∀ i, Presentation (D.piece i))
    (Y : ∀ i, VectorFieldData.SmoothField (R i).bundle) :=
  Lift D T R Y univ trivialBase 0

def Represents (Q : Manifold m l P) (w : ∀ a, Tangent Q a)
    (c : ModelChart m l P) (a : P) (b : ModelData.Euclidean m) :=
  ∃ hc : c ∈ Q.smoothStructure.val, ∃ ha : a ∈ c.source,
    tangentClass _ a c hc ha b = w a

theorem cutoffField (c : ModelChart m l P) (hc : c ∈ Q.smoothStructure.val)
    (χ : P → ℝ) (hχ : PartitionData.ScalarSmooth Q.smoothStructure.val χ)
    (sub : tsupport χ ⊆ c.source) (b : ModelData.Euclidean m) :
    ∃ w, SmoothField Q w ∧
      (∀ a ∈ c.source, Represents Q w c a (χ a • b)) ∧
      ∀ a ∉ tsupport χ, ∀ d ∈ Q.smoothStructure.val, a ∈ d.source → Represents Q w d a 0 := by
  classical
  choose d hd hx using Q.smoothStructure.property.1.1
  let w : ∀ a, Tangent Q a := fun a => if h : a ∈ c.source then
    tangentClass _ a c hc h (χ a • b) else tangentClass _ a (d a) (hd a) (hx a) 0
  have onC (a) (ha : a ∈ c.source) : Represents Q w c a (χ a • b) :=
    ⟨hc,ha,by simp only [w,dite_eq_left ha]⟩
  have off (a) (ha : a ∉ tsupport χ) (e) (he : e ∈ Q.smoothStructure.val)
      (h : a ∈ e.source) : Represents Q w e a 0 := by
    have zero : χ a = 0 := by
      by_contra ne
      exact ha (subset_closure (show a ∈ Function.support χ from ne))
    refine ⟨he,h,?_⟩
    dsimp [w]
    split <;> apply (FiniteRegularity.tangentClass_eq_iff ⊤ le_top _
      Q.smoothStructure.property.1 a _ _ _ _ _ _ _ _).mpr <;> simp [zero]
  refine ⟨w,?_,onC,off⟩
  intro e he a ha
  by_cases h : a ∈ c.source
  · have hs := (scalarContDiffAt_iff _ _ _ _).mp (hχ a)
    apply fieldChange (R := Q) hc h (v := fun y => χ y • b) _ _ e he ha
    · refine ⟨hs.1.smul continuousAt_const,?_⟩
      intro g hg hg'
      obtain ⟨V,o,v,G,s,eq⟩ := hs.2 g hg hg'
      exact ⟨V,o,v,fun t => G t • b,s.smul contDiffOn_const,
        eq.mono fun _ hh => congrArg (fun r : ℝ => r • b) hh⟩
    · filter_upwards [c.open_source.mem_nhds h] with y hy
      exact (onC y hy).choose_spec
  refine ⟨univ,isOpen_univ,trivial,fun _ => 0,contDiffOn_const,?_⟩
  filter_upwards [e.open_source.mem_nhds ha,
    (isClosed_tsupport χ).isOpen_compl.mem_nhds (show a ∉ tsupport χ from mt (@sub a) h)]
    with y hy hzero
  exact (off y hzero e he hy).choose_spec

def Projects (R : ∀ i, Presentation (D.piece i))
    (Y : ∀ i, VectorFieldData.SmoothField (R i).bundle)
    (w : ∀ a, Tangent Q a) : Prop :=
  ∀ i γ s, Velocity (R i) (Y i) γ s →
    ∀ c b, Represents Q w c (f (inclusion D i (γ s))) b →
      HasDerivAt (fun r => (c (f (inclusion D i (γ r)))).val) b s

theorem liftField (T : System.{u,v,w,z} D) (h : CompatibleTubeData D T Q f)
    (R : ∀ i, Presentation (D.piece i)) (w : ∀ a, Tangent Q a) (hw : SmoothField Q w) :
    ∃ Y, Trapped D T R Y ∧ Projects f D (Q := Q) R Y w := by
  obtain ⟨ξ,hξ,push⟩ := controlledLift D T Q f h w hw
  obtain ⟨Y,hy,read⟩ := realizeLift D T ξ univ trivialBase 0 hξ (by
    intro i x
    obtain ⟨e,he,hx⟩ := (D.piece i).smooth.smoothStructure.property.1.1 x
    obtain ⟨d,hd,hy⟩ := Q.smoothStructure.property.1.1 (f (inclusion D i x))
    obtain ⟨v,hv,_⟩ := push i x e he d hd hx hy
    exact ⟨e,he,hx,v,0,hv,⟨fun _ => 0,hasFDerivAt_const _ _,Eventually.of_forall fun _ => rfl⟩,rfl⟩) R
  refine ⟨Y,hy,?_⟩
  rintro i γ s vel c b ⟨hc,hy,eq⟩
  obtain ⟨e,he,hx⟩ := (D.piece i).smooth.smoothStructure.property.1.1 (γ s)
  obtain ⟨v,hv,ev⟩ := push i _ e he c hc hx hy
  obtain ⟨u,hu,_,du⟩ := read i γ s vel e he hx
  have uv := class_inj _ _ e he hx (hu.trans hv.symm)
  subst u
  have vb := class_inj Q _ c hc hy (ev.trans eq.symm)
  obtain ⟨G,dG,rep⟩ := FiniteRegularity.chartDerivative_exists ⊤ (by simp)
    e c (f ∘ inclusion D i) (γ s) (((h.2.2.1.2.2 i).1 _).2 e he c hc hx hy)
  rw [← vb]
  exact (dG.comp_hasDerivAt s du).congr_of_eventuallyEq (rep.comp_tendsto vel.1).symm

/-- Along a connected time segment, coincidence persists if in some common
chart the two velocities agree locally at each coincidence. -/
theorem follow [T2Space P] {J : Set ℝ} (pc : IsPreconnected J)
    (x y : ℝ → P) (cx : ∀ s ∈ J, ContinuousAt x s) (cy : ∀ s ∈ J, ContinuousAt y s)
    (vel : ∀ s ∈ J, x s = y s →
      ∃ c : ModelChart m l P, x s ∈ c.source ∧
      ∀ᶠ r in 𝓝 s, ∃ b, HasDerivAt (fun a => (c (x a)).val) b r ∧
        HasDerivAt (fun a => (c (y a)).val) b r)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (eq : x s = y s) : x t = y t := by
  let A := {r | x r = y r}
  have pos (a) (ha : a ∈ J) (ea : x a = y a) : a ∈ interior A := by
    obtain ⟨c,hc,hv⟩ := vel a ha ea
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hv
    have same : EqOn (fun r => (c (x r)).val) (fun r => (c (y r)).val) (Metric.ball a ε) :=
      Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball a ε).isPreconnected
        (fun r hr => (hball hr).choose_spec.1.differentiableAt.differentiableWithinAt)
        (fun r hr => (hball hr).choose_spec.2.differentiableAt.differentiableWithinAt)
        (fun r hr => (hball hr).choose_spec.1.deriv.trans (hball hr).choose_spec.2.deriv.symm)
        (Metric.mem_ball_self hε) (by rw [ea])
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Metric.ball_mem_nhds a hε,(cx a ha).preimage_mem_nhds
      (c.open_source.mem_nhds hc),(cy a ha).preimage_mem_nhds
      (c.open_source.mem_nhds (ea ▸ hc))] with r hr xr yr
    exact c.injOn xr yr (Subtype.ext (same hr))
  have neg (a) (ha : a ∈ J) (ea : x a ≠ y a) : a ∈ interior Aᶜ :=
    mem_interior_iff_mem_nhds.mpr (((cx a ha).prodMk_nhds (cy a ha)).eventually
      (isClosed_diagonal.isOpen_compl.eventually_mem ea))
  by_contra ne
  obtain ⟨r,_,h1,h2⟩ := pc _ _ (isOpen_interior (s := A)) (isOpen_interior (s := Aᶜ))
    (fun r hr => (eq_or_ne (x r) (y r)).imp (pos r hr) (neg r hr))
    ⟨s,hs,pos s hs eq⟩ ⟨t,ht,neg t ht ne⟩
  exact interior_subset h2 (interior_subset h1)

variable {T : System.{u,v,w,z} D} {R : ∀ i, Presentation (D.piece i)}
  {Y : ∀ i, VectorFieldData.SmoothField (R i).bundle} {w : ∀ a, Tangent Q a}
  {i : ι} {F : CurveFamily (D.piece i).carrier}

theorem orbitCont (hf : Continuous f) (hF : IsMaximalFamily (Y i) F)
    (x : (D.piece i).carrier) (s) (hs : s ∈ (F.interval x).carrier) :
    ContinuousAt (fun r => f (inclusion D i (F.curve x r))) s :=
  hf.continuousAt.comp ((continuous_subtype_val.subtype_mk
    (fun a : (D.piece i).carrier => (inclusion D i a).property)).continuousAt.comp
      (velocity hF x s hs).1)

theorem complete (hf : Continuous f) (hp : RestrictContracts.proper f)
    (lift : Trapped D T R Y) (pr : Projects f D (Q := Q) R Y w)
    (K : Set P) (hK : IsCompact K)
    (off : ∀ a ∉ K, ∀ d ∈ Q.smoothStructure.val, a ∈ d.source → Represents Q w d a 0)
    (hF : IsMaximalFamily (Y i) F) (x : (D.piece i).carrier) :
    ∀ t, t ∈ (F.interval x).carrier := by
  let := Q.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let I := (F.interval x).carrier
  let y := fun r => f (inclusion D i (F.curve x r))
  have ct : ∀ s ∈ I, ContinuousAt y s := orbitCont f D hf hF x
  have bound (s) (hs : s ∈ I) : y s ∈ insert (y 0) K := by
    by_cases hk : y s ∈ K
    · exact mem_insert_of_mem _ hk
    have eq : y 0 = y s := by
      apply follow (m := m) (l := l) (F.interval x).ordConnected.isPreconnected y
        (fun _ => y s) ct (fun _ _ => continuousAt_const) _ hs (hF x).1 rfl
      intro a ha ea
      obtain ⟨d,hd,hd'⟩ := Q.smoothStructure.property.1.1 (y a)
      refine ⟨d,hd',?_⟩
      filter_upwards [(F.interval x).isOpen.mem_nhds ha,
        (ct a ha).preimage_mem_nhds (d.open_source.mem_nhds hd'),
        (ct a ha).preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds
          (show y a ∉ K by rw [ea]; exact hk))] with r hr hd'' hkr
      exact ⟨0,pr i _ _ (velocity hF x r hr) d _ (off _ hkr d hd hd''),hasDerivAt_const _ _⟩
    exact Or.inl eq.symm
  have closed : IsClosed I := by
    apply isClosed_of_closure_subset
    intro t ht
    obtain ⟨s,hs,ls⟩ := mem_closure_iff_seq_limit.mp ht
    have mem (n) : inclusion D i (F.curve x (s n)) ∈ f ⁻¹' insert (y 0) K :=
      bound _ (hs n)
    obtain ⟨a,_,φ,hφ,lim⟩ := (hp _ (hK.insert (y 0))).tendsto_subseq mem
    exact TargetFlow.extend lift hF x t (s ∘ φ) (fun n => hs (φ n)) (ls.comp hφ.tendsto_atTop) a lim
  have hu : I = univ := (isClopen_iff.mp ⟨closed,(F.interval x).isOpen⟩).resolve_left
    (nonempty_iff_ne_empty.mp ⟨0,(hF x).1⟩)
  intro t
  exact show t ∈ I by rw [hu]; trivial

theorem straight (hf : Continuous f) (pr : Projects f D (Q := Q) R Y w)
    (b : ModelData.Euclidean m) (one : ∀ a ∈ U, Represents Q w B.c a b)
    (hF : IsMaximalFamily (Y i) F) (x : (D.piece i).carrier)
    (dom : ∀ t, t ∈ (F.interval x).carrier)
    (hx : f (inclusion D i x) ∈ U) (t : ℝ)
    (ht : (B.c (f (inclusion D i x))).val + t • b ∈ rect B) :
    f (inclusion D i (F.curve x t)) ∈ U ∧
    (B.c (f (inclusion D i (F.curve x t)))).val = (B.c (f (inclusion D i x))).val + t • b := by
  classical
  let := Q.topologicalManifold.hausdorff
  let a : U := ⟨f (inclusion D i x),hx⟩
  let L := fun r : ℝ => (toRect B a).val + r • b
  have op : IsOpen (rect B) := by
    change IsOpen {z : ModelData.Euclidean m | ∀ j, z j ∈ B.I j}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (B.intervals j).1.preimage (continuous_apply j)
  have line (s) (hs : s ∈ uIcc 0 t) : L s ∈ rect B := by
    apply (convex_rect B).segment_subset (toRect B a).property ht
    rw [← segment_eq_uIcc] at hs
    obtain ⟨u,v,hu,hv,huv,rfl⟩ := hs
    refine ⟨u,v,hu,hv,huv,?_⟩
    change u • (toRect B a).val + v • ((toRect B a).val + t • b) =
      (toRect B a).val + (u • (0:ℝ) + v • t) • b
    rw [smul_add,← add_assoc,← add_smul,huv,one_smul,smul_zero,zero_add,smul_eq_mul,mul_smul]
  let g : ℝ → rect B := fun r => if h : L r ∈ rect B then ⟨L r,h⟩ else toRect B a
  let y : ℝ → P := fun r => ((toRect B).symm (g r)).val
  have near (s) (hs : s ∈ uIcc 0 t) : (fun r => (g r).val) =ᶠ[𝓝 s] L := by
    have cl : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [cl.continuousAt.preimage_mem_nhds (op.mem_nhds (line s hs))] with r hr
    exact show (g r).val = L r by simp only [g,dite_eq_left (show L r ∈ rect B from hr)]
  have cy (s) (hs : s ∈ uIcc 0 t) : ContinuousAt y s := by
    have cl : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have cg : ContinuousAt g s := tendsto_subtype_rng.mpr (ContinuousAt.congr (cl.continuousAt (x := s)) (near s hs).symm).tendsto
    exact continuous_subtype_val.continuousAt.comp ((toRect B).symm.continuous.continuousAt.comp cg)
  have coordY (r) : (B.c (y r)).val = (g r).val :=
    congrArg Subtype.val ((toRect B).apply_symm_apply (g r))
  let z := fun r => f (inclusion D i (F.curve x r))
  have cz (r) : ContinuousAt z r := orbitCont f D hf hF x r (dom r)
  have eq : z t = y t := by
    refine follow (m := m) (l := l) isPreconnected_uIcc z y (fun r _ => cz r) cy ?_
      left_mem_uIcc right_mem_uIcc ?_
    · intro s hs e
      have hu : z s ∈ U := e.symm ▸ ((toRect B).symm (g s)).property
      refine ⟨B.c,B.sub hu,?_⟩
      filter_upwards [(cz s).preimage_mem_nhds (B.opened.mem_nhds hu),
        eventually_eventually_nhds.mpr (near s hs)] with r hr er
      refine ⟨b,pr i _ _ (velocity hF x r (dom r)) _ _ (one _ hr),?_⟩
      have dl : HasDerivAt L b r := ((hasDerivAt_id' r).smul_const b).const_add _ |>.congr_deriv
        (one_smul ℝ b)
      exact dl.congr_of_eventuallyEq (er.mono fun u hu => (coordY u).trans hu)
    · have g0 : g 0 = toRect B a := Subtype.ext ((near 0 left_mem_uIcc).eq_of_nhds.trans
        (by simp [L]))
      simp only [z,y,(hF x).2.1,g0,Homeomorph.symm_apply_apply]
      rfl
  change z t ∈ U ∧ (B.c (z t)).val = L t
  rw [eq]
  exact ⟨((toRect B).symm (g t)).property,(coordY t).trans (near t right_mem_uIcc).eq_of_nhds⟩

omit [TopologicalSpace P] in
theorem assembleComplete [Finite ι] (lift : Trapped D T R Y)
    (compat : Compatible D T f)
    (G : ∀ j, CurveFamily (D.piece j).carrier)
    (hG : ∀ j, IsMaximalFamily (Y j) (G j))
    (dom : ∀ j x t, t ∈ ((G j).interval x).carrier) :
    ∃ Φ : ℝ × X → X, Continuous Φ ∧
      ∀ j x t, Φ (t,inclusion D j x) = inclusion D j ((G j).curve x t) := by
  classical
  have atPoint (a : ℝ × X) : ∃ y : X, ∀ j x, a.2 = inclusion D j x →
      y = inclusion D j ((G j).curve x a.1) := by
    obtain ⟨k,z,hz⟩ := represent D a.2
    refine ⟨inclusion D k ((G k).curve z a.1),?_⟩
    intro j x hx
    have eq : z.val = x.val := congrArg Subtype.val (hz.symm.trans hx)
    have kj : k = j := by
      by_contra ne
      exact disjoint_left.mp (D.disjoint ne) z.property (eq.symm ▸ x.property)
    subst k
    rw [Subtype.ext eq]
  choose Φ hΦ using atPoint
  have agree (j x t) := hΦ (t,inclusion D j x) j x rfl
  refine ⟨Φ,continuous_iff_continuousAt.mpr ?_,agree⟩
  rintro ⟨t,x⟩
  obtain ⟨j,a,rfl⟩ := represent D x
  by_cases low : Lower D j
  · have comp : Compatible D T (trivialBase (X := X)) :=
      ⟨compat.1,fun _ _ _ _ => rfl,compat.2.2⟩
    have h := lowerLimit (f := trivialBase) (b := 0) G hG (fun k y s => iff_of_true (dom k y s) trivial)
      Φ agree comp lift low a t (dom j a t)
    exact h.continuousAt (show (univ : Set (ℝ × X)) ∈ 𝓝 _ from univ_mem)
  exact maximalLimit G hG Φ agree low a t (dom j a t)

/-- Only compact containment in a single chart is needed for a cutoff.
There is no compactness requirement on the total space. -/
theorem localMotion (T : System.{u,v,w,z} D) (h : CompatibleTubeData D T Q f)
    (hp : RestrictContracts.proper f) (K : Set P) (hk : IsCompact K)
    (hu : U ⊆ K) (hc : K ⊆ B.c.source) (j : Fin m) :
    Nonempty (Motion B f D j) := by
  classical
  let := h.2.1
  obtain ⟨χ,sχ,_,⟨V,_,kv,ones⟩,sub,ck⟩ :=
    Partition.compactSmoothCutoff Q K B.c.source hk B.c.open_source hc
  obtain ⟨W,hw,onC,off⟩ := cutoffField B.c B.chart χ sχ sub (direction j)
  have one (a) (ha : a ∈ U) : Represents Q W B.c a (direction j) := by
    have eq : χ a = 1 := ones (kv (hu ha))
    simpa only [eq,one_smul] using onC a (B.sub ha)
  let R := fun i => (presentation (D.piece i)).some
  obtain ⟨Y,lift,pr⟩ := liftField f D T h R W hw
  choose G hG using fun i => Flow.flow.1 _ _ (Y i)
  have dom := fun i => complete f D h.2.2.1.2.1 hp lift pr _ ck off (hG i)
  obtain ⟨Φ,ct,agree⟩ := assembleComplete f D lift h.2.2.2 G hG dom
  have project (s) (x : OverSet f U) (hv : valid B f j s x) :
      f (Φ (s,x.val)) ∈ U ∧
      (B.c (f (Φ (s,x.val)))).val = (projection B f x).val + s • direction j := by
    obtain ⟨i,a,eq⟩ := represent D x.val
    have start : f (inclusion D i a) ∈ U := eq ▸ x.property
    have baseEq : (projection B f x).val = (B.c (f (inclusion D i a))).val :=
      congrArg (fun y => (B.c (f y)).val) eq
    rw [eq,agree,baseEq]
    exact straight B f D h.2.2.1.2.1 pr _ one (hG i) a (dom i a) start s
      (by rw [← baseEq]; exact hv)
  let φ : ℝ × OverSet f U → OverSet f U := fun a =>
    if h : valid B f j a.1 a.2 then ⟨Φ (a.1,a.2.val),(project _ _ h).1⟩ else a.2
  have val (s x) (hv : valid B f j s x) : (φ (s,x)).val = Φ (s,x.val) := by
    simp only [φ,dite_eq_left hv]
  have move (s x) (hv : valid B f j s x) :
      (projection B f (φ (s,x))).val = (projection B f x).val + s • direction j := by
    change (B.c (f (φ (s,x)).val)).val = _
    rw [val s x hv]
    exact (project s x hv).2
  have stays (s x) (hv : valid B f j s x) (i)
      (hx : x.val.val ∈ (D.piece i).carrier) :
      (φ (s,x)).val.val ∈ (D.piece i).carrier := by
    rw [val _ _ hv]
    let a : (D.piece i).carrier := ⟨x.val.val,hx⟩
    change (Φ (s,inclusion D i a)).val ∈ _
    rw [agree]
    exact ((G i).curve a s).property
  refine ⟨⟨φ,?_,move,?_,stays,?_⟩⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let Z := {a : ℝ × OverSet f U // valid B f j a.1 a.2}
    have cg : Continuous (fun a : Z => Φ (a.val.1,a.val.2.val)) :=
      ct.comp (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.subtype_val)
    exact (cg.subtype_mk (fun a => (project _ _ a.property).1)).congr
      (fun a => Subtype.ext (val _ _ a.property).symm)
  · intro s x hv
    have back : valid B f j (-s) (φ (s,x)) := by
      unfold valid
      rw [move _ _ hv,neg_smul,add_neg_cancel_right]
      exact (projection B f x).property
    apply Subtype.ext
    rw [val _ _ back,val _ _ hv]
    obtain ⟨i,a,eq⟩ := represent D x.val
    rw [eq,agree,agree,(Flow.flow.2.2.1 _ _ _ _ (hG i) a s (dom i a s)).2 _ (dom i a _),
      add_neg_cancel,(hG i a).2.1]
  intro i
  dsimp only
  intro z c h1 d h2 hx hy
  let Z := {a : Times B f j // a.val.1.val.val ∈ (D.piece i).carrier}
  let a : Z → ℝ × (D.piece i).carrier := fun t =>
    (t.val.val.2,⟨t.val.val.1.val.val,t.property⟩)
  have ca : Continuous a := continuous_subtype_val.subtype_val.snd.prodMk
    (continuous_subtype_val.subtype_val.fst.subtype_val.subtype_val.subtype_mk _)
  let y : Z → (D.piece i).carrier := fun t =>
    ⟨(φ t.val.val.swap).val.val,stays _ _ ((admissible B f j _ _).mpr t.val.property) i t.property⟩
  have eq (t : Z) : y t = flow (G i) (a t) := by
    apply Subtype.ext
    change (φ (t.val.val.2,t.val.val.1)).val.val = _
    rw [val _ _ ((admissible B f j _ _).mpr t.val.property)]
    exact congrArg (fun x : X => x.val) (agree i (a t).2 (a t).1)
  change y z ∈ d.source at hy
  rw [eq] at hy
  change Germ _ (fun t => (d (y t)).val) z
  simp_rw [eq]
  exact intrinsicFlow (R i) (G i) a ca z
    ((Flow.flow.2.1 _ _ _ _ (hG i)).2 _ (dom i _ _)) c d h1 h2 hx hy

end Transport


/-- A sup norm ball in the chart target gives a rectangular neighborhood,
also for a zero dimensional base. -/
theorem existsCompactBox (hQ : IsBoundaryless Q) (p : P) :
    ∃ U, ∃ B : Box Q p U, ∃ K, IsCompact K ∧ U ⊆ K ∧ K ⊆ B.c.source := by
  obtain ⟨c,hc,hp⟩ := Q.smoothStructure.property.1.1 p
  have hint : (c p).val ∈ interior (modelSet m l) := by
    by_contra hn
    have hb : p ∈ JointTopology.boundary Q :=
      ⟨c,hc,hp,(mem_modelFace_iff_not_mem_interior (c p)).mpr hn⟩
    rw [hQ] at hb
    exact hb
  let := TopologicalManifold.locallyCompactSpace Q.topologicalManifold
  obtain ⟨K,hK,pk,kc⟩ := exists_compact_subset c.open_source hp
  obtain ⟨V,oV,hV⟩ := isOpen_induced_iff.mp (c.isOpen_inter_preimage_symm
    (isOpen_interior (s := K)))
  have hv : (c p).val ∈ V := by
    change c p ∈ Subtype.val ⁻¹' V
    rw [hV]
    exact ⟨c.map_source hp,by change c.symm (c p) ∈ interior K; rwa [c.left_inv hp]⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (oV.inter isOpen_interior) _ ⟨hv,hint⟩
  let U := c.source ∩ (fun y => (c y).val) ⁻¹' Metric.ball (c p).val r
  have op : IsOpen U := by
    exact (continuous_subtype_val.comp_continuousOn c.continuousOn).isOpen_inter_preimage
      c.open_source Metric.isOpen_ball
  have uk : U ⊆ K := by
    rintro y ⟨hy,hy'⟩
    have hv' : c y ∈ Subtype.val ⁻¹' V := (sub hy').1
    rw [hV] at hv'
    have hyk : c.symm (c y) ∈ interior K := hv'.2
    rw [c.left_inv hy] at hyk
    exact interior_subset hyk
  refine ⟨U,⟨hQ,⟨hp,Metric.mem_ball_self hr⟩,op,c,hc,inter_subset_left,
    fun j => Metric.ball ((c p).val j) r,fun j => ⟨Metric.isOpen_ball,?_⟩,?_⟩,K,hK,uk,kc⟩
  · rw [Real.ball_eq_Ioo]
    infer_instance
  have he : (fun y => (c y).val) '' U = Metric.ball (c p).val r := by
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro y hy
    let a : ModelSpace m l := ⟨y,interior_subset (sub hy).2⟩
    have hv' : a ∈ Subtype.val ⁻¹' V := (sub hy).1
    rw [hV] at hv'
    have ha := hv'.1
    refine ⟨c.symm a,⟨c.map_target ha,?_⟩,?_⟩
    · change (c (c.symm a)).val ∈ Metric.ball (c p).val r
      rw [c.right_inv ha]
      exact hy
    · exact congrArg Subtype.val (c.right_inv ha)
  rw [he,ball_pi _ hr]
  ext y
  simp [Set.mem_pi]

/-- The cutoff is chosen on the parameter manifold before lifting. Thus the
original strata and all their tubes can be used throughout the proof. -/
theorem controlledIsotopy : controlledIsotopyType.{u,v,w,z,t} := by
  intro n m k l M _ P _ S X ι D T Q f h hf
  have around (p : P) : ∃ U e, IsStratifiedProduct D Q f p U e ∧
      (IsEmpty (FiberAt f p) → IsEmpty (OverSet f U)) := by
    obtain ⟨U,B,K,hk,hu,hc⟩ := existsCompactBox h.2.2.1.1 p
    obtain ⟨F⟩ := Transport.flowsOfMotions B f D h.2.2.1
      (Transport.localMotion B f D T h hf K hk hu hc)
    obtain ⟨e,he,hempty,_⟩ := BoxFlow.product.{u,v,t,0,0} F
    exact ⟨U,e,he,hempty⟩
  refine ⟨⟨h.2.2.1,fun p => ?_⟩,around,?_⟩
  · obtain ⟨U,e,he,_⟩ := around p
    exact ⟨U,e,he⟩
  rintro p ⟨hq,hp,ho,c,hc,hs,I,hi,hr⟩
  let B : Box Q p univ := ⟨hq,hp,ho,c,hc,hs,I,hi,hr⟩
  exact Transport.wholeBox B f D (fun _ => trivial) T h hf

end
end JointTopology.Control
