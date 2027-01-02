import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantExtensionComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantPatchComparison
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open ExpandedFA.Fredholm Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}

namespace Extension
open Conjugation

def identityAlong (a : SummandAction (G := G) I D) :
    Along (identityBase U) univ a a where
  f _ := LinearMap.id
  continuous := by
    intro u v w x hx
    have h := a.regular v u w 1 x hx.2.2 (by simpa using hx.2.1)
    apply ContinuousAt.continuousWithinAt
    apply ((h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt).congr
    exact Filter.Eventually.of_forall fun y =>
      congrArg (fun z : D.fiber y => D.B.coord v y z.val)
        (a.unit (fun z => D.project z ((D.B.coord u z).symm w)) y)
  equiv := by
    intro g x _ s t h
    exact congrArg (a.act g x) (h _ (mem_univ _)).symm

def reflexive (p : Seam a b) : Extension (identityBase U) p p where
  W := univ
  opened := isOpen_univ
  stable _ _ _ := mem_univ _
  core := subset_univ _
  image := (Set.image_id _).symm
  src := identityAlong a
  dst := identityAlong b
  back _ := LinearMap.id
  retract _ _ _ := rfl
  continuous := (identityAlong a).continuous
  equiv := by
    intro g x _ t s h
    exact congrArg (a.act g x) (h _ (mem_univ _)).symm
  extra _ := 0
  regular := by
    intro u v w
    simp only [LinearMap.zero_apply, Submodule.coe_zero, map_zero]
    exact continuousOn_const
  intertwine := by
    intro g x _ t s h
    exact (map_zero (b.act g x)).symm.trans (congrArg (b.act g x) (h (g⁻¹ • x) (mem_univ _)).symm)
  target := by
    intro x _
    constructor
    · rintro ⟨z,w⟩ ⟨v,t⟩ he
      apply Prod.ext
      · simp only [LinearMap.zero_apply,add_zero] at he
        exact he
      · exact Subtype.ext (show w.val = t.val from
          (show w.val = 0 from w.property).trans (show t.val = 0 from t.property).symm)
    · exact fun z => ⟨(z,0), add_zero _⟩
  block := by
    intro x _ r ξ _ v w
    have hw : w.val = 0 := w.property
    rw [push_identity,hw,add_zero,LinearMap.zero_apply,add_zero]
    rfl
end Extension

theorem identityExtension : ComparisonSpec.identityExtension := by
  intro L H G _ _ _ _ _ _ I U _ _ D T a b p
  exact ⟨Conjugation.identityBase U,rfl,fun _ _ => rfl,⟨Extension.reflexive p⟩⟩

namespace Collar
open Filter Topology

/-- A family fixed at its final seam beyond a compact buffer. The initial seam
has the original core and agrees with the original seam on an open patch. -/
structure Family (p s : Seam a b) where
  K : Set U
  compact : IsCompact K
  stable : ∀ g : G, ∀ x ∈ K, g • x ∈ K
  start : p.K ⊆ K
  finish : s.K ⊆ K
  C : Set U
  buffer : IsCompact C
  invariant : ∀ g : G, ∀ x ∈ C, g • x ∈ C
  sub : K ⊆ interior C
  initial : Seam a b
  core : initial.K = p.K
  O : Set U
  opened : IsOpen O
  near : K ⊆ O
  stableO : ∀ g : G, ∀ x ∈ O, g • x ∈ O
  agree : ∀ x ∈ O, ∀ r ξ, Edge p.K x r ξ → initial.s r x ξ = p.s r x ξ
  h : ℝ → Seam a b
  joint : ContinuousSeam K (fun t => (h t).s)
  support : ∀ t, (h t).K = K
  ends : ∀ x r ξ, Edge K x r ξ →
    (h 0).s r x ξ = initial.s r x ξ ∧ (h 1).s r x ξ = s.s r x ξ
  outside : ∀ t x, x ∉ C → ∀ r ξ, Edge K x r ξ → (h t).s r x ξ = s.s r x ξ

variable {p s : Seam a b} {K : Set U}

lemma paste (hk : IsCompact K) (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K)
    (sp : p.K ⊆ K) (q : Seam a b) (eq : q.K = K)
    (O : Set U) (ho : IsOpen O) (inc : K ⊆ O)
    (matchOn : ∀ x ∈ O, ∀ r ξ, Edge K x r ξ → q.s r x ξ = p.s r x ξ) :
    ∃ w : Seam a b, w.K = p.K ∧
      (∀ x ∈ K, ∀ r ξ, Edge p.K x r ξ → w.s r x ξ = p.s r x ξ) ∧
      ∀ x r ξ, Edge K x r ξ → q.s r x ξ = w.s r x ξ := by
  classical
  subst K
  let f : ℝ → D.Symb T := fun r x => if x ∈ q.K then p.s r x else q.s r x
  have e (x r ξ) (he : Edge q.K x r ξ) : q.s r x ξ = f r x ξ := by
    unfold f
    split
    · exact matchOn x (inc ‹_›) r ξ he
    · rfl
  have c : ContinuousSeam p.K (fun _ => f) := by
    intro u v z hz
    by_cases hx : z.2.1 ∈ q.K
    · apply (p.continuous u v z hz).congr_of_eventuallyEq_of_mem _ hz
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((ho.preimage continuous_snd.fst).mem_nhds (inc hx))] with y hy hyo
      unfold f extendSym
      dsimp only
      split
      · rfl
      · rw [matchOn _ hyo _ _ ⟨hy.2.2.1,Or.inr ‹_›,hy.2.2.2.2⟩]
    · have hz' : Edge q.K z.2.1 z.2.2.1 (cov u z.2.1 z.2.2.2) :=
        ⟨hz.2.2.1,Or.inr hx,hz.2.2.2.2⟩
      have hn := (hk.isClosed.isOpen_compl.preimage
        (show Continuous (fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) => z.2.1) by fun_prop)).mem_nhds
          (x := z) hx
      refine ((q.continuous u v z ⟨hz.1,hz.2.1,hz'⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq_of_mem ?_ hz
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hn] with y hy h
        exact ⟨hy.1,hy.2.1,hy.2.2.1,Or.inr h,hy.2.2.2.2⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with y hy
        simp only [extendSym,f,ite_eq_right (show y.2.1 ∉ q.K from hy)]
  let w : Seam a b := {
    K := p.K
    compact := p.compact
    stable := p.stable
    s := f
    continuous := c
    iso := by
      intro x r ξ he
      unfold f
      split
      · exact p.iso _ _ _ he
      · exact q.iso _ _ _ ⟨he.1,Or.inr ‹_›,he.2.2⟩
    rays := by
      intro x r ξ he
      unfold f
      split
      · exact p.rays _ _ _ he
      · exact q.rays _ _ _ ⟨he.1,Or.inr ‹_›,he.2.2⟩
    center := by
      intro x hx ξ
      unfold f
      split
      · exact p.center _ hx _
      · exact q.center _ ‹_› _
    invariant := by
      intro g x r ξ he
      have iff : (backMap I g).f x ∈ q.K ↔ x ∈ q.K :=
        ⟨fun h => by simpa [backMap] using st g _ h,st _ _⟩
      simp only [symbolOrbit,f,iff]
      split
      · exact p.invariant g _ _ _ he
      · exact q.invariant g _ _ _ ⟨he.1,Or.inr ‹_›,he.2.2⟩ }
  exact ⟨w,rfl,fun x hx r ξ _ => by change f r x ξ = _; simp [f,hx],e⟩

theorem localize [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [SecondCountableTopology G] [BoundarylessManifold U.model U] [LocallyCompactSpace U]
    (cut : cutoffSpec) (path : Path p s) : Nonempty (Family p s) := by
  obtain ⟨K,hk,st,sp,ss,h,ch,sh,ends⟩ := path
  obtain ⟨χ,C,reg,bnd,inv,one,hc,_,stable,zero⟩ :=
    cut (G := G) I U.model K univ hk isOpen_univ (subset_univ _) (fun _ _ _ => mem_univ _)
  have sub : K ⊆ interior C := by
    refine one.trans (interior_mono ?_)
    intro x hx
    by_contra hn
    exact zero_ne_one ((zero x hn).symm.trans hx)
  let τ (t : ℝ) (x : U) := 1 - χ x * (1 - max 0 (min t 1))
  have bound (t x) : τ t x ∈ Icc (0:ℝ) 1 := by
    have h0 : 0 ≤ max 0 (min t 1) := le_max_left _ _
    have h1 : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right (bnd x).1
      (sub_le_self _ h0)).trans (bnd x).2),
      sub_le_self _ (mul_nonneg (bnd x).1 (sub_nonneg.mpr h1))⟩
  have ct : Continuous (fun z : ℝ × U => τ z.1 z.2) := by
    have := reg.continuous
    unfold τ
    fun_prop
  let f : ℝ → ℝ → D.Symb T := fun t r x => (h (τ t x)).s r x
  have joint (l : ℝ → ℝ) (cl : Continuous l) : ContinuousSeam K (fun t => f (l t)) := by
    intro u v
    let F := fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) => (τ (l z.1) z.2.1,z.2)
    have cf : Continuous F :=
      (ct.comp ((cl.comp continuous_fst).prodMk continuous_snd.fst)).prodMk continuous_snd
    apply (ch u v).comp cf.continuousOn
    exact fun z hz => ⟨bound _ _,hz.2⟩
  let w (t : ℝ) : Seam a b := {
    K := K
    compact := hk
    stable := st
    s := f t
    continuous := joint (fun _ => t) continuous_const
    iso := fun x r ξ he => (h (τ t x)).iso _ _ _ (he.mono (sh _ (bound t x)))
    rays := fun x r ξ he => (h (τ t x)).rays _ _ _ (he.mono (sh _ (bound t x)))
    center := fun x hx ξ => (h (τ t x)).center x (mt (@sh _ (bound t x) x) hx) ξ
    invariant := by
      intro g x r ξ he
      have eq : τ t ((backMap I g).f x) = τ t x := by change τ t (g⁻¹ • x) = _; simp only [τ,inv]
      simp only [symbolOrbit,f,eq]
      exact (h (τ t x)).invariant g x r ξ (he.mono (sh _ (bound t x))) }
  obtain ⟨w₀,core,agree,e⟩ := paste hk st sp (w 0) rfl _ isOpen_interior one (by
    intro x hx r ξ he
    change (h (τ 0 x)).s r x ξ = _
    have hx' : χ x = 1 := show x ∈ {y | χ y = 1} from interior_subset hx
    rw [show τ 0 x = 0 by simp [τ,hx']]
    exact (ends x r ξ he).1)
  refine ⟨⟨K,hk,st,sp,ss,C,hc,stable,sub,w₀,core,_,isOpen_interior,one,?_,?_,w,joint id continuous_id,
    fun _ => rfl,?_,?_⟩⟩
  · exact PatchApprox.stableInterior (I := I) (K := {x | χ x = 1}) (fun g x hx => (inv g x).trans hx)
  · intro x hx r ξ he
    by_cases hxK : x ∈ K
    · exact agree x hxK r ξ he
    have edge : Edge K x r ξ := ⟨he.1,Or.inr hxK,he.2.2⟩
    rw [← e x r ξ edge]
    change (h (τ 0 x)).s r x ξ = _
    have hx' : χ x = 1 := show x ∈ {y | χ y = 1} from interior_subset hx
    rw [show τ 0 x = 0 by simp [τ,hx']]
    exact (ends x r ξ edge).1
  · intro x r ξ he
    refine ⟨e x r ξ he,?_⟩
    change (h (τ 1 x)).s r x ξ = _
    rw [show τ 1 x = 1 by simp [τ]]
    exact (ends x r ξ he).2
  · intro t x hx r ξ he
    change (h (τ t x)).s r x ξ = _
    rw [show τ t x = 1 by simp [τ,zero x hx]]
    exact (ends x r ξ he).2

open D01_02 Conjugation
variable {M : Manifold} [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
  {A B : Psi.Summand M} {α : SummandAction (G := G) I A}
  {β : SummandAction (G := G) I B} {i : Inclusion U M} {q : Seam α β}

def restrictAlong {W O : Set U} (f : Along i W a α)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (sub : O ⊆ W) (st : ∀ g : G, ∀ x ∈ O, g • x ∈ O) : Along i O a α :=
  let m : PatchMap (identityBase U) i W a α := ⟨f.f,f.continuous,f.equiv⟩
  let r := PatchApprox.restrictMap m hi sub st
  ⟨r.f,r.continuous,r.equiv⟩

def Family.rebase (d : Family p s) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (e : Extension i d.initial q) : Extension i p q :=
  let st : ∀ g : G, ∀ x ∈ e.W ∩ d.O, g • x ∈ e.W ∩ d.O :=
    fun g x hx => ⟨e.stable g x hx.1,d.stableO g x hx.2⟩
  let back : PatchMap i (identityBase U) e.W α a := ⟨e.back,e.continuous,e.equiv⟩
  let extra : PatchMap i i e.W α β := ⟨e.extra,e.regular,e.intertwine⟩
  { W := e.W ∩ d.O
    opened := e.opened.inter d.opened
    stable := st
    core := fun _ hx => ⟨e.core (d.core.symm ▸ hx),d.near (d.start hx)⟩
    image := e.image.trans (congrArg (i.f '' ·) d.core)
    src := restrictAlong e.src hi inter_subset_left st
    dst := restrictAlong e.dst hi inter_subset_left st
    back := e.back
    retract := fun x hx => e.retract x hx.1
    continuous := fun u v w => (e.continuous u v w).mono (fun _ h => ⟨h.1.1,h.2⟩)
    equiv := (PatchApprox.restrictMap back (fun _ _ => rfl) inter_subset_left st).equiv
    extra := e.extra
    regular := fun u v w => (e.regular u v w).mono (fun _ h => ⟨h.1.1,h.2⟩)
    intertwine := (PatchApprox.restrictMap extra hi inter_subset_left st).equiv
    target := fun x hx => e.target x hx.1
    block := by
      intro x hx r ξ he v w
      rw [← d.agree x hx.2 r ξ he]
      exact e.block x hx.1 r ξ (by rw [d.core]; exact he) v w }

open Neighborhood Neighborhood.Link Excision Stabilize Exterior LocalApprox
variable {W C : Set U} {f : Neighborhood.Frame a W} {t : Neighborhood.Frame b W} {l : Link f t C}
  (d : Neighborhood.Link.Realization l i)

def transport (l : Link f t C) (i : Inclusion U M) (σ : D.Symb T)
    (y : M) (η : Orbit.Raw M) : f.Space × t.Space →ₗ[ℂ] t.Space :=
  moveMatrix i W (fun x => (l.data x).symbol (σ x ((pushEquiv i x).symm η)))
    (LinearMap.snd ℂ _ _) y

def lift (σ : D.Symb T) : d.S.bundle.Symb d.Tgt.bundle :=
  fun y η => (d.Tgt.write y).comp ((transport l i σ y η).comp (d.S.read y))

lemma onImage (σ : D.Symb T) (x : U) (hx : x ∈ W) (ξ : Cotangent U x) :
    transport l i σ (i.f x) (push i x ξ) = (l.data x).symbol (σ x ξ) := by
  unfold transport
  rw [moveMatrix_image _ _ _ _ _ hx]
  exact congrArg (fun z => (l.data x).symbol (σ x z)) ((pushEquiv i x).symm_apply_apply ξ)

lemma lift_image (σ : D.Symb T) (x : U) (hx : x ∈ W) (ξ : Cotangent U x) :
    lift d σ (i.f x) (push i x ξ) = d.liftMap x (σ x ξ) := by
  rw [lift,onImage σ x hx]
  rfl

lemma pullEdge {x : U} {r : ℝ} {ξ : Cotangent U x}
    (he : Edge (i.f '' K) (i.f x) r (push i x ξ)) : Edge K x r ξ :=
  ⟨he.1,he.2.1.imp_right (fun h hk => h ⟨x,hk,rfl⟩),
    he.2.2.imp_right (fun h hz => h (hz ▸ (pushEquiv i x).map_zero))⟩

lemma equivTransport (p : Seam a b) (g : G) (y : M) (r : ℝ) (η : Cotangent M y)
    (he : Edge (i.f '' p.K) y r η) (v : f.Space × t.Space)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    transport l i (p.s r) y η (combined f t g v) =
      t.R g (transport l i (p.s r) (g⁻¹ • y) (push (backMap I g) y η) v) := by
  by_cases hw : y ∈ i.f '' W
  · obtain ⟨x,hx,rfl⟩ := hw
    obtain ⟨ξ,rfl⟩ := (pushEquiv i x).surjective η
    have e := pullEdge (i := i) (ξ := ξ) he
    have comm (u : D.fiber (g⁻¹ • x)) :
        p.s r x ξ (a.act g x u) = b.act g x (p.s r _ (push (backMap I g) x ξ) u) := by
      have h := LinearMap.congr_fun (p.invariant g x r ξ e) (a.act g x u)
      change b.act g x (p.s r (g⁻¹ • x) (push (backMap I g) x ξ)
        (inverseAct a g x (a.act g x u))) = _ at h
      erw [inverseAct_act] at h
      exact h.symm
    erw [natural I hi g x ξ,← hi,onImage _ x hx ξ,onImage _ _ (l.stable _ x hx)]
    change t.i x (p.s r x ξ ((l.data x).back (combined f t g v))) +
      (l.data x).extra (combined f t g v) = _
    erw [l.equivBack g hx,comm,t.embed g x hx,l.equivExtra g hx,← map_add]
    rfl
  have hn : g⁻¹ • y ∉ i.f '' W := by
    rintro ⟨x,hx,h⟩
    exact hw ⟨g • x,l.stable g x hx,by rw [hi,h,smul_inv_smul]⟩
  unfold transport
  rw [moveMatrix_off _ _ _ _ _ hw,moveMatrix_off _ _ _ _ _ hn]
  rfl

lemma readLift (σ : D.Symb T) (y : M) (η : Cotangent M y) (v : d.S.bundle.fiber y) :
    d.Tgt.read y (lift d σ y η v) = transport l i σ y η (d.S.read y v) := by
  simp only [lift,LinearMap.comp_apply,d.Tgt.read_write,d.target]

lemma liftInvariant (p : Seam a b) (g : G) (y : M) (r : ℝ) (η : Cotangent M y)
    (he : Edge (i.f '' p.K) y r η) :
    symbolOrbit d.S.action d.Tgt.action (lift d (p.s r)) g y η = lift d (p.s r) y η := by
  apply LinearMap.ext
  intro v
  let w := inverseAct d.S.action g y v
  have hv : combined f t g (d.S.read _ w) = d.S.read y v := by
    rw [← d.srcRep,← d.S.read_move]
    exact congrArg (d.S.read y) (Control.act_inverseAct d.S.action g y v)
  apply (show Function.LeftInverse (d.Tgt.write y) (d.Tgt.read y) from d.Tgt.write_read y).injective
  change d.Tgt.read _ (d.Tgt.move g y (lift d (p.s r) (g⁻¹ • y) (push (backMap I g) y η) w)) = _
  rw [d.Tgt.read_move,d.dstRep,readLift d _ y η v]
  have e := equivTransport (l := l) p g y r η he (d.S.read _ w) d.eqv
  rw [hv] at e
  exact (congrArg (t.R g) (readLift d (p.s r) (g⁻¹ • y) _ w)).trans e.symm

lemma transportContinuous (σ : ℝ → ℝ → D.Symb T) (hs : ContinuousSeam K σ)
    (u : M) (z : Params M) (hz : z ∈ domain A B (i.f '' K) u)
    (hw : z.2.1 ∈ i.f '' W) (v : f.Space × t.Space) :
    ContinuousWithinAt (fun y : Params M =>
      transport l i (σ y.1 y.2.2.1) y.2.1 (cov u y.2.1 y.2.2.2) v)
      (domain A B (i.f '' K) u) z := by
  obtain ⟨x,hx,ex⟩ := hw
  letI : Nonempty U := ⟨x⟩
  let g := Function.invFun i.f
  have hg : Function.LeftInverse g i.f := Function.leftInverse_invFun i.embedding.injective
  have eg : g z.2.1 = x := ex ▸ hg x
  let X := fun y : Params M => g y.2.1
  have cx : ContinuousAt X z :=
    (show ContinuousAt g z.2.1 by rw [← ex]; exact (i.smoothInverse hg x).continuousAt).comp (f := fun y : Params M => y.2.1)
      continuous_snd.fst.continuousAt
  let F := fun y : Params M => (y.1,X y,y.2.2.1,pullCoords i u x (X y,y.2.2.2))
  have ox : X z ∈ operatorPatch D.B T.B x := by
    change g z.2.1 ∈ _
    rw [eg]
    exact ⟨⟨mem_extChartAt_source x,D.B.covers x⟩,T.B.covers x⟩
  have wx : X z ∈ W := by change g z.2.1 ∈ W; rw [eg]; exact hx
  have hu : i.f (X z) ∈ chartDomain u := by
    change i.f (g z.2.1) ∈ _
    rw [eg,ex]
    exact hz.2.1.1.1
  have cp := (pullCoords_smooth i u x (X z,z.2.2.2) hu ox.1.1).continuousAt
  have cf : ContinuousAt F z :=
    continuous_fst.continuousAt.prodMk (cx.prodMk
      (continuous_snd.snd.fst.continuousAt.prodMk
        (cp.comp (f := fun y : Params M => (X y,y.2.2.2))
          (cx.prodMk continuous_snd.snd.snd.continuousAt))))
  let O := {y : Params M | X y ∈ operatorPatch D.B T.B x ∧ y.2.1 ∈ i.f '' W}
  have ho : O ∈ 𝓝 z := inter_mem (cx ((chartOpen D T x).mem_nhds ox))
    (continuous_snd.fst.continuousAt ((i.embedding.isOpenMap W l.opened).mem_nhds ⟨x,hx,ex⟩))
  have hm : MapsTo F (domain A B (i.f '' K) u ∩ O) (domain D T K x) := by
    rintro ⟨τ,y,r,η⟩ ⟨hy,hxy,w,_,rfl⟩
    refine ⟨hy.1,hxy,?_⟩
    change Edge K (g (i.f w)) r (cov x _ (pullCoords i u x (g (i.f w),η)))
    rw [hg w,pullCoords_eq i u x (w,η)]
    apply pullEdge (i := i)
    change Edge (i.f '' K) (i.f w) r (pushEquiv i w ((pushEquiv i w).symm (cov u (i.f w) η)))
    rw [LinearEquiv.apply_symm_apply]
    exact hy.2.2
  have cm : ContinuousWithinAt (symMatrix σ x x) (domain D T K x) (F z) :=
    continuousWithinAt_clm_apply.mpr fun b => hs x b _ (hm ⟨hz,mem_of_mem_nhds ho⟩)
  have cb := (Neighborhood.Link.Realization.back_coord (l := l) x v (X z) wx ox.1.2).continuousAt.comp cx
  have ca := (cm.comp cf.continuousWithinAt hm).clm_apply cb.continuousWithinAt
  let E := fun w => ((t.i w).comp (Exterior.proj T x w)).toContinuousLinearMap.restrictScalars ℝ
  have ce : ContinuousAt E (X z) := continuousAt_clm_apply.mpr fun b =>
    (t.incl x b (X z) wx ox.2).continuousAt
  have cr := ((ce.comp cx).continuousWithinAt.clm_apply ca).add
    (((l.smoothExtra v (X z) wx).continuousAt.comp cx).continuousWithinAt)
  apply (continuousWithinAt_inter ho).mp
  refine cr.congr_of_eventuallyEq_of_mem ?_ ⟨hz,mem_of_mem_nhds ho⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rcases y with ⟨τ,y,r,η⟩
  obtain ⟨w,hw,rfl⟩ := show y ∈ i.f '' W from hy.2.2
  change transport l i (σ τ r) (i.f w) (cov u (i.f w) η) v =
    t.i (g (i.f w)) (Exterior.proj T x (g (i.f w)) (Exterior.incl T x (g (i.f w))
      (σ τ r (g (i.f w)) (cov x (g (i.f w)) (pullCoords i u x (g (i.f w),η)))
        (Exterior.proj D x (g (i.f w)) (Exterior.incl D x (g (i.f w)) ((l.data (g (i.f w))).back v)))))) +
          (l.data (g (i.f w))).extra v
  unfold transport
  rw [hg w,Exterior.retract,Exterior.retract,pullCoords_eq i u x (w,η),
    moveMatrix_image _ _ _ _ _ hw]
  rfl

open Neighborhood.ImageData
lemma liftCoord (σ : D.Symb T) (u y : M) (η : Cotangent M y)
    (v : LocalTriple.MatrixModel.V (Module.finrank ℂ (f.Space × t.Space))) :
    d.Tgt.bundle.B.coord u y (extendSym (lift d σ) y η
      ((d.S.bundle.B.coord u y).symm v)) =
    coord t.Space (transport l i σ y η (d.S.P y ((coord _).symm v))) := by
  obtain ⟨w,rfl⟩ := (coord (f.Space × t.Space)).surjective v
  change (lift d σ y η (d.S.write y w)).val = _
  rw [Neighborhood.Link.Realization.Image_val d.Tgt,readLift,d.S.read_write,LinearEquiv.symm_apply_apply]

def Tail (l : Link f t C) (K : Set U) (σ : ℝ → D.Symb T) : Prop :=
  ∀ x ∉ C, ∀ r ξ, Edge K x r ξ → σ r x ξ = l.m x

lemma transportFar {σ : ℝ → D.Symb T} (out : Tail l K σ)
    {y : M} (hy : y ∉ i.f '' C) {r : ℝ} {η : Cotangent M y}
    (he : Edge (i.f '' K) y r η) :
    transport l i (σ r) y η = LinearMap.snd ℂ _ _ := by
  by_cases hw : y ∈ i.f '' W
  · obtain ⟨x,hx,rfl⟩ := hw
    obtain ⟨ξ,rfl⟩ := (pushEquiv i x).surjective η
    have hn : x ∉ C := fun h => hy ⟨x,h,rfl⟩
    erw [onImage _ _ hx ξ,out x hn r ξ (pullEdge (i := i) he)]
    exact l.mapFar x hx hn
  exact moveMatrix_off _ _ _ _ _ hw

lemma liftContinuous (σ : ℝ → ℝ → D.Symb T) (hs : ContinuousSeam K σ)
    (out : ∀ τ, Tail l K (σ τ)) :
    ContinuousSeam (i.f '' K) (fun τ r => lift d (σ τ r)) := by
  intro u v z hz
  let w := (coord (f.Space × t.Space)).symm v
  let Z := domain d.S.bundle d.Tgt.bundle (i.f '' K) u
  let F := fun y : Params M =>
    (transport l i (σ y.1 y.2.2.1) y.2.1 (cov u y.2.1 y.2.2.2)).toContinuousLinearMap
  have cf : ContinuousWithinAt F Z z := by
    apply continuousWithinAt_clm_apply.mpr
    intro b
    by_cases hw : z.2.1 ∈ i.f '' W
    · exact transportContinuous (A := d.S.bundle) (B := d.Tgt.bundle) σ hs u z hz hw b
    have hn : z.2.1 ∉ i.f '' C := fun h => hw (image_mono l.sub h)
    have ho := (l.compact.image i.embedding.continuous).isClosed.isOpen_compl
    refine (continuousWithinAt_const (b := b.2)).congr_of_eventuallyEq_of_mem ?_ hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((ho.preimage continuous_snd.fst).mem_nhds (x := z) hn)] with y hy h
    exact LinearMap.congr_fun (transportFar (out _) h hy.2.2) b
  have cg : ContinuousAt (fun y : Params M => d.S.P y.2.1 w) z :=
    (d.S.smooth w _).continuousAt.comp continuous_snd.fst.continuousAt
  have cr := ((coord t.Space).toLinearMap.toContinuousLinearMap.continuous.continuousAt.comp_continuousWithinAt
    (cf.clm_apply cg.continuousWithinAt))
  apply cr.congr_of_eventuallyEq_of_mem _ hz
  exact Filter.Eventually.of_forall fun y => liftCoord d _ _ _ _ _

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
def ambient (p : Seam a b) (sub : p.K ⊆ C) (out : Tail l p.K p.s) :
    Seam d.S.action d.Tgt.action where
  K := i.f '' p.K
  compact := p.compact.image i.embedding.continuous
  stable := PatchApprox.imageStable i d.eqv p.stable
  s r := lift d (p.s r)
  continuous := liftContinuous d _ p.continuous (fun _ => out)
  invariant := liftInvariant d p
  center := by
    intro y hy η
    by_cases hw : y ∈ i.f '' W
    · obtain ⟨x,hx,rfl⟩ := hw
      have hn : x ∉ p.K := fun h => hy ⟨x,h,rfl⟩
      unfold lift transport
      rw [moveMatrix_image _ _ _ _ _ hx,moveMatrix_image _ _ _ _ _ hx,
        p.center x hn,p.center x hn ((pushEquiv i x).symm 0)]
    unfold lift transport
    rw [moveMatrix_off _ _ _ _ _ hw,moveMatrix_off _ _ _ _ _ hw]
  rays := by
    intro y r η he c hc
    by_cases hw : y ∈ i.f '' W
    · obtain ⟨x,hx,rfl⟩ := hw
      obtain ⟨ξ,rfl⟩ := (pushEquiv i x).surjective η
      rw [← map_smul]
      erw [lift_image d _ x hx (c • ξ),lift_image d _ x hx ξ,
        p.rays x r ξ (pullEdge (i := i) he) c hc]
    unfold lift transport
    rw [moveMatrix_off _ _ _ _ _ hw,moveMatrix_off _ _ _ _ _ hw]
  iso := by
    intro y r η he
    by_cases hw : y ∈ i.f '' W
    · obtain ⟨x,hx,rfl⟩ := hw
      obtain ⟨ξ,rfl⟩ := (pushEquiv i x).surjective η
      erw [lift_image d _ x hx ξ]
      exact d.iso hx _ (p.iso x r ξ (pullEdge (i := i) he))
    have hn : y ∉ i.f '' C := fun h => hw (image_mono l.sub h)
    have eq : d.S.P y = tailMap f t := by rw [d.source]; exact (l.exterior i y hn).1
    let j := fun w => d.S.write y (0,d.Tgt.read y w)
    have h (v) : d.Tgt.read y (lift d (p.s r) y η v) = (d.S.read y v).2 := by
      rw [readLift,transportFar out hn he]; rfl
    constructor
    · apply Function.LeftInverse.injective (g := j)
      intro v
      unfold j
      rw [h]
      change d.S.write y (tailMap f t (d.S.read y v)) = _
      rw [← eq,d.S.fixed,d.S.write_read]
    · apply Function.RightInverse.surjective (g := j)
      intro v
      apply (show Function.LeftInverse (d.Tgt.write y) (d.Tgt.read y) from d.Tgt.write_read y).injective
      rw [h]
      unfold j
      rw [d.S.read_write,eq]
      rfl

lemma extendAmbient (p : Seam a b) (sub : p.K ⊆ C) (st : ∀ g : G, ∀ x ∈ C, g • x ∈ C)
    (out : Tail l p.K p.s) : Nonempty (Extension i p (ambient d p sub out)) := by
  obtain ⟨p',_,hk,es⟩ := p.enlarge l.compact st sub
  obtain ⟨q',_,hk',es'⟩ := (ambient d p sub out).enlarge (l.compact.image i.embedding.continuous)
    (PatchApprox.imageStable i d.eqv st) (image_mono sub)
  let e := d.extension p' q' hk (by rw [hk,hk']) (by
    intro x hx r ξ _
    rw [es,es']
    exact lift_image d _ _ hx _)
  exact ⟨{ W := W
           opened := l.opened
           stable := l.stable
           core := sub.trans l.sub
           image := rfl
           src := d.srcAlong
           dst := d.dstAlong
           back := d.back
           retract := e.retract
           continuous := e.continuous
           equiv := e.equiv
           extra := d.extra
           regular := e.regular
           intertwine := e.intertwine
           target := e.target
           block := by
             intro x hx r ξ _ v w
             change lift d (p.s r) (i.f x) (push i x ξ) (d.src x v + w.val) = _
             rw [lift_image d _ _ hx]
             exact d.block hx _ v w }⟩

lemma equalLift {σ τ : D.Symb T} (r : ℝ)
    (eq : ∀ x ξ, Edge K x r ξ → σ x ξ = τ x ξ)
    (y : M) (η : Cotangent M y) (he : Edge (i.f '' K) y r η) :
    lift d σ y η = lift d τ y η := by
  by_cases hw : y ∈ i.f '' W
  · obtain ⟨x,hx,rfl⟩ := hw
    obtain ⟨ξ,rfl⟩ := (pushEquiv i x).surjective η
    erw [lift_image d σ x hx ξ,lift_image d τ x hx ξ,eq x ξ (pullEdge (i := i) he)]
  unfold lift transport
  rw [moveMatrix_off _ _ _ _ _ hw,moveMatrix_off _ _ _ _ _ hw]

lemma Family.liftPath (z : Family p s) (hc : z.C = C) (hs : Tail l s.K s.s) :
    ∃ q r : Seam d.S.action d.Tgt.action,
      Nonempty (Extension i p q) ∧ Nonempty (Extension i s r) ∧ Path q r := by
  subst C
  have sub := z.sub.trans interior_subset
  have st (τ : ℝ) : Tail l z.K (z.h τ).s := by
    intro x hx r ξ he
    exact (z.outside τ x hx r ξ he).trans (hs x hx r ξ (he.mono z.finish))
  have h₀ : Tail l z.initial.K z.initial.s := by
    intro x hx r ξ he
    have h : Edge z.K x r ξ := ⟨he.1,Or.inr (mt (@sub x) hx),he.2.2⟩
    exact (z.ends _ _ _ h).1.symm.trans (st 0 _ hx _ _ h)
  have s₀ : z.initial.K ⊆ z.C := by rw [z.core]; exact z.start.trans sub
  have s₁ := z.finish.trans sub
  let w (τ : ℝ) := ambient d (z.h τ) (by rw [z.support]; exact sub)
    (by rw [z.support]; exact st τ)
  obtain ⟨e⟩ := extendAmbient d z.initial s₀ z.invariant h₀
  refine ⟨ambient d z.initial s₀ h₀,ambient d s s₁ hs,⟨z.rebase d.eqv e⟩,
    extendAmbient d s s₁ z.invariant hs,i.f '' z.K,z.compact.image i.embedding.continuous,
    PatchApprox.imageStable i d.eqv z.stable,image_mono (z.core.symm ▸ z.start),
    image_mono z.finish,w,liftContinuous d _ z.joint st,?_,?_⟩
  · intro τ _
    exact image_mono (show (z.h τ).K ⊆ z.K by rw [z.support])
  · intro y r η he
    exact ⟨equalLift d r (fun x ξ h => (z.ends x r ξ h).1) y η he,
      equalLift d r (fun x ξ h => (z.ends x r ξ h).2) y η he⟩

theorem closedPair (cut : cutoffSpec) (split : splittingSpec)
    {ι : Type} [Fintype ι] (ρ : G → Matrix ι ι ℝ)
    (hc : ∀ i j, Continuous (fun g => ρ g i j)) (hm : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hi : Function.Injective ρ) (hM : Closed M) (i : Inclusion U M)
    (eqv : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (path : Path p s) (smooth : SmoothFlat s) :
    ∃ (A B : Psi.Summand M) (α : SummandAction (G := G) I A)
      (β : SummandAction (G := G) I B) (q r : Seam α β),
      Nonempty (Extension i p q) ∧ Nonempty (Extension i s r) ∧ Path q r := by
  let : CompactSpace M := hM.1
  let : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  let : BoundarylessManifold U.model U := openBoundary i hM (fun h => i.smoothInverse h)
  obtain ⟨z⟩ := localize cut path
  obtain ⟨flat,_,m,n,sm,sn,out⟩ := smooth
  obtain ⟨W,ho,sub,_,st,⟨f⟩,⟨t⟩⟩ := commonFrames cut split ρ hc hm hi a b z.buffer
  have ss := z.finish.trans (z.sub.trans interior_subset)
  let link : Link f t z.C := {
    opened := ho
    stable := st
    sub := sub
    compact := z.buffer
    m := m
    n := n
    left := fun x _ h => (out x (mt (@ss x) h)).2.1
    right := fun x _ h => (out x (mt (@ss x) h)).2.2
    equivM := fun g x _ => sm.1 g x
    equivN := fun g x _ => sn.1 g x
    smoothM := f.mapSmooth t sm
    smoothN := t.mapSmooth f sn }
  have ht : Tail link s.K s.s := by
    intro x hx r ξ he
    have hn := mt (@ss x) hx
    exact (flat x hn r ξ he).trans (out x hn).1
  let data := link.realize i (fun h => i.smoothInverse h) eqv
  exact ⟨_,_,data.S.action,data.Tgt.action,z.liftPath data rfl ht⟩
end Collar

namespace Generators
open D01_02 Exterior Conjugation Filter Topology
variable {M N : Manifold} [MulAction G M] [MulAction G N]
  [ContMDiffSMul I M.model ∞ G M] [ContMDiffSMul I N.model ∞ G N]
  {A B : Psi.Summand M} {C E : Psi.Summand N}
  {α : SummandAction (G := G) I A} {β : SummandAction (G := G) I B}
  {γ : SummandAction (G := G) I C} {δ : SummandAction (G := G) I E}
  {i : Inclusion U M} {j : Inclusion U N} {W : Set U}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  {R : G → Z → Z}

/-- Constant parameters generate sections over the patch. -/
structure Fields (i : Inclusion U M) (W : Set U) (α : SummandAction (G := G) I A)
    (R : G → Z → Z) where
  f : ∀ x, Z →ₗ[ℂ] A.fiber (i.f x)
  cont : ∀ y v x, x ∈ W → i.f x ∈ A.B.patch y →
    ContinuousAt (fun w => A.B.coord y (i.f w) (f w v).val) x
  equiv : ∀ g x, x ∈ W → ∀ v (s : ∀ y, A.fiber y),
    s (i.f (g⁻¹ • x)) = f _ v → f x (R g v) = α.act g (i.f x) (s _)

lemma sectionAt (i : Inclusion U M) (v : ∀ x, A.fiber (i.f x)) :
    ∃ s : ∀ y, A.fiber y, ∀ x, s (i.f x) = v x := by
  classical
  have hs (y : M) : ∃ z : A.fiber y, ∀ x, ∀ e : i.f x = y, z = moveFiber A e (v x) := by
    by_cases h : ∃ x, i.f x = y
    · obtain ⟨x,rfl⟩ := h
      refine ⟨v x,fun t ht => ?_⟩
      obtain rfl := i.embedding.injective ht
      rfl
    · exact ⟨0,fun x e => (h ⟨x,e⟩).elim⟩
  choose s he using hs
  exact ⟨s,fun x => he _ x rfl⟩

variable (u : Fields i W α R) (v : Fields j W γ R)
def Fields.post (u : Fields i W α R) (m : PatchMap i j W α γ)
    (ho : IsOpen W) (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x) : Fields j W γ R where
  f x := (m.f x).comp (u.f x)
  cont := by
    intro z w x hx hz
    let y := i.f x
    let P (r : U) := ((incl C z (j.f r)).comp
      ((m.f r).comp (Exterior.proj A y (i.f r)))).toContinuousLinearMap
    have cp : ContinuousAt P x := by
      apply continuousAt_clm_apply.mpr
      intro b
      exact (m.continuous y z b).continuousAt ((ho.inter
        (((A.B.opened y).preimage i.embedding.continuous).inter
          ((C.B.opened z).preimage j.embedding.continuous))).mem_nhds ⟨hx,A.B.covers y,hz⟩)
    apply (cp.clm_apply (u.cont y w x hx (A.B.covers y))).congr_of_eventuallyEq
    filter_upwards with r
    change _ = incl C z _ (m.f r (Exterior.proj A y _ (incl A y _ (u.f r w))))
    rw [retract]
    rfl
  equiv := by
    intro g x hx w s hs
    obtain ⟨a,ha⟩ := sectionAt i (A := A) (fun y => u.f y w)
    rw [LinearMap.comp_apply,u.equiv g x hx w a (ha _)]
    exact m.atPoint hj g x hx a s (by rw [ha]; exact hs)

def Fields.add (u v : Fields i W α R) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    Fields i W α R where
  f x := u.f x + v.f x
  cont := by
    intro y w x hx hy
    simp only [LinearMap.add_apply,Submodule.coe_add,map_add]
    exact (u.cont y w x hx hy).add (v.cont y w x hx hy)
  equiv := by
    intro g x hx w s hs
    obtain ⟨a,ha⟩ := sectionAt i (A := A) (fun y => u.f y w)
    obtain ⟨b,hb⟩ := sectionAt i (A := A) (fun y => v.f y w)
    rw [LinearMap.add_apply,u.equiv g x hx w a (ha _),v.equiv g x hx w b (hb _),← map_add]
    apply congrArg
    rw [← hi,ha,hb,hs]
    rfl

def Fields.neg (u : Fields i W α R) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    Fields i W α R where
  f x := -u.f x
  cont := by
    intro y w x hx hy
    simp only [LinearMap.neg_apply,Submodule.coe_neg,map_neg]
    exact (u.cont y w x hx hy).neg
  equiv := by
    intro g x hx w s hs
    obtain ⟨a,ha⟩ := sectionAt i (A := A) (fun y => u.f y w)
    rw [LinearMap.neg_apply,u.equiv g x hx w a (ha _),← map_neg]
    apply congrArg
    rw [← hi,ha,hs]
    rfl

lemma Fields.descend (ho : IsOpen W)
    (sur : ∀ x ∈ W, Function.Surjective (u.f x))
    (m : ∀ x, A.fiber (i.f x) →ₗ[ℂ] C.fiber (j.f x))
    (hm : ∀ x ∈ W, ∀ z, m x (u.f x z) = v.f x z) (y : M) (z : N) (w : V A.B.rank) :
    ContinuousOn (fun x => C.B.coord z (j.f x)
      (m x (A.project _ ((A.B.coord y (i.f x)).symm w))).val)
      (W ∩ (i.f ⁻¹' A.B.patch y ∩ j.f ⁻¹' C.B.patch z)) := by
  intro x hx
  let J (r : U) := incl A y (i.f r)
  let L (r : U) := Exterior.proj A y (i.f r)
  let P (r : U) := ((J r).comp (L r)).toContinuousLinearMap
  let F (r : U) := ((J r).comp (u.f r)).toContinuousLinearMap
  let H (r : U) := ((incl C z (j.f r)).comp (v.f r)).toContinuousLinearMap
  have cp : ContinuousAt P x := continuousAt_clm_apply.mpr fun b =>
    ((smoothProjection α y _ hx.2.1 b).comp x (i.smooth x)).continuousAt
  have cf : ContinuousAt F x := continuousAt_clm_apply.mpr fun b => u.cont y b x hx.1 hx.2.1
  have ch : ContinuousAt H x := continuousAt_clm_apply.mpr fun b => v.cont z b x hx.1 hx.2.2
  obtain ⟨s,hs⟩ := (u.f x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (sur x hx.1))
  let B := (s.comp (L x)).toContinuousLinearMap
  let K (r : U) := (1 : V A.B.rank →L[ℂ] V A.B.rank) - P r + (F r).comp B
  have ck : ContinuousAt K x := by
    apply continuousAt_clm_apply.mpr
    intro b
    exact (continuousAt_const.sub (cp.clm_apply continuousAt_const)).add (cf.clm_apply continuousAt_const)
  have kx : K x = 1 := by
    apply ContinuousLinearMap.ext
    intro b
    change b - J x (L x b) + J x (u.f x (s (L x b))) = b
    rw [show u.f x (s (L x b)) = L x b from LinearMap.congr_fun hs _,sub_add_cancel]
  have ci : ContinuousAt Ring.inverse (K x) := by
    rw [kx]
    exact (contDiffAt_ringInverse (n := ∞) ℝ (1 : (V A.B.rank →L[ℂ] V A.B.rank)ˣ)).continuousAt
  have cv := (ci.comp ck).clm_apply (cp.clm_apply (continuousAt_const (y := w)))
  apply ContinuousAt.continuousWithinAt
  apply (ch.clm_apply (B.continuous.continuousAt.comp cv)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx.1,ck.eventually
    (Units.isOpen.eventually_mem (show IsUnit (K x) by rw [kx]; exact isUnit_one))] with r hr hk
  let b := Ring.inverse (K r) (P r w)
  have eq : K r b = P r w :=
    congrArg (fun a : V A.B.rank →L[ℂ] V A.B.rank => a (P r w)) (Ring.mul_inverse_cancel _ hk)
  have e := congrArg (L r) eq
  change L r (b - J r (L r b) + J r (u.f r (B b))) = L r (J r (L r w)) at e
  have re (a) : L r (J r a) = a := retract A y _ _
  rw [map_add,map_sub,re,re,re,sub_self,zero_add] at e
  change incl C z _ (m r (L r w)) = incl C z _ (v.f r (B b))
  rw [← e,hm r hr]

lemma Fields.mapExists (ho : IsOpen W) (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (sur : ∀ x ∈ W, Function.Surjective (u.f x))
    (ker : ∀ x ∈ W, ∀ z, u.f x z = 0 → v.f x z = 0) :
    ∃ m : PatchMap i j W α γ, ∀ x ∈ W, ∀ z, m.f x (u.f x z) = v.f x z := by
  classical
  have ex (x : U) : ∃ m : A.fiber (i.f x) →ₗ[ℂ] C.fiber (j.f x),
      x ∈ W → ∀ z, m (u.f x z) = v.f x z := by
    by_cases hx : x ∈ W
    · obtain ⟨s,hs⟩ := (u.f x).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (sur x hx))
      refine ⟨(v.f x).comp s,fun _ z => ?_⟩
      have e := ker x hx (s (u.f x z) - z) (by
        rw [map_sub,show u.f x (s (u.f x z)) = u.f x z from LinearMap.congr_fun hs _,sub_self])
      rw [map_sub] at e
      exact sub_eq_zero.mp e
    exact ⟨0,fun h => (hx h).elim⟩
  choose m hm using ex
  refine ⟨⟨m,u.descend v ho sur m hm,?_⟩,hm⟩
  intro g x hx a b h
  obtain ⟨w,hw⟩ := sur _ (st g⁻¹ x hx) (a _)
  rw [← u.equiv g x hx w a hw.symm,hm x hx,v.equiv g x hx w b]
  rw [h _ (st g⁻¹ x hx),← hw,hm _ (st g⁻¹ x hx)]

lemma Fields.compare (ho : IsOpen W) (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (su : ∀ x ∈ W, Function.Surjective (u.f x))
    (sv : ∀ x ∈ W, Function.Surjective (v.f x))
    (ker : ∀ x ∈ W, ∀ z, u.f x z = 0 ↔ v.f x z = 0) :
    ∃ m : PatchEquiv i j W α γ, ∀ x ∈ W, ∀ z, m.toMap.f x (u.f x z) = v.f x z := by
  obtain ⟨m,hm⟩ := u.mapExists v ho st hi su (fun x hx z => (ker x hx z).mp)
  obtain ⟨n,hn⟩ := v.mapExists u ho st hj sv (fun x hx z => (ker x hx z).mpr)
  refine ⟨⟨m,n,?_,?_⟩,hm⟩
  · intro x hx w
    obtain ⟨z,rfl⟩ := su x hx w
    rw [hm x hx,hn x hx]
  · intro x hx w
    obtain ⟨z,rfl⟩ := sv x hx w
    rw [hn x hx,hm x hx]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {S : G → X → X}

def pair (S : G → X → X) (R : G → Z → Z) : G → X × Z → X × Z :=
  fun g z => (S g z.1,R g z.2)

def Fields.join (u : Fields i W α S) (v : Fields i W α R)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) : Fields i W α (pair S R) :=
  let l : Fields i W α (pair S R) :=
    ⟨fun x => (u.f x).comp (LinearMap.fst ℂ X Z),fun y w => u.cont y w.1,
      fun g x hx w => u.equiv g x hx w.1⟩
  let r : Fields i W α (pair S R) :=
    ⟨fun x => (v.f x).comp (LinearMap.snd ℂ X Z),fun y w => v.cont y w.2,
      fun g x hx w => v.equiv g x hx w.2⟩
  l.add r hi

open Neighborhood
abbrev rep (f : Neighborhood.Frame a W) (g : G) : f.Space → f.Space := f.R g

def base (f : Neighborhood.Frame a W) : Fields (identityBase U) W a (rep f) where
  f := f.r
  cont y v x hx hy := (f.proj y v x hx hy).continuousAt
  equiv := by
    intro g x hx v s hs
    exact (f.retract g x hx v).trans (congrArg (a.act g x) hs.symm)

def arrow (m : SmoothArrow α β) (i : Inclusion U M) (W : Set U) (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) : PatchMap i i W α β where
  f x := m.f (i.f x)
  continuous := fun u v w x hx =>
    ((m.regular u v w _ hx.2.1 hx.2.2).comp x (i.smooth x)).continuousAt.continuousWithinAt
  equiv := by
    intro g x hx s t h
    rw [m.equiv]
    apply congrArg
    rw [← hi,h]
    exact st _ _ hx

/-- Embed each ambient source in the same representation space. -/
structure Room (α : SummandAction (G := G) I A) (P : Representation ℂ G Z) where
  inc : ∀ y, A.fiber y →ₗ[ℂ] Z
  ret : ∀ y, Z →ₗ[ℂ] A.fiber y
  left : ∀ y, Function.LeftInverse (ret y) (inc y)
  proj : ∀ v y, ContMDiffAt M.model 𝓘(ℝ,Z) ∞ (fun z => inc z (ret z v)) y
  reg : ∀ y v x, x ∈ A.B.patch y →
    ContinuousAt (fun z => A.B.coord y z (ret z v).val) x
  orbit : ∀ v, ContMDiff I 𝓘(ℝ,Z) ∞ (fun g => P g v)
  comm : ∀ g y v, ret y (P g v) = α.act g y (ret _ v)
  embed : ∀ g y v, inc y (α.act g y v) = P g (inc _ v)

def prodRep (P : Representation ℂ G Z) (Q : Representation ℂ G X) :
    Representation ℂ G (Z × X) where
  toFun g := (P g).prodMap (Q g)
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' g h := by rw [map_mul,map_mul]; rfl

def leftRoom (u : Neighborhood.Frame α univ) (v : Neighborhood.Frame γ univ) :
    Room α (prodRep u.R v.R) where
  inc y := (LinearMap.inl ℂ _ _).comp (u.i y)
  ret y := (u.r y).comp (LinearMap.fst ℂ _ _)
  left y w := u.left y (mem_univ _) w
  proj z y := (u.smoothProj z.1 y (mem_univ _)).prodMk_space contMDiffAt_const
  reg y z x hx := (u.proj y z.1 x (mem_univ _) hx).continuousAt
  orbit := fun z => (u.smooth z.1).prodMk_space (v.smooth z.2)
  comm g y z := u.retract g y (mem_univ _) z.1
  embed g y w := Prod.ext (u.embed g y (mem_univ _) w) (map_zero (v.R g)).symm

def rightRoom (u : Neighborhood.Frame α univ) (v : Neighborhood.Frame γ univ) :
    Room γ (prodRep u.R v.R) where
  inc y := (LinearMap.inr ℂ _ _).comp (v.i y)
  ret y := (v.r y).comp (LinearMap.snd ℂ _ _)
  left y w := v.left y (mem_univ _) w
  proj z y := contMDiffAt_const.prodMk_space (v.smoothProj z.2 y (mem_univ _))
  reg y z x hx := (v.proj y z.2 x (mem_univ _) hx).continuousAt
  orbit := fun z => (u.smooth z.1).prodMk_space (v.smooth z.2)
  comm g y z := v.retract g y (mem_univ _) z.2
  embed g y w := Prod.ext (map_zero (u.R g)).symm (v.embed g y (mem_univ _) w)

variable {P : Representation ℂ G Z} (r : Room α P) (f : Neighborhood.Frame a W)

def padding : ImageData I G M (Z × f.Space) where
  P y := (LinearMap.id - (r.inc y).comp (r.ret y)).prodMap LinearMap.id
  R := prodRep P f.R
  idem y z := by
    change (z.1 - r.inc y (r.ret y z.1) - r.inc y (r.ret y (z.1 - r.inc y (r.ret y z.1))),z.2) =
      (z.1 - r.inc y (r.ret y z.1),z.2)
    rw [map_sub,r.left y,sub_self,map_zero,sub_zero]
  smooth z y := (contMDiffAt_const.sub (r.proj z.1 y)).prodMk_space contMDiffAt_const
  orbit z := (r.orbit z.1).prodMk_space (f.smooth z.2)
  comm g y z := by
    change (P g z.1 - r.inc y (r.ret y (P g z.1)),f.R g z.2) =
      (P g (z.1 - r.inc (g⁻¹ • y) (r.ret (g⁻¹ • y) z.1)),f.R g z.2)
    rw [r.comm,r.embed,map_sub]

abbrev params (P : Representation ℂ G Z) (f : Neighborhood.Frame a W) (g : G) :
    Z × f.Space → Z × f.Space := fun w => (P g w.1,f.R g w.2)

def projected (i : Inclusion U M) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    Fields i W α (params P f) where
  f x := (r.ret (i.f x)).comp (LinearMap.fst ℂ _ _)
  cont y z x _ hx := (r.reg y z.1 _ hx).comp i.embedding.continuous.continuousAt
  equiv := by
    intro g x hx z s hs
    apply (r.comm g (i.f x) z.1).trans
    apply congrArg
    rw [← hi]
    exact hs.symm

variable (B₀ : Fields (identityBase U) W a (params P f))

abbrev vals (x : U) : Z × f.Space →ₗ[ℂ] D.fiber x := B₀.f x

def adjust (x : U) : Z × f.Space →ₗ[ℂ] Z × f.Space :=
  (LinearMap.fst ℂ Z f.Space).prod
    (LinearMap.snd ℂ Z f.Space +
      (f.i x).comp (vals f B₀ x - (f.r x).comp (LinearMap.snd ℂ _ _)))

lemma adjust_cont (z : Z × f.Space) (x : U) (hx : x ∈ W) :
    ContinuousAt (fun w => adjust f B₀ w z) x := by
  let F := fun w => ((f.i w).comp (Exterior.proj D x w)).toContinuousLinearMap
  have c : ContinuousAt F x :=
    continuousAt_clm_apply.mpr fun v => (f.incl x v x hx (D.B.covers x)).continuousAt
  have h := c.clm_apply (B₀.cont x z x hx (D.B.covers x))
  have e : ContinuousAt (fun w => f.i w (vals f B₀ w z)) x := by
    apply h.congr_of_eventuallyEq
    filter_upwards with w
    change _ = f.i w (Exterior.proj D x w (incl D x w (vals f B₀ w z)))
    erw [retract]
  apply (continuousAt_const (y := z.1) |>.prodMk
    ((continuousAt_const (y := z.2)).add (e.sub (f.smoothProj z.2 x hx).continuousAt))).congr_of_eventuallyEq
  filter_upwards with w
  change (z.1,z.2 + f.i w (vals f B₀ w z - f.r w z.2)) = _
  rw [map_sub]
  rfl

lemma adjust_comm (g : G) (z : Z × f.Space) (x : U) (hx : x ∈ W) :
    adjust f B₀ x (params P f g z) = params P f g (adjust f B₀ (g⁻¹ • x) z) := by
  have e := B₀.equiv g x hx z (fun w => vals f B₀ w z) rfl
  change vals f B₀ x (params P f g z) = a.act g x (vals f B₀ (g⁻¹ • x) z) at e
  change (P g z.1, f.R g z.2 + f.i x (vals f B₀ x (params P f g z) - f.r x (f.R g z.2))) =
    (P g z.1,f.R g (z.2 + f.i (g⁻¹ • x) (vals f B₀ (g⁻¹ • x) z - f.r _ z.2)))
  rw [e,f.retract g x hx,← map_sub,f.embed g x hx,map_add]

def supplement (i : Inclusion U M) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    Fields i W (padding r f).action (params P f) where
  f x := ((padding r f).write (i.f x)).comp (adjust f B₀ x)
  cont := by
    intro y z x hx _
    let d := padding r f
    have cp : ContinuousAt (fun w => (d.P (i.f w)).toContinuousLinearMap) x :=
      continuousAt_clm_apply.mpr fun b =>
        ((d.smooth b _).continuousAt.comp i.embedding.continuous.continuousAt)
    have c := (ImageData.coord (Z × f.Space)).toLinearMap.toContinuousLinearMap.continuous.continuousAt.comp
      (cp.clm_apply (adjust_cont f B₀ z x hx))
    apply c.congr_of_eventuallyEq
    filter_upwards with w
    change (d.write (i.f w) (adjust f B₀ w z)).val = ImageData.coord _ (d.P _ (adjust f B₀ w z))
    rw [Link.Realization.Image_val d,d.read_write]
  equiv := by
    intro g x hx z s hs
    let d := padding r f
    apply (show Function.LeftInverse (d.write (i.f x)) (d.read _) from d.write_read _).injective
    change d.read _ (d.write _ (adjust f B₀ x (params P f g z))) = d.read _ (d.move g _ (s _))
    rw [d.read_write,d.read_move,adjust_comm f B₀ g z x hx]
    change d.P (i.f x) (d.R g (adjust f B₀ (g⁻¹ • x) z)) = _
    rw [d.comm,← hi,hs,LinearMap.comp_apply]
    exact congrArg (d.R g) (d.read_write _ _).symm

variable {p : Seam a b} {q : Seam α β} (e : Extension i p q)
  (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
  (ho : IsOpen W) (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W) (sub : W ⊆ e.W)

def alongMap (m : Along i e.W a α) (sub : W ⊆ e.W)
    (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) :
    PatchMap (identityBase U) i W a α :=
  PatchApprox.restrictMap ⟨m.f,m.continuous,m.equiv⟩ hi sub st

def backFields : Fields (identityBase U) W a (params P f) :=
  let m : PatchMap i (identityBase U) e.W α a := ⟨e.back,e.continuous,e.equiv⟩
  (projected r f i hi).post (PatchApprox.restrictMap m (fun _ _ => rfl) sub st) ho (fun _ _ => rfl)

def remainder : Fields i W α (params P f) :=
  let h := (backFields r f e hi ho st sub).post (alongMap e e.src sub st hi) ho hi
  (projected r f i hi).add (h.neg hi) hi

def extraFields : Fields i W β (params P f) :=
  let m : PatchMap i i e.W α β := ⟨e.extra,e.regular,e.intertwine⟩
  (remainder r f e hi ho st sub).post (PatchApprox.restrictMap m hi sub st) ho hi

variable {F S' : Psi.Summand M} {h : SummandAction (G := G) I F}
    {c : SummandAction (G := G) I S'}

def joined (m : SumIdentification α h c) (u : Fields i W α S)
    (v : Fields i W α R) (w : Fields i W h R)
    (ho : IsOpen W) (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) : Fields i W c (pair S R) :=
  (u.post (arrow m.inl i W st hi) ho hi).join
    ((v.post (arrow m.inl i W st hi) ho hi).add
      (w.post (arrow m.inr i W st hi) ho hi) hi) hi

lemma joined_apply (m : SumIdentification α h c) (u : Fields i W α S)
    (v : Fields i W α R) (w : Fields i W h R)
    (ho : IsOpen W) (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x) (x : U) (z : X × Z) :
    (joined m u v w ho st hi).f x z =
      m.inl.f _ (u.f x z.1 + v.f x z.2) + m.inr.f _ (w.f x z.2) := by
  rw [map_add,add_assoc]
  rfl

/-- The common kernel description does not depend on the original extra bundle. -/
def nullPart (x : U) (z : Z × f.Space) := z.1 = 0 ∧ z.2 = f.i x (f.r x z.2)

def remAt (x : U) (z : Z × f.Space) : LinearMap.ker (e.back x) := by
  classical
  let v := r.ret (i.f x) z.1
  exact if hx : x ∈ e.W then
    ⟨v - e.src.f x (e.back x v),by
      change e.back x (_ - _) = 0
      rw [map_sub,e.retract x hx,sub_self]⟩ else 0

lemma remAt_eq (x : U) (hx : x ∈ e.W) (z : Z × f.Space) :
    (remAt r f e x z).val =
      r.ret (i.f x) z.1 - e.src.f x (e.back x (r.ret (i.f x) z.1)) := by
  simp only [remAt,dite_eq_left hx]

def padAt (x : U) (z : Z × f.Space) :=
  (padding r f).write (i.f x)
    (z.1,z.2 + f.i x (e.back x (r.ret (i.f x) z.1) - f.r x z.2))

lemma padRead (x : U) (z : Z × f.Space) :
    (padding r f).read (i.f x) (padAt r f e x z) =
      (z.1 - r.inc (i.f x) (r.ret (i.f x) z.1),
       z.2 + f.i x (e.back x (r.ret (i.f x) z.1) - f.r x z.2)) := by
  rw [padAt,ImageData.read_write]
  rfl

lemma extraKer (x : U) (hx : x ∈ W) (he : x ∈ e.W) (z : Z × f.Space) :
    (remAt r f e x z = 0 ∧ padAt r f e x z = 0) ↔ nullPart f x z := by
  constructor
  · rintro ⟨h,k⟩
    have h₁ := congrArg (fun w : LinearMap.ker (e.back x) => w.val) h
    rw [remAt_eq r f e x he] at h₁
    have h₂ := padRead r f e x z
    rw [k,map_zero] at h₂
    have a := congrArg Prod.fst h₂.symm
    have b := congrArg Prod.snd h₂.symm
    change z.1 - r.inc (i.f x) (r.ret (i.f x) z.1) = 0 at a
    change z.2 + f.i x (e.back x (r.ret (i.f x) z.1) - f.r x z.2) = 0 at b
    have c := congrArg (f.r x) b
    rw [map_add,f.left x hx,map_zero,add_comm,sub_add_cancel] at c
    rw [c,map_zero,sub_zero] at h₁
    change r.ret (i.f x) z.1 = 0 at h₁
    rw [h₁,map_zero,sub_zero] at a
    rw [c,zero_sub,map_neg,← sub_eq_add_neg] at b
    exact ⟨a,sub_eq_zero.mp b⟩
  · rintro ⟨h,k⟩
    constructor
    · apply Subtype.ext
      rw [remAt_eq r f e x he,h,map_zero,map_zero,map_zero,sub_zero]
      rfl
    · apply (show Function.LeftInverse ((padding r f).write (i.f x))
        ((padding r f).read _) from (padding r f).write_read _).injective
      rw [padRead,map_zero,h,map_zero,map_zero,map_zero,sub_zero,zero_sub,map_neg,
        ← sub_eq_add_neg,sub_eq_zero.mpr k]
      rfl

lemma extraSurj (x : U) (hx : x ∈ W) (he : x ∈ e.W)
    (w : LinearMap.ker (e.back x)) (v : (padding r f).bundle.fiber (i.f x)) :
    ∃ z, remAt r f e x z = w ∧ padAt r f e x z = v := by
  let y := i.f x
  let d := padding r f
  let a := d.read y v
  have ha : r.ret y a.1 = 0 := by
    have h := congrArg Prod.fst (d.fixed y v)
    change a.1 - r.inc y (r.ret y a.1) = a.1 at h
    have ht := congrArg (r.ret y) h
    rw [map_sub,r.left y,sub_self] at ht
    exact ht.symm
  let b := w.val + e.src.f x (f.r x a.2)
  let z : Z × f.Space := (a.1 + r.inc y b,a.2)
  have hz : r.ret y z.1 = b := by
    change r.ret y (_ + _) = _
    rw [map_add,ha,r.left y,zero_add]
  have hb : e.back x b = f.r x a.2 := by
    unfold b
    rw [map_add,show e.back x w.val = 0 from w.property,e.retract x he,zero_add]
  refine ⟨z,?_,?_⟩
  · apply Subtype.ext
    rw [remAt_eq r f e x he,hz,hb]
    exact add_sub_cancel_right _ _
  · apply (show Function.LeftInverse (d.write y) (d.read y) from d.write_read _).injective
    rw [padRead,hz,hb]
    change (a.1 + r.inc y b - r.inc y b,a.2 + f.i x (f.r x a.2 - f.r x a.2)) = a
    rw [add_sub_cancel_right,sub_self,map_zero,add_zero]

lemma sourceBij (x : U) (hx : x ∈ e.W) :
    Function.Bijective (fun z : D.fiber x × LinearMap.ker (e.back x) =>
      e.src.f x z.1 + z.2.val) := by
  let g := fun v : A.fiber (i.f x) => (e.back x v,
    (⟨v - e.src.f x (e.back x v),by
      change e.back x (_ - _) = 0
      rw [map_sub,e.retract x hx,sub_self]⟩ : LinearMap.ker (e.back x)))
  constructor
  · apply Function.LeftInverse.injective (g := g)
    rintro ⟨v,w⟩
    have h : e.back x (e.src.f x v + w.val) = v := by
      rw [map_add,e.retract x hx,show e.back x w.val = 0 from w.property,add_zero]
    exact Prod.ext h (Subtype.ext (show e.src.f x v + w.val -
      e.src.f x (e.back x (e.src.f x v + w.val)) = w.val by rw [h,add_sub_cancel_left]))
  · exact fun v => ⟨g v,add_sub_cancel _ _⟩

lemma generated {D' : Psi.Summand U} {a' : SummandAction (G := G) I D'}
    (t : Neighborhood.Frame a' W) {S B₁ : Psi.Summand M} {β₁ : SummandAction (G := G) I B₁}
    {c : SummandAction (G := G) I S}
    (m : SumIdentification β₁ (padding r f).action c)
    (x : U) (hx : x ∈ W) (he : x ∈ e.W)
    (φ : D'.fiber x × LinearMap.ker (e.back x) → B₁.fiber (i.f x))
    (bij : Function.Bijective φ) (zero : φ 0 = 0)
    (g : t.Space × (Z × f.Space) → S.fiber (i.f x))
    (eq : ∀ z, g z = m.inl.f _ (φ (t.r x z.1,remAt r f e x z.2)) +
        m.inr.f _ (padAt r f e x z.2)) :
    Function.Surjective g ∧ ∀ z, g z = 0 ↔ t.r x z.1 = 0 ∧ nullPart f x z.2 := by
  constructor
  · intro y
    obtain ⟨⟨v,w⟩,h⟩ := bij.2 (m.fst.f _ y)
    obtain ⟨z,hz,ez⟩ := extraSurj r f e x hx he w (m.snd.f _ y)
    refine ⟨(t.i x v,z),?_⟩
    rw [eq]
    dsimp only
    rw [t.left x hx,hz,ez,h,m.total]
  · intro z
    rw [eq,← extraKer r f e x hx he]
    constructor
    · intro h
      have l := m.first (i.f x) (φ (t.r x z.1,remAt r f e x z.2)) (padAt r f e x z.2)
      have k := m.second (i.f x) (φ (t.r x z.1,remAt r f e x z.2)) (padAt r f e x z.2)
      rw [h,map_zero] at l k
      have E := bij.1 (l.symm.trans zero.symm)
      exact ⟨congrArg Prod.fst E,congrArg Prod.snd E,k.symm⟩
    · rintro ⟨h,k,l⟩
      rw [h,k,l,show φ (0,0) = 0 from zero,map_zero,map_zero,add_zero]

variable (t : Neighborhood.Frame b W)
structure Presented (P : Representation ℂ G Z) (f : Neighborhood.Frame a W)
    (t : Neighborhood.Frame b W) (i : Inclusion U M) (p : Seam a b) (q : Seam α β) where
  core : q.K = i.f '' p.K
  src : Fields i W α (pair (rep f) (params P f))
  dst : Fields i W β (pair (rep t) (params P f))
  source : ∀ x ∈ W, Function.Surjective (src.f x) ∧
    ∀ z, src.f x z = 0 ↔ f.r x z.1 = 0 ∧ nullPart f x z.2
  target : ∀ x ∈ W, Function.Surjective (dst.f x) ∧
    ∀ z, dst.f x z = 0 ↔ t.r x z.1 = 0 ∧ nullPart f x z.2
  block : ∀ x ∈ W, ∀ r ξ, Edge p.K x r ξ → ∀ z,
    q.s r (i.f x) (Excision.push i x ξ) (src.f x z) =
      dst.f x (t.i x (p.s r x ξ (f.r x z.1)),z.2)

variable {T' : Psi.Summand M} {c' : SummandAction (G := G) I T'} {q' : Seam c c'}

include hi ho st sub in
lemma present (m : IdentityStabilization q (padding r f).action q') :
    Nonempty (Presented P f t i p q') := by
  let k := supplement r f (backFields r f e hi ho st sub) i hi
  let u := (base f).post (alongMap e e.src sub st hi) ho hi
  let v := (base t).post (Collar.restrictAlong e.dst hi sub st |>
    fun w => (⟨w.f,w.continuous,w.equiv⟩ : PatchMap (identityBase U) i W b β)) ho hi
  let l := joined m.src u (remainder r f e hi ho st sub) k ho st hi
  let n := joined m.dst v (extraFields r f e hi ho st sub) k ho st hi
  have hl (x : U) (hx : x ∈ W) (z : f.Space × Z × f.Space) :
      l.f x z = m.src.inl.f _ (e.src.f x (f.r x z.1) + (remAt r f e x z.2).val) +
        m.src.inr.f _ (padAt r f e x z.2) := by
    unfold l
    rw [joined_apply,remAt_eq r f e x (sub hx),sub_eq_add_neg]
    rfl
  have hn (x : U) (hx : x ∈ W) (z : t.Space × Z × f.Space) :
      n.f x z = m.dst.inl.f _ (e.dst.f x (t.r x z.1) + e.extra x (remAt r f e x z.2).val) +
        m.dst.inr.f _ (padAt r f e x z.2) := by
    unfold n
    rw [joined_apply,remAt_eq r f e x (sub hx),sub_eq_add_neg]
    rfl
  refine ⟨⟨m.core.trans e.image,l,n,?_,?_,?_⟩⟩
  · intro x hx
    exact generated r f e f m.src x hx (sub hx) _ (sourceBij e x (sub hx))
      (by simp) (l.f x) (hl x hx)
  · intro x hx
    exact generated r f e t m.dst x hx (sub hx) _ (e.target x (sub hx))
      (by simp) (n.f x) (hn x hx)
  · intro x hx ρ ξ he z
    have hedge : Edge q.K (i.f x) ρ (Excision.push i x ξ) := by
      rw [e.image]
      refine ⟨he.1,he.2.1.imp_right ?_,he.2.2.imp_right ?_⟩
      · rintro h ⟨w,hw,eq⟩
        exact h (i.embedding.injective eq ▸ hw)
      · exact (map_ne_zero_iff _ (Excision.pushEquiv i x).injective).mpr
    rw [hl x hx,m.block _ _ _ hedge,e.block _ (sub hx) _ _ he,hn x hx]
    dsimp only
    rw [t.left x hx]

lemma matchOfPresentations {p : Seam a b} {q : Seam α β} {q' : Seam γ δ}
    (m : Presented P f t i p q) (n : Presented P f t j p q')
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (ho : IsOpen W) (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (sub : p.K ⊆ W) : Nonempty (PatchMatch i j q q') := by
  obtain ⟨a,ha⟩ := m.src.compare n.src ho st hi hj
    (fun x hx => (m.source x hx).1) (fun x hx => (n.source x hx).1)
    (fun x hx z => ((m.source x hx).2 z).trans ((n.source x hx).2 z).symm)
  obtain ⟨b,hb⟩ := m.dst.compare n.dst ho st hi hj
    (fun x hx => (m.target x hx).1) (fun x hx => (n.target x hx).1)
    (fun x hx z => ((m.target x hx).2 z).trans ((n.target x hx).2 z).symm)
  refine ⟨⟨hi,hj,p.K,p.compact,p.stable,W,ho,st,sub,m.core,n.core,a,b,?_⟩⟩
  intro x hx r ξ he v
  obtain ⟨z,rfl⟩ := (m.source x hx).1 v
  rw [ha x hx,n.block x hx r ξ he,m.block x hx r ξ he,hb x hx]

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
  (cut : cutoffSpec) (split : splittingSpec) (bundle : bundleSpec) (add : additiveSpec)
  (unit : unitarizeSpec) (strong : strongAverageSpec) (path : pathInvariantSpec)
  (ci : compactInvariantSpec) {ι : Type} [Fintype ι] (ρ : G → Matrix ι ι ℝ)
  (hc : ∀ i j, Continuous (fun g => ρ g i j)) (hm : ∀ g h, ρ (g*h) = ρ g * ρ h)
  (inj : Function.Injective ρ)

include cut split hc hm inj in
lemma fullFrame (hM : Closed M) (α : SummandAction (G := G) I A) :
    Nonempty (Neighborhood.Frame α univ) := by
  let : CompactSpace M := hM.1
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  obtain ⟨_,_,h,_,_,⟨u⟩,_⟩ := commonFrames cut split ρ hc hm inj α α isCompact_univ
  exact ⟨u.restrict h⟩

include cut split bundle add unit strong path ci hc hm inj in
theorem sameSeam (hM : Closed M) (hN : Closed N)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    {q₁ : Seam γ δ} (e₀ : Extension i p q) (e₁ : Extension j p q₁)
    (k : G → ℂ → ℤ) : ClosedValue q k ↔ ClosedValue q₁ k := by
  let : CompactSpace M := hM.1
  let : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  let : BoundarylessManifold U.model U := openBoundary i hM (fun h => i.smoothInverse h)
  obtain ⟨u⟩ := fullFrame cut split ρ hc hm inj hM α
  obtain ⟨v⟩ := fullFrame cut split ρ hc hm inj hN γ
  obtain ⟨O,hO,hsub,_,hstab,⟨f₀⟩,⟨t₀⟩⟩ := commonFrames cut split ρ hc hm inj a b p.compact
  let V := O ∩ (e₀.W ∩ e₁.W)
  have ho : IsOpen V := hO.inter (e₀.opened.inter e₁.opened)
  have st : ∀ g : G, ∀ x ∈ V, g • x ∈ V := fun g x hx =>
    ⟨hstab g x hx.1,e₀.stable g x hx.2.1,e₁.stable g x hx.2.2⟩
  have sub : p.K ⊆ V := subset_inter hsub (subset_inter e₀.core e₁.core)
  let f := f₀.restrict (show V ⊆ O from inter_subset_left)
  let t := t₀.restrict (show V ⊆ O from inter_subset_left)
  let h₀ := (padding (leftRoom u v) f).action
  let h₁ := (padding (rightRoom u v) f).action
  obtain ⟨_,_,_,_,q₀',⟨m⟩⟩ := stabilizationExists cut split bundle add unit strong path ci
    I ρ hc hm inj hM q h₀
  obtain ⟨_,_,_,_,q₁',⟨n⟩⟩ := stabilizationExists cut split bundle add unit strong path ci
    I ρ hc hm inj hN q₁ h₁
  obtain ⟨m'⟩ := present (r := leftRoom u v) (f := f) (t := t) (e := e₀) (hi := hi)
    (ho := ho) (st := st) (sub := fun _ hx => hx.2.1) m
  obtain ⟨n'⟩ := present (r := rightRoom u v) (f := f) (t := t) (e := e₁) (hi := hj)
    (ho := ho) (st := st) (sub := fun _ hx => hx.2.2) n
  obtain ⟨match'⟩ := matchOfPresentations f t m' n' hi hj ho st sub
  exact (stabilizationComparison cut split bundle add unit strong path ci I ρ hc hm inj
    hM q h₀ q₀' m k).trans ((patchComparison cut split bundle add unit strong path ci
      I ρ hc hm inj hM hN i j q₀' q₁' match' k).trans
        (stabilizationComparison cut split bundle add unit strong path ci I ρ hc hm inj
          hN q₁ h₁ q₁' n k).symm)

end Generators

theorem extensionComparison : ComparisonSpec.extensionComparison := by
  intro cut split bundle add unit strong path ci L H G ι _ _ _ I _ _ _ _ _ _ _ _ ρ hc hm inj
    U _ _ D T a b p₀ p₁ hp M N _ _ _ _ A B C E α β γ δ hM hN i j hi hj q₀ q₁ e₀ e₁ k₀ k₁ v₀ v₁
  obtain ⟨s,ps,hs⟩ := smoothApprox cut p₁ i hM hi
  obtain ⟨_,_,_,_,u₀,w₀,⟨a₀⟩,⟨b₀⟩,hw₀⟩ :=
    Collar.closedPair cut split ρ hc hm inj hM i hi (hp.trans ps) hs
  obtain ⟨_,_,_,_,u₁,w₁,⟨a₁⟩,⟨b₁⟩,hw₁⟩ :=
    Collar.closedPair cut split ρ hc hm inj hN j hj ps hs
  have hu₀ := (Generators.sameSeam cut split bundle add unit strong path ci ρ hc hm inj
    hM hM hi hi e₀ a₀ k₀).mp v₀
  have hu₁ := (Generators.sameSeam cut split bundle add unit strong path ci ρ hc hm inj
    hN hN hj hj e₁ a₁ k₁).mp v₁
  have h := (Generators.sameSeam cut split bundle add unit strong path ci ρ hc hm inj
    hM hN hi hj b₀ b₁ k₀).mp ((closedValuePath hw₀ k₀).mp hu₀)
  exact (closedValueUnique cut unit strong path ci hN w₁).unique h
    ((closedValuePath hw₁ k₁).mp hu₁)

end IndexGeometry.GEO12.Equivariant.Relative
