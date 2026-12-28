import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassLimit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassStable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipalRange
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Grass.Models
open Frames Specs.Geo0702.Core.Principal P202.Cellular P202Specs.Topology Topology
open Homotopy.HSphereConn.Spec
open private JointTopology.Bundles.Comparison.transfer from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_9
universe u v
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- The comparison argument needs only the topological group version of
Milnor's construction, available for each of the matrix subgroups. -/
lemma universal_of_weak {G B T : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace T]
    (P : PrincipalBundle G B T) (hp : NumerablePrincipal P) (ht : BFibration.weak T) :
    Universal.{v} P := by
  have := P.group_topology
  have := API.contractibleJoin G
  have he := BFibration.weak_of_contractible (EG G)
  constructor
  · obtain ⟨_,_,_,_,_,_,_,U,pr,act,hu⟩ := joinChart G
    obtain ⟨f,a,_⟩ := (Classification.classification G U pr act hu B).2.2.1 P hp
    exact JointTopology.Bundles.Comparison.transfer P hp U pr act hu f a (Comparison.weakBase P U hp hu ht he f a)
  intro U pr act hu
  constructor
  · obtain ⟨f,_,e,_⟩ := (Classification.classification G U pr act hu B).2.2.1 P hp
    exact ⟨f,⟨e⟩⟩
  rintro f ⟨i⟩
  have hw := Comparison.weakBase P U hp hu ht he f (Comparison.coverMap P U f i)
  exact ⟨hw,Comparison.cohomology f hw⟩

theorem models : modelsType.{v} := by
  refine ⟨Charts.principal,Charts.rotations,Charts.associated,Charts.associatedOriented,
    Schubert.ordinary,Schubert.oriented,?_,?_⟩
  · intro K _ r hr
    have := (Charts.planesT2 K r hr).2
    have := (Charts.matrix_embedding (K := K) (r := r)).t2Space
    obtain ⟨P,p,a,h,_⟩ := (Charts.principal K r hr).2
    exact ⟨P,p,a,h,universal_of_weak P h (weakStiefel K r)⟩
  · intro r hr
    have := (Charts.orientedT2 r hr).2
    have := (Charts.matrix_embedding (K := ℝ) (r := r)).t2Space
    obtain ⟨_,_,_,P,p,a,h,_⟩ := (Charts.rotations r hr).2
    exact ⟨P,p,a,h,universal_of_weak P h (weakStiefel ℝ r)⟩

variable {K : Type} [RCLike K] {N r k : ℕ}

lemma range_of_frames {G B Y : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace B] [TopologicalSpace Y]
    (P : PrincipalBundle G B (Stiefel K r ↑N)) (Q : PrincipalBundle G Y (Stiefel K r ⊤))
    (hp : NumerablePrincipal P) (hq : NumerablePrincipal Q) (i : B → Y) (hi : Continuous i)
    (pr : ∀ x, Q.proj (extend le_top x) = i (P.proj x))
    (act : ∀ x g, extend le_top (P.action.act x g) = Q.action.act (extend le_top x) g)
    (hk : 1 ≤ k) (hc : ConnectedBelow (k+1) (Stages.V K N r)) : Range i k := by
  obtain ⟨e,_⟩ := Stages.prove_comparison K N r
  have h := Stages.transfer e hc
  let a : PrincipalMap P Q ⟨i,hi⟩ :=
    ⟨⟨extend le_top,continuous_iSup_rng (i := N) continuous_coinduced_rng⟩,pr,act⟩
  exact ⟨hi,BPrincipalRange.comparison P Q hp hq _ a k hk (h.2.1 (by omega))
    (fun n hn => h.2.2 n (by omega)) (weakStiefel K r)⟩

lemma ordinary_range (hr : 1 ≤ r) (hk : 1 ≤ k) (hc : ConnectedBelow (k+1) (Stages.V K N r)) :
    Range (extendPlane (𝕜 := K) (r := r) (s := ↑N) le_top) k := by
  obtain ⟨a,b⟩ := Charts.principal K r hr
  obtain ⟨P,p,u,h,_⟩ := a N
  obtain ⟨Q,q,v,l,_⟩ := b
  refine range_of_frames P Q h l _ (continuous_iSup_rng (i := N) continuous_coinduced_rng)
    ?_ ?_ hk hc
  · intro x
    rw [q,p]
    rfl
  · intro x g
    rw [u,v]
    rfl

theorem stability : stabilityType.{v} := by
  refine ⟨Stability.ordinary,Stability.oriented,?_⟩
  intro r N k hr hN hk
  obtain _|j := r
  · omega
  constructor
  · intro e
    have hc := (Stages.prove_realStages N j hN).2
    rw [show N - (j+1) = k+1 by omega] at hc
    refine ⟨ordinary_range hr hk hc,?_⟩
    obtain ⟨a,b⟩ := Charts.rotations _ hr
    obtain ⟨_,_,_,P,p,u,h,_⟩ := a N
    obtain ⟨_,_,_,Q,q,v,l,_⟩ := b
    refine range_of_frames P Q h l _ (continuous_iSup_rng (i := N) continuous_coinduced_rng)
      ?_ ?_ hk hc
    · intro x
      rw [q,p]
      rfl
    · intro x g
      rw [u,v]
      rfl
  · intro e
    have hc := (Stages.prove_complexStages N j hN).2
    rw [show 2*(N-j)-1 = k+1 by omega] at hc
    exact ordinary_range hr hk hc

section Compact
variable {X : Type u} [TopologicalSpace X] (V : VBundle K X) (m : V.Metric)

def ortho (x : X) (a : Basis V x) : Prop :=
  ∀ v w, m.inner x (a v) (a w) = pairing v w

lemma fullAtlas : Atlas V m (ortho V m) := by
  intro x
  let e := trivializationAt V.F V.E x
  obtain ⟨b,ho,h⟩ := gs_chart V e m
  refine ⟨e.baseSet,e.open_baseSet,FiberBundle.mem_baseSet_trivializationAt _ _ _,
    b,ho,ho,?_,?_⟩
  · intro v
    have L := from_std V e continuous_subtype_val (fun y : e.baseSet => y.property)
      (gl_eval h (continuous_const (y := v)))
    simpa only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using L
  · let S := {p : V.Total // p.1 ∈ e.baseSet}
    let y := fun p : S => (⟨p.val.1,p.property⟩ : e.baseSet)
    have cy : Continuous y :=
      ((FiberBundle.continuous_proj V.F V.E).comp continuous_subtype_val).subtype_mk _
    have c := to_std V e (x := fun p : S => p.val.1) (fun p => p.property)
      (v := fun p => p.val.2) continuous_subtype_val
    have L := gl_eval ((gl_symm h).comp cy) c
    simpa only [Function.comp_apply,y,LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_apply_apply] using L

def zeroPad : Std K N →ₗ[K] (ℕ → K) where
  toFun v i := if h : i < N then v ⟨i,h⟩ else 0
  map_add' v w := by funext i; by_cases h : i < N <;> simp [h]
  map_smul' c v := by funext i; by_cases h : i < N <;> simp [h]

@[simp] lemma zeroPad_fin (v : Std K N) (i : Fin N) : zeroPad v i.val = v i := by
  simp [zeroPad,i.isLt]

structure Inclusion (N : ℕ) where
  i : ∀ x, V.E x →ₗ[K] Std K N
  ret : ∀ x, Std K N →ₗ[K] V.E x
  ci : Continuous fun p : V.Total => i p.1 p.2
  cr : Continuous fun p : X × Std K N => (⟨p.1,ret p.1 p.2⟩ : V.Total)
  left : ∀ x v, ret x (i x v) = v
  iso : ∀ x v w, pairing (i x v) (i x w) = m.inner x v w

variable {V m}
namespace Inclusion
variable (I : Inclusion V m N)

def push {x : X} (a : Basis V x) (h : ortho V m x a) : Stiefel K V.rank ↑N where
  eval := zeroPad.comp ((I.i x).comp a.toLinearMap)
  inj := by
    intro u v e
    have hi : I.i x (a u) = I.i x (a v) := by
      funext j
      change zeroPad (I.i x (a u)) = zeroPad (I.i x (a v)) at e
      simpa using congrFun e j.val
    apply a.injective
    rw [← I.left x (a u),hi,I.left]
  orth := by
    refine ⟨N,le_rfl,fun v j hj => ?_,fun v w => ?_⟩
    · simp [zeroPad,not_lt.mpr hj]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,zeroPad_fin]
    exact (I.iso _ _ _).trans (h v w)

lemma push_cont {U : Set X} (b : ∀ y : U, Basis V y.val)
    (ho : ∀ y, ortho V m y.val (b y))
    (hc : ∀ v, Continuous fun y => (⟨y.val,b y v⟩ : V.Total)) :
    Continuous fun y => I.push (b y) (ho y) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  apply continuous_pi
  intro l
  by_cases h : l < N
  · simpa [columns,push,zeroPad,h,Function.comp_def] using
      (continuous_apply (⟨l,h⟩ : Fin N)).comp (I.ci.comp (hc (Pi.single j 1)))
  · simp [columns,push,zeroPad,h,continuous_const]

end Inclusion

structure Evaluation (K : Type) [RCLike K] (r N : ℕ) (B T : Type)
    [TopologicalSpace B] [TopologicalSpace T] where
  q : Stiefel K r ↑N → B
  base : T → B
  vec : T → ℕ → K
  ev : Stiefel K r ↑N × Std K r → T
  cq : Continuous q
  ce : Continuous ev
  cv : Continuous vec
  proj : ∀ a v, base (ev (a,v)) = q a
  value : ∀ a v, vec (ev (a,v)) = a.eval v
  ext : ∀ z w, base z = base w → vec z = vec w → z = w
  onto : ∀ a z, base z = q a → ∃ v, a.eval v = vec z

lemma vector_cont : Continuous fun p : Stiefel K r ↑N × Std K r => p.1.eval p.2 := by
  have hc : Continuous (columns : Stiefel K r ↑N → _) := continuous_induced_dom
  apply continuous_pi
  intro i
  simp_rw [Charts.row_eval]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).comp ((continuous_apply j).comp (hc.comp continuous_fst))).mul
      ((continuous_apply j).comp continuous_snd)

def standard (K : Type) [RCLike K] (r N : ℕ) :
    Evaluation K r N (Plane K r ↑N) (Tautological K r ↑N) where
  q := spanMap
  base := Tautological.base
  vec z := z.vector.val
  ev := evaluate
  cq := continuous_coinduced_rng
  ce := continuous_coinduced_rng
  cv := continuous_coinduced_dom.mpr vector_cont
  proj _ _ := rfl
  value _ _ := rfl
  ext := by
    rintro ⟨x,v⟩ ⟨y,w⟩ (h : x = y) e
    subst y
    exact congrArg (Tautological.mk x) (Subtype.ext e)
  onto := by
    rintro a ⟨y,w⟩ (h : y = spanMap a)
    subst y
    exact w.property

def oriented (r N : ℕ) :
    Evaluation ℝ r N (Oriented r ↑N) (OrientedTautological r ↑N) where
  q := orientedSpan
  base := OrientedTautological.base
  vec z := z.vector.val
  ev := evaluateOriented
  cq := continuous_coinduced_rng
  ce := continuous_coinduced_rng
  cv := continuous_coinduced_dom.mpr vector_cont
  proj _ _ := rfl
  value _ _ := rfl
  ext := by
    rintro ⟨x,v⟩ ⟨y,w⟩ (h : x = y) e
    subst y
    exact congrArg (OrientedTautological.mk x) (Subtype.ext e)
  onto := by
    rintro a ⟨y,w⟩ (h : y = orientedSpan a)
    subst y
    exact w.property

lemma local_cont {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (h : ∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      Continuous (fun p : U => f p.val)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨U,o,hy,c⟩ := h y
  exact ((continuousOn_iff_continuous_domRestrict.mpr c) y hy).continuousAt (o.mem_nhds hy)

lemma realize {A : ∀ x, Basis V x → Prop} (ha : Atlas V m A)
    (ho : ∀ x a, A x a → ortho V m x a)
    (I : Inclusion V m N) {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
    (D : Evaluation K V.rank N B T)
    (same : ∀ x a b (h : A x a) (l : A x b),
      D.q (I.push a (ho x a h)) = D.q (I.push b (ho x b l))) :
    Realizes V m A N D.q D.base D.vec := by
  have ex (x : X) : ∃ a, A x a := by
    obtain ⟨U,_,hx,b,h,_⟩ := ha x
    exact ⟨b ⟨x,hx⟩,h ⟨x,hx⟩⟩
  choose a good using ex
  let s (x : X) := I.push (a x) (ho x _ (good x))
  let f (x : X) := D.q (s x)
  have cf : Continuous f := by
    apply local_cont
    intro x
    obtain ⟨U,o,hx,b,h,l,c,_⟩ := ha x
    refine ⟨U,o,hx,(D.cq.comp (I.push_cont b l c)).congr ?_⟩
    exact fun y => same _ _ _ (h y) (good _)
  let F (z : V.Total) := D.ev (s z.1,(a z.1).symm z.2)
  have pr (z : V.Total) : D.base (F z) = f z.1 := D.proj _ _
  have val (z : V.Total) : D.vec (F z) = zeroPad (I.i z.1 z.2) := by
    unfold F
    rw [D.value]
    change zeroPad (I.i z.1 (a z.1 ((a z.1).symm z.2))) = _
    rw [LinearEquiv.apply_symm_apply]
  have cp : Continuous V.proj := FiberBundle.continuous_proj V.F V.E
  have cF : Continuous F := by
    apply local_cont
    intro z
    obtain ⟨U,o,hz,b,h,l,c,d⟩ := ha z.1
    let S := {p : V.Total // p.1 ∈ U}
    let y := fun p : S => (⟨p.val.1,p.property⟩ : U)
    have cy : Continuous y := (cp.comp continuous_subtype_val).subtype_mk _
    refine ⟨V.proj ⁻¹' U,o.preimage cp,hz,
      (D.ce.comp (((I.push_cont b l c).comp cy).prodMk d)).congr ?_⟩
    intro p
    change D.ev (I.push (b (y p)) (l _),(b (y p)).symm p.val.2) = F p.val
    apply D.ext
    · rw [D.proj,pr]
      exact same _ _ _ (h (y p)) (good _)
    · rw [D.value,val]
      change zeroPad (I.i _ (b (y p) ((b (y p)).symm p.val.2))) = _
      rw [LinearEquiv.apply_symm_apply]
  refine ⟨⟨f,cf⟩,F,I.i,?_,?_,I.iso,?_,?_⟩
  · let back (p : X × T) : V.Total :=
      ⟨p.1,I.ret p.1 (fun j => D.vec p.2 j.val)⟩
    have cb : Continuous back := I.cr.comp (continuous_fst.prodMk
      (continuous_pi fun j => (continuous_apply j.val).comp (D.cv.comp continuous_snd)))
    refine IsEmbedding.of_leftInverse (f := back) ?_ cb (cp.prodMk cF)
    intro z
    change (⟨z.1,I.ret z.1 (fun j => D.vec (F z) j.val)⟩ : V.Total) = z
    simp only [val,zeroPad_fin,I.left]
  · ext p
    constructor
    · rintro ⟨z,rfl⟩
      exact pr z
    · intro hp
      obtain ⟨v,hv⟩ := D.onto (s p.1) p.2 hp
      refine ⟨⟨p.1,a p.1 v⟩,Prod.ext rfl (D.ext _ _ ((pr _).trans (Eq.symm hp)) ?_)⟩
      rw [val]
      exact hv
  · intro x v j
    rw [val]
    rfl
  · intro x b h
    refine ⟨I.push b (ho _ _ h),same _ _ _ h (good x),?_⟩
    intro v
    rw [val]
    rfl

lemma inclusion_exists [CompactSpace X] [T2Space X] (m : V.Metric) :
    ∃ N ≥ V.rank, Nonempty (Inclusion V m N) := by
  obtain ⟨n,h⟩ := Ambient.eventuallyComplement V (some m)
  obtain ⟨i,t,ci,ct,left,_,_,iso⟩ := h (max n V.rank) (le_max_left _ _)
  exact ⟨_,le_max_right _ _,⟨⟨i,t,ci,ct,left,iso m rfl⟩⟩⟩

theorem compact : compactType.{u} := by
  intro Y _ _ _
  constructor
  · intro L _ W _ m
    obtain ⟨N,hN,⟨I⟩⟩ := inclusion_exists m
    refine ⟨N,hN,realize (fullAtlas W m) (fun _ _ h => h) I (standard L _ N) ?_⟩
    intro x a b h l
    change spanMap _ = spanMap _
    unfold spanMap
    simp only [Plane.mk.injEq]
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨b.symm (a v),?_⟩
      change zeroPad (I.i x (b (b.symm (a v)))) = zeroPad (I.i x (a v))
      rw [LinearEquiv.apply_symm_apply]
    · rintro ⟨v,rfl⟩
      refine ⟨a.symm (b v),?_⟩
      change zeroPad (I.i x (a (a.symm (b v)))) = zeroPad (I.i x (b v))
      rw [LinearEquiv.apply_symm_apply]
  · intro W _ m A h
    obtain ⟨N,hN,⟨I⟩⟩ := inclusion_exists m
    have ho (x) (a) (ha : A x a) : ortho W m x a := by
      obtain ⟨U,_,hx,b,hb,l,_⟩ := h.1 x
      obtain ⟨g,rfl⟩ := (h.2 x _ (hb ⟨x,hx⟩) a).mp ha
      exact fun v w => (l ⟨x,hx⟩ _ _).trans (g.val.property v w)
    refine ⟨N,hN,realize h.1 ho I (oriented _ N) ?_⟩
    intro x a b ha hb
    obtain ⟨g,rfl⟩ := (h.2 x a ha b).mp hb
    exact Quotient.sound (s := rotationRel W.rank ↑N) ⟨g,rfl⟩

end Compact
end JointTopology.Bundles.Grass.Models
