import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Grassmann
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Analysis.Convex.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableUnitary
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottLoopInverse

noncomputable section
namespace IndexGeometry.TOP05.BottLoopInverse
open BottLoopInverseSpec BottSpaceSpec ThomTowerSpec StableUnitarySpec
open Set Topology
open scoped unitInterval

variable (U : StageUnion)

/-- We equip only the abstract union with the final topology. -/
@[instance_reducible] def finalTopology : TopologicalSpace U.S := ⨆ k, TopologicalSpace.coinduced (U.j k) inferInstance
local instance unionTopology : TopologicalSpace U.S := finalTopology U

lemma continuous_stage (k : ℕ) : Continuous (U.j k) :=
  continuous_iSup_rng (i := k) continuous_coinduced_rng

lemma continuous_from {Y : Type} [TopologicalSpace Y] {f : U.S → Y} :
    Continuous f ↔ ∀ k, Continuous (f ∘ U.j k) := by
  simp +instances only [unionTopology, finalTopology, continuous_iSup_dom, continuous_coinduced_dom]

lemma closed_union {s : Set U.S} : IsClosed s ↔ ∀ k, IsClosed (U.j k ⁻¹' s) := by
  simp +instances only [unionTopology, finalTopology, isClosed_iSup_iff, isClosed_coinduced]

lemma stage_mono : Monotone (fun k => range (U.j k)) := by
  apply monotone_nat_of_le_succ
  rintro k _ ⟨a,rfl⟩
  exact ⟨_, U.compat k a⟩

local instance pathHausdorff {Y : Type} [TopologicalSpace Y] [T2Space Y] {x y : Y} :
    T2Space (Path x y) :=
  (show IsEmbedding (fun p : Path x y => (p : C(I,Y))) from
    ⟨⟨rfl⟩,fun _ _ h => Path.ext (congrArg (fun f : C(I,Y) => (f : I → Y)) h)⟩).t2Space

lemma closed_step (c : columns) (l : loopFiber) (k : ℕ) (hk : 1 ≤ k) :
    IsClosedMap (U.i k) := by
  obtain ⟨j,p,hj,_,_,he,hr,_⟩ := c k hk
  obtain ⟨hc,e,ev,_⟩ := l k j p he hr
  have closed : IsClosed {γ : Loops (k+1) | γ.map p.continuous = Path.refl (p (base (k+1)))} :=
    isClosed_eq hc continuous_const
  have eq : ⇑(U.i k) = (Subtype.val : FiberLoops p → _) ∘ e := by
    funext a
    apply Path.ext
    funext t
    change U.i k a t = (e a).val t
    rw [ev]
    exact Subtype.ext (Subtype.ext ((U.standard k a t).trans (hj _).symm))
  rw [eq]
  exact closed.isClosedMap_subtype_val.comp e.isClosedMap

lemma stage_embedding (c : columns) (l : loopFiber) (k : ℕ) (hk : 1 ≤ k) :
    IsClosedEmbedding (U.j k) := by
  refine .of_continuous_injective_isClosedMap (continuous_stage U k) (U.inj k) ?_
  intro s hs
  apply (closed_union U).mpr
  intro n
  rcases le_total k n with h|h
  · induction n, h using Nat.le_induction with
    | base => rwa [preimage_image_eq _ (U.inj k)]
    | succ n hn ih =>
      have eq : U.j (n+1) ⁻¹' (U.j k '' s) = U.i n '' (U.j n ⁻¹' (U.j k '' s)) := by
        ext a
        constructor
        · rintro ⟨b,hb,eq⟩
          obtain ⟨d,hd⟩ := stage_mono U hn (mem_range_self (f := U.j k) b)
          exact ⟨d, ⟨b,hb,hd.symm⟩, U.inj _ ((U.compat n d).trans (hd.trans eq))⟩
        · rintro ⟨d,hd,rfl⟩
          rwa [mem_preimage,U.compat]
      rw [eq]
      exact closed_step U c l n (hk.trans hn) _ ih
  · induction h using Nat.decreasingInduction with
    | self => rwa [preimage_image_eq _ (U.inj k)]
    | of_succ n hn ih =>
      have eq : U.j n = U.j (n+1) ∘ U.i n := funext fun a => (U.compat n a).symm
      rw [eq,preimage_comp]
      exact ih.preimage (U.i n).continuous

lemma bounded {K : Type} [TopologicalSpace K] [CompactSpace K]
    (f : C(K,U.S)) : ∃ n, ∀ x, f x ∈ range (U.j n) := by
  by_contra! bad
  choose x hx using bad
  let T (n : ℕ) := (fun m => f (x m)) '' Ici n
  have closed (n : ℕ) : IsClosed (T n) := by
    apply (closed_union U).mpr
    intro k
    have fin := (finite_Iio k).image (fun m => f (x m))
    apply Set.Finite.isClosed
    apply (fin.preimage (U.inj k).injOn).subset
    rintro a ⟨m,_,eq⟩
    exact ⟨m,lt_of_not_ge fun h => hx m (stage_mono U h ⟨a,eq.symm⟩),eq⟩
  have h (n : ℕ) := (closed n).preimage f.continuous
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => f ⁻¹' T n) (fun n => preimage_mono (image_mono (Ici_subset_Ici.mpr n.le_succ)))
    (fun n => ⟨x n,n,Nat.le_refl n,rfl⟩) (h 0).isCompact h
  obtain ⟨k,a,ha⟩ := U.cover (f y)
  obtain ⟨m,hm,eq⟩ := mem_iInter.mp hy k
  exact hx m (stage_mono U hm ⟨a,ha.trans eq.symm⟩)

lemma factor (c : columns) (l : loopFiber) {K : Type} [TopologicalSpace K] [CompactSpace K]
    (f : C(K,U.S)) : ∃ n, 1 ≤ n ∧ ∃ q : C(K,Loops n), ∀ x, U.j n (q x) = f x := by
  obtain ⟨m,hm⟩ := bounded U f
  choose q hq using fun x => stage_mono U m.le_succ (hm x)
  refine ⟨m+1,Nat.succ_pos _,⟨q,?_⟩,hq⟩
  apply (stage_embedding U c l _ (Nat.succ_pos m)).isEmbedding.continuous_iff.mpr
  exact f.continuous.congr fun x => (hq x).symm

lemma admissible_of_continuous (c : columns) (l : loopFiber)
    {X : Type} [TopologicalSpace X] {f : X → U.S} (h : Continuous f) : Admissible U f := by
  intro K _ _ _ p
  obtain ⟨n,_,q,hq⟩ := factor U c l (ContinuousMap.comp ⟨f,h⟩ p)
  exact ⟨n,q,hq⟩

variable {X : Type} [TopologicalSpace X] {x : X}

def realize (a : Family x) : C(X,U.S) :=
  (ContinuousMap.mk _ (continuous_stage U a.k)).comp a.map

lemma realize_point (a : Family x) : realize U a x = U.e := by
  change U.j _ (a.map x) = _
  rw [a.point,U.unit]

lemma realize_step {a b : Family x} (h : Step x a b) :
    (realize U a).HomotopicRel (realize U b) {x} := by
  cases h with
  | @homotopy k p f g a b H fixed =>
    have hfg : f.HomotopicRel g {x} := by
      refine ⟨⟨H,?_⟩⟩
      rintro t _ rfl
      exact (fixed t).trans a.symm
    exact hfg.comp_continuousMap ⟨_,continuous_stage U k⟩
  | pad _ g b eq =>
    have e : g = (U.i _).comp a.map := by
      apply ContinuousMap.ext
      intro z
      apply Path.ext
      funext t
      exact Subtype.ext (Subtype.ext ((eq z t).trans (U.standard _ (a.map z) t).symm))
    subst g
    have r : realize U (⟨_,Nat.succ_pos _,(U.i _).comp a.map,b⟩ : Family x) = realize U a :=
      ContinuousMap.ext fun z => U.compat _ (a.map z)
    rw [r]
    exact .refl _

lemma realize_eq {a b : Family x} (h : cls a = cls b) :
    (realize U a).HomotopicRel (realize U b) {x} := by
  let P : StableSUClass x → Prop := Quot.lift
    (fun y : Family x => (realize U a).HomotopicRel (realize U y) {x})
    (fun _ _ s => propext ⟨fun t => t.trans (realize_step U s),
      fun t => t.trans (realize_step U s).symm⟩)
  change P (cls b)
  rw [← h]
  exact ContinuousMap.HomotopicRel.refl _

variable {B : BU} (F : BottMaps B) (L : U.S → B.Space)
  (restriction : ∀ k a, L (U.j k a) = F.map k a)

include restriction in
lemma continuous_L : Continuous L :=
  (continuous_from U).mpr fun k => (F.map k).continuous.congr fun a => (restriction k a).symm

include restriction in
lemma point_L : L U.e = B.pt := by
  rw [← U.unit 1,restriction,F.unit]

include restriction in
lemma finite_tests (c : columns) (l : loopFiber) (w : Weak B F)
    [CompactSpace X] [T2Space X] (y : X) (v : StableGrass.Vertex y) :
    let M : C(U.S,B.Space) := ⟨L,continuous_L U F L restriction⟩
    (∀ g : C(X,B.Space), g y = B.pt → ∃ f : C(X,U.S), f y = U.e ∧
      (M.comp f).HomotopicRel g {y}) ∧
    ∀ f g : C(X,U.S), f y = U.e → g y = U.e →
      (M.comp f).HomotopicRel (M.comp g) {y} → f.HomotopicRel g {y} := by
  intro M
  have cmp (a : Family y) : M.comp (realize U a) = (F.map a.k).comp a.map :=
    ContinuousMap.ext fun z => restriction _ (a.map z)
  constructor
  · intro g hg
    obtain ⟨a,ha⟩ := (w y v).1 g hg
    exact ⟨realize U a,realize_point U a,by rw [cmp]; exact ha⟩
  · have rep (f : C(X,U.S)) (hf : f y = U.e) : ∃ a : Family y, realize U a = f := by
      obtain ⟨n,hn,q,hq⟩ := factor U c l f
      exact ⟨⟨n,hn,q,U.inj n ((hq y).trans (hf.trans (U.unit n).symm))⟩,ContinuousMap.ext hq⟩
    intro f g hf hg h
    obtain ⟨a,rfl⟩ := rep f hf
    obtain ⟨b,rfl⟩ := rep g hg
    rw [cmp,cmp] at h
    exact realize_eq U ((w y v).2 a b |>.mpr h)

lemma inverse_of_homotopies (c : columns) (l : loopFiber) (M : C(U.S,B.Space))
    (g : C(B.Space,U.S)) (hg : g B.pt = U.e)
    (h : (M.comp g).HomotopicRel (ContinuousMap.id _) {B.pt})
    (d : (g.comp M).HomotopicRel (ContinuousMap.id _) {U.e}) :
    Nonempty (Inverse B U M) := by
  obtain ⟨H⟩ := h
  obtain ⟨D⟩ := d
  refine ⟨⟨g,hg,admissible_of_continuous U c l g.continuous,
    H.toHomotopy.toContinuousMap,H.map_zero_left,H.map_one_left,?_,
    D,?_,D.map_zero_left,D.map_one_left,?_⟩⟩
  · intro t
    exact (H.prop t B.pt rfl).trans (H.fst_eq_snd rfl)
  · intro k
    exact admissible_of_continuous U c l (D.continuous.comp
      (continuous_fst.prodMk ((continuous_stage U k).comp continuous_snd)))
  · intro t
    exact (D.prop t U.e rfl).trans (D.fst_eq_snd rfl)

open P202.Cellular

lemma cw_generated [CWStructure X] : CompactlyGeneratedSpace X := by
  apply compactlyGeneratedSpace_of_isClosed
  intro s h
  apply (CWStructure.weak_topology s).mpr
  intro n a
  exact h _ _ (characteristic X n a).continuous

lemma bu_generated (A : BU) : CompactlyGeneratedSpace A.Space := by
  let := A.tower.cw
  exact cw_generated

lemma continuous_of_admissible [CompactlyGeneratedSpace X] {f : X → U.S}
    (h : Admissible U f) : Continuous f := by
  apply continuous_from_compactlyGeneratedSpace
  intro K _ _ _ p hp
  obtain ⟨n,q,hq⟩ := h ⟨p,hp⟩
  exact ((continuous_stage U n).comp q.continuous).congr hq

lemma continuous_probe [CompactlyGeneratedSpace X] {Y : Type} [TopologicalSpace Y]
    {f : X → U.S} (h : Admissible U f) {a : U.S → Y}
    (ha : ∀ n, Continuous (a ∘ U.j n)) : Continuous (a ∘ f) :=
  ((continuous_from U).mpr ha).comp (continuous_of_admissible U h)

lemma common_stage {K : Type} [TopologicalSpace K] [CompactSpace K]
    (a b : C(K,U.S)) (c : columns) (l : loopFiber) :
    ∃ n, ∃ q r : C(K,Loops n), (∀ x, U.j n (q x) = a x) ∧ (∀ x, U.j n (r x) = b x) := by
  let f : C(K ⊕ K,U.S) := ⟨Sum.elim a b, continuous_sum_dom.mpr ⟨a.continuous,b.continuous⟩⟩
  obtain ⟨n,_,q,hq⟩ := factor U c l f
  exact ⟨n,q.comp ⟨_,continuous_inl⟩,q.comp ⟨_,continuous_inr⟩,
    fun x => hq (.inl x),fun x => hq (.inr x)⟩

lemma continuous_binary [CompactlyGeneratedSpace X] {Y : Type} [TopologicalSpace Y]
    (c : columns) (l : loopFiber) {f g : X → U.S}
    (hf : Admissible U f) (hg : Admissible U g) (a : U.S → U.S → Y)
    (ha : ∀ n, Continuous (fun p : Loops n × Loops n => a (U.j n p.1) (U.j n p.2))) :
    Continuous (fun x => a (f x) (g x)) := by
  apply continuous_from_compactlyGeneratedSpace
  intro K _ _ _ p hp
  obtain ⟨n,q,r,hq,hr⟩ := common_stage U
    ⟨_,(continuous_of_admissible U hf).comp hp⟩
    ⟨_,(continuous_of_admissible U hg).comp hp⟩ c l
  exact ((ha n).comp (q.continuous.prodMk r.continuous)).congr
    fun x => congrArg₂ a (hq x) (hr x)

lemma continuous_parameter {K Y : Type} [TopologicalSpace K] [LocallyCompactSpace K]
    [TopologicalSpace Y] (a : K × U.S → Y)
    (ha : ∀ n, Continuous (fun p : K × Loops n => a (p.1,U.j n p.2))) :
    Continuous a := by
  have cont (x : U.S) : Continuous fun t => a (t,x) := by
    obtain ⟨n,b,rfl⟩ := U.cover x
    exact (ha n).comp (continuous_id.prodMk continuous_const)
  let f (x : U.S) : C(K,Y) := ⟨_,cont x⟩
  have cf : Continuous f := by
    apply (continuous_from U).mpr
    intro n
    exact ContinuousMap.continuous_of_continuous_uncurry _ ((ha n).comp continuous_swap)
  exact (cf.comp continuous_snd).eval continuous_fst

lemma loops_first (k : ℕ) : FirstCountableTopology (Loops k) := by
  let : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
  let : SecondCountableTopology (G k) :=
    (show IsInducing (fun a : G k => (a.val.val : Matrix (Fin k) (Fin k) ℂ)) from
      (show IsInducing (fun a : ClassicalGroups.U ℂ k => a.val) from ⟨rfl⟩).comp
        (show IsInducing (fun a : G k => a.val) from ⟨rfl⟩)).secondCountableTopology
  let : SecondCountableTopology C(I,G k) := inferInstance
  exact (show IsInducing (fun p : Loops k => (p : C(I,G k))) from ⟨rfl⟩).firstCountableTopology

lemma continuous_inverse_map (R : Inverse B U L) : Continuous R.g := by
  let := bu_generated B
  exact continuous_of_admissible U R.adm

lemma continuous_deformation (R : Inverse B U L) : Continuous R.D := by
  apply continuous_parameter U
  intro n
  let := loops_first n
  exact continuous_of_admissible U (R.stages n)

lemma precompose_based {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(Y,Z)} {y : Y} (h : f.HomotopicRel g {y}) (p : C(X,Y)) (hp : p x = y) :
    (f.comp p).HomotopicRel (g.comp p) {x} := by
  obtain ⟨H⟩ := h
  refine ⟨⟨H.toHomotopy.compContinuousMap p,?_⟩⟩
  rintro t _ rfl
  exact H.prop t _ hp

/-- Only injectivity on a dominating space is needed, even if its comparison
to the union is not itself a homotopy equivalence. -/
lemma inverse_of_domination (c : columns) (l : loopFiber)
    (M : C(U.S,B.Space)) (hM : M U.e = B.pt)
    (y : X) (i : C(U.S,X)) (p : C(X,U.S)) (hi : i U.e = y) (hp : p y = U.e)
    (dom : (p.comp i).HomotopicRel (ContinuousMap.id _) {U.e})
    (surj : ∀ b : C(B.Space,B.Space), b B.pt = B.pt → ∃ a : C(B.Space,U.S),
      a B.pt = U.e ∧ (M.comp a).HomotopicRel b {B.pt})
    (inj : ∀ a b : C(X,U.S), a y = U.e → b y = U.e →
      (M.comp a).HomotopicRel (M.comp b) {y} → a.HomotopicRel b {y}) :
    Nonempty (Inverse B U M) := by
  obtain ⟨g,hg,H⟩ := surj (.id _) rfl
  apply inverse_of_homotopies U c l M g hg H
  have ep : (M.comp p) y = B.pt := by simp [hp,hM]
  have d := inj (g.comp (M.comp p)) p (by rw [ContinuousMap.comp_apply,ep,hg]) hp
    (precompose_based H (M.comp p) ep)
  exact ((dom.comp_continuousMap (g.comp M)).symm.trans (precompose_based d i hi)).trans dom

lemma bu_vertex (A : BU) : letI := A.tower.cw
    ∃ d : Cell A.Space 0, A.pt ∈ openCell A.Space 0 d := by
  let := A.tower.cw
  obtain ⟨M,hM⟩ := A.stages.2.1
  let := (M 0).cw
  have mem : A.zero ∈ ⋃ n, ⋃ a, openCell _ n a := by rw [CWStructure.cover]; trivial
  obtain ⟨n,hn⟩ := mem_iUnion.mp mem
  obtain ⟨a,ha⟩ := mem_iUnion.mp hn
  have eq : 0 = n := by
    simpa [JointTopology.Bundles.Grass.Schubert.dim] using (M 0).dimension n a
  subst n
  obtain ⟨d,hd⟩ := hM 0 0 a
  exact ⟨d,hd ▸ mem_image_of_mem _ ha⟩

lemma raise_stage {m n : ℕ} (h : m ≤ n) :
    ∃ q : C(Loops m,Loops n), ∀ a, U.j n (q a) = U.j m a := by
  induction h with
  | refl => exact ⟨.id _,fun _ => rfl⟩
  | @step n _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨(U.i n).comp q,fun a => (U.compat n _).trans (hq a)⟩

lemma descend {Y : Type} [TopologicalSpace Y] (f : ∀ n, C(Loops n,Y))
    (h : ∀ n a, f (n+1) (U.i n a) = f n a) :
    ∃ g : C(U.S,Y), ∀ n a, g (U.j n a) = f n a := by
  have lift (m n : ℕ) (le : m ≤ n) (a : Loops m) :
      ∃ b, U.j n b = U.j m a ∧ f n b = f m a := by
    induction le with
    | refl => exact ⟨a,rfl,rfl⟩
    | @step k _ ih =>
      obtain ⟨b,hb,eb⟩ := ih
      exact ⟨_,(U.compat k b).trans hb,(h k b).trans eb⟩
  choose k b hb using U.cover
  let g (s : U.S) := f (k s) (b s)
  have eq (n : ℕ) (a : Loops n) : g (U.j n a) = f n a := by
    let s := U.j n a
    obtain ⟨v,hv,ev⟩ := lift _ _ (le_max_left (k s) n) (b s)
    obtain ⟨w,hw,ew⟩ := lift _ _ (le_max_right (k s) n) a
    exact ev.symm.trans ((congrArg (f _) (U.inj _ (hv.trans ((hb s).trans hw.symm)))).trans ew)
  exact ⟨⟨g,(continuous_from U).mpr fun n => (f n).continuous.congr fun a => (eq n a).symm⟩,eq⟩

/-- Comparison on based homotopy classes for one pointed source. -/
def Comparison (M : C(U.S,B.Space)) (y : X) : Prop :=
  (∀ g : C(X,B.Space), g y = B.pt → ∃ f : C(X,U.S), f y = U.e ∧
    (M.comp f).HomotopicRel g {y}) ∧
  ∀ f g : C(X,U.S), f y = U.e → g y = U.e →
    (M.comp f).HomotopicRel (M.comp g) {y} → f.HomotopicRel g {y}

def Dominated : Prop :=
  ∃ (Y : Type) (_t : TopologicalSpace Y) (_cw : CWStructure Y) (y : Y),
    (∃ a : Cell Y 0, y ∈ openCell Y 0 a) ∧
    ∃ (i : C(U.S,Y)) (p : C(Y,U.S)), i U.e = y ∧ p y = U.e ∧
      (p.comp i).HomotopicRel (ContinuousMap.id _) {U.e}

def ExtendTests (M : C(U.S,B.Space)) : Prop :=
  (∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y : Y),
    StableGrass.Vertex y → Comparison U (B := B) M y) →
  ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] (y : Y),
    (∃ a : Cell Y 0, y ∈ openCell Y 0 a) → Comparison U (B := B) M y

include restriction in
lemma reduce_to_cw (c : columns) (l : loopFiber) (w : Weak B F)
    (dom : Dominated U)
    (ext : ExtendTests U (B := B) ⟨L,continuous_L U F L restriction⟩) :
    Nonempty (Inverse B U L) := by
  let M : C(U.S,B.Space) := ⟨L,continuous_L U F L restriction⟩
  have allTests {Y : Type} [TopologicalSpace Y] [CWStructure Y] (y : Y)
      (hy : ∃ a : Cell Y 0, y ∈ openCell Y 0 a) : Comparison U (B := B) M y :=
    ext (fun {_} _ _ _ z v => finite_tests U F L restriction c l w z v) y hy
  obtain ⟨Y,t,cw,y,hy,i,p,hi,hp,d⟩ := dom
  let := B.tower.cw
  exact inverse_of_domination U (B := B) c l M (point_L U F L restriction) y i p hi hp d
    (allTests B.pt (bu_vertex B)).1 (allTests y hy).2

end IndexGeometry.TOP05.BottLoopInverse

namespace IndexGeometry.TOP05.BottLoopInverse.Nerve
open BottLoopInverseSpec BottSpaceSpec ThomTowerSpec ClassicalGroups Matrix Set Filter
open StableUnitary (Mat)
open scoped Topology unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k n : ℕ}
open private scalar_one from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

def includeLoop (k : ℕ) : C(Loops k,Loops (k+1)) :=
  StableUnitary.paddedMap (ContinuousMap.id _) 1

lemma standard (k : ℕ) (γ : Loops k) : Pad γ (includeLoop k γ) := by
  intro t
  rw [block,scalar_one]
  rfl
abbrev Ambient (k : ℕ) := C(I,Mat k)
def code (k : ℕ) : C(Loops k,Ambient k) :=
  ⟨fun γ => ⟨fun t => (γ t).val.val,
    continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_subtype_val.comp
      (continuous_subtype_val.comp (continuous_fst.eval continuous_snd)))⟩

def ends (k : ℕ) : Set (Ambient k) := {A | A 0 = 1 ∧ A 1 = 1}
def domain (k : ℕ) : Set (Ambient k) := {A | A ∈ ends k ∧ ∀ t, IsUnit (A t)}

lemma ends_convex (k : ℕ) : Convex ℝ (ends k) := by
  intro f hf g hg a b _ _ hab
  constructor
  · change a • f 0 + b • g 0 = _
    rw [hf.1,hg.1,← add_smul,hab,one_smul]
  · change a • f 1 + b • g 1 = _
    rw [hf.2,hg.2,← add_smul,hab,one_smul]

lemma ends_code (γ : Loops k) : code k γ ∈ ends k := by
  change (γ 0).val.val = 1 ∧ (γ 1).val.val = 1
  rw [γ.source,γ.target]
  exact ⟨rfl,rfl⟩
/-- Adjoin an identity corner on the right. -/
def corner (A : Mat k) : Mat (k+1) :=
  (fromBlocks A 0 0 (1 : Mat 1)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma corner_one : corner (1 : Mat k) = 1 :=
  congrArg Subtype.val (diagU_one (K := ℂ) (n := k) (m := 1))

lemma corner_mul (A B : Mat k) : corner (A*B) = corner A * corner B := by
  simp only [corner,submatrix_mul_equiv,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,zero_add,Matrix.one_mul]

lemma corner_star (A : Mat k) : corner (star A) = star (corner A) := by
  simp [corner,star_eq_conjTranspose,fromBlocks_conjTranspose]

lemma corner_det (A : Mat k) : (corner A).det = A.det := by
  rw [corner,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,det_one,mul_one]

lemma corner_unit {A : Mat k} (h : IsUnit A) : IsUnit (corner A) := by
  rwa [isUnit_iff_isUnit_det,corner_det,← isUnit_iff_isUnit_det]

open private scalar_one from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups
lemma diag_cont : Continuous (fun a : U ℂ k => diagU a (1 : U ℂ 1)) := by
  obtain ⟨i,hi⟩ := ClassicalGroups.inclusion ℂ k
  refine i.map.continuous.congr fun a => Subtype.ext ?_
  rw [hi,block,scalar_one]
  rfl

section Polar
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open private abs_unit polar_eq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

lemma corner_pos {A : Mat k} (h : 0 ≤ A) : 0 ≤ corner A := by
  let R := CFC.sqrt A
  have e : star R * R = A := by
    rw [(CFC.sqrt_nonneg A).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self A h
  exact (show 0 ≤ star (corner R) * corner R from star_mul_self_nonneg _)
    |>.trans_eq (by rw [← corner_star,← corner_mul,e])

lemma corner_abs (A : Mat k) : CFC.abs (corner A) = corner (CFC.abs A) := by
  apply CFC.sqrt_unique _ (corner_pos (CFC.abs_nonneg _))
  rw [← corner_mul,CFC.abs_mul_abs,corner_mul,corner_star]

lemma corner_polar (A : Mat k) (h : IsUnit A) :
    polar (corner A) (corner_unit h) = diagU (polar A h) (1 : U ℂ 1) := by
  apply Subtype.ext
  apply (abs_unit (corner_unit h)).mul_right_cancel
  change (corner A * (CFC.abs (corner A))⁻¹) * _ =
    corner (A * (CFC.abs A)⁻¹) * _
  rw [polar_eq (corner_unit h),corner_abs,← corner_mul,polar_eq h]

end Polar

/-- Place the scalar determinant correction in coordinate zero. -/
def firstScalar : ∀ n, C(↥(unitary ℂ),U ℂ (n+1))
  | 0 => ⟨fun z => ⟨!![z.val],by
      rw [mem_unitaryGroup_iff]
      ext i j
      fin_cases i; fin_cases j
      simpa [star_eq_conjTranspose,Matrix.mul_apply] using z.property.2⟩,by
      apply Continuous.subtype_mk
      apply continuous_matrix
      intro i j
      fin_cases i; fin_cases j
      exact continuous_subtype_val⟩
  | n+1 => ⟨fun z => diagU (firstScalar n z) 1,diag_cont.comp (firstScalar n).continuous⟩

lemma firstScalar_det (n) (z : unitary ℂ) : (firstScalar n z).val.det = z.val := by
  induction n with
  | zero => exact det_fin_one _
  | succ n ih =>
    change (corner (firstScalar n z).val).det = _
    rw [corner_det,ih]

lemma firstScalar_one (n) : firstScalar n 1 = 1 := by
  induction n with
  | zero => exact Subtype.ext scalar_one
  | succ n ih =>
    change diagU (firstScalar n 1) (1 : U ℂ 1) = _
    rw [ih,diagU_one]

def fixDet (n : ℕ) : C(U ℂ (n+1),G (n+1)) := by
  let d : C(U ℂ (n+1),↥(unitary ℂ)) :=
    ⟨fun a => star (⟨a.val.det,det_of_mem_unitary a.property⟩ : unitary ℂ),
      continuous_subtype_val.matrix_det.star.subtype_mk _⟩
  have h (a : U ℂ (n+1)) : (a * firstScalar n (d a)).val.det = 1 := by
    change (a.val * (firstScalar n (d a)).val).det = _
    rw [det_mul,firstScalar_det]
    exact (det_of_mem_unitary a.property).2
  exact ⟨fun a => ⟨a * firstScalar n (d a),h a⟩,
    (continuous_id.mul ((firstScalar n).continuous.comp d.continuous)).subtype_mk h⟩

lemma fixDet_su (a : G (n+1)) : fixDet n a.val = a := by
  apply Subtype.ext
  let z : unitary ℂ := ⟨a.val.val.det,det_of_mem_unitary a.val.property⟩
  change a.val * firstScalar n (star z) = a.val
  rw [show z = 1 from Subtype.ext a.property,star_one,firstScalar_one,mul_one]

lemma fixDet_pad (a : U ℂ (n+1)) :
    fixDet (n+1) (diagU a 1) = StableUnitary.direct (fixDet n a) (base 1) := by
  apply Subtype.ext
  let d {r} (v : U ℂ r) : unitary ℂ := ⟨v.val.det,det_of_mem_unitary v.property⟩
  have e : d (diagU a (1 : U ℂ 1)) = d a := Subtype.ext (corner_det a.val)
  change diagU a (1 : U ℂ 1) * firstScalar (n+1) (star (d (diagU a (1 : U ℂ 1)))) =
    diagU (a * firstScalar n (star (d a))) (1 : U ℂ 1)
  rw [e]
  change diagU a (1 : U ℂ 1) * diagU (firstScalar n (star (d a))) (1 : U ℂ 1) = _
  rw [← diagU_mul,one_mul]

def project (n : ℕ) : C(↥(domain (n+1)),Loops (n+1)) := by
  let A (p : ↥(domain (n+1)) × I) := p.1.val p.2
  have h (p) : IsUnit (A p) := p.1.property.2 _
  have c : Continuous A := (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  let P (p) := fixDet n (polar (A p) (h p))
  have e (p) (ha : A p = 1) : P p = base (n+1) := by
    have fix (M : Mat (n+1)) (u : IsUnit M) (hm : M = 1) :
        polar M u = (base (n+1)).val := by
      subst M
      exact StableUnitary.polar_fix (base (n+1)).val u
    unfold P
    rw [fix _ _ ha,fixDet_su]
  exact StableUnitary.loopFamily (fun z t => P (z,t))
    ((fixDet n).continuous.comp (continuous_polar A h c))
    (fun z => e _ z.property.1.1) (fun z => e _ z.property.1.2)

lemma project_code (γ : Loops (n+1)) (h : code _ γ ∈ domain _) :
    project n ⟨code _ γ,h⟩ = γ := by
  apply Path.ext
  funext t
  change fixDet n (polar (γ t).val.val (h.2 t)) = γ t
  rw [StableUnitary.polar_fix,fixDet_su]

lemma project_pad (A : ↥(domain (n+1))) (B : ↥(domain (n+2)))
    (h : ∀ t, B.val t = corner (A.val t)) :
    project (n+1) B = includeLoop _ (project n A) := by
  apply Path.ext
  funext t
  have e : polar (B.val t) (B.property.2 t) =
      diagU (polar (A.val t) (A.property.2 t)) (1 : U ℂ 1) := by
    generalize_proofs p
    revert p
    rw [h t]
    exact fun _ => corner_polar _ _
  change fixDet (n+1) (polar (B.val t) (B.property.2 t)) =
    StableUnitary.direct (fixDet n (polar (A.val t) (A.property.2 t))) (base 1)
  rw [e,fixDet_pad]
open scoped Matrix.Norms.Frobenius

lemma frob_trace (A : Mat k) : ‖A‖ = ((trace (star A * A)).re) ^ (1 / 2 : ℝ) := by
  rw [frobenius_norm_def,Finset.sum_comm]
  congr 1
  simp only [trace,diag_apply,star_eq_conjTranspose,Matrix.mul_apply,conjTranspose_apply,
    Complex.re_sum,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,Real.rpow_two]

lemma frob_unit (u : U ℂ k) (A : Mat k) : ‖u.val * A‖ = ‖A‖ := by
  rw [frob_trace,frob_trace A,star_mul,Matrix.mul_assoc,← Matrix.mul_assoc (star u.val),
    u.property.1,Matrix.one_mul]

lemma uniform {A : Mat k} (u : U ℂ k) (h : dist A u.val < 1) : IsUnit A := by
  have d : ‖1 - (u⁻¹).val * A‖ < 1 := by
    have e : (u⁻¹).val * u.val = 1 := congrArg Subtype.val (inv_mul_cancel u)
    rw [show 1 - (u⁻¹).val * A = (u⁻¹).val * (u.val - A) by rw [mul_sub,e],
      frob_unit,norm_sub_rev,← dist_eq_norm]
    exact h
  have q := isUnit_one_sub_of_norm_lt_one d
  rw [sub_sub_cancel] at q
  have a := (Unitary.isUnit_coe (U := u)).mul q
  rw [← Matrix.mul_assoc,show u.val * (u⁻¹).val = 1 from congrArg Subtype.val
    (mul_inv_cancel u),Matrix.one_mul] at a
  exact a

lemma corner_dist (A B : Mat k) : dist (corner A) (corner B) = dist A B := by
  rw [dist_eq_norm,dist_eq_norm,frobenius_norm_def,frobenius_norm_def]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc]
  simp [corner,submatrix_apply,show ∀ i : Fin k, i.castSucc = i.castAdd 1 from fun _ => rfl,
    show Fin.last k = Fin.natAdd k (0 : Fin 1) from rfl]

def addCorner (k : ℕ) (x : Ambient k) : Ambient (k+1) :=
  ⟨fun t => corner (x t),by
    apply continuous_matrix
    intro i j
    simp only [corner,submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp only [fromBlocks,of_apply]
    · exact x.continuous.matrix_elem _ _
    all_goals exact continuous_const⟩

lemma addCorner_iso (k : ℕ) : Isometry (addCorner k) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [ContinuousMap.dist_eq_iSup,ContinuousMap.dist_eq_iSup (f := x) (g := y)]
  exact congrArg iSup (funext fun i => corner_dist (x i) (y i))

lemma addCorner_mix (x y : Ambient k) {a b : ℝ} (e : a+b = 1) :
    addCorner k (a • x + b • y) = a • addCorner k x + b • addCorner k y := by
  apply ContinuousMap.ext
  intro t
  change corner (a • x t + b • y t) = a • corner (x t) + b • corner (y t)
  ext i j
  simp only [corner,Matrix.add_apply,Matrix.smul_apply,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp only [fromBlocks,of_apply,Sum.elim_inl,Sum.elim_inr,Matrix.add_apply,Matrix.smul_apply,← add_smul,e,one_smul]

abbrev World := Metric.InductiveLimit addCorner_iso
abbrev slot (k : ℕ) := Metric.toInductiveLimit addCorner_iso k

lemma iso (k : ℕ) : Isometry (slot k) := Metric.toInductiveLimit_isometry _ _

lemma commute (x : Ambient k) : slot (k+1) (addCorner k x) = slot k x :=
  congrFun (Metric.toInductiveLimit_commute addCorner_iso k) x

lemma slot_pad (γ : Loops k) :
    slot (k+1) (code _ (includeLoop k γ)) = slot k (code k γ) :=
  commute (code k γ)

def imageStage (k : ℕ) : C(Loops k,World) :=
  ⟨fun γ => slot k (code k γ),(iso k).continuous.comp (code k).continuous⟩

def stages : Set World := ⋃ k, range (imageStage k)
abbrev Z := ↥stages
def send (k : ℕ) : C(Loops k,Z) :=
  ⟨fun γ => ⟨imageStage k γ,mem_iUnion.mpr ⟨k,mem_range_self _⟩⟩,
    (imageStage k).continuous.subtype_mk _⟩

lemma send_pad (γ : Loops k) : send (k+1) (includeLoop k γ) = send k γ :=
  Subtype.ext (slot_pad γ)

def origin : Z := send 0 (Path.refl _)

lemma send_unit (k) : send k (Path.refl _) = origin := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : includeLoop k (Path.refl _) = Path.refl _ := by
      apply Path.ext
      funext t
      exact StableUnitary.direct_base
    rw [← e,send_pad,ih]

def Fits (x : Z) (n : ℕ) := ∃ γ : Loops (n+1), send _ γ = x

lemma fits_mono {x : Z} (p : Fits x k) (h : k ≤ n) : Fits x n := by
  induction n,h using Nat.le_induction with
  | base => exact p
  | succ n _ ih =>
    obtain ⟨γ,e⟩ := ih
    exact ⟨_,(send_pad γ).trans e⟩

lemma fits (x : Z) : ∃ n, Fits x n := by
  obtain ⟨j,γ,e⟩ := mem_iUnion.mp x.property
  exact ⟨j,includeLoop j γ, (send_pad γ).trans (Subtype.ext e)⟩

abbrev Book := ∀ n : ℕ, Ambient (n+1)

def entry (x : Z) (n : ℕ) : Loops (n+1) := by
  classical
  exact if h : Fits x n then h.choose else Path.refl _

lemma entry_eq {x : Z} (p : Fits x n) : send _ (entry x n) = x := by
  classical
  unfold entry
  rw [dite_eq_left p]
  exact p.choose_spec

def book (x : Z) : Book := fun n => code _ (entry x n)

lemma slot_book {x : Z} (p : Fits x n) : slot _ (book x n) = x.val :=
  congrArg Subtype.val (entry_eq p)

lemma book_step {x : Z} (p : Fits x n) : book x (n+1) = addCorner _ (book x n) := by
  apply (iso _).injective
  rw [slot_book (fits_mono p (Nat.le_succ _)),commute,slot_book p]

lemma book_dist {x y : Z} (p : Fits x n) (q : Fits y n) :
    dist (book x n) (book y n) = dist x y := by
  rw [← (iso _).dist_eq,slot_book p,slot_book q]
  rfl

def Good (m : ℕ) (w : Book) := ∀ n ≥ m,
  w n ∈ domain (n+1) ∧ w (n+1) = addCorner _ (w n)

def Near (m : ℕ) (x : Z) : Set Book := {w | ∀ n ≥ m,
  w n ∈ Metric.ball (book x n) 1 ∩ ends (n+1) ∧ w (n+1) = addCorner _ (w n)}

lemma near_convex (m) (x) : Convex ℝ (Near m x) := by
  intro w hw v hv a b ha hb e n h
  refine ⟨((convex_ball _ _).inter (ends_convex _)) (hw n h).1 (hv n h).1 ha hb e,?_⟩
  change a • w (n+1) + b • v (n+1) = addCorner _ (a • w n + b • v n)
  rw [(hw n h).2,(hv n h).2,addCorner_mix _ _ e]

lemma good {w : Book} {m} {x} (h : w ∈ Near m x) : Good m w := by
  intro n hn
  obtain ⟨⟨b,e⟩,s⟩ := h n hn
  exact ⟨⟨e,fun t => uniform (entry x n t).val
    (lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := w n) (g := book x n) t) b)⟩,s⟩

lemma near_book {x y : Z} (hx : Fits x n) (hy : Fits y n) (h : dist y x < 1) :
    book y ∈ Near n x := by
  intro m hm
  exact ⟨⟨by rw [Metric.mem_ball,book_dist (fits_mono hy hm) (fits_mono hx hm)]; exact h,
    ends_code _⟩,book_step (fits_mono hy hm)⟩


open P202.Cellular
open P202.Topology (simplicialRealizationCW simplicialChart_interior simplicialChart_range
  simplicialChartContinuous simplicialChartEmbedding)

def coverSet (x : Z) := Metric.ball x 1 ∩ {y | y ≠ origin ∨ x = origin}

lemma cover_open (x : Z) : IsOpen (coverSet x) := by
  apply Metric.isOpen_ball.inter
  by_cases h : x = origin
  · simp [h]
  · simpa [h] using (isOpen_ne_fun continuous_id (continuous_const (y := origin)))

def nerve : P202.Cellular.AbstractSimplicialComplex Z where
  simplices := {s | s.Nonempty ∧ ∃ x, ∀ i ∈ s, x ∈ coverSet i}
  nonempty _ h := h.1
  face := by
    rintro s t ⟨_,x,h⟩ hts ht
    exact ⟨ht,x,fun i hi => h i (hts hi)⟩

abbrev Y := nerve.Realization

lemma partition_exists : ∃ ρ : PartitionOfUnity Z Z univ, ρ.IsSubordinate coverSet := by
  exact PartitionOfUnity.exists_isSubordinate isClosed_univ _ cover_open fun x _ =>
    mem_iUnion.mpr ⟨x,Metric.mem_ball_self zero_lt_one,(Classical.em (x = origin)).symm⟩

def weight (ρ : PartitionOfUnity Z Z univ) (x : Z) : Convexity.StdSimplex ℝ Z where
  weights := ⟨ρ.finsupport x,fun i => ρ i x,fun i => ρ.mem_finsupport x⟩
  nonneg i := ρ.nonneg i x
  total := ρ.sum_finsupport (mem_univ x)

variable {ρ : PartitionOfUnity Z Z univ} (hρ : ρ.IsSubordinate coverSet)

include hρ in
lemma active (x : Z) (i : Z) (h : i ∈ (weight ρ x).weights.support) : x ∈ coverSet i :=
  hρ i (subset_closure (show x ∈ Function.support (ρ i) from (ρ.mem_finsupport x).mp h))

def toNerve (hρ : ρ.IsSubordinate coverSet) (x : Z) : Y :=
  ⟨weight ρ x, Convexity.StdSimplex.support_weights_nonempty _, x, active hρ x⟩

lemma local_face (x : Z) : ∃ s : nerve.Simplex,
    ∀ᶠ y in 𝓝 x, (toNerve hρ y).val.weights.support ⊆ s.val := by
  obtain ⟨s,N,hN,hV,hs⟩ := ρ.exists_finset_nhds_support_subset hρ cover_open x
  have sub (y) (hy : y ∈ N) : (weight ρ y).weights.support ⊆ s :=
    fun i hi => hs y hy ((ρ.mem_finsupport y).mp hi)
  have ne := (Convexity.StdSimplex.support_weights_nonempty _).mono (sub x (mem_of_mem_nhds hN))
  exact ⟨⟨s,ne,x,mem_iInter₂.mp (hV (mem_of_mem_nhds hN))⟩,Filter.mem_of_superset hN sub⟩

lemma continuous_toNerve : Continuous (toNerve hρ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨s,hs⟩ := local_face hρ x
  let T := {y | (toNerve hρ y).val.weights.support ⊆ s.val}
  suffices ContinuousOn (toNerve hρ) T from this.continuousAt hs
  choose b hb using fun y : T => (simplicialChart_range nerve s (toNerve hρ y)).mpr y.property
  let coord (a : Y) : Z → ℝ := a.val.weights
  have emb : Topology.IsEmbedding (coord ∘ nerve.simplexChart s) := by
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact continuous_pi fun i => (Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
        (Convexity.StdSimplex.continuous_map ℝ (Subtype.val : s.val → Z))
    · intro u v e
      apply (simplicialChartEmbedding nerve s).injective
      exact Subtype.ext (Convexity.StdSimplex.ext (Finsupp.ext (congrFun e)))
  have cb : Continuous b := by
    apply emb.continuous_iff.mpr
    have eq : (coord ∘ nerve.simplexChart s) ∘ b = fun y => coord (toNerve hρ y.val) :=
      funext fun y => congrArg coord (hb y)
    rw [eq]
    exact continuous_pi fun i => (ρ i).continuous.comp continuous_subtype_val
  exact continuousOn_iff_continuous_domRestrict.mpr
    (((simplicialChartContinuous nerve s).comp cb).congr hb)

lemma nerve_vertex : ∃ cw : CWStructure Y, letI := cw
    ∃ a : Cell Y 0, toNerve hρ origin ∈ openCell Y 0 a := by
  obtain ⟨cw,e,h⟩ := simplicialRealizationCW nerve
  let := cw
  let z := toNerve hρ origin
  let s : nerve.Simplex := ⟨z.val.weights.support,z.property⟩
  have one : s.val.card = 0 + 1 := by
    obtain ⟨i,hi⟩ := nerve.nonempty _ s.property
    have eq (j) (hj : j ∈ s.val) : j = origin :=
      (active hρ origin j hj).2.resolve_left (not_not.mpr rfl)
    apply Finset.card_eq_one.mpr
    exact ⟨origin,Finset.ext fun j => by
      rw [Finset.mem_singleton]
      exact ⟨eq j,fun hj => (hj.trans (eq i hi).symm).symm ▸ hi⟩⟩
  let a := (e 0).symm ⟨s,one⟩
  refine ⟨cw,a,?_⟩
  rw [(h 0 a).1,simplicialChart_interior]
  simp only [a,Equiv.apply_symm_apply]
  rfl

def average (p : Y) : Book := ∑ i ∈ p.val.weights.support, p.val.weights i • book i

lemma average_on (s : nerve.Simplex) (p : Y) (h : p.val.weights.support ⊆ s.val) :
    average p = ∑ i ∈ s.val, p.val.weights i • book i := by
  apply Finset.sum_subset h
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi]
  funext j
  apply ContinuousMap.ext
  intro t
  apply Matrix.ext
  intro a b
  exact zero_smul ℝ (book i j t a b)

lemma average_chart (s : nerve.Simplex) : Continuous (average ∘ nerve.simplexChart s) := by
  have c (i : Z) : Continuous (fun t => (nerve.simplexChart s t).val.weights i) :=
    (Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
      (Convexity.StdSimplex.continuous_map ℝ (Subtype.val : s.val → Z))
  refine (continuous_finsetSum s.val (fun i _ => (c i).smul (continuous_const (y := book i)))).congr ?_
  exact fun t => (average_on s _ ((simplicialChart_range nerve s _).mp ⟨t,rfl⟩)).symm

lemma continuous_average : Continuous average := by
  change Continuous[⨆ s : nerve.Simplex,
    TopologicalSpace.coinduced (nerve.simplexChart s) inferInstance, _] average
  rw [continuous_iSup_dom]
  exact fun s => continuous_coinduced_dom.mpr (average_chart s)

lemma average_mem (p : Y) (s : Set Book) (c : Convex ℝ s)
    (h : ∀ i ∈ p.val.weights.support, book i ∈ s) : average p ∈ s := by
  exact c.sum_mem (t := p.val.weights.support) (w := fun i => p.val.weights i) (z := book)
    (fun i _ => p.val.nonneg i) p.val.total h

lemma average_near (p : Y) (x : Z) (m : ℕ) (hx : Fits x m)
    (hs : ∀ i ∈ p.val.weights.support, Fits i m ∧ x ∈ coverSet i) :
    average p ∈ Near m x := by
  apply average_mem p _ (near_convex m x)
  intro i hi
  obtain ⟨h,d,_⟩ := hs i hi
  exact near_book hx h (by rw [dist_comm]; exact d)

lemma face_good (s : nerve.Simplex) :
    ∃ m, ∀ p : Y, p.val.weights.support ⊆ s.val → Good m (average p) := by
  classical
  obtain ⟨x,hx⟩ := s.property.2
  let m := (insert x s.val).sup (fun i => (fits i).choose)
  have bound (i) (hi : i ∈ insert x s.val) : Fits i m :=
    fits_mono (fits i).choose_spec (Finset.le_sup (f := fun i => (fits i).choose) hi)
  exact ⟨m,fun p hp => good (average_near p x m (bound x (Finset.mem_insert_self _ _))
    fun i hi => ⟨bound i (Finset.mem_insert_of_mem (hp hi)),hx i (hp hi)⟩)⟩

lemma avg_point : average (toNerve hρ origin) = book origin := by
  change average _ ∈ ({book origin} : Set Book)
  refine (show Convex ℝ ({book origin} : Set Book) from convex_singleton _).sum_mem
    (t := (weight ρ origin).weights.support) (z := book) (w := fun i => (weight ρ origin).weights i)
    (fun i _ => (weight ρ origin).nonneg i) (weight ρ origin).total ?_
  intro i hi
  exact congrArg book ((active hρ origin i hi).2.resolve_left (not_not.mpr rfl))

attribute [local instance] unionTopology
variable (A : StageUnion)

lemma incl (k : ℕ) (a : Loops k) : A.i k a = includeLoop k a := by
  apply Path.ext
  funext t
  exact Subtype.ext (Subtype.ext ((A.standard k a t).trans (standard k a t).symm))

lemma pad_j (k : ℕ) (a : Loops k) : A.j (k+1) (includeLoop k a) = A.j k a := by
  rw [← incl A,A.compat]

lemma toMetric : ∃ u : C(A.S,Z), ∀ k a, u (A.j k a) = send k a :=
  descend A send fun n a => by rw [incl,send_pad]

def atRank (m : ℕ) (w : Book) (h : w m ∈ domain (m+1)) :=
  A.j (m+1) (project m ⟨w m,h⟩)

lemma stable_rank (w : Book) (h : Good k w) (le : k ≤ n) :
    atRank A n w (h n le).1 = atRank A k w (h k le_rfl).1 := by
  induction n,le using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    refine Eq.trans ?_ ih
    unfold atRank
    have e := project_pad (n := j) ⟨w j,(h j hj).1⟩ ⟨w (j+1),(h _ (by omega)).1⟩
      (fun t => DFunLike.congr_fun (h j hj).2 t)
    rw [e,pad_j]

open scoped Classical in
def evaluate (w : Book) : A.S :=
  if h : ∃ m, Good m w then atRank A h.choose w (h.choose_spec _ le_rfl).1 else A.e

lemma evaluate_eq {w : Book} (h : Good k w) :
    evaluate A w = atRank A k w (h k le_rfl).1 := by
  have p : ∃ m, Good m w := ⟨_,h⟩
  rw [evaluate,dite_eq_left p]
  exact (stable_rank A w p.choose_spec (le_max_left _ k)).symm.trans
    (stable_rank A w h (le_max_right _ _))

lemma evaluate_cont {T : Type} [TopologicalSpace T] (w : T → Book)
    (h : ∀ t, Good k (w t)) (c : Continuous (fun t => w t k)) :
    Continuous (fun t => evaluate A (w t)) := by
  have hc := (continuous_stage A (k+1)).comp ((project k).continuous.comp
    (c.subtype_mk (fun t => (h t k le_rfl).1)))
  exact hc.congr fun t => (evaluate_eq A (h t)).symm

lemma continuous_back : Continuous (evaluate A ∘ average) := by
  change Continuous[⨆ s : nerve.Simplex,
    TopologicalSpace.coinduced (nerve.simplexChart s) inferInstance, _] _
  rw [continuous_iSup_dom]
  intro s
  apply continuous_coinduced_dom.mpr
  obtain ⟨m,hm⟩ := face_good s
  exact evaluate_cont A (average ∘ nerve.simplexChart s)
    (fun t => hm _ ((simplicialChart_range nerve s _).mp ⟨t,rfl⟩))
    ((continuous_apply m).comp (average_chart s))
private lemma zero_path (f : Ambient k) : (0 : ℝ) • f = 0 := by
  apply ContinuousMap.ext
  intro t
  apply Matrix.ext
  intro i j
  change (0 : ℝ) • (f t i j) = (0 : ℂ)
  exact zero_smul ℝ (f t i j)
lemma send_injective (k) : Function.Injective (send k) := by
  intro a b e
  have h : code k a = code k b := (iso k).injective (congrArg Subtype.val e)
  apply Path.ext
  funext t
  exact Subtype.ext (Subtype.ext (DFunLike.congr_fun h t))

lemma eval_send (a : Loops k) : evaluate A (book (send k a)) = A.j k a := by
  let b := includeLoop k a
  have hs : send (k+1) b = send k a := send_pad a
  have h : Fits (send k a) k := ⟨b,hs⟩
  have g := good (near_book h h (by simp))
  rw [evaluate_eq A g, atRank]
  have e : entry (send k a) k = b :=
    send_injective _ ((entry_eq h).trans hs.symm)
  exact (congrArg (A.j (k+1)) ((project_code _ _).trans e)).trans (pad_j A k a)

def blend (hρ : ρ.IsSubordinate coverSet) (t : I) (x : Z) : Book :=
  (1-t.val) • average (toNerve hρ x) + t.val • book x

lemma blend_point (t : I) : blend hρ t origin = book origin := by
  rw [blend,avg_point]
  funext j
  apply ContinuousMap.ext
  intro u
  apply Matrix.ext
  intro a b
  change (1-t.val) • (book origin j u a b) + t.val • (book origin j u a b) = _
  rw [← add_smul,sub_add_cancel,one_smul]

lemma blend_zero (x : Z) : blend hρ 0 x = average (toNerve hρ x) := by
  funext m
  change (1-(0 : I).val) • average (toNerve hρ x) m + (0 : I).val • book x m = _
  simp [zero_path]

lemma blend_one (x : Z) : blend hρ 1 x = book x := by
  funext m
  change (1-(1 : I).val) • average (toNerve hρ x) m + (1 : I).val • book x m = _
  simp [zero_path]

lemma blend_good (t : I) (x : Z) (m : ℕ) (hx : Fits x m)
    (hs : ∀ i ∈ (toNerve hρ x).val.weights.support, Fits i m) :
    Good m (blend hρ t x) := by
  exact good (near_convex m x
    (average_near _ x m hx fun i hi => ⟨hs i hi,active hρ x i hi⟩)
    (near_book hx hx (by simp)) (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _))

lemma continuous_book (le : k ≤ n) :
    Continuous fun a : Loops k => book (send k a) n := by
  apply (iso _).isEmbedding.continuous_iff.mpr
  refine (imageStage k).continuous.congr fun a => ?_
  have h : Fits (send k a) k := ⟨_,send_pad a⟩
  exact (slot_book (fits_mono h le)).symm

lemma continuous_blend (k : ℕ) : Continuous fun z : I × Loops k =>
    evaluate A (blend hρ z.1 (send k z.2)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨s,hs⟩ := local_face hρ (send k z.2)
  let T := {p : I × Loops k | (toNerve hρ (send k p.2)).val.weights.support ⊆ s.val}
  have ht : T ∈ 𝓝 z := ((send k).continuous.comp continuous_snd).continuousAt hs
  let m := max k (s.val.sup (fun i => (fits i).choose))
  let w (p : T) := blend hρ p.val.1 (send k p.val.2)
  have gw (p : T) : Good m (w p) := by
    apply blend_good
    · exact fits_mono (k := k) ⟨_,send_pad _⟩ (le_max_left _ _)
    · intro i hi
      exact fits_mono (fits i).choose_spec ((Finset.le_sup (f := fun i => (fits i).choose)
        (p.property hi)).trans (le_max_right _ _))
  have cw : Continuous (fun p : T => w p m) := by
    have ct : Continuous (fun p : T => p.val.1.val) := continuous_subtype_val.fst.subtype_val
    have cs : Continuous (fun p : T => p.val.2) := continuous_subtype_val.snd
    have ca := (continuous_apply m).comp (continuous_average.comp
      ((continuous_toNerve hρ).comp ((send k).continuous.comp cs)))
    exact (((continuous_const (y := (1 : ℝ))).sub ct).smul ca).add
      (ct.smul ((continuous_book (show k ≤ m from le_max_left _ _)).comp cs))
  apply ContinuousOn.continuousAt _ ht
  exact continuousOn_iff_continuous_domRestrict.mpr (evaluate_cont A w gw cw)

theorem domination : Dominated A := by
  obtain ⟨part,hpart⟩ := partition_exists
  obtain ⟨u,hu⟩ := toMetric A
  have ue : u A.e = origin := by rw [← A.unit 0,hu]; rfl
  obtain ⟨cw,hv⟩ := nerve_vertex hpart
  let i : C(A.S,Y) := ⟨_,(continuous_toNerve hpart).comp u.continuous⟩
  let p : C(Y,A.S) := ⟨_,continuous_back A⟩
  have pe : p (toNerve hpart origin) = A.e := by
    change evaluate A (average _) = _
    rw [avg_point,origin,eval_send,A.unit]
  refine ⟨Y,_,cw,_,hv,i,p,congrArg (toNerve hpart) ue,pe,?_⟩
  let D (z : I × A.S) := evaluate A (blend hpart z.1 (u z.2))
  have cont : Continuous D := by
    apply continuous_parameter A
    intro r
    exact (continuous_blend hpart A r).congr fun z => by simp [D,hu]
  have start (x : A.S) : D (0,x) = p (i x) := by simp only [D,blend_zero]; rfl
  have finish (x : A.S) : D (1,x) = x := by
    obtain ⟨r,a,rfl⟩ := A.cover x
    simp only [D,blend_one,hu,eval_send]
  refine ⟨⟨⟨⟨D,cont⟩,start,finish⟩,?_⟩⟩
  intro t x hx
  change x = A.e at hx
  subst x
  change D (t,A.e) = p (i A.e)
  rw [← start]
  simp only [D,ue,blend_point]

end IndexGeometry.TOP05.BottLoopInverse.Nerve
namespace IndexGeometry.TOP05.BottLoopInverse.Test
open P202.Cellular P202.Topology Set Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

inductive Shape (m : ℕ) : ℕ → Type
  | pt : Shape m 0
  | top : Shape m m

variable {X : Type} [TopologicalSpace X] [T2Space X] {m : ℕ} (x : X) (q : C(Disk m,X))

@[instance_reducible] def cells : CellStructure X where
  Cell := Shape m
  characteristic
    | _, .pt => .const _ x
    | _, .top => q

lemma finite_shape (n : ℕ) : Finite (Σ i, Shape n i) := by
  apply Finite.of_surjective (fun b : Bool => if b then (⟨0,.pt⟩ : Σ i, Shape n i) else ⟨n,.top⟩)
  rintro ⟨i,a⟩
  cases a
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

lemma vertex_of_disk
    (emb : IsEmbedding (q ∘ interiorInclusion m))
    (ran : range (q ∘ interiorInclusion m) = {x}ᶜ)
    (bd : ∀ z : Sphere m, q (boundaryInclusion m z) = x) :
    StableGrass.Vertex x := by
  classical
  let := cells x q
  have pt : openCell X 0 (Shape.pt (m := m)) = {x} := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨0,Metric.mem_ball_self zero_lt_one⟩,rfl⟩
  have top : openCell X m (Shape.top (m := m)) = {x}ᶜ := ran
  have cov (y : X) : ∃ i, ∃ a : Cell X i, y ∈ openCell X i a := by
    by_cases h : y = x
    · exact ⟨0,.pt,pt.symm ▸ h⟩
    · exact ⟨m,.top,top.symm ▸ h⟩
  have hi : ∀ n (c : Cell X n), IsEmbedding (interiorMap X n c) := by
    intro i a
    cases a with
    | pt => exact .of_subsingleton _
    | top => exact emb
  have hd : (univ : Set (Σ n, Cell X n)).PairwiseDisjoint
      (fun c => openCell X c.1 c.2) := by
    rintro ⟨i,a⟩ _ ⟨j,b⟩ _ ne
    cases a <;> cases b
    · exact (ne rfl).elim
    · exact (show Disjoint (openCell X 0 (.pt : Shape m 0)) (openCell X m (.top : Shape m m))
        by rw [pt,top]; exact disjoint_compl_right)
    · exact (show Disjoint (openCell X m (.top : Shape m m)) (openCell X 0 (.pt : Shape m 0))
        by rw [pt,top]; exact disjoint_compl_left)
    · exact (ne rfl).elim
  have hc : ⋃ (n : ℕ) (c : Cell X n), openCell X n c = univ := by
    ext y
    simp only [mem_iUnion,mem_univ,iff_true]
    exact cov y
  have hb : ∀ n (c : Cell X n), MapsTo (boundaryMap X n c) univ (skeletonLT X n) := by
    intro i a z _
    have pos : 0 < i := by
      by_contra! hn
      have e := Metric.mem_sphere.mp z.property
      obtain rfl : i = 0 := by omega
      simp [Subsingleton.elim z.val 0] at e
    cases a with
    | pt => exact (lt_irrefl _ pos).elim
    | top =>
      refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨pos,mem_iUnion.mpr ⟨.pt,?_⟩⟩⟩
      rw [pt]
      exact bd z
  have hf : ∀ n (c : Cell X n), ∃ F : Finset (Σ i, Cell X i),
      closedCell X n c ⊆ ⋃ d ∈ F, openCell X d.1 d.2 := by
    let := finite_shape m
    let := Fintype.ofFinite (Σ i, Shape m i)
    intro n c
    refine ⟨Finset.univ,fun y _ => ?_⟩
    obtain ⟨i,a,h⟩ := cov y
    exact mem_iUnion₂.mpr ⟨⟨i,a⟩,Finset.mem_univ _,h⟩
  have hw : ∀ S : Set X, IsClosed S ↔
      ∀ n (c : Cell X n), IsClosed (characteristic X n c ⁻¹' S) := by
    intro S
    refine ⟨fun h i a => h.preimage (characteristic X i a).continuous,fun h => ?_⟩
    have e : S = ({x} ∩ S) ∪ q '' (q ⁻¹' S) := by
      ext y
      constructor
      · intro hy
        by_cases h : y = x
        · exact Or.inl ⟨h,hy⟩
        · obtain ⟨z,hz⟩ := ran.ge (show y ∈ ({x} : Set X)ᶜ from h)
          exact Or.inr ⟨interiorInclusion m z,show (q ∘ interiorInclusion m) z ∈ S from hz.symm ▸ hy,hz⟩
      · exact fun h => h.elim And.right (fun he => image_preimage_subset q S he)
    rw [e]
    exact (finite_singleton x |>.inter_of_left S |>.isClosed).union
      (((h m .top).isCompact.image q.continuous).isClosed)
  exact ⟨cwStructureOfWeak hi hd hc hb hf hw,finite_shape m,.pt,pt.symm ▸ mem_singleton x⟩

lemma bool_vertex : StableGrass.Vertex false := by
  refine vertex_of_disk false (m := 0) (.const _ true) (.of_subsingleton _) ?_ ?_
  · ext b
    cases b
    · exact iff_of_false (by rintro ⟨z,h⟩; cases h) (by simp)
    · exact iff_of_true ⟨⟨0,Metric.mem_ball_self zero_lt_one⟩,rfl⟩ (by simp)
  · intro z
    have e := Metric.mem_sphere.mp z.property
    simp [Subsingleton.elim z.val 0] at e

open P202Specs.Topology (UnitCube CubeBoundary)
lemma quotient_vertex {n : ℕ} (p : X) (q : C(UnitCube n,X))
    (hq : IsQuotientMap q)
    (bd : ∀ t, q t = p ↔ t ∈ CubeBoundary n)
    (fiber : ∀ a b, q a = q b → a = b ∨ q a = p) : StableGrass.Vertex p := by
  let e := DiskCylinder.cube n
  let f : C(Disk n,X) := q.comp ⟨e,e.continuous⟩
  have hf : IsQuotientMap f := hq.comp e.isQuotientMap
  have eq (z : Disk n) : f z = p ↔ ‖z.val‖ = 1 :=
    (bd _).trans (DiskCylinder.cube_boundary n z)
  have neq (a : OpenDisk n) : f (interiorInclusion n a) ≠ p := by
    rw [Ne,eq]
    exact (show ‖a.val‖ < 1 by simpa using Metric.mem_ball.mp a.property).ne
  have unique (a : OpenDisk n) (b : Disk n) (h : f (interiorInclusion n a) = f b) :
      interiorInclusion n a = b :=
    e.injective ((fiber _ _ h).resolve_right (neq a))
  refine vertex_of_disk p f ?_ ?_ ?_
  · have ci : IsEmbedding (interiorInclusion n) := .inclusion Metric.ball_subset_closedBall
    refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (f.continuous.comp ci.continuous) (fun a b h => ci.injective (unique a _ h)) ?_).isEmbedding
    intro S hs
    apply hf.isOpen_preimage.mp
    have h : f ⁻¹' ((f ∘ interiorInclusion n) '' S) = interiorInclusion n '' S := by
      ext b
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨a,ha,unique a b h⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨a,ha,rfl⟩
    rw [h]
    exact Metric.isOpen_ball.isOpenMap_inclusion Metric.ball_subset_closedBall S hs
  · ext b
    constructor
    · rintro ⟨a,rfl⟩
      exact neq a
    · intro h
      obtain ⟨a,rfl⟩ := hf.surjective b
      have le : ‖a.val‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp a.property
      have lt := le.lt_of_ne fun ha => h ((eq a).mpr ha)
      exact ⟨⟨a.val,Metric.mem_ball.mpr (by simpa using lt)⟩,rfl⟩
  · intro z
    apply (eq _).mpr
    change ‖z.val‖ = 1
    simpa only [dist_zero_right] using Metric.mem_sphere.mp z.property

end IndexGeometry.TOP05.BottLoopInverse.Test
namespace IndexGeometry.TOP05.BottLoopInverse
attribute [local instance] unionTopology
open BottLoopInverseSpec BottSpaceSpec P202.Cellular P202Specs.Topology
open JointTopology.Homotopy
open scoped unitInterval Topology
variable (A : StageUnion) {D : BU} (M : C(A.S,D.Space))

def Tests : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y : Y),
    StableGrass.Vertex y → Comparison A (B := D) M y

variable (pt : M A.e = D.pt) (tests : Tests A (D := D) M)

include pt tests in
lemma path_to (z : A.S) : Nonempty (Path A.e z) := by
  let := Grassmann.connected.{0}.2.2 D.tower D.stages
  let p := PathConnectedSpace.somePath (M A.e) (M z)
  let a : C(Bool,A.S) := .const _ A.e
  let b : C(Bool,A.S) := ⟨fun j => if j then z else A.e,continuous_of_discreteTopology⟩
  let H (w : I × Bool) := if w.2 then p w.1 else M A.e
  have h : (M.comp a).HomotopicRel (M.comp b) {false} := by
    have c : Continuous H := by
      apply continuous_iff_continuousAt.mpr
      intro w
      have ev : ∀ᶠ v : I × Bool in 𝓝 w, v.2 = w.2 :=
        continuous_snd.continuousAt (isOpen_discrete {w.2} |>.mem_nhds rfl)
      have cc : Continuous (fun v : I × Bool => if w.2 then p v.1 else M A.e) := by
        cases hw : w.2 <;> simp <;> fun_prop
      exact cc.continuousAt.congr (ev.mono fun v hv => by simp [H,hv])
    refine ⟨⟨⟨⟨H,c⟩,?_,?_⟩,?_⟩⟩
    · rintro (_|_) <;> simp [H,a]
    · rintro (_|_) <;> simp [H,b]
    · rintro t _ rfl
      rfl
  obtain ⟨K⟩ := (tests false Test.bool_vertex).2 a b rfl rfl h
  exact ⟨⟨⟨fun t => K (t,true),K.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    K.apply_zero true,K.apply_one true⟩⟩

include pt tests in
lemma based_bijective (n : ℕ) : Function.Bijective
    (higherInduced n (⟨M,rfl⟩ : PointedMap _ _ A.e (M A.e))) := by
  let P : PointedMap _ _ A.e (M A.e) := ⟨M,rfl⟩
  obtain ⟨p,q,hq,bd,fi,classes⟩ := C1_1.spheres.{0} n
  have v := Test.quotient_vertex p q hq bd fi
  have cp : IsCompact (Set.univ : Set (C1_1.Spec.Sphere (n+1))) := by
    rw [← Set.range_eq_univ.mpr hq.surjective]
    exact isCompact_range q.continuous
  let := isCompact_univ_iff.mp cp
  obtain ⟨a,ra,sa,ea⟩ := classes A.S A.e
  obtain ⟨b,rb,sb,eb⟩ := classes D.Space (M A.e)
  have natural (u : PointedMap _ _ p A.e) :
      higherInduced n P (a u) = b (P.comp u) := by
    obtain ⟨i,hi,ei⟩ := ra u
    obtain ⟨j,hj,ej⟩ := rb (P.comp u)
    rw [ei,ej,C1_1.maps.{0,0,0}.1]
    apply congrArg cubeClass
    apply Subtype.ext
    change M.comp i.val = j.val
    rw [hi,hj]
    rfl
  constructor
  · intro x y e
    obtain ⟨u,rfl⟩ := sa x
    obtain ⟨w,rfl⟩ := sa y
    change higherInduced n P (a u) = higherInduced n P (a w) at e
    rw [natural,natural] at e
    exact (ea u w).mpr ((tests p v).2 u.map w.map u.point w.point
      ((eb _ _).mp e))
  · intro y
    obtain ⟨u,rfl⟩ := sb y
    obtain ⟨f,hf,h⟩ := (tests p v).1 u.map (u.point.trans pt)
    exact ⟨_,(natural ⟨f,hf⟩).trans ((eb _ u).mpr h)⟩

open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

include pt tests in
lemma weak_equivalence : IsWeakHomotopyEquivalence M := by
  constructor
  · constructor
    · intro x y _
      obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective x
      obtain ⟨b,rfl⟩ := ZerothHomotopy.mk_surjective y
      have e (z) := (C1_1.lowDegrees.{0,0}.2.1 A.S A.e z).mpr (path_to A M pt tests z)
      exact (e a).symm.trans (e b)
    · intro y
      obtain ⟨z,rfl⟩ := ZerothHomotopy.mk_surjective y
      let := Grassmann.connected.{0}.2.2 D.tower D.stages
      exact ⟨ZerothHomotopy.mk A.e,(C1_1.lowDegrees.{0,0}.2.1 D.Space (M A.e) z).mpr
        ⟨PathConnectedSpace.somePath _ _⟩⟩
  · intro n z
    obtain ⟨d⟩ := path_to A M pt tests z
    exact moveBij M n d (based_bijective A M pt tests n)

include pt in
lemma extend_tests : ExtendTests A (B := D) M := by
  intro h W _ _ w hw
  have we := weak_equivalence A M pt h
  obtain ⟨c,hc⟩ := hw
  obtain ⟨S,hS⟩ := C2_3.vertexPair w (Set.mem_iUnion.mpr
    ⟨0,Set.mem_iUnion.mpr ⟨by simp,Set.mem_iUnion.mpr ⟨c,hc⟩⟩⟩)
  constructor
  · intro g hg
    obtain ⟨a,ha,H⟩ := HWeakLift.lift M we W S g (.const _ A.e) (fun z =>
      pt.trans (hg.symm.trans (congrArg g (Set.mem_singleton_iff.mp (hS.le z.property)).symm)))
    rw [hS] at H
    exact ⟨a,ha ⟨w,hS.ge rfl⟩,H.symm⟩
  · intro f g hf hg H
    rw [← hS] at H ⊢
    apply HWeakLift.reflectRel M we S _ H
    rw [hS]
    rintro _ rfl
    exact hf.trans hg.symm

theorem existence : BottLoopInverseSpec.existence := by
  intro _ c l _ _ _ _ B F w U L r
  exact reduce_to_cw U F L r c l w (Nerve.domination U)
    (extend_tests U (D := B) ⟨L,continuous_L U F L r⟩ (point_L U F L r))

end IndexGeometry.TOP05.BottLoopInverse
