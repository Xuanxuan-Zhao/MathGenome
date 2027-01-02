import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.DiscreteSubset
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Convex.Topology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableUnitary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottLoopInverse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottBinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottAssociativity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottAddition

noncomputable section
open IndexGeometry.TOP05.BottLoopInverse.Nerve
  (includeLoop standard Ambient code ends domain ends_convex ends_code)
open private zero_path from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottLoopInverse

namespace IndexGeometry.TOP05.BottSpace
open BottSpaceSpec ThomTowerSpec ThomTowerSpec.Bott StableUnitarySpec StableGrass
open BundleKSpec (K0 rankAt evaluation)
open JointTopology.Bundles.Grass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev BU := BottSpaceSpec.BU
abbrev BottSystem := BottSpaceSpec.BottSystem

theorem grassExists : BottSpaceSpec.grassExists := by
  obtain ⟨U,w,ht,_⟩ := StableGrass.representation.{0}
  exact ⟨⟨U,ht,w⟩⟩

theorem stagesResult : BottSpaceSpec.stagesResult := by
  intro B
  refine ⟨fun r N => ⟨fun w => B.tower.inc r (extendPlane le_top w),
    (B.tower.emb r).continuous.comp (extendCont r N)⟩,fun _ _ _ => rfl,?_⟩
  intro Y _ _ f
  obtain ⟨r,g,hg⟩ := B.stages.2.2 Y f
  obtain ⟨N,h,hh⟩ := Grassmann.reduction.1 ℂ r Y g
  exact ⟨r,N,h,ContinuousMap.ext fun y => (congrArg (B.tower.inc r) (hh y)).trans (hg y)⟩

/-- The base plane of a complex Thom representative has the same image in BU
after the first coordinate is added by the double suspension map. -/
theorem fixedLine (B : BU) {r N : ℕ} (a : ThomLevels.Frame ℂ r N)
    (b : ThomLevels.Frame ℂ (r+1) (N+1)) (h : ThomLevels.addsLine a b) :
    B.tower.inc (r+1) (extendPlane le_top (spanMap b)) =
      B.tower.inc r (extendPlane le_top (spanMap a)) := by
  have w : extendPlane le_top (spanMap b) =
      B.tower.step r (extendPlane le_top (spanMap a)) := by
    apply (Plane.mk.injEq ..).mpr
    ext z
    rw [B.stages.1]
    change (∃ v, b.eval v = z) ↔ (∃ v, a.eval v = fun j => z (j+1))
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,funext fun j => ((h v).2 j).symm⟩
    · rintro ⟨v,hv⟩
      refine ⟨Fin.cons (z 0) v,?_⟩
      funext j
      cases j with
      | zero => exact ((h _).1).trans (Fin.cons_zero ..)
      | succ j =>
        rw [(h _).2]
        simpa only [Fin.cons_succ] using congrFun hv j
  rw [w,B.tower.compat]

theorem grass (B : BU) : GrassClassification B := by
  intro Y _ _ _
  exact ⟨StableGrass.classification B.stages,
    fun y hy => based_classification B.stages y hy B.zero,
    fun f => realized B.stages (liftMap B f)⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {B : BU} {a b : K0 X} {f g : C(X,B.Space)}

/-- Rank zero at every point is essential for disconnected tests. -/
lemma rank_zero (a : ↥(vanishing X)) (x : X) : rankAt ℂ x a.val = 0 := by
  obtain ⟨E,r,h⟩ := BundleGroup.normal a.val
  have e := (StableUnitary.point_vanish a E r h x).1
  rw [h,map_sub]
  change (E.rank x : ℤ) - (0 : ℕ) - ((r : ℤ) - (0 : ℕ)) = 0
  rw [e,sub_self]

open private pointwiseZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottAddition

lemma dropRank (a : ↥(vanishing X)) (l : C(X,Target B.tower))
    (h : Represents B.tower a.val l) :
    Classifies B a.val (ContinuousMap.snd.comp l) := by
  have e : liftMap B (ContinuousMap.snd.comp l) = l :=
    ContinuousMap.ext fun x => Prod.ext ((rank_rep h x).trans (rank_zero a x)).symm rfl
  unfold Classifies
  rwa [e]

lemma equal_iff (hf : Classifies B a f) (hg : Classifies B b g) :
    a = b ↔ f.Homotopic g := by
  have e := (StableGrass.classification B.stages).2.2.1 a b _ _ hf hg
  constructor
  · intro h
    exact (ContinuousMap.Homotopic.refl (ContinuousMap.snd : C(Target B.tower,B.Space))).comp
      (e.mp h)
  · intro h
    let j : C(B.Space,Target B.tower) := ⟨fun y => (0,y),continuous_const.prodMk continuous_id⟩
    exact e.mpr ((ContinuousMap.Homotopic.refl j).comp h)

lemma based_equal_iff {x : X} (hx : Vertex x) (p : f x = B.pt) (q : g x = B.pt)
    (hf : Classifies B a f) (hg : Classifies B b g) :
    a = b ↔ f.HomotopicRel g {x} := by
  refine ⟨?_,fun h => (equal_iff hf hg).mpr h.homotopic⟩
  rintro rfl
  let v : (evaluation ℂ x).ker := ⟨a,(eval_zero x a).mpr (rank_rep hf x).symm⟩
  have e := (based_classification B.stages x hx B.zero).2.2 v v
    (liftMap B f) (liftMap B g) (Prod.ext rfl p) (Prod.ext rfl q) hf hg
  exact (e.mp rfl).comp_continuousMap ContinuousMap.snd

lemma classify (B : BU) (f : C(X,B.Space)) : ∃ a : ↥(vanishing X), Classifies B a.val f := by
  obtain ⟨a,h⟩ := (StableGrass.classification B.stages).2.1 (liftMap B f)
  exact ⟨⟨a,pointwiseZero (B := B) (f := f) h⟩,h⟩

lemma classify_iff (hf : Classifies B a f) : Classifies B b f ↔ a = b :=
  ⟨fun h => (equal_iff hf h).mpr (.refl _),fun e => e ▸ hf⟩

lemma based_realize (B : BU) {x : X} (hx : Vertex x) (a : ↥(vanishing X)) :
    ∃ g : C(X,B.Space), g x = B.pt ∧ Classifies B a.val g := by
  let v : (evaluation ℂ x).ker := ⟨a.val,(eval_zero x a.val).mpr (rank_zero a x)⟩
  obtain ⟨l,p,h⟩ := (based_classification B.stages x hx B.zero).1 v
  exact ⟨ContinuousMap.snd.comp l,congrArg Prod.snd p,dropRank a l h⟩

theorem testMaps : BottSpaceSpec.testMaps := by
  intro one col fib lift c n d D Y _ _ _ k F
  obtain ⟨a,ha,ua⟩ := SUFamilies.uniqueIndex c F
  let v : ↥(vanishing Y) := ⟨a,SUFamilies.rankZero one col fib lift c n d Y k F a ha⟩
  obtain ⟨l,h⟩ := exists_rep D.tower a
  let g : C(Y,D.Space) := ContinuousMap.snd.comp l
  have hg : Classifies D a g := dropRank v l h
  have eq (b) : SUIndex F b ↔ a = b :=
    ⟨fun hb => (ua b hb).symm,fun e => e ▸ ha⟩
  refine ⟨g,fun b => (eq b).trans (classify_iff hg).symm,?_⟩
  intro u
  constructor
  · intro hu
    exact (equal_iff hg ((hu a).mp ha)).mp rfl
  · intro hu b
    obtain ⟨w,hw⟩ := classify D u
    have e : a = w.val := (equal_iff hg hw).mpr hu
    exact (eq b).trans ((show a = b ↔ w.val = b by rw [e]).trans (classify_iff hw).symm)

theorem compactResult : BottSpaceSpec.compactResult := by
  intro one col fib lift c n d D
  obtain ⟨e,he⟩ := StableUnitary.stableClassification one col fib lift c n d
  refine ⟨grass D,?_⟩
  intro Y _ _ _ y hy
  have idx (F : Family y) := (he y F).1
  refine ⟨?_,?_,?_⟩
  · intro F
    obtain ⟨g,p,hg⟩ := based_realize D hy (e y (cls F))
    exact ⟨g,p,fun a => (idx F a).trans (classify_iff hg).symm⟩
  · intro g _
    obtain ⟨a,hg⟩ := classify D g
    obtain ⟨u,hu⟩ := (e y).surjective a
    obtain ⟨F,rfl⟩ := Quot.exists_rep u
    change e y (cls F) = a at hu
    refine ⟨F,fun b => (idx F b).trans ?_⟩
    rw [hu]
    exact (classify_iff hg).symm
  · intro F G f g p q hf hg
    have cf := (hf _).mp ((idx F _).mpr rfl)
    have cg := (hg _).mp ((idx G _).mpr rfl)
    rw [← based_equal_iff hy p q cf cg]
    exact ⟨fun h => congrArg Subtype.val (congrArg (e y) h),
      fun h => (e y).injective (Subtype.ext h)⟩

theorem weakResult : BottSpaceSpec.weakResult := by
  intro one col fib lift c n d D F Y _ _ _ y hy
  obtain ⟨_,surj,eq⟩ := (compactResult one col fib lift c n d D).2 y hy
  have point (f : Family y) : ((F.map f.k).comp f.map) y = D.pt :=
    (congrArg (F.map f.k) f.point).trans (F.unit f.k)
  constructor
  · intro g hg
    obtain ⟨f,hf⟩ := surj g hg
    exact ⟨f,(eq f f _ g (point f) hg (F.positive _ f.map) hf).mp rfl⟩
  · intro f h
    exact eq f h _ _ (point f) (point h) (F.positive _ f.map) (F.positive _ h.map)

section Operations
open ClassicalGroups

def times {k : ℕ} (a b : G k) : G k :=
  ⟨a.val * b.val,by
    change (a.val.val * b.val.val).det = 1
    rw [Matrix.det_mul,a.property,b.property,one_mul]⟩

lemma times_base (k : ℕ) : times (base k) (base k) = base k :=
  Subtype.ext (one_mul _)

def mul (k : ℕ) : C(Loops k × Loops k,Loops k) :=
  StableUnitary.loopFamily (fun z t => times (z.1 t) (z.2 t))
    (by
      have c : Continuous fun p : (Loops k × Loops k) × unitInterval => p.1.1 p.2 :=
        continuous_fst.fst.eval continuous_snd
      have d : Continuous fun p : (Loops k × Loops k) × unitInterval => p.1.2 p.2 :=
        continuous_fst.snd.eval continuous_snd
      exact ((continuous_subtype_val.comp c).mul (continuous_subtype_val.comp d)).subtype_mk _)
    (by intro z; rw [Path.source,Path.source,times_base])
    (by intro z; rw [Path.target,Path.target,times_base])

lemma pointwise (k : ℕ) (a b : Loops k) : Product a b (mul k (a,b)) := fun _ => rfl

lemma include_mul (k : ℕ) (a b : Loops k) :
    includeLoop k (mul k (a,b)) = mul (k+1) (includeLoop k a,includeLoop k b) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change diagU ((a t).val * (b t).val) (1 : U ℂ 1) =
    diagU (a t).val (1 : U ℂ 1) * diagU (b t).val (1 : U ℂ 1)
  rw [← diagU_mul,one_mul]

lemma mul_assoc_loop (k : ℕ) (a b c : Loops k) :
    mul k (mul k (a,b),c) = mul k (a,mul k (b,c)) := by
  apply Path.ext
  funext t
  exact Subtype.ext (mul_assoc (a t).val (b t).val (c t).val)

lemma mul_unit_loop (k : ℕ) (a : Loops k) :
    mul k (Path.refl _,a) = a ∧ mul k (a,Path.refl _) = a := by
  constructor
  · apply Path.ext
    funext t
    exact Subtype.ext (one_mul (a t).val)
  · apply Path.ext
    funext t
    exact Subtype.ext (mul_one (a t).val)

end Operations

/-- A choice on compact parameter spaces, unique up to free homotopy. -/
structure Tests (D : BU) where
  map : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {k : ℕ}, C(Y,Loops k) → C(Y,D.Space)
  spec : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {k : ℕ} (u : C(Y,Loops k)) a, SUIndex u a ↔ Classifies D a (map u)

theorem testsExist (D : BU) : Premises (Nonempty (Tests D)) := by
  intro one col fib lift c n d
  exact ⟨⟨fun {_} _ _ _ {k} u => (testMaps one col fib lift c n d D k u).choose,
    fun {_} _ _ _ {k} u => (testMaps one col fib lift c n d D k u).choose_spec.1⟩⟩

namespace Tests

variable (T : Tests B) {k : ℕ} (u v : C(X,Loops k))
  {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

lemma naturalityOn (c : Bott.classification) (n : Bott.naturality) (h : C(Y,X)) :
    (T.map (u.comp h)).Homotopic ((T.map u).comp h) := by
  obtain ⟨a,ha,_⟩ := SUFamilies.uniqueIndex c u
  obtain ⟨q,hq,_⟩ := BundleGroup.pull h
  have l := (T.spec _ _).mp (SUFamilies.pullIndex n ha h q hq)
  have r : Classifies B (q a) ((T.map u).comp h) :=
    StableGrass.natural h q hq ((T.spec u a).mp ha)
  exact (equal_iff l r).mp rfl

lemma stabilization (c : Bott.classification) (cmp : comparison) :
    (T.map ((includeLoop k).comp u)).Homotopic (T.map u) := by
  obtain ⟨a,ha,_⟩ := SUFamilies.uniqueIndex c u
  have l := ((cmp X k u).2 a ha).2.2.2.2 ((includeLoop k).comp u) (fun x => standard k (u x))
  exact (equal_iff ((T.spec _ _).mp l) ((T.spec _ _).mp ha)).mp rfl

lemma product (d : Bott.composition) (hu : Classifies B a (T.map u))
    (hv : Classifies B b (T.map v)) :
    Classifies B (a+b) (T.map ((mul k).comp
      ⟨fun x => (u x,v x),u.continuous.prodMk v.continuous⟩)) :=
  (T.spec _ _).mp (SUFamilies.mulIndex d ((T.spec u _).mpr hu)
    ((T.spec v _).mpr hv) _ (fun _ _ => rfl))


include T in
open P202.Cellular in
/-- A chosen classifying map on a compact subcomplex extends strictly.
The homotopy extension changes the representative, preserving its index. -/
lemma extend [CWStructure X] (A : Subcomplex X) [CompactSpace ↥A.carrier]
    (c : Bott.classification) (n : Bott.naturality)
    (g : C(↥A.carrier,B.Space))
    (hg : ∀ a, SUIndex (u.comp ⟨Subtype.val,continuous_subtype_val⟩) a ↔ Classifies B a g) :
    ∃ f : C(X,B.Space), (∀ z : A, f z.val = g z) ∧
      ∀ a, SUIndex u a ↔ Classifies B a f := by
  let i : C(↥A.carrier,X) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨a,ha,_⟩ := SUFamilies.uniqueIndex c (u.comp i)
  have e := (equal_iff ((T.spec _ _).mp ha) ((hg a).mp ha)).mp rfl
  obtain ⟨H⟩ := (T.naturalityOn u c n i).symm.trans e
  obtain ⟨f,K,h⟩ := P202.Topology.cwHomotopyExtension X B.Space A (T.map u) g H
  refine ⟨f,fun z => (K.apply_one _).symm.trans ((h 1 z).trans (H.apply_one z)),?_⟩
  obtain ⟨v,hv⟩ := classify B f
  intro b
  rw [T.spec, classify_iff hv]
  exact ⟨fun hb => ((equal_iff hb hv).mpr ⟨K⟩).symm,fun h => by
    subst b
    obtain ⟨w,hw⟩ := classify B (T.map u)
    exact (classify_iff hw).mpr ((equal_iff hw hv).mpr ⟨K⟩)⟩

open P202.Cellular JointTopology.HCWGlueSpec

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma adjust [CWStructure X] [CWStructure Y] (i : C(X,Y)) (hi : SubcomplexMap i)
    (g : C(Y,B.Space)) (f : C(X,B.Space)) (h : (g.comp i).Homotopic f) :
    ∃ l : C(Y,B.Space), g.Homotopic l ∧ l.comp i = f := by
  obtain ⟨A,e,_⟩ := hi.2
  have sur (z : A) : ∃ x, i x = z.val := by
    change z.val ∈ Set.range i
    rw [← e]
    exact z.property
  choose r hr using sur
  let j : C(↥A.carrier,X) := ⟨r,hi.1.isEmbedding.continuous_iff.mpr
    (continuous_subtype_val.congr fun z => (hr z).symm)⟩
  have eq : (g.comp i).comp j = g.comp ⟨Subtype.val,continuous_subtype_val⟩ :=
    ContinuousMap.ext fun z => congrArg g (hr z)
  have path := h.comp (.refl j)
  rw [eq] at path
  obtain ⟨H⟩ := path
  obtain ⟨l,K,hK⟩ := P202.Topology.cwHomotopyExtension Y B.Space A g (f.comp j) H
  refine ⟨l,⟨K⟩,ContinuousMap.ext fun x => ?_⟩
  let z : A := ⟨i x,by rw [e]; exact Set.mem_range_self x⟩
  exact (K.apply_one (i x)).symm.trans ((hK 1 z).trans
    ((H.apply_one z).trans (congrArg f (hi.1.injective (hr z)))))

variable {A : ℕ → Type} [∀ m, TopologicalSpace (A m)]

lemma assemble (U : GrassSpec.Union A) (g : ∀ m, C(A m,B.Space))
    (hg : ∀ m z, g (m+1) (U.step m z) = g m z) :
    ∃ F : C(U.space,B.Space), ∀ m z, F (U.inc m z) = g m z := by
  have agree (m l : ℕ) (p : m ≤ l) (x : A m) (y : A l)
      (e : U.inc m x = U.inc l y) : g m x = g l y := by
    induction l,p using Nat.le_induction with
    | base => exact congrArg (g m) ((U.emb m).injective e)
    | succ l p ih =>
      have ex : ∃ z : A l, U.inc l z = U.inc m x := by
        clear ih y e
        induction l,p using Nat.le_induction with
        | base => exact ⟨x,rfl⟩
        | succ l _ ih =>
          obtain ⟨z,hz⟩ := ih
          exact ⟨_,(U.compat l z).trans hz⟩
      obtain ⟨z,hz⟩ := ex
      have hy := (U.emb _).injective ((U.compat l z).trans (hz.trans e))
      subst y
      rw [hg]
      exact ih z hz.symm
  choose m t ht using U.cover
  let F (z : U.space) := g (m z) (t z)
  have eq (l) (y : A l) : F (U.inc l y) = g l y := by
    rcases le_total (m (U.inc l y)) l with p|p
    · exact agree _ _ p _ _ (ht _)
    · exact (agree _ _ p _ _ (ht _).symm).symm
  refine ⟨⟨F,continuous_iff_isClosed.mpr ?_⟩,eq⟩
  intro S hS
  apply (U.finalTopology _).mpr
  intro l
  rw [Set.preimage_preimage,show (fun x => F (U.inc l x)) = g l from funext (eq l)]
  exact hS.preimage (g l).continuous

include T in
/-- Strictify compact representatives on a countable CW filtration.
The result is a single map on the union, even when the union is noncompact. -/
theorem filtered [∀ m, CWStructure (A m)] [∀ m, CompactSpace (A m)] [∀ m, T2Space (A m)]
    (U : GrassSpec.Union A) (i : ∀ m, C(A m,A (m+1)))
    (hi : ∀ m, SubcomplexMap (i m)) (step : ∀ m z, U.step m z = i m z)
    (c : Bott.classification) (n : Bott.naturality) (cmp : comparison)
    (p : ∀ m, C(A m,Loops (k+m)))
    (hp : ∀ m, (p (m+1)).comp (i m) = (includeLoop _).comp (p m)) :
    ∃ F : C(U.space,B.Space), ∀ m a, SUIndex (p m) a ↔
      Classifies B a (F.comp ⟨U.inc m,(U.emb m).continuous⟩) := by
  let R (m) := {g : C(A m,B.Space) // (T.map (p m)).Homotopic g}
  have next (m) (g : R m) : ∃ l : R (m+1), l.val.comp (i m) = g.val := by
    have h := (T.naturalityOn (p (m+1)) c n (i m)).symm
    rw [hp] at h
    obtain ⟨l,hl,el⟩ := adjust (i m) (hi m) _ g.val
      (h.trans ((T.stabilization (p m) c cmp).trans g.property))
    exact ⟨⟨l,hl⟩,el⟩
  let G : ∀ m, R m := Nat.rec (motive := R) ⟨_,.refl _⟩ (fun m g => (next m g).choose)
  have comm (m) (z : A m) : (G (m+1)).val (U.step m z) = (G m).val z := by
    rw [step]
    exact DFunLike.congr_fun (next m (G m)).choose_spec z
  obtain ⟨F,hF⟩ := assemble U (fun m => (G m).val) comm
  refine ⟨F,fun m a => ?_⟩
  rw [show F.comp ⟨U.inc m,(U.emb m).continuous⟩ = (G m).val from ContinuousMap.ext (hF m)]
  obtain ⟨v,hv⟩ := classify B (T.map (p m))
  obtain ⟨w,hw⟩ := classify B (G m).val
  rw [T.spec,classify_iff hv,classify_iff hw,(equal_iff hv hw).mpr (G m).property]

/-- The map on a CW union has the correct coefficient after any compact
pullback to a stage, and every compact probe of the union factors this way. -/
theorem onUnion [∀ m, CWStructure (A m)] [∀ m, CompactSpace (A m)] [∀ m, T2Space (A m)]
    (D : BU) (i : ∀ m, C(A m,A (m+1))) (hi : ∀ m, SubcomplexMap (i m))
    (p : ∀ m, C(A m,Loops (k+m)))
    (hp : ∀ m, (p (m+1)).comp (i m) = (includeLoop _).comp (p m)) :
    Premises (∃ U : GrassSpec.Union A, U.step = (fun m => ⇑(i m)) ∧
      GrassSpec.Factors.{0} A U.inc ∧ ∃ F : C(U.space,D.Space),
        ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
          (m : ℕ) (h : C(Z,A m)) a, SUIndex ((p m).comp h) a ↔
            Classifies D a ((F.comp ⟨U.inc m,(U.emb m).continuous⟩).comp h)) := by
  intro one col fib lift c n d
  obtain ⟨T⟩ := testsExist D one col fib lift c n d
  obtain ⟨U,step,fac,_⟩ := Grassmann.Tower.build.{0} i hi
  obtain ⟨F,hF⟩ := T.filtered U i hi (by rw [step]; intros; rfl)
    c n (SUFamilies.comparison c n d) p hp
  refine ⟨U,step,fac,F,?_⟩
  intro Z _ _ _ m h a
  obtain ⟨b,hb,_⟩ := SUFamilies.uniqueIndex c (p m)
  obtain ⟨q,hq,_⟩ := BundleGroup.pull h
  have e := SUFamilies.pullIndex n hb h q hq
  have t : Classifies D (q b) ((F.comp ⟨U.inc m,(U.emb m).continuous⟩).comp h) :=
    StableGrass.natural h q hq ((hF m b).mp hb)
  rw [classify_iff t]
  exact ⟨fun ha => (SUFamilies.uniqueIndex c _).unique e ha,fun eq => eq ▸ e⟩

end Tests
end IndexGeometry.TOP05.BottSpace

namespace IndexGeometry.TOP05.BottSpace
noncomputable section
open Set Filter BottSpaceSpec ThomTowerSpec ThomTowerSpec.Bott
open scoped Topology unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Exhaustion
variable {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]

/-- Extend a homotopy on a closed set, after changing its speed to zero
outside the interior. Only the prescribed endpoint on the inner core matters. -/
lemma freeze [NormalSpace Z] {S D : Set Z} (hs : IsClosed S) (hd : IsClosed D)
    (h : D ⊆ interior S) (f : C(Z,W)) (g : C(↥S,W))
    (e : (f.comp ⟨Subtype.val,continuous_subtype_val⟩).Homotopic g) :
    ∃ l : C(Z,W), f.Homotopic l ∧ ∀ z : S, z.val ∈ D → l z.val = g z := by
  classical
  obtain ⟨H⟩ := e
  obtain ⟨u,hu,hv,hr⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hd (Set.disjoint_left.mpr fun x a b => a (h b))
  let F (p : I × Z) : W := if a : p.2 ∈ S then
    H (p.1 * (⟨u p.2,hr _⟩ : I),⟨p.2,a⟩) else f p.2
  have c : Continuous F := by
    let A : Set (I × Z) := Prod.snd ⁻¹' S
    let B : Set (I × Z) := Prod.snd ⁻¹' (interior S)ᶜ
    have eq : A ∪ B = univ := Set.eq_univ_of_forall fun p =>
      or_iff_not_imp_left.mpr fun hp hi => hp (show p.2 ∈ S from interior_subset hi)
    rw [← continuousOn_univ,← eq,continuousOn_union_iff_of_isClosed
      (hs.preimage continuous_snd) (isOpen_interior.isClosed_compl.preimage continuous_snd)]
    constructor
    · rw [continuousOn_iff_continuous_domRestrict]
      let a : A → S := fun p => ⟨p.val.2,p.property⟩
      let b : A → I := fun p => ⟨u p.val.2,hr _⟩
      have ca : Continuous a := continuous_subtype_val.snd.subtype_mk _
      have cb : Continuous b := (u.continuous.comp continuous_subtype_val.snd).subtype_mk _
      refine (H.continuous.comp ((continuous_subtype_val.fst.mul cb).prodMk ca)).congr ?_
      intro p
      change _ = F p.val
      unfold F
      rw [dite_eq_left (show p.val.2 ∈ S from p.property)]
      rfl
    · apply (f.continuous.comp continuous_snd).continuousOn.congr
      intro p hp
      dsimp [F]
      split
      · rename_i a
        have z : (⟨u p.2,hr _⟩ : I) = 0 := Subtype.ext (hu hp)
        rw [z,mul_zero]
        exact H.apply_zero _
      · rfl
  let l : C(Z,W) := ⟨fun z => F (1,z),c.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨l,⟨⟨⟨F,c⟩,?_,fun _ => rfl⟩⟩,?_⟩
  · intro z
    change F (0,z) = _
    dsimp [F]
    split
    · rw [zero_mul]; exact H.apply_zero _
    · rfl
  intro z hz
  change F (1,z.val) = _
  have o : (⟨u z.val,hr _⟩ : I) = 1 := Subtype.ext (hv hz)
  dsimp [F]
  rw [dite_eq_left z.property,o,one_mul]
  exact H.apply_one z

/-- Homotopy-compatible maps on closed pieces with exhausting cores give a
single map whose restriction to each core is homotopic to the original. -/
lemma glue [NormalSpace Z] (S D : ℕ → Set Z)
    (hs : ∀ m, IsClosed (S m)) (hd : ∀ m, IsClosed (D m))
    (ms : Monotone S) (md : Monotone D) (sub : ∀ m, D m ⊆ interior (S m))
    (cov : ∀ z, ∃ m, z ∈ interior (D m))
    (f : ∀ m, C(↥(S m),W))
    (compat : ∀ m, ((f (m+1)).comp
      ⟨Set.inclusion (ms (Nat.le_succ m)),continuous_inclusion _⟩).Homotopic (f m)) :
    ∃ F : C(Z,W), ∀ m, ∃ g : C(↥(S m),W), (f m).Homotopic g ∧
      ∀ z : S m, z.val ∈ D m → F z.val = g z := by
  let R (m) := {g : C(↥(S m),W) // (f m).Homotopic g}
  have step (m) (g : R m) : ∃ l : R (m+1), ∀ z : S m, z.val ∈ D m →
      l.val (Set.inclusion (ms (Nat.le_succ m)) z) = g.val z := by
    let A : Set (S (m+1)) := Subtype.val ⁻¹' S m
    let D' : Set (S (m+1)) := Subtype.val ⁻¹' D m
    let j : C(↥A,↥(S m)) := ⟨fun z => ⟨z.val.val,z.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have ha : D' ⊆ interior A := (preimage_mono (sub m)).trans
      (preimage_interior_subset_interior_preimage continuous_subtype_val)
    let : NormalSpace ↥(S (m+1)) := (hs (m+1)).isClosedEmbedding_subtypeVal.normalSpace
    obtain ⟨l,hl,eq⟩ := freeze (S := A) (D := D') ((hs m).preimage continuous_subtype_val)
      ((hd m).preimage continuous_subtype_val) ha (f (m+1)) (g.val.comp j)
      (((compat m).trans g.property).comp (.refl j))
    exact ⟨⟨l,hl⟩,fun z hz => eq ⟨Set.inclusion (ms (Nat.le_succ m)) z,z.property⟩ hz⟩
  let G : ∀ m, R m := Nat.rec (motive := R) ⟨f 0,.refl _⟩ (fun m g => (step m g).choose)
  have up (m l) (e : m ≤ l) (z : S m) (hz : z.val ∈ D m) :
      (G l).val (Set.inclusion (ms e) z) = (G m).val z := by
    induction l,e using Nat.le_induction with
    | base => rfl
    | succ l h ih =>
      exact ((step l (G l)).choose_spec (Set.inclusion (ms h) z) (md h hz)).trans ih
  choose r hr using cov
  have small (m) : D m ⊆ S m := (sub m).trans interior_subset
  let F (z : Z) := (G (r z)).val ⟨z,small _ (interior_subset (hr z))⟩
  have eq (m) (z : S m) (hz : z.val ∈ D m) : F z.val = (G m).val z := by
    rcases le_total m (r z.val) with h|h
    · exact up _ _ h z hz
    · exact (up _ _ h ⟨z.val,small _ (interior_subset (hr _))⟩ (interior_subset (hr _))).symm
  refine ⟨⟨F,continuous_iff_continuousAt.mpr ?_⟩,fun m =>
    ⟨_,(G m).property,eq m⟩⟩
  intro z
  have c : ContinuousOn F (D (r z)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((G (r z)).val.continuous.comp (continuous_inclusion (small (r z)))).congr
      fun x => (eq _ (Set.inclusion (small (r z)) x) x.property).symm
  exact c.continuousAt (mem_interior_iff_mem_nhds.mp (hr z))
def LocalCompactRange (f : C(Z,W)) : Prop :=
  ∀ z : Z, ∃ K : Set W, IsCompact K ∧ f ⁻¹' K ∈ 𝓝 z

lemma controls [T1Space Z] [NormalSpace Z] [LindelofSpace Z] [Nonempty Z] [T2Space W]
    {f : C(Z,W)} (h : LocalCompactRange f) :
    ∃ K : ℕ → Set W, ∃ D : ℕ → Set Z, (∀ m, IsCompact (K m)) ∧ Monotone K ∧
      (∀ m, IsClosed (D m)) ∧ Monotone D ∧
      (∀ m, D m ⊆ interior (f ⁻¹' K m)) ∧ ∀ z, ∃ m, z ∈ interior (D m) := by
  choose L c hL using h
  choose V o a b using fun z => normal_exists_closure_subset
    (isClosed_singleton (x := z)) isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (hL z)))
  obtain ⟨r,hr⟩ := isLindelof_univ.indexed_countable_subcover V o
    (fun z _ => mem_iUnion.mpr ⟨z,a z rfl⟩)
  let K (m : ℕ) := ⋃ j ∈ Finset.range (m+1), L (r j)
  let D (m : ℕ) := ⋃ j ∈ Finset.range (m+1), closure (V (r j))
  refine ⟨K,D,fun m => (Finset.range _).finite_toSet.isCompact_biUnion
    (fun j _ => c _),?_,fun m => (Finset.range _).finite_toSet.isClosed_biUnion
    (fun j _ => isClosed_closure),?_,?_,?_⟩
  · intro m l e
    refine iUnion₂_subset fun j hj => subset_biUnion_of_mem (u := fun t => L (r t)) (Finset.range_mono (Nat.succ_le_succ e) hj)
  · intro m l e
    refine iUnion₂_subset fun j hj => subset_biUnion_of_mem (u := fun t => closure (V (r t))) (Finset.range_mono (Nat.succ_le_succ e) hj)
  · intro m
    refine iUnion₂_subset fun j hj => (b _).trans (interior_mono (preimage_mono ?_))
    exact subset_biUnion_of_mem (u := fun t => L (r t)) hj
  · intro z
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hr (mem_univ z))
    exact ⟨j,interior_maximal (subset_closure.trans (subset_biUnion_of_mem (u := fun t => closure (V (r t))) (s := ↑(Finset.range (j+1)))
      (Finset.mem_range.mpr (Nat.lt_succ_self j)))) (o _) hj⟩

end Exhaustion
open Exhaustion
open scoped Matrix.Norms.L2Operator
open StableUnitary (Mat)

namespace Tests
variable {B : BU} {Z : Type} [TopologicalSpace Z] {k : ℕ}

/-- Positive comparison on a noncompact source whose loop family has
locally relatively compact image. No CW structure on the source is needed. -/
theorem realizeLocal [T1Space Z] [NormalSpace Z] [LindelofSpace Z] [Nonempty Z]
    (T : Tests B) (c : Bott.classification) (n : Bott.naturality)
    (f : C(Z,Loops k)) (h : LocalCompactRange f)
    (b₀ : Z) (hb₀ : ∀ᶠ z in 𝓝 b₀, f z = f b₀) :
    ∃ F : C(Z,B.Space), F b₀ = B.pt ∧ ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (u : C(X,Z)) a, SUIndex (f.comp u) a ↔ Classifies B a (F.comp u) := by
  let : T2Space (Loops k) := T2Space.of_injective_continuous
    (f := fun γ : Loops k => fun t => γ t) (fun _ _ e => Path.ext e)
    (continuous_pi fun t => continuous_id.eval continuous_const)
  obtain ⟨K,D,cK,mK,hd,md,sub,cov⟩ := controls h
  let S (m) := f ⁻¹' K m
  have hs (m) : IsClosed (S m) := (cK m).isClosed.preimage f.continuous
  have ms : Monotone S := fun _ _ e => preimage_mono (mK e)
  let : ∀ m, CompactSpace ↥(K m) := fun m => isCompact_iff_compactSpace.mp (cK m)
  let j (m) : C(↥(K m),Loops k) := ⟨Subtype.val,continuous_subtype_val⟩
  let r (m) : C(↥(S m),↥(K m)) := ⟨fun z => ⟨f z.val,z.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g (m) := (T.map (j m)).comp (r m)
  have compat (m) : ((g (m+1)).comp
      ⟨Set.inclusion (ms (Nat.le_succ m)),continuous_inclusion _⟩).Homotopic (g m) := by
    let i : C(↥(K m),↥(K (m+1))) :=
      ⟨Set.inclusion (mK (Nat.le_succ m)),continuous_inclusion _⟩
    exact ((T.naturalityOn (j (m+1)) c n i).symm.comp (.refl (r m)))
  obtain ⟨F,hF⟩ := glue S D hs hd ms md sub cov g compat
  obtain ⟨m₀,bm⟩ := cov b₀
  obtain ⟨A,hA,cA,sA⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (mem_interior_iff_mem_nhds.mp bm) hb₀)
  let v₀ : C(↥A,↥(S m₀)) :=
    ⟨fun z => ⟨z.val,interior_subset (sub m₀ (sA z.property).1)⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨l₀,hl₀,el₀⟩ := hF m₀
  let j₀ : C(↥A,Z) := ⟨Subtype.val,continuous_subtype_val⟩
  let y₀ := r m₀ (v₀ ⟨b₀,mem_of_mem_nhds hA⟩)
  let w₀ := T.map (j m₀) y₀
  have eg : (g m₀).comp v₀ = ContinuousMap.const A w₀ :=
    ContinuousMap.ext fun x => congrArg (T.map (j m₀)) (Subtype.ext (sA x.property).2)
  have ef : l₀.comp v₀ = F.comp j₀ := ContinuousMap.ext fun x =>
    (el₀ (v₀ x) (sA x.property).1).symm
  have hom₀ := (hl₀.comp (.refl v₀)).symm
  rw [ef,eg] at hom₀
  let : SimplyConnectedSpace B.Space := Grassmann.connected.2.2 _ B.stages
  let p := PathConnectedSpace.somePath w₀ B.pt
  have hom₁ : (ContinuousMap.const A w₀).Homotopic (ContinuousMap.const A B.pt) :=
    ⟨⟨⟨fun z => p z.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩⟩
  obtain ⟨G,hG,eG⟩ := freeze cA (isClosed_singleton (x := b₀))
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hA))
    F _ (hom₀.trans hom₁)
  refine ⟨G,eG ⟨b₀,mem_of_mem_nhds hA⟩ rfl,?_⟩
  intro X _ _ _ u a
  obtain ⟨m,hm⟩ := (isCompact_range u.continuous).elim_directed_cover
    (fun i => interior (D i)) (fun _ => isOpen_interior)
    (fun z _ => mem_iUnion.mpr (cov z))
    (show Monotone (fun i => interior (D i)) from
      fun _ _ e => interior_mono (md e)).directed_le
  have hu (x : X) : u x ∈ D m := interior_subset (hm (mem_range_self x))
  let v : C(X,↥(S m)) := ⟨fun x => ⟨u x,interior_subset (sub m (hu x))⟩,
    u.continuous.subtype_mk _⟩
  obtain ⟨l,hl,el⟩ := hF m
  have e : l.comp v = F.comp u := ContinuousMap.ext fun x => (el (v x) (hu x)).symm
  have hom : (T.map (f.comp u)).Homotopic (F.comp u) := by
    rw [← e]
    exact (T.naturalityOn (j m) c n ((r m).comp v)).trans (hl.comp (.refl v))
  obtain ⟨b,hb⟩ := classify B (T.map (f.comp u))
  obtain ⟨w,hw⟩ := classify B (G.comp u)
  rw [T.spec,classify_iff hb,classify_iff hw,(equal_iff hb hw).mpr (hom.trans (hG.comp (.refl u)))]

end Tests

namespace Approx
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma localApprox (S V : Set E) (b : S) (T : S → Set E)
    (hT : ∀ x, Convex ℝ (T x)) (sub : ∀ x, T x ⊆ V)
    (nb : ∀ x : S, {y : S | x.val ∈ T y} ∈ 𝓝 x) :
    ∃ g : C(↥S,↥V), LocalCompactRange g ∧ (∀ x, (g x).val ∈ T x) ∧
      ∀ᶠ x in 𝓝 b, (g x).val = b.val := by
  classical
  let U (x : S) := interior {y : S | x.val ∈ T y} ∩ {y | y ≠ b ∨ x = b}
  have o (x) : IsOpen (U x) := by
    apply isOpen_interior.inter
    by_cases h : x = b
    · simp [h]
    · simpa [h] using (isOpen_ne_fun continuous_id (continuous_const (y := b)))
  have cov : univ ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (nb x),(Classical.em (x = b)).symm⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U o cov
  let F (x : S) := ∑ᶠ i : S, ρ i x • i.val
  have c : Continuous F := ρ.continuous_finsum_smul (g := fun i _ => i.val)
    (fun _ _ _ => continuousAt_const)
  have mem (x : S) : F x ∈ T x :=
    ρ.finsum_smul_mem_convex (g := fun i _ => i.val) (mem_univ x)
      (fun i hi => interior_subset (s := {y : S | i.val ∈ T y}) (hρ i (subset_closure hi)).1) (hT x)
  let g : C(↥S,↥V) := ⟨fun x => ⟨F x,sub x (mem x)⟩,c.subtype_mk _⟩
  refine ⟨g,?_,mem,?_⟩
  · intro x
    obtain ⟨s,N,hN,hU,hs⟩ := ρ.exists_finset_nhds_support_subset hρ o x
    let K := convexHull ℝ (Subtype.val '' (↑s : Set S))
    have hk : IsCompact K := (s.finite_toSet.image _).isCompact_convexHull ℝ
    have incl : K ⊆ V := by
      refine (convexHull_min ?_ (hT x)).trans (sub x)
      rintro _ ⟨i,hi,rfl⟩
      exact interior_subset (s := {y : S | i.val ∈ T y}) ((mem_iInter₂.mp (hU (mem_of_mem_nhds hN))) i hi).1
    refine ⟨Subtype.val ⁻¹' K,Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr ?_,?_⟩
    · rw [image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact incl)]
      exact hk
    · refine Filter.mem_of_superset hN fun y hy =>
        ρ.finsum_smul_mem_convex (g := fun i _ => i.val) (t := K) (mem_univ y)
          (fun i hi => subset_convexHull ℝ _ ⟨i,hs y hy hi,rfl⟩) (convex_convexHull _ _)
  · obtain ⟨s,N,hN,hU,hs⟩ := ρ.exists_finset_nhds_support_subset hρ o b
    filter_upwards [hN] with y hy
    change F y ∈ ({b.val} : Set E)
    refine ρ.finsum_smul_mem_convex (g := fun i _ => i.val) (mem_univ y) ?_ (convex_singleton _)
    intro i hi
    have e := ((mem_iInter₂.mp (hU (mem_of_mem_nhds hN))) i (hs y hy hi)).2
    exact congrArg Subtype.val (e.resolve_left (not_not.mpr rfl))

open ClassicalGroups Matrix
variable {k : ℕ}
def source (k : ℕ) := range (code k)
def inc (k : ℕ) : C(Loops k,↥(source k)) :=
  ⟨fun γ => ⟨_,mem_range_self γ⟩,(code k).continuous.subtype_mk _⟩

lemma thickness (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : source k, Metric.ball x.val ε ∩ ends k ⊆ domain k := by
  obtain ⟨ε,p,h⟩ := Metric.isOpen_iff.mp (Units.isOpen (R := Mat k)) 1 isUnit_one
  refine ⟨ε,p,?_⟩
  rintro ⟨_,γ,rfl⟩ A ⟨ha,hA⟩
  refine ⟨hA,fun t => ?_⟩
  let u := (γ t).val
  have d : dist (A t) u.val < ε :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := A) (g := code k γ) t) ha
  have q : IsUnit ((u⁻¹).val * A t) := by
    apply h
    rw [Metric.mem_ball,dist_eq_norm]
    have e : (u⁻¹).val * u.val = 1 := congrArg Subtype.val (inv_mul_cancel u)
    rw [show (u⁻¹).val * A t - 1 = (u⁻¹).val * (A t - u.val) by rw [mul_sub,e],
      CStarRing.norm_coe_unitary_mul u⁻¹]
    simpa only [dist_eq_norm] using d
  have uunit : IsUnit u.val := Unitary.isUnit_coe (U := u)
  have r := uunit.mul q
  rw [← mul_assoc,show u.val * (u⁻¹).val = 1 from congrArg Subtype.val (mul_inv_cancel u),one_mul] at r
  exact r

def retract (k : ℕ) : C(↥(domain k),Loops (k+1)) := by
  let A (p : ↥(domain k) × I) := p.1.val p.2
  have h (p) : IsUnit (A p) := p.1.property.2 _
  have c : Continuous A := (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  let P (p) := StableUnitary.correct (polar (A p) (h p))
  have e (p) (ha : A p = 1) : P p = base (k+1) := by
    have fix (M : Mat k) (u : IsUnit M) (hm : M = 1) :
        polar M u = (base k).val := by
      subst M
      exact StableUnitary.polar_fix (base k).val u
    unfold P
    rw [fix _ _ ha,StableUnitary.correct_fix,StableUnitary.direct_base]
  exact StableUnitary.loopFamily (fun z t => P (z,t))
    (StableUnitary.correct_cont.comp (continuous_polar A h c))
    (fun z => e _ z.property.1.1) (fun z => e _ z.property.1.2)

lemma retract_code (γ : Loops k) (h : code k γ ∈ domain k) :
    retract k ⟨code k γ,h⟩ = includeLoop k γ := by
  apply Path.ext
  funext t
  change StableUnitary.correct (polar (γ t).val.val (h.2 t)) =
    StableUnitary.direct (γ t) (base 1)
  rw [StableUnitary.polar_fix,StableUnitary.correct_fix]

lemma compress (k : ℕ) :
    ∃ q : C(↥(source k),Loops (k+1)), LocalCompactRange q ∧
      (includeLoop k).Homotopic (q.comp (inc k)) ∧
      ∀ᶠ x in 𝓝 (inc k (Path.refl _)), q x = Path.refl _ := by
  obtain ⟨ε,hε,h⟩ := thickness k
  let T (x : source k) := Metric.ball x.val ε ∩ ends k
  have cv (x) : Convex ℝ (T x) := (convex_ball _ _).inter (ends_convex k)
  have nb (x : source k) : {y : source k | x.val ∈ T y} ∈ 𝓝 x := by
    obtain ⟨γ,e⟩ := x.property
    have hx : x.val ∈ ends k := e ▸ ends_code γ
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds x.val hε)] with y hy
    exact ⟨by rw [Metric.mem_ball,dist_comm]; exact hy,hx⟩
  have center (x : source k) : x.val ∈ T x := (show ∀ᶠ y in 𝓝 x, x.val ∈ T y from nb x).self_of_nhds
  let b := inc k (Path.refl _)
  obtain ⟨g,hg,gt,hb⟩ := localApprox (source k) (domain k) b T cv h nb
  refine ⟨(retract k).comp g,?_,?_,?_⟩
  · intro x
    obtain ⟨K,cK,eK⟩ := hg x
    exact ⟨_,cK.image (retract k).continuous,Filter.mem_of_superset eK
      (fun y hy => ⟨g y,hy,rfl⟩)⟩
  · let L (p : I × Loops k) : Ambient k :=
      (1-p.1.val) • code k p.2 + p.1.val • (g (inc k p.2)).val
    have c : Continuous L := by unfold L; fun_prop
    have hl (p) : L p ∈ domain k := h (inc k p.2)
      (cv _ (center (inc k p.2)) (gt (inc k p.2))
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _))
    refine ⟨⟨⟨fun p => retract k ⟨L p,hl p⟩,
      (retract k).continuous.comp (c.subtype_mk _)⟩,?_,?_⟩⟩
    · intro γ
      have hm : code k γ ∈ domain k := h (inc k γ) (center (inc k γ))
      refine (congrArg (retract k) (Subtype.ext ?_)).trans (retract_code γ hm)
      change L (0,γ) = code k γ
      simp [L,zero_path]
    · intro γ
      apply congrArg (retract k)
      apply Subtype.ext
      change L (1,γ) = (g (inc k γ)).val
      simp [L,zero_path]
  · filter_upwards [hb] with x hx
    have hm : code k (Path.refl _) ∈ domain k := h b (center b)
    refine (congrArg (retract k) (Subtype.ext hx)).trans ((retract_code _ hm).trans ?_)
    apply Path.ext
    funext t
    exact StableUnitary.direct_base

/-- A continuous based classifying map on every entire compact-open loop
space, realizing the positive clutching coefficient on every compact test. -/
theorem stage (D : BU) (k : ℕ) : Premises
    (∃ F : C(Loops k,D.Space), F (Path.refl _) = D.pt ∧
      ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        (u : C(Y,Loops k)) a, SUIndex u a ↔ Classifies D a (F.comp u)) := by
  intro one col fib lift c n d
  obtain ⟨T⟩ := testsExist D one col fib lift c n d
  obtain ⟨q,hq,hom,hb⟩ := compress k
  let b := inc k (Path.refl _)
  let : Nonempty ↥(source k) := ⟨b⟩
  obtain ⟨F,p,e⟩ := T.realizeLocal c n q hq b (hb.mono fun _ hy => hy.trans hb.self_of_nhds.symm)
  refine ⟨F.comp (inc k),p,?_⟩
  intro Y _ _ _ u a
  have cmp := SUFamilies.comparison c n d
  have forward (w : BundleKSpec.K0 Y) (h : SUIndex u w) :
      SUIndex (q.comp ((inc k).comp u)) w :=
    SUFamilies.homotopyIndex c n
      (((cmp Y k u).2 w h).2.2.2.2 ((includeLoop k).comp u) (fun x => standard k (u x)))
      (hom.comp (.refl u))
  constructor
  · intro h
    exact (e _ _).mp (forward _ h)
  · intro h
    obtain ⟨w,hw,_⟩ := SUFamilies.uniqueIndex c u
    have ha := (e ((inc k).comp u) a).mpr h
    exact ((SUFamilies.uniqueIndex c _).unique (forward _ hw) ha) ▸ hw


end Approx

/-- Choice of actual maps on the full spaces. No strict stabilization is
built into this intermediate structure. -/
structure StageMaps (D : BU) where
  map : ∀ k : ℕ, C(Loops k,D.Space)
  unit : ∀ k, map k (Path.refl _) = D.pt
  positive : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (k : ℕ) (f : C(Y,Loops k)) a, SUIndex f a ↔ Classifies D a ((map k).comp f)

theorem allStages (D : BU) : Premises (Nonempty (StageMaps D)) := by
  intro one col fib lift c n d
  choose F h using fun k => Approx.stage D k one col fib lift c n d
  exact ⟨⟨F,fun k => (h k).1,fun {_} _ _ _ k => (h k).2⟩⟩

namespace StageMaps
open StableUnitarySpec StableGrass
variable {D : BU} (F : StageMaps D) {k : ℕ}

theorem weak : Premises (
    ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y : Y), Vertex y →
    (∀ g : C(Y,D.Space), g y = D.pt → ∃ f : Family y,
      ((F.map f.k).comp f.map).HomotopicRel g {y}) ∧
    ∀ f h : Family y, cls f = cls h ↔
      ((F.map f.k).comp f.map).HomotopicRel ((F.map h.k).comp h.map) {y}) := by
  intro one col fib lift c n d Y _ _ _ y hy
  obtain ⟨_,surj,eq⟩ := (compactResult one col fib lift c n d D).2 y hy
  have point (f : Family y) : ((F.map f.k).comp f.map) y = D.pt :=
    (congrArg (F.map f.k) f.point).trans (F.unit f.k)
  constructor
  · intro g hg
    obtain ⟨f,hf⟩ := surj g hg
    exact ⟨f,(eq f f _ g (point f) hg (F.positive _ f.map) hf).mp rfl⟩
  · intro f h
    exact eq f h _ _ (point f) (point h) (F.positive _ f.map) (F.positive _ h.map)

def Restricts (m : ℕ) : Prop :=
  ∀ j < m, ∀ a b, Pad (k := j) a b → F.map (j+1) b = F.map j a

lemma pad_unique (a : Loops k) (b : Loops (k+1)) (h : Pad a b) :
    b = includeLoop k a := by
  apply Path.ext
  funext t
  exact Subtype.ext (Subtype.ext ((h t).trans (standard k a t).symm))

def up (j m : ℕ) (e : j ≤ m) : C(Loops j,Loops m) :=
  if h : j = m then (by subst j; exact ContinuousMap.id _)
  else (up (j+1) m (by omega)).comp (includeLoop j)
termination_by m-j

lemma up_unit (j m : ℕ) (e : j ≤ m) : up j m e (Path.refl _) = Path.refl _ := by
  rw [up]
  split
  · subst j; rfl
  · have z : includeLoop j (Path.refl _) = Path.refl _ := by
      apply Path.ext
      funext t
      exact StableUnitary.direct_base
    rw [ContinuousMap.comp_apply,z]
    exact up_unit (j+1) m (by omega)
termination_by m-j

lemma up_index (c : Bott.classification) (cmp : comparison)
    (j m : ℕ) (e : j ≤ m) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (u : C(X,Loops j)) (a : BundleKSpec.K0 X) :
    SUIndex u a ↔ SUIndex ((up j m e).comp u) a := by
  have go (b : BundleKSpec.K0 X) (hb : SUIndex u b) :
      SUIndex ((up j m e).comp u) b := by
    rw [up]
    split
    · subst j; exact hb
    · exact (up_index c cmp (j+1) m (by omega) ((includeLoop j).comp u) b).mp
        (((cmp X j u).2 b hb).2.2.2.2 _ (fun x => standard j (u x)))
  refine ⟨go a,fun ha => ?_⟩
  obtain ⟨b,hb,_⟩ := SUFamilies.uniqueIndex c u
  exact ((SUFamilies.uniqueIndex c _).unique (go _ hb) ha) ▸ hb
termination_by m-j

/-- Strict compatibility on an arbitrary finite initial segment by restriction
from the map on its largest rank. -/
theorem finite (m : ℕ) (c : Bott.classification) (cmp : comparison) :
    ∃ L : StageMaps D, L.Restricts m ∧ ∀ j ≥ m, L.map j = F.map j := by
  let M (j : ℕ) := if h : j ≤ m then (F.map m).comp (up j m h) else F.map j
  have p (j) : M j (Path.refl _) = D.pt := by
    unfold M
    split
    · rw [ContinuousMap.comp_apply,up_unit,F.unit]
    · exact F.unit _
  refine ⟨⟨M,p,?_⟩,?_,?_⟩
  · intro Y _ _ _ j u a
    unfold M
    split
    · rename_i h
      exact (up_index c cmp j m h u a).trans (F.positive _ _ _)
    · exact F.positive _ _ _
  · intro j h a b e
    change M (j+1) b = M j a
    unfold M
    have eq : up j m h.le = (up (j+1) m h).comp (includeLoop j) := by
      rw [up,dite_eq_right h.ne]
    rw [dite_eq_left (show j+1 ≤ m from h),dite_eq_left h.le,pad_unique a b e,eq]
    rfl
  · intro j h
    change M j = _
    unfold M
    split
    · have : j = m := by omega
      subst j
      rw [up,dite_eq_left (show m = m from rfl)]
      rfl
    · rfl

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Compatibility with the sum of the actual virtual bundles on every
compact Hausdorff probe, for arbitrary choices of the maps on each stage. -/
theorem product (d : Bott.composition) (u v : C(X,Loops k)) (a b : BundleKSpec.K0 X)
    (hu : Classifies D a ((F.map k).comp u)) (hv : Classifies D b ((F.map k).comp v)) :
    Classifies D (a+b) ((F.map k).comp ((mul k).comp
      ⟨fun z => (u z,v z),u.continuous.prodMk v.continuous⟩)) :=
  (F.positive k _ _).mp (SUFamilies.mulIndex d ((F.positive k u a).mpr hu)
    ((F.positive k v b).mpr hv) _ (fun _ _ => rfl))

lemma stabilized (c : Bott.classification) (cmp : comparison) (u : C(X,Loops k)) :
    ((F.map (k+1)).comp ((includeLoop k).comp u)).Homotopic ((F.map k).comp u) := by
  obtain ⟨a,ha,_⟩ := SUFamilies.uniqueIndex c u
  have r := ((cmp X k u).2 a ha).2.2.2.2 ((includeLoop k).comp u) (fun z => standard k (u z))
  exact (equal_iff ((F.positive _ _ _).mp r) ((F.positive _ _ _).mp ha)).mp rfl

end StageMaps
end
end IndexGeometry.TOP05.BottSpace
namespace IndexGeometry.TOP05.BottSpace.Stable
noncomputable section
open Set Filter BottSpaceSpec ThomTowerSpec ThomTowerSpec.Bott
open Exhaustion
open BottLoopInverse.Nerve
open scoped Topology unitInterval Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : ℕ}

local instance lind : LindelofSpace Z := by
  apply isLindelof_iff_lindelofSpace.mp
  apply isLindelof_iUnion
  intro j
  have e : range (imageStage j) = slot j '' range (code j) := by
    rw [← Set.range_comp]
    rfl
  rw [e]
  exact (HereditarilyLindelofSpace.isLindelof _).image (iso j).continuous

/-- A common partition on the metrized union. Locally the whole sequence of
approximants lies in one finite convex hull of sequences, with a uniform
starting rank for invertibility and compatibility on that hull. -/
lemma approximation :
    ∃ q : C(Z,Book), (∀ᶠ z in 𝓝 origin, q z = q origin) ∧
    ∀ x, ∃ m K, IsCompact K ∧ q ⁻¹' K ∈ 𝓝 x ∧ (K ⊆ Near m x) := by
  classical
  obtain ⟨ρ,hρ⟩ := partition_exists
  let q : C(Z,Book) := ⟨fun x => ∑ᶠ i, ρ i x • book i,
    ρ.continuous_finsum_smul (g := fun i _ => book i) (fun _ _ _ => continuousAt_const)⟩
  refine ⟨q,?_,?_⟩
  · obtain ⟨s,N,hN,hV,hs⟩ := ρ.exists_finset_nhds_support_subset hρ cover_open origin
    have eq : ∀ᶠ x in 𝓝 origin, q x = book origin := by
      filter_upwards [hN] with y hy
      change q y ∈ ({book origin} : Set Book)
      refine ρ.finsum_smul_mem_convex (g := fun i _ => book i) (mem_univ y) ?_
        (convex_singleton _)
      intro i hi
      have e := ((mem_iInter₂.mp (hV (mem_of_mem_nhds hN))) i (hs y hy hi)).2
      exact congrArg book (e.resolve_left (not_not.mpr rfl))
    exact eq.mono fun _ hy => hy.trans eq.self_of_nhds.symm
  · intro x
    obtain ⟨s,N,hN,hV,hs⟩ := ρ.exists_finset_nhds_support_subset hρ cover_open x
    let K := convexHull ℝ (book '' (↑s : Set Z))
    let m := (insert x s).sup (fun i => (fits i).choose)
    have bound (i) (hi : i ∈ insert x s) : Fits i m :=
      fits_mono (fits i).choose_spec (Finset.le_sup (f := fun i => (fits i).choose) hi)
    refine ⟨m,K,(s.finite_toSet.image _).isCompact_convexHull ℝ,?_,?_⟩
    · refine Filter.mem_of_superset hN fun y hy =>
        ρ.finsum_smul_mem_convex (g := fun i _ => book i) (t := K) (mem_univ y)
          (fun i hi => subset_convexHull ℝ _ ⟨i,hs y hy hi,rfl⟩) (convex_convexHull _ _)
    · refine convexHull_min ?_ (near_convex m x)
      rintro _ ⟨i,hi,rfl⟩
      refine near_book (bound x (Finset.mem_insert_self _ _))
        (bound i (Finset.mem_insert_of_mem hi)) ?_
      rw [dist_comm]
      exact ((mem_iInter₂.mp (hV (mem_of_mem_nhds hN))) i hi).1

lemma pieces (q : C(Z,Book)) (h : ∀ x, ∃ m K, IsCompact K ∧ q ⁻¹' K ∈ 𝓝 x ∧ K ⊆ Near m x) :
    ∃ (K : ℕ → Set Book) (D : ℕ → Set Z), (∀ m, IsCompact (K m)) ∧ Monotone K ∧
      (∀ m, IsClosed (D m)) ∧ Monotone D ∧
      (∀ m, D m ⊆ interior (q ⁻¹' K m)) ∧ (∀ z, ∃ m, z ∈ interior (D m)) ∧
      ∀ m w, w ∈ K m → Good m w := by
  classical
  choose b L c hL near using h
  choose V o a d using fun z => normal_exists_closure_subset
    (isClosed_singleton (x := z)) isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (hL z)))
  let : Nonempty Z := ⟨origin⟩
  obtain ⟨r,hr⟩ := isLindelof_univ.indexed_countable_subcover V o
    (fun z _ => mem_iUnion.mpr ⟨z,a z rfl⟩)
  let s (m : ℕ) := (Finset.range (m+1)).filter fun j => b (r j) ≤ m
  have mono {m l} (e : m ≤ l) : s m ⊆ s l := by
    intro j hj
    obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.range_mono (Nat.succ_le_succ e) hj,hb.trans e⟩
  let K (m : ℕ) := ⋃ j ∈ s m, L (r j)
  let D (m : ℕ) := ⋃ j ∈ s m, closure (V (r j))
  refine ⟨K,D,fun m => (s m).isCompact_biUnion (fun j _ => c _),?_,
    fun m => (s m).finite_toSet.isClosed_biUnion (fun j _ => isClosed_closure),?_,?_,?_,?_⟩
  · intro m l e
    exact iUnion₂_subset fun j hj => subset_biUnion_of_mem (u := fun t => L (r t)) (mono e hj)
  · intro m l e
    exact iUnion₂_subset fun j hj =>
      subset_biUnion_of_mem (u := fun t => closure (V (r t))) (mono e hj)
  · intro m
    exact iUnion₂_subset fun j hj => (d _).trans (interior_mono
      (preimage_mono (subset_biUnion_of_mem (u := fun t => L (r t)) hj)))
  · intro z
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hr (mem_univ z))
    let m := max j (b (r j))
    have e : j ∈ s m := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)),le_max_right _ _⟩
    exact ⟨m,interior_maximal (subset_closure.trans
      (subset_biUnion_of_mem (u := fun t => closure (V (r t))) e)) (o _) hj⟩
  · intro m w hw n hn
    obtain ⟨j,hj,eq⟩ := mem_iUnion₂.mp hw
    exact good (near _ eq) n ((Finset.mem_filter.mp hj).2.trans hn)

lemma common_dist {w : Book} (hw : Good k w) (γ : Loops (k+1))
    (n : ℕ) (hn : k ≤ n) :
    dist (w n) (book (send _ γ) n) = dist (w k) (code _ γ) := by
  have p : Fits (send _ γ) k := ⟨γ,rfl⟩
  induction n,hn using Nat.le_induction with
  | base =>
    have h : book (send _ γ) k = code _ γ :=
      (iso _).injective (slot_book p)
    rw [h]
  | succ n h ih =>
    rw [(hw n h).2,book_step (fits_mono p h),(addCorner_iso _).dist_eq,ih]

lemma prior {w : Book} (hw : Good k w) (γ : Loops (k+1))
    {m} (near : w ∈ Near m (send _ γ)) : dist (w k) (code _ γ) < 1 := by
  rw [← common_dist hw γ (max k m) (le_max_left _ _)]
  exact (near _ (le_max_right _ _)).1.1

lemma inDomain (γ : Loops k) {v : Ambient k}
    (e : v ∈ Metric.ball (code _ γ) 1 ∩ ends k) : v ∈ domain k :=
  ⟨e.2,fun t => uniform (γ t).val
    (lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := v) (g := code _ γ) t) e.1)⟩

lemma interpolate {X : Type} [TopologicalSpace X] (u : C(X,Loops (k+1)))
    (v : C(X,↥(domain (k+1)))) (h : ∀ x, dist (v x).val (code _ (u x)) < 1) :
    u.Homotopic ((project k).comp v) := by
  let L (p : I × X) : Ambient (k+1) :=
    (1-p.1.val) • code _ (u p.2) + p.1.val • (v p.2).val
  have c : Continuous L := by unfold L; fun_prop
  have hl (p) : L p ∈ domain (k+1) :=
    inDomain (u p.2) (((convex_ball _ _).inter (ends_convex _))
      ⟨Metric.mem_ball_self zero_lt_one,ends_code _⟩ ⟨h p.2,(v p.2).property.1⟩
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _))
  refine ⟨⟨⟨fun p => project k ⟨L p,hl p⟩,
    (project k).continuous.comp (c.subtype_mk _)⟩,?_,?_⟩⟩
  · intro x
    have hm : code _ (u x) ∈ domain _ :=
      inDomain _ ⟨Metric.mem_ball_self zero_lt_one,ends_code _⟩
    refine (congrArg (project k) (Subtype.ext ?_)).trans (project_code (u x) hm)
    change L (0,x) = code _ (u x)
    simp [L,zero_path]
  · intro x
    apply congrArg (project k)
    apply Subtype.ext
    change L (1,x) = (v x).val
    simp [L,zero_path]

lemma send_up (j m : ℕ) (e : j ≤ m) (γ : Loops j) :
    send m (StageMaps.up j m e γ) = send j γ := by
  rw [StageMaps.up]
  split
  · subst j; rfl
  · rw [ContinuousMap.comp_apply,send_up (j+1) m (by omega),send_pad]
termination_by m-j

/-- Evaluate the compact family of valid tails at rank m+1. -/
def read (m : ℕ) (K : Set Book) (h : ∀ w ∈ K, Good m w) :
    C(↥K,↥(domain (m+1))) :=
  ⟨fun w => ⟨w.val m,(h _ w.property m le_rfl).1⟩,
    ((continuous_apply m).comp continuous_subtype_val).subtype_mk _⟩

variable {B : BU}

/-- Glue representatives from different ranks. All comparisons used for
gluing are homotopies over compact families of entire sequences. -/
theorem simultaneous (F : StageMaps B) (c : Bott.classification)
    (cmp : comparison) :
    ∃ L : C(Z,B.Space), L origin = B.pt ∧ ∃ T : BottMaps B, ∀ k, T.map k = L.comp (send k) := by
  obtain ⟨q,h₀,localQ⟩ := approximation
  obtain ⟨K,D,cK,mK,hd,md,sub,cov,ok⟩ := pieces q localQ
  let S (m) := q ⁻¹' K m
  have hs (m) : IsClosed (S m) := (cK m).isClosed.preimage q.continuous
  have ms : Monotone S := fun _ _ e => preimage_mono (mK e)
  let : ∀ m, CompactSpace ↥(K m) := fun m => isCompact_iff_compactSpace.mp (cK m)
  let j (m) := (project m).comp (read m (K m) (ok m))
  let r (m) : C(↥(S m),↥(K m)) := ⟨fun z => ⟨q z.val,z.property⟩,
    (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g (m) := ((F.map (m+1)).comp (j m)).comp (r m)
  have compat (m) : ((g (m+1)).comp
      ⟨Set.inclusion (ms (Nat.le_succ m)),continuous_inclusion _⟩).Homotopic (g m) := by
    let i : C(↥(K m),↥(K (m+1))) :=
      ⟨Set.inclusion (mK (Nat.le_succ m)),continuous_inclusion _⟩
    have e : (j (m+1)).comp i = (includeLoop _).comp (j m) := by
      apply ContinuousMap.ext
      intro w
      exact project_pad (read m _ (ok m) w) (read (m+1) _ (ok (m+1)) (i w))
        (fun t => DFunLike.congr_fun (ok m w.val w.property m le_rfl).2 t)
    have t := F.stabilized c cmp (j m)
    rw [← e] at t
    have ht := t.comp (.refl (r m))
    let a : C(↥(S m),↥(S (m+1))) := ⟨Set.inclusion (ms (Nat.le_succ m)),continuous_inclusion _⟩
    have er : i.comp (r m) = (r (m+1)).comp a := rfl
    simp only [ContinuousMap.comp_assoc,er] at ht
    unfold g
    simp only [ContinuousMap.comp_assoc]
    exact ht
  obtain ⟨G,hG⟩ := glue S D hs hd ms md sub cov g compat
  obtain ⟨l,bl⟩ := cov origin
  obtain ⟨A,hA,cA,sA⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (mem_interior_iff_mem_nhds.mp bl) h₀)
  let v₀ : C(↥A,↥(S l)) :=
    ⟨fun z => ⟨z.val,interior_subset (sub l (sA z.property).1)⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨d,hd₀,ed⟩ := hG l
  let i₀ : C(↥A,Z) := ⟨Subtype.val,continuous_subtype_val⟩
  let w₀ := g l (v₀ ⟨origin,mem_of_mem_nhds hA⟩)
  have eg : (g l).comp v₀ = ContinuousMap.const A w₀ :=
    ContinuousMap.ext fun x => congrArg ((F.map _).comp (j l)) (Subtype.ext (sA x.property).2)
  have ef : d.comp v₀ = G.comp i₀ := ContinuousMap.ext fun x =>
    (ed (v₀ x) (sA x.property).1).symm
  have hom₀ := (hd₀.comp (.refl v₀)).symm
  rw [ef,eg] at hom₀
  let : SimplyConnectedSpace B.Space := Grassmann.connected.2.2 _ B.stages
  let p := PathConnectedSpace.somePath w₀ B.pt
  have hom₁ : (ContinuousMap.const A w₀).Homotopic (ContinuousMap.const A B.pt) :=
    ⟨⟨⟨fun z => p z.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩⟩
  obtain ⟨L,hL,eL⟩ := freeze cA (isClosed_singleton (x := origin))
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hA))
    G _ (hom₀.trans hom₁)
  have baseL : L origin = B.pt := eL ⟨origin,mem_of_mem_nhds hA⟩ rfl
  refine ⟨L,baseL,⟨fun k => L.comp (send k),fun k => (congrArg L (send_unit k)).trans baseL,
    fun k a b h => congrArg L ((congrArg (send _) (StageMaps.pad_unique a b h)).trans
      (send_pad a)),?_⟩,fun _ => rfl⟩
  intro X _ _ _ k u a
  let z := (send k).comp u
  obtain ⟨m₀,hm⟩ := (isCompact_range z.continuous).elim_directed_cover
    (fun i => interior (D i)) (fun _ => isOpen_interior)
    (fun y _ => mem_iUnion.mpr (cov y))
    (show Monotone (fun i => interior (D i)) from
      fun _ _ e => interior_mono (md e)).directed_le
  let m := max k m₀
  have e : k ≤ m+1 := Nat.le_succ_of_le (le_max_left _ _)
  let U := (StageMaps.up k (m+1) e).comp u
  have hu (x : X) : z x ∈ D m :=
    md (le_max_right _ _) (interior_subset (hm (mem_range_self x)))
  let v : C(X,↥(S m)) := ⟨fun x => ⟨z x,interior_subset (sub m (hu x))⟩,
    z.continuous.subtype_mk _⟩
  obtain ⟨d',h',e'⟩ := hG m
  have eq : d'.comp v = G.comp z := ContinuousMap.ext fun x => (e' (v x) (hu x)).symm
  have t : U.Homotopic ((j m).comp ((r m).comp v)) := by
    apply interpolate U ((read m _ (ok m)).comp ((r m).comp v))
    intro x
    obtain ⟨s,P,_,hp,near⟩ := localQ (z x)
    have hx := near (show z x ∈ q ⁻¹' P from mem_of_mem_nhds hp)
    have ez : send _ (U x) = z x := send_up k _ e (u x)
    have hx₂ : q (z x) ∈ Near s (send _ (U x)) := by rw [ez]; exact hx
    exact prior (ok m (q (z x)) (v x).property) (U x) hx₂
  have hom : ((F.map (m+1)).comp U).Homotopic (L.comp z) := by
    apply ContinuousMap.Homotopic.trans ((ContinuousMap.Homotopic.refl (F.map (m+1))).comp t)
    apply ContinuousMap.Homotopic.trans _ (hL.comp (.refl z))
    rw [← eq]
    have hv := h'.comp (.refl v)
    simp only [g,ContinuousMap.comp_assoc] at hv
    exact hv
  obtain ⟨b,hb⟩ := classify B ((F.map (m+1)).comp U)
  obtain ⟨w,hw⟩ := classify B (L.comp z)
  change SUIndex u a ↔ Classifies B a (L.comp z)
  rw [StageMaps.up_index c cmp k (m+1) e u a,F.positive,classify_iff hb,classify_iff hw,
    (equal_iff hb hw).mpr hom]

theorem maps (D : BU) : Premises
    (∃ L : C(Z,D.Space), L origin = D.pt ∧ ∃ T : BottMaps D,
      Weak D T ∧ ∀ k, T.map k = L.comp (send k)) := by
  intro one col fib lift c n d
  obtain ⟨F⟩ := allStages D one col fib lift c n d
  obtain ⟨L,h,T,e⟩ := simultaneous F c (SUFamilies.comparison c n d)
  exact ⟨L,h,T,weakResult one col fib lift c n d D T,e⟩

end
end IndexGeometry.TOP05.BottSpace.Stable
namespace IndexGeometry.TOP05.BottSpace.Stable
noncomputable section
open Set Filter BottSpaceSpec ThomTowerSpec ThomTowerSpec.Bott
open ClassicalGroups (U)
open Matrix BottLoopInverse.Nerve
open StableUnitary (Mat)
open scoped Topology unitInterval Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {k : ℕ}

lemma eventual_entry (x : Z) : ∀ᶠ m in atTop, send _ (entry x m) = x := by
  obtain ⟨k,h⟩ := fits x
  exact (eventually_ge_atTop k).mono fun m e => entry_eq (fits_mono h e)

lemma up_mul (k m : ℕ) (e : k ≤ m) (a b : Loops k) :
    StageMaps.up k m e (mul k (a,b)) =
      mul m (StageMaps.up k m e a,StageMaps.up k m e b) := by
  rw [StageMaps.up]
  split
  · subst k; rfl
  · simp only [ContinuousMap.comp_apply,include_mul]
    exact up_mul (k+1) m (by omega) _ _
termination_by m-k

def times (x y : Z) : Z :=
  let m := ((eventual_entry x).and (eventual_entry y)).exists.choose
  send _ (mul _ (entry x m,entry y m))

lemma times_send (a b : Loops k) :
    times (send k a) (send k b) = send k (mul k (a,b)) := by
  generalize ex : send k a = x
  generalize ey : send k b = y
  let m := ((eventual_entry x).and (eventual_entry y)).exists.choose
  obtain ⟨hx,hy⟩ := ((eventual_entry x).and (eventual_entry y)).exists.choose_spec
  let l := max (m+1) k
  have e : m+1 ≤ l := le_max_left _ _
  have f : k ≤ l := le_max_right _ _
  have ax : StageMaps.up _ l e (entry x m) = StageMaps.up _ l f a :=
    send_injective _ (by rw [send_up,send_up,ex]; exact hx)
  have ay : StageMaps.up _ l e (entry y m) = StageMaps.up _ l f b :=
    send_injective _ (by rw [send_up,send_up,ey]; exact hy)
  change send _ (mul _ (entry x m,entry y m)) = _
  rw [← send_up _ l e,← send_up k l f,up_mul,up_mul,ax,ay]

lemma times_unit (x : Z) : times origin x = x ∧ times x origin = x := by
  obtain ⟨m,h⟩ := (eventual_entry x).exists
  generalize entry x m = a at h
  subst x
  rw [← send_unit (m+1),times_send,times_send,(mul_unit_loop _ _).1,(mul_unit_loop _ _).2]
  exact ⟨rfl,rfl⟩

lemma times_assoc (x y z : Z) : times (times x y) z = times x (times y z) := by
  obtain ⟨m,hx,hy,hz⟩ := ((eventual_entry x).and
    ((eventual_entry y).and (eventual_entry z))).exists
  rw [← hx,← hy,← hz,times_send,times_send,times_send,times_send,mul_assoc_loop]

lemma frob_right (u : U ℂ k) (A : Mat k) : ‖A * u.val‖ = ‖A‖ := by
  rw [frob_trace,frob_trace A,star_mul,Matrix.mul_assoc,
    trace_mul_comm (star u.val),Matrix.mul_assoc,Matrix.mul_assoc,
    u.property.2,Matrix.mul_one]

lemma dist_send (a b : Loops k) :
    dist (send _ a) (send _ b) = dist (code _ a) (code _ b) := (iso k).dist_eq _ _

lemma times_dist (x y z : Z) :
    dist (times x y) (times x z) = dist y z ∧
    dist (times y x) (times z x) = dist y z := by
  obtain ⟨m,hx,hy,hz⟩ := ((eventual_entry x).and
    ((eventual_entry y).and (eventual_entry z))).exists
  rw [← hx,← hy,← hz]
  simp only [times_send,dist_send,ContinuousMap.dist_eq_iSup]
  constructor
  · apply congrArg iSup
    funext t
    let a := (entry x m t).val
    let b := (entry y m t).val
    let c := (entry z m t).val
    change dist (a.val*b.val) (a.val*c.val) = dist b.val c.val
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,frob_unit]
  · apply congrArg iSup
    funext t
    let a := (entry x m t).val
    let b := (entry y m t).val
    let c := (entry z m t).val
    change dist (b.val*a.val) (c.val*a.val) = dist b.val c.val
    rw [dist_eq_norm,dist_eq_norm,← sub_mul,frob_right]

def multiplication : C(Z × Z,Z) := by
  refine ⟨fun p => times p.1 p.2,Metric.continuous_iff.mpr ?_⟩
  intro p ε h
  refine ⟨ε/2,half_pos h,fun q e => ?_⟩
  rw [Prod.dist_eq,max_lt_iff] at e
  refine lt_of_le_of_lt (dist_triangle _ (times p.1 q.2) _) ?_
  rw [(times_dist _ _ _).2,(times_dist _ _ _).1]
  exact (add_lt_add e.1 e.2).trans_eq (add_halves ε)

end
end IndexGeometry.TOP05.BottSpace.Stable

namespace IndexGeometry.TOP05.BottSpace.StableSU
open ThomTowerSpec BottSpaceSpec BottLoopInverseSpec Set Topology
open BottLoopInverse.Nerve (corner corner_dist standard includeLoop)
open StableUnitary (direct direct_base)
open scoped Matrix.Norms.Frobenius unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Use the metric limit to distinguish matrices up to identity padding. -/
lemma corner_iso (k : ℕ) : Isometry (@corner k) :=
  Isometry.of_dist_eq corner_dist

abbrev MatLimit := Metric.InductiveLimit corner_iso

def matrix (k : ℕ) (a : G k) : MatLimit :=
  Metric.toInductiveLimit corner_iso k a.val.val

lemma matrix_embedding (k : ℕ) : IsEmbedding (matrix k) :=
  (Metric.toInductiveLimit_isometry corner_iso k).isEmbedding.comp
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

/-- The infinite special unitary group with the final topology of the inclusions. -/
@[ext] structure Space where
  mat : MatLimit
  finite : ∃ k a, matrix k a = mat

def inc (k : ℕ) (a : G k) : Space := ⟨matrix k a,k,a,rfl⟩

instance : TopologicalSpace Space :=
  ⨆ k, TopologicalSpace.coinduced (inc k) inferInstance

lemma continuous_inc (k : ℕ) : Continuous (inc k) :=
  continuous_iSup_rng (i := k) continuous_coinduced_rng

lemma continuous_mat : Continuous Space.mat := by
  rw [continuous_iSup_dom]
  exact fun k => continuous_coinduced_dom.mpr (matrix_embedding k).continuous

instance : T2Space Space :=
  T2Space.of_injective_continuous (f := Space.mat) (fun _ _ => Space.ext) continuous_mat

instance : CompactlyGeneratedSpace Space := by
  apply compactlyGeneratedSpace_of_continuous_maps
  intro Y _ f h
  rw [continuous_iSup_dom]
  intro k
  exact continuous_coinduced_dom.mpr (continuous_from_compactlyGeneratedSpace _ fun K _ _ _ g hg =>
    h K _ ((continuous_inc k).comp hg))

lemma embedding (k : ℕ) : IsEmbedding (inc k) :=
  IsEmbedding.of_comp (continuous_inc k) continuous_mat (matrix_embedding k)

lemma inc_next (k : ℕ) (a : G k) :
    inc (k+1) (direct a (base 1)) = inc k a :=
  Space.ext (congrFun (Metric.toInductiveLimit_commute corner_iso k) a.val.val)

def pt := inc 0 (base 0)

lemma inc_base (k : ℕ) : inc k (base k) = pt := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← direct_base (k := k) (m := 1),inc_next,ih]

lemma cover (x : Space) : ∃ k, x ∈ range (inc k) := by
  obtain ⟨k,a,h⟩ := x.finite
  exact ⟨k,a,Space.ext h⟩

lemma mono : Monotone (fun k => range (inc k)) := by
  apply monotone_nat_of_le_succ
  rintro k _ ⟨a,rfl⟩
  exact ⟨_,inc_next k a⟩

/-- Points outside successively larger stages would give a closed discrete
subset of a compact set, since each stage meets only finitely many of them. -/
lemma compact_stage (S : Set Space) (hS : IsCompact S) : ∃ k, S ⊆ range (inc k) := by
  by_contra bad
  choose x h hx using fun k => Set.not_subset.mp (not_exists.mp bad k)
  have closed (T : Set Space) (ht : T ⊆ range x) : IsClosed T := by
    rw [isClosed_iSup_iff]
    intro k
    rw [isClosed_coinduced]
    apply Set.Finite.isClosed
    refine (((finite_Iio k).image x).preimage (embedding k).injective.injOn).subset ?_
    intro a ha
    obtain ⟨n,hn⟩ := ht ha
    exact ⟨n,lt_of_not_ge fun e => hx n (mono e ⟨a,hn.symm⟩),hn⟩
  have hd : IsDiscrete (range x) := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun T ht => ⟨T,closed T ht,inter_eq_left.mpr ht⟩
  have hc := hS.of_isClosed_subset (closed _ (Subset.refl _)) (range_subset_iff.mpr h)
  obtain ⟨m,hm⟩ := ((hc.finite hd).image fun a => (cover a).choose).bddAbove
  exact hx m (mono (hm (mem_image_of_mem _ (mem_range_self m))) (cover (x m)).choose_spec)

abbrev LoopsSU := Path pt pt

def includeStage (k : ℕ) : C(Loops k,LoopsSU) :=
  ⟨fun a => ⟨⟨fun t => inc k (a t),(continuous_inc k).comp a.continuous⟩,
      (congrArg (inc k) a.source).trans (inc_base k),
      (congrArg (inc k) a.target).trans (inc_base k)⟩,
    Path.continuous_uncurry_iff.mp ((continuous_inc k).comp (continuous_fst.eval continuous_snd))⟩

/-- Evaluate the entire compact family on the interval before choosing the rank. -/
lemma compact_loops {K : Type} [TopologicalSpace K] [CompactSpace K] (f : C(K,LoopsSU)) :
    ∃ k, ∃ q : C(K,Loops k), ∀ x, includeStage k (q x) = f x := by
  let v : C(K × I,Space) := ⟨fun p => f p.1 p.2,
    (f.continuous.comp continuous_fst).eval continuous_snd⟩
  obtain ⟨k,a,ha⟩ := Grassmann.factorStage inc embedding compact_stage _ v
  have e (x : K) (t : I) : inc k (a (x,t)) = f x t := ha (x,t)
  let q := StableUnitary.loopFamily (fun x t => a (x,t)) a.continuous
    (fun x => (embedding k).injective (by rw [e,Path.source,inc_base]))
    (fun x => (embedding k).injective (by rw [e,Path.target,inc_base]))
  exact ⟨k,q,fun x => Path.ext (funext (e x))⟩

def stages : StageUnion where
  S := LoopsSU
  e := Path.refl _
  j k := includeStage k
  inj k := by
    intro a b h
    exact Path.ext (funext fun t => (embedding k).injective
      (congrArg (fun p : LoopsSU => p t) h))
  cover p := by
    obtain ⟨k,q,h⟩ := compact_loops (ContinuousMap.const Unit p)
    exact ⟨k,q (),h ()⟩
  unit k := Path.ext (funext fun _ => inc_base k)
  i := includeLoop
  standard := standard
  compat k a := Path.ext (funext fun t => inc_next k (a t))

open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

/-- In compactly generated spaces loops on the union carry exactly the
final topology of the finite-rank loop spaces. -/
theorem loops_topology :
    BottLoopInverse.finalTopology stages = TopologicalSpace.compactlyGenerated.{0} LoopsSU := by
  apply le_antisymm
  · apply iSup_le
    intro k
    rw [← continuous_iff_coinduced_le]
    let := BottLoopInverse.loops_first k
    exact intoK.{0} (B := LoopsSU) (includeStage k).continuous
  · rw [← continuous_id_iff_le]
    refine @continuous_from_compactlyGenerated.{0} LoopsSU stages.S _
      (BottLoopInverse.finalTopology stages) id ?_
    intro K f
    obtain ⟨k,q,h⟩ := compact_loops f
    let : TopologicalSpace stages.S := BottLoopInverse.finalTopology stages
    exact ((BottLoopInverse.continuous_stage stages k).comp q.continuous).congr h

/-- Based loops on the infinite group with the compactly generated
compact-open topology, identified by `loops_topology`. -/
def Omega := stages.S
instance loopTopology : TopologicalSpace Omega := BottLoopInverse.finalTopology stages

open scoped ContinuousMap

section
open BottLoopInverse BottBinary BottAssociativity
attribute [local instance] BottLoopInverse.unionTopology

/-- Both factors of a compact family in the product fit into one stage. -/
lemma continuous_pair (U : StageUnion) (c : columns) (l : loopFiber)
    {Y : Type} [TopologicalSpace Y] (f : U.S × U.S → Y)
    (h : ∀ k, Continuous fun p : Loops k × Loops k => f (U.j k p.1,U.j k p.2)) :
    Continuous[TopologicalSpace.compactlyGenerated.{0} (U.S × U.S),inferInstance] f := by
  apply continuous_from_compactlyGenerated
  intro K g
  obtain ⟨k,p,q,hp,hq⟩ := common_stage U (ContinuousMap.fst.comp g) (ContinuousMap.snd.comp g) c l
  exact ((h k).comp (p.continuous.prodMk q.continuous)).congr
    fun x => congrArg f (Prod.ext (hp x) (hq x))

theorem loopProduct (U : StageUnion) (c : columns) (l : loopFiber)
    {B : BU} (T : BottSystem B) (L : U.S → B.Space)
    (res : ∀ k a, L (U.j k a) = T.map k a)
    (hm : ∀ k a b, U.i k (T.mul k (a,b)) = T.mul (k+1) (U.i k a,U.i k b)) :
    LoopProduct T L U.j := by
  obtain ⟨m,em⟩ := descend_binary U T.mul hm
  have cm := continuous_pair U c l (fun p => m p.1 p.2) fun k =>
    ((continuous_stage U k).comp (T.mul k).continuous).congr fun p => (em k p.1 p.2).symm
  -- Use the compatible path construction with an unused third coordinate.
  obtain ⟨H,eH⟩ := descendPath U B (fun k t a b _ => T.H k (t,a,b))
    (fun k => (T.H k).continuous.comp
      (continuous_fst.prodMk ((continuous_snd.fst).prodMk continuous_snd.snd.fst)))
    (fun k t => ((T.traces k (Path.refl _) t).1).trans (by rw [T.unit]; exact (T.units.2 t).1))
    (fun k t a b _ => T.coherent k a b _ _ (U.standard k a) (U.standard k b) t)
  let Q (p : U.S × U.S) : C(I,B.Space) :=
    ⟨fun t => (H t).val ⟨p.1,p.2,p.1⟩,
      (continuous_eval_const _).comp (continuous_subtype_val.comp H.continuous)⟩
  have eQ (k t a b) : Q (U.j k a,U.j k b) t = T.H k (t,a,b) := eH k t a b a
  have cQ := continuous_pair U c l Q fun k =>
    ContinuousMap.continuous_of_continuous_uncurry _ (((T.H k).continuous.comp
      continuous_swap).congr fun p => (eQ k p.2 p.1.1 p.1.2).symm)
  let : TopologicalSpace (U.S × U.S) := TopologicalSpace.compactlyGenerated.{0} (U.S × U.S)
  let M : C(U.S × U.S,U.S) := ⟨fun p => m p.1 p.2,cm⟩
  let P : C(I × U.S × U.S,B.Space) :=
    ⟨fun p => Q p.2 p.1,(cQ.comp continuous_snd).eval continuous_fst⟩
  refine ⟨M,P,em,eQ,?_⟩
  intro x y
  obtain ⟨k,a,b,rfl,rfl⟩ := pair_stage U x y
  change Q _ 0 = _ ∧ Q _ 1 = L (m _ _)
  rw [eQ,eQ,em,res,res,res]
  exact T.product k a b
end

open private scalar_one from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

theorem basedEquivalence {B : BU} (F : BottSystem B) (L : stages.S → B.Space)
    (res : ∀ k a, L (stages.j k a) = F.map k a) (R : Inverse B stages L)
    (prod : @LoopProduct B F Omega loopTopology L stages.j) :
    LoopComparison F := by
  let f : C(Omega,B.Space) := ⟨L,BottLoopInverse.continuous_L stages F.toBottMaps L res⟩
  let g : C(B.Space,Omega) := ⟨R.g,BottLoopInverse.continuous_inverse_map stages L R⟩
  have h : (g.comp f).HomotopicRel (.id _) {Path.refl pt} := by
    refine ⟨⟨⟨⟨R.D,BottLoopInverse.continuous_deformation stages L R⟩,R.left,R.right⟩,?_⟩⟩
    rintro t _ rfl
    exact (R.based t).trans ((R.based 0).symm.trans (R.left stages.e))
  have h' : (f.comp g).HomotopicRel (.id _) {B.pt} := by
    refine ⟨⟨⟨R.H,R.start,R.finish⟩,?_⟩⟩
    rintro t _ rfl
    exact (R.fixed t).trans ((R.fixed 0).symm.trans (R.start B.pt))
  refine ⟨Space,inferInstance,pt,inc,inferInstance,embedding,cover,?_,inc_base,?_,?_⟩
  · intro A
    simp +instances only [instTopologicalSpaceSpace,isClosed_iSup_iff,isClosed_coinduced]
  · intro k a
    refine ⟨direct a (base 1),?_,inc_next k a⟩
    rw [ClassicalGroups.block,scalar_one]
    rfl
  · rw [← loops_topology]
    let E : Omega ≃ₕ B.Space := ⟨f,g,h.homotopic,h'.homotopic⟩
    let j (k : ℕ) : C(Loops k,Omega) := ⟨stages.j k,BottLoopInverse.continuous_stage stages k⟩
    exact ⟨E,j,fun _ _ _ => rfl,res,prod,
      BottLoopInverse.point_L stages F.toBottMaps L res,R.point,h,h'⟩

end IndexGeometry.TOP05.BottSpace.StableSU

namespace IndexGeometry.TOP05.BottSpace
open BottSpaceSpec
open scoped Matrix.Norms.Frobenius
set_option backward.isDefEq.respectTransparency false

/-- Transfer the pointwise loop product along the based comparison. Its
binary homotopy supplies both the addition law and the sides of the two squares. -/
theorem stableRealization : BottSpaceSpec.stableRealization := by
  intro one col fib lift c n d B
  obtain ⟨M,_,F,w,r⟩ := Stable.maps B one col fib lift c n d
  obtain ⟨q,hq⟩ := BottLoopInverse.Nerve.toMetric StableSU.stages
  let L := fun x => M (q x)
  have res : ∀ k a, L (StableSU.stages.j k a) = F.map k a :=
    fun k a => (congrArg M (hq k a)).trans (DFunLike.congr_fun (r k).symm a)
  obtain ⟨R⟩ := BottLoopInverse.existence one col fib lift c n d B F w StableSU.stages L res
  obtain ⟨A⟩ := BottBinary.existence one col fib lift c n d B F StableSU.stages L res R
    mul pointwise mul_unit_loop mul_assoc_loop include_mul
  obtain ⟨P⟩ := BottAssociativity.existence one col fib lift c n d B F StableSU.stages L res R
    mul pointwise mul_unit_loop mul_assoc_loop include_mul A
  let T : BottSystem B := {
    toBottMaps := F
    grass := grass B
    finite := stagesResult B
    weak := w
    sum := A.sum
    add := BottAddition.addition one col fib lift c n d B F A.sum mul pointwise A.H A.product
    left := A.left
    right := A.right
    units := A.units
    associator := P.associator
    assoc := P.assoc
    mul := mul
    pointwise := pointwise
    H := A.H
    product := A.product
    traces := A.traces
    coherent := A.coherent
    fill := P.fill
    faces := P.faces
    fillStable := P.fillStable }
  exact ⟨T,StableSU.basedEquivalence T L res R
    (StableSU.loopProduct StableSU.stages col fib T L res include_mul)⟩

theorem existence : BottSpaceSpec.existence := by
  intro one col fib lift c n d
  obtain ⟨B⟩ := grassExists
  obtain ⟨T,_⟩ := stableRealization one col fib lift c n d B
  exact ⟨B,⟨T⟩⟩

end IndexGeometry.TOP05.BottSpace
