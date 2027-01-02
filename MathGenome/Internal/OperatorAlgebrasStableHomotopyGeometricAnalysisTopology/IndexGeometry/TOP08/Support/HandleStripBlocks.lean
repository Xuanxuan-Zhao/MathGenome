import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Convex.Contractible
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleStripBlocks

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
open JointTopology HandleData Topology Set Filter Classical SmoothManifolds.ModelData
open scoped ContDiff

namespace Cancellation

section
variable {X : Type} [TopologicalSpace X]

lemma component_boundary [LocallyConnectedSpace X] {V : Set X} (o : IsOpen V) (p : X) :
    frontier (connectedComponentIn V p) ⊆ frontier V := by
  rw [frontier, frontier, o.interior_eq, o.connectedComponentIn.interior_eq]
  intro x hx
  refine ⟨closure_mono (connectedComponentIn_subset _ _) hx.1,fun m => hx.2 ?_⟩
  obtain ⟨y,hy,gy⟩ := mem_closure_iff.mp hx.1 _ o.connectedComponentIn
    (mem_connectedComponentIn m)
  rw [connectedComponentIn_eq gy, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn m

/-- Take the lower component attached to the negative end, then the upper
component of the exterior of its closure. This fills in bounded holes. -/
lemma above_open [LocallyConnectedSpace X] (h : X → ℝ) (a : ℝ) (p q : X) :
    IsOpen (above h a p q) := isClosed_closure.isOpen_compl.connectedComponentIn

lemma above_boundary [LocallyConnectedSpace X] {h : X → ℝ} (ch : Continuous h)
    (a : ℝ) (p q : X) : frontier (above h a p q) ⊆ {x | h x = a} := by
  refine (component_boundary isClosed_closure.isOpen_compl q).trans ?_
  rw [frontier_compl]
  refine frontier_closure_subset.trans ((component_boundary (isOpen_lt ch continuous_const) p).trans ?_)
  rw [frontier, (isOpen_lt ch continuous_const).interior_eq]
  intro x hx
  exact le_antisymm (closure_minimal (fun y (m : h y < a) => m.le)
    (isClosed_le ch continuous_const) hx.1) (not_lt.mp hx.2)

lemma below_avoids [LocallyConnectedSpace X] {h : X → ℝ} (ch : Continuous h)
    {a : ℝ} {p q : X} {K : Set X} (c : IsPreconnected K) (m : p ∈ K)
    (s : ∀ x ∈ K, h x < a) : K ⊆ (closure (above h a p q))ᶜ := by
  intro x hx g
  have o : IsOpen {z | h z < a} := isOpen_lt ch continuous_const
  obtain ⟨y,my,hy⟩ := mem_closure_iff.mp g _ o.connectedComponentIn
    (c.subset_connectedComponentIn m (show K ⊆ {z | h z < a} from s) hx)
  exact (connectedComponentIn_subset _ _ hy) (subset_closure my)

lemma above_contains {h : X → ℝ} (ch : Continuous h)
    {a : ℝ} {p q : X} {K : Set X} (c : IsPreconnected K) (m : q ∈ K)
    (s : ∀ x ∈ K, a < h x) : K ⊆ above h a p q := by
  refine c.subset_connectedComponentIn m (fun x hx g => (s x hx).not_ge ?_)
  exact closure_minimal (fun y hy => (show h y < a from connectedComponentIn_subset {z | h z < a} p hy).le)
    (isClosed_le ch continuous_const) g

/-- Unicoherence via lifting a circle-valued function. -/
lemma connected_inter [NormalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {S T : Set X} (cs : IsClosed S) (ct : IsClosed T)
    (ps : IsPreconnected S) (pt : IsPreconnected T) (cover : S ∪ T = univ) :
    IsPreconnected (S ∩ T) := by
  apply isPreconnected_closed_iff.mpr
  rintro a b ca cb sub ⟨x,mx,ax⟩ ⟨y,my,by'⟩
  by_contra bad
  have dis : Disjoint (S ∩ T ∩ a) (S ∩ T ∩ b) :=
    disjoint_left.mpr fun z h k => bad ⟨z,h.1,h.2,k.2⟩
  obtain ⟨g,ga,gb,_⟩ := exists_continuous_zero_one_of_isClosed
    ((cs.inter ct).inter ca) ((cs.inter ct).inter cb) dis
  let w := ((↑) : ℝ → AddCircle (1 : ℝ))
  have cov : IsCoveringMap w := AddCircle.isCoveringMap_coe _
  let f : X → AddCircle (1 : ℝ) := S.piecewise (w ∘ g) (fun _ => w 0)
  have left : EqOn f (w ∘ g) S := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have right : EqOn f (fun _ => w 0) T := by
    intro z hz
    by_cases h : z ∈ S
    · rw [left h,Function.comp_apply]
      rcases sub ⟨h,hz⟩ with ha|hb
      · rw [show g z = 0 from ga ⟨⟨h,hz⟩,ha⟩]
      · rw [show g z = 1 from gb ⟨⟨h,hz⟩,hb⟩]
        exact (AddCircle.coe_period (1 : ℝ)).trans (AddCircle.coe_zero _).symm
    · exact piecewise_eq_of_notMem _ _ _ h
  have cf : Continuous f := by
    have l : ContinuousOn f S := (cov.continuous.comp g.continuous).continuousOn.congr left
    have r : ContinuousOn f T := continuousOn_const.congr right
    exact continuousOn_univ.mp (cover ▸ l.union_of_isClosed r cs ct : ContinuousOn f univ)
  obtain ⟨L,⟨hx,e⟩,_⟩ := cov.existsUnique_continuousMap_lifts ⟨f,cf⟩ x 0 (right mx.2).symm
  have el : EqOn L g S := cov.eqOn_of_comp_eqOn ps L.continuous.continuousOn
    g.continuous.continuousOn (fun z hz => (congrFun e z).trans (left hz)) mx.1
    (hx.trans (ga ⟨mx,ax⟩).symm)
  have er : EqOn L (fun _ => 0) T := cov.eqOn_of_comp_eqOn pt L.continuous.continuousOn
    continuousOn_const (fun z hz => (congrFun e z).trans (right hz)) mx.2 hx
  exact zero_ne_one ((er my.2).symm.trans ((el my.1).trans (gb ⟨my,by'⟩)))

lemma connected_outside [PreconnectedSpace X] {V K : Set X} (o : IsOpen V)
    (c : IsPreconnected K) (sub : K ⊆ Vᶜ) (front : frontier V ⊆ K) :
    IsPreconnected Vᶜ := by
  apply isPreconnected_closed_iff.mpr
  intro a b ca cb cover ma mb
  by_contra bad
  have aux (s t : Set X) (cs : IsClosed s) (ct : IsClosed t)
      (cov : Vᶜ ⊆ s ∪ t) (ms : (Vᶜ ∩ s).Nonempty) (mt : (Vᶜ ∩ t).Nonempty)
      (no : ¬ (Vᶜ ∩ (s ∩ t)).Nonempty) : (K ∩ t).Nonempty := by
    have h : univ ⊆ (closure V ∪ s) ∪ (Vᶜ ∩ t) := by
      intro x _
      by_cases m : x ∈ V
      · exact .inl (.inl (subset_closure m))
      rcases cov m with l|r
      · exact .inl (.inr l)
      · exact .inr ⟨m,r⟩
    obtain ⟨x,_,(l|l),r⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
      (isClosed_closure.union cs) (o.isClosed_compl.inter ct) h
      ⟨ms.choose,trivial,.inr ms.choose_spec.2⟩ ⟨mt.choose,trivial,mt.choose_spec⟩
    · exact ⟨x,front ⟨l,fun m => r.1 (interior_subset m)⟩,r.2⟩
    · exact (no ⟨x,r.1,l,r.2⟩).elim
  have hb := aux a b ca cb cover ma mb bad
  have ha := aux b a cb ca (by rwa [union_comm]) mb ma (by rwa [inter_comm b a])
  obtain ⟨z,m,h⟩ := isPreconnected_closed_iff.mp c a b ca cb (sub.trans cover) ha hb
  exact bad ⟨z,sub m,h⟩

end

variable {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ}
  {C : BandChart U d v}

def strip (C : BandChart U d v) (hu : u < v) : Icc (-u) u × ℝ ≃ₜ Core d u where
  toFun y :=
    let x : U := ⟨C.fromBand (y.1.val,y.2), C.inside _ ((abs_le.mpr y.1.property).trans_lt hu)⟩
    ⟨x,show d x ≤ u by
      rw [← C.width,show C.toBand x.val = (y.1.val,y.2) from C.right _]
      exact abs_le.mpr y.1.property⟩
  invFun x := (⟨(C.toBand (coord x)).1,abs_le.mp ((C.width x.val).le.trans x.property)⟩,
    C.height x)
  left_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (C.right (y.1.val,y.2))
    · exact congrArg (fun z : Plane => z.2) (C.right (y.1.val,y.2))
  right_inv x := Subtype.ext (Subtype.ext (C.left x.val))
  continuous_toFun := ((C.from_smooth.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h := C.to_smooth.continuousOn.comp_continuous
      (coord_embedding (d := d) (u := u)).continuous (fun x => x.val.property)
    exact (h.fst.subtype_mk _).prodMk h.snd

variable {A : BandMap f C u}
namespace Cuts
variable (D : Cuts A)

include D in
lemma localConn : LocallyConnectedSpace (Core d u) := by
  letI := (convex_Icc (-u) u).locallyPathConnectedSpace
  exact (strip C D.uv).isOpenQuotientMap.isQuotientMap.isCoinducing.locallyConnectedSpace

lemma op (i : ℤ) : IsOpen (D.upper i) := by
  letI := D.localConn
  exact above_open _ _ _ _

lemma boundary (i : ℤ) : frontier (D.upper i) ⊆ {x | H A x = D.t i} := by
  letI := D.localConn
  exact above_boundary A.proper.continuous _ _ _

include D in
lemma slice (s : Set ℝ) (hs : IsPreconnected s) :
    IsPreconnected ((C.height (u := u)) ⁻¹' s) := by
  have e : C.height ⁻¹' s = strip C D.uv '' (univ ×ˢ s) := by
    ext x
    rw [Homeomorph.image_eq_preimage_symm]
    exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  rw [e]
  letI := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc (a := -u) (b := u))
  exact (isPreconnected_univ.prod hs).image _ (strip C D.uv).continuous.continuousOn

lemma low (i : ℤ) (x : Core d u) (m : C.height x ≤ D.t i - 4) :
    x ∉ closure (D.upper i) := by
  letI := D.localConn
  apply below_avoids (h := H A) A.proper.continuous (D.slice _ isPreconnected_Iic)
    (show C.height (D.lo i) ≤ D.t i - 4 by linarith [(show C.height (D.lo i) = D.t i - 5 from (D.base i).1)]) _ m
  intro y hy
  change C.height y ≤ D.t i - 4 at hy
  have h : dist (H A y) (C.height y) < 4 := D.close y
  rw [Real.dist_eq,abs_lt] at h
  linarith

lemma high (i : ℤ) (x : Core d u) (m : D.t i + 4 ≤ C.height x) :
    x ∈ D.upper i := by
  apply above_contains (h := H A) A.proper.continuous (D.slice _ isPreconnected_Ici)
    (show D.t i + 4 ≤ C.height (D.hi i) by linarith [(show C.height (D.hi i) = D.t i + 5 from (D.base i).2)]) _ m
  intro y hy
  change D.t i + 4 ≤ C.height y at hy
  have h : dist (H A y) (C.height y) < 4 := D.close y
  rw [Real.dist_eq,abs_lt] at h
  linarith

lemma limits {i : ℤ} {x : Core d u} (m : x ∈ D.block i) :
    12 * (i : ℝ) - 4 < C.height x ∧ C.height x < 12 * (i : ℝ) + 17 := by
  have l := lt_of_not_ge (fun h => D.low i x h m.1)
  have r := lt_of_not_ge (fun h => m.2 (D.high (i+1) x h))
  have b := (D.bounds (i+1)).2
  push_cast at b
  constructor <;> linarith [(D.bounds i).1]

lemma closed (i : ℤ) : IsClosed (D.block i) :=
  isClosed_closure.inter (D.op _).isClosed_compl

lemma compact (i : ℤ) : IsCompact (D.block i) :=
  ((C.proper_height D.uv).isCompact_preimage
    (isCompact_Icc (a := 12 * (i : ℝ) - 4) (b := 12 * (i : ℝ) + 17))).of_isClosed_subset
    (D.closed i) fun _ m => ⟨(D.limits m).1.le,(D.limits m).2.le⟩

lemma cover (x : Core d u) : ∃ i, x ∈ D.block i := by
  obtain ⟨l,hl⟩ := exists_int_lt ((C.height x - 5) / 12)
  obtain ⟨r,hr⟩ := exists_int_gt ((C.height x + 4) / 12)
  have hb : ∀ i : ℤ, x ∉ D.upper i → l ≤ i := by
    intro i hi
    by_contra! h
    exact hi (D.high i x (by linarith [(D.bounds i).2,show (i : ℝ) < l by exact_mod_cast h]))
  obtain ⟨i,hi,mi⟩ := Int.exists_least_of_bdd (P := fun i => x ∉ D.upper i)
    ⟨l,hb⟩ ⟨r,fun m => D.low r x (by linarith [(D.bounds r).1]) (subset_closure m)⟩
  refine ⟨i-1,subset_closure ?_,by simpa using hi⟩
  by_contra h
  exact (show ¬ i ≤ i-1 by omega) (mi _ h)

lemma overlaps {i j : ℤ} {x : Core d u} (m : x ∈ D.block i) (n : x ∈ D.block j)
    (lt : i < j) : j = i + 1 ∧ x ∈ frontier (D.upper j) := by
  have eq : j = i+1 := by
    by_contra h
    have a : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
    linarith [(D.limits m).2,(D.limits n).1]
  subst j
  rw [frontier,(D.op _).interior_eq]
  exact ⟨rfl,n.1,m.2⟩

lemma locallyFinite : LocallyFinite D.block := by
  intro x
  obtain ⟨l,hl⟩ := exists_int_lt ((C.height x - 18) / 12)
  obtain ⟨r,hr⟩ := exists_int_gt ((C.height x + 5) / 12)
  refine ⟨C.height ⁻¹' Ioo (C.height x - 1) (C.height x + 1),
    (C.proper_height D.uv).continuous.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)),(finite_Icc l r).subset ?_⟩
  rintro i ⟨y,m,hy⟩
  change C.height x - 1 < C.height y ∧ C.height y < C.height x + 1 at hy
  have a : (l : ℝ) ≤ i := by linarith [(D.limits m).2]
  have b : (i : ℝ) ≤ r := by linarith [(D.limits m).1]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

/-- A compact piece only needs a local height, with prescribed germs where
the piece meets its neighbours and the two sides. -/
structure Repair (i : ℤ) (g : Plane → ℝ) : Prop where
  smooth : ∀ x ∈ D.block i, ContDiffAt ℝ ∞ g (point f x)
  rank : ∀ x ∈ D.block i, fderiv ℝ g (point f x) ≠ 0
  fixed : ∀ x ∈ D.block i, d x.val = u ∨ x ∈ frontier (D.upper i) ∨
    x ∈ frontier (D.upper (i+1)) → g =ᶠ[𝓝 (point f x)] A.level

lemma regular_repair (hU : IsOpen U) (hf : IsEmbedding f) (i : ℤ)
    (free : ∀ x ∈ D.block i, x ∉ A.critical) : D.Repair i A.level := by
  refine ⟨?_,free,fun _ _ _ => EventuallyEq.rfl⟩
  intro x _
  exact A.smooth.snd.contDiffAt ((BandMap.range_open hU hf).isOpen_range.mem_nhds
    (mem_range_self x.val))

lemma bound (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    {i : ℤ} {g : Plane → ℝ} (ok : D.Repair i g) (x : Core d u) (m : x ∈ D.block i) :
    dist (g (point f x)) (C.height x) < 26 := by
  let j := point (d := d) (u := u) f
  have hj : IsEmbedding j :=
    (BandMap.range_open hU hf).isEmbedding.comp IsEmbedding.subtypeVal
  have ext (z : Plane) (mz : z ∈ j '' D.block i) (e : IsExtrOn g (j '' D.block i) z) :
      12 * (i : ℝ) - 8 < g z ∧ g z < 12 * (i : ℝ) + 21 := by
    obtain ⟨y,my,rfl⟩ := mz
    have fixed : d y.val = u ∨ y ∈ frontier (D.upper i) ∨ y ∈ frontier (D.upper (i+1)) := by
      by_contra! h
      have l : d y.val < u := lt_of_le_of_ne y.property h.1
      have a : D.upper i ∈ 𝓝 y := by
        apply mem_interior_iff_mem_nhds.mp
        exact by_contra fun n => h.2.1 ⟨my.1,n⟩
      have b : (closure (D.upper (i+1)))ᶜ ∈ 𝓝 y :=
        isClosed_closure.isOpen_compl.mem_nhds
          (fun n => h.2.2 ⟨n,fun r => my.2 (interior_subset r)⟩)
      have w : D.block i ∈ 𝓝 y :=
        inter_mem (mem_of_superset a subset_closure)
          (mem_of_superset b (compl_subset_compl.mpr subset_closure))
      have r : range j ∈ 𝓝 (j y) := by
        refine mem_of_superset ((middle_open hU hf hd).mem_nhds
          (show j y ∈ middleImage f d u from ⟨y.val,l,rfl⟩)) ?_
        rintro _ ⟨p,hp,rfl⟩
        exact ⟨⟨p,le_of_lt (show d p < u from hp)⟩,rfl⟩
      apply ok.rank y my
      apply IsLocalExtr.fderiv_eq_zero
      apply e.isLocalExtr
      rw [← nhdsWithin_eq_nhds.mpr r, ← hj.isInducing.map_nhds_eq]
      exact image_mem_map w
    rw [show g (j y) = H A y from (ok.fixed y my fixed).self_of_nhds]
    have h : dist (H A y) (C.height y) < 4 := D.close y
    rw [Real.dist_eq,abs_lt] at h
    constructor <;> linarith [D.limits my]
  have c := (D.compact i).image hj.continuous
  have cg : ContinuousOn g (j '' D.block i) := by
    rintro _ ⟨y,my,rfl⟩
    exact (ok.smooth y my).continuousAt.continuousWithinAt
  have mx : j x ∈ j '' D.block i := mem_image_of_mem _ m
  obtain ⟨a,ma,la⟩ := c.exists_isMinOn ⟨_,mx⟩ cg
  obtain ⟨b,mb,lb⟩ := c.exists_isMaxOn ⟨_,mx⟩ cg
  change dist (g (j x)) (C.height x) < 26
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(ext a ma (.inl la)).1,(ext b mb (.inr lb)).2,
    show g a ≤ g (j x) from la mx,show g (j x) ≤ g b from lb mx,D.limits m]

lemma assemble (hf : IsEmbedding f) (g : ℤ → Plane → ℝ) (ok : ∀ i, D.Repair i (g i)) :
    ∃ k : Core d u → ℝ, ∀ i, ∀ x ∈ D.block i,
      k =ᶠ[𝓝 x] fun y => g i (point f y) := by
  choose n hn using D.cover
  refine ⟨fun y => g (n y) (point f y),?_⟩
  intro i x mx
  have pair (a b : ℤ) (ma : x ∈ D.block a) (mb : x ∈ D.block b) (lt : a < b) :
      g a =ᶠ[𝓝 (point f x)] g b := by
    obtain ⟨rfl,e⟩ := D.overlaps ma mb lt
    exact ((ok a).fixed x ma (.inr (.inr e))).trans
      ((ok _).fixed x mb (.inr (.inl e))).symm
  have all : ∀ᶠ y in 𝓝 x, ∀ j ∈ {j | x ∈ D.block j}, g j (point f y) = g i (point f y) := by
    rw [eventually_all_finite (D.locallyFinite.point_finite x)]
    intro j mj
    have c : Continuous (point (d := d) (u := u) f) :=
      continuous_subtype_val.comp (hf.continuous.comp continuous_subtype_val)
    suffices h : g j =ᶠ[𝓝 (point f x)] g i from h.comp_tendsto (c.continuousAt (x := x))
    rcases lt_trichotomy j i with h|rfl|h
    · exact pair _ _ mj mx h
    · exact EventuallyEq.rfl
    · exact (pair _ _ mx mj h).symm
  filter_upwards [all,D.locallyFinite.eventually_subset D.closed x] with y hy sub
  exact hy _ (sub (hn y))

lemma glue (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (pieces : ∀ i, ∃ g, D.Repair i g) :
    ∃ E : BandMap f C u, ∀ x : Core d u, x ∉ E.critical := by
  choose g ok using pieces
  obtain ⟨k,hk⟩ := D.assemble hf g ok
  let j : U → Plane := Subtype.val ∘ f
  have hj := BandMap.range_open hU hf
  let b (x : U) := if h : d x ≤ u then k ⟨x,h⟩ else A.level (j x)
  let G := Function.extend j b A.level
  have eg (x : U) : G (j x) = b x := hj.injective.extend_apply _ _ _
  have onCore (x : Core d u) : G (j x.val) = k x := by
    rw [eg]
    exact dite_eq_left x.property
  have germ (x : Core d u) (i : ℤ) (m : x ∈ D.block i) :
      G =ᶠ[𝓝 (point f x)] g i := by
    change G =ᶠ[𝓝 (j x.val)] g i
    rw [← hj.map_nhds_eq]
    apply eventually_map.mpr
    have e : ∀ᶠ y in 𝓝[Core d u] x.val, G (j y) = g i (j y) := by
      apply (eventually_nhds_subtype_iff (Core d u) x (fun y => G (j y) = g i (j y))).mp
      filter_upwards [hk i x m] with y hy
      exact (onCore y).trans hy
    rcases lt_or_eq_of_le (show d x.val ≤ u from x.property) with l|l
    · filter_upwards [eventually_nhdsWithin_iff.mp e,
        hd.continuousAt.eventually (gt_mem_nhds l)] with y hy ly
      exact hy (le_of_lt ly)
    · filter_upwards [eventually_nhdsWithin_iff.mp e,
        hj.continuous.continuousAt.eventually ((ok i).fixed x m (.inl l))] with y hy fy
      by_cases a : d y ≤ u
      · exact hy a
      rw [eg]
      exact (dite_eq_right a).trans fy.symm
  have sm : ContDiffOn ℝ ∞ G (range j) := by
    rintro _ ⟨x,rfl⟩
    apply ContDiffAt.contDiffWithinAt
    rcases le_or_gt (d x) u with h|h
    · obtain ⟨i,m⟩ := D.cover ⟨x,h⟩
      exact ((ok i).smooth _ m).congr_of_eventuallyEq (germ _ i m)
    · apply (show ContDiffAt ℝ ∞ A.level (j x) from A.smooth.snd.contDiffAt
        (hj.isOpen_range.mem_nhds (mem_range_self x))).congr_of_eventuallyEq
      rw [← hj.map_nhds_eq]
      apply eventually_map.mpr
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with y hy
      rw [eg]
      exact dite_eq_right (not_le.mpr hy)
  have prop : IsProperMap (fun x : Core d u => G (point f x)) := by
    refine proper_near (C.proper_height D.uv) (sm.continuousOn.comp_continuous
      (continuous_subtype_val.comp (hf.continuous.comp continuous_subtype_val))
      (fun x => mem_range_self (f := j) x.val)) 26 ?_
    intro x
    obtain ⟨i,m⟩ := D.cover x
    rw [(germ _ i m).self_of_nhds]
    exact D.bound hU hf hd (ok i) x m
  refine ⟨⟨fun y => (A.horizontal y,G y),A.smooth.fst.prodMk sm,?_,A.inside,prop⟩,?_⟩
  · intro x hx
    obtain ⟨i,m⟩ := D.cover ⟨x,hx.le⟩
    have e : G =ᶠ[𝓝 (j x)] A.level :=
      (germ _ i m).trans ((ok i).fixed _ m (.inl hx))
    filter_upwards [A.fixed x hx,hj.continuous.continuousAt.eventually e] with y hy ey
    exact (Prod.ext rfl ey : (A.horizontal (j y),G (j y)) = A.map (j y)).trans hy
  · intro x
    obtain ⟨i,m⟩ := D.cover x
    change fderiv ℝ G (point f x) ≠ 0
    rw [(germ _ i m).fderiv_eq]
    exact (ok i).rank _ m

lemma connected_lower [PreconnectedSpace (Core d u)] (i : ℤ) :
    IsPreconnected (D.upper i)ᶜ := by
  letI := D.localConn
  let K := closure (connectedComponentIn {x | H A x < D.t i} (D.lo i))
  apply connected_outside (K := K) (D.op i) isPreconnected_connectedComponentIn.closure
  · intro x hx m
    exact (connectedComponentIn_subset Kᶜ (D.hi i) m) hx
  · have h := component_boundary (V := Kᶜ) isClosed_closure.isOpen_compl (D.hi i)
    rw [frontier_compl] at h
    exact h.trans (frontier_subset_closure.trans isClosed_closure.closure_eq.subset)

lemma connected_pieces (pos : 0 < u) (i : ℤ) :
    IsPreconnected (frontier (D.upper i)) ∧ IsPreconnected (D.block i) := by
  letI := (convex_Icc (-u) u).contractibleSpace ⟨u,neg_le_self pos.le,le_rfl⟩
  letI := (convex_Icc (-u) u).locallyPathConnectedSpace
  letI := (strip C D.uv).symm.contractibleSpace
  letI := (strip C D.uv).locallyPathConnectedSpace
  have p : IsPreconnected (closure (D.upper i)) := isPreconnected_connectedComponentIn.closure
  have aux (j : ℤ) (m : D.upper j ⊆ closure (D.upper i)) :
      IsPreconnected (closure (D.upper i) ∩ (D.upper j)ᶜ) := by
    apply connected_inter isClosed_closure (D.op j).isClosed_compl p (D.connected_lower j)
    exact eq_univ_of_forall fun x => (Classical.em (x ∈ D.upper j)).imp (fun h => m h) (fun h => h)
  constructor
  · rw [frontier,(D.op i).interior_eq,Set.sdiff_eq]
    exact aux i subset_closure
  · apply aux (i+1)
    intro x hx
    have l := lt_of_not_ge fun h => D.low (i+1) x h (subset_closure hx)
    have b := (D.bounds (i+1)).1
    push_cast at b
    exact subset_closure (D.high i x (by linarith [(D.bounds i).2]))

lemma finite_critical (hU : IsOpen U) (hf : IsEmbedding f)
    (morse : Tilt.MorseOn A.level (range (Subtype.val ∘ f))) (i : ℤ) :
    (D.block i ∩ A.critical).Finite := by
  refine (A.critical_finite hU hf morse (12 * (i : ℝ) - 8) (12 * (i : ℝ) + 21)).subset ?_
  rintro x ⟨m,c⟩
  have h : dist (H A x) (C.height x) < 4 := D.close x
  rw [Real.dist_eq,abs_lt] at h
  refine ⟨show H A x ∈ Icc _ _ from ?_,c⟩
  constructor <;> linarith [D.limits m]

lemma cut_regular (i : ℤ) (x : Core d u) (m : x ∈ frontier (D.upper i)) :
    x ∉ A.critical := by
  intro h
  obtain ⟨z,hz⟩ := D.good i _ (mem_range_self x.val) (D.boundary i m) 1
  rw [Function.comp_apply,show fderiv ℝ A.level (f x.val).val = 0 from h] at hz
  exact zero_ne_one hz

def side (s : Icc (-u) u) (t : ℝ) := strip C D.uv (s,t)

lemma side_cont (s : Icc (-u) u) : Continuous (D.side s) :=
  (strip C D.uv).continuous.comp (continuous_const.prodMk continuous_id)

lemma side_height (s : Icc (-u) u) (t : ℝ) : C.height (D.side s t) = t :=
  congrArg Prod.snd ((strip C D.uv).symm_apply_apply (s,t))

lemma side_level {s : Icc (-u) u} (hs : |s.val| = u) (t : ℝ) :
    H A (D.side s t) = t := by
  have m : d (D.side s t).val = u := by
    rw [← C.width]
    exact (congrArg (fun y : Icc (-u) u × ℝ => |y.1.val|)
      ((strip C D.uv).symm_apply_apply (s,t))).trans hs
  exact (congrArg Prod.snd (A.fixed _ m).self_of_nhds).trans (D.side_height s t)

lemma side_high {s : Icc (-u) u} (hs : |s.val| = u) (i : ℤ) {t : ℝ} (ht : D.t i < t) :
    D.side s t ∈ D.upper i := by
  let R := D.side s '' Ioi (D.t i)
  have c : IsPreconnected R := isPreconnected_Ioi.image _ (D.side_cont s).continuousOn
  let L := C.height (u := u) ⁻¹' Ici (D.t i + 4)
  have l : D.hi i ∈ L := show D.t i + 4 ≤ C.height (D.hi i) by linarith [(show C.height (D.hi i) = D.t i + 5 from (D.base i).2)]
  have m : (L ∩ R).Nonempty := by
    refine ⟨D.side s (D.t i + 4),?_,_,show D.t i < D.t i + 4 by linarith,rfl⟩
    exact (D.side_height _ _).ge
  apply above_contains (h := H A) A.proper.continuous
    ((D.slice _ isPreconnected_Ici).union' m c) (.inl l) _ (.inr ⟨t,ht,rfl⟩)
  rintro y (a|⟨r,hr,rfl⟩)
  · have h : dist (H A y) (C.height y) < 4 := D.close y
    rw [Real.dist_eq,abs_lt] at h
    change D.t i + 4 ≤ C.height y at a
    linarith
  · rw [D.side_level hs]
    exact hr

lemma side_low {s : Icc (-u) u} (hs : |s.val| = u) (i : ℤ) {t : ℝ} (ht : t < D.t i) :
    D.side s t ∉ closure (D.upper i) := by
  letI := D.localConn
  let R := D.side s '' Iio (D.t i)
  have c : IsPreconnected R := isPreconnected_Iio.image _ (D.side_cont s).continuousOn
  let L := C.height (u := u) ⁻¹' Iic (D.t i - 4)
  have l : D.lo i ∈ L := show C.height (D.lo i) ≤ D.t i - 4 by linarith [(show C.height (D.lo i) = D.t i - 5 from (D.base i).1)]
  have m : (L ∩ R).Nonempty := by
    refine ⟨D.side s (D.t i - 4),?_,_,show D.t i - 4 < D.t i by linarith,rfl⟩
    exact (D.side_height _ _).le
  apply below_avoids (h := H A) A.proper.continuous
    ((D.slice _ isPreconnected_Iic).union' m c) (.inl l) _ (.inr ⟨t,ht,rfl⟩)
  rintro y (a|⟨r,hr,rfl⟩)
  · have h : dist (H A y) (C.height y) < 4 := D.close y
    rw [Real.dist_eq,abs_lt] at h
    change C.height y ≤ D.t i - 4 at a
    linarith
  · rw [D.side_level hs]
    exact hr

lemma side_cut {s : Icc (-u) u} (hs : |s.val| = u) (i : ℤ) (t : ℝ) :
    D.side s t ∈ frontier (D.upper i) ↔ t = D.t i := by
  refine ⟨fun h => (D.side_level hs t).symm.trans (D.boundary i h),?_⟩
  intro eq; subst t
  rw [frontier_eq_closure_inter_closure]
  constructor
  · have sub : Ioi (D.t i) ⊆ D.side s ⁻¹' closure (D.upper i) := fun _ h => subset_closure (D.side_high hs i h)
    apply closure_minimal sub (isClosed_closure.preimage (D.side_cont s))
    rw [closure_Ioi]
    exact self_mem_Ici
  · have sub : Iio (D.t i) ⊆ D.side s ⁻¹' closure ((D.upper i)ᶜ) :=
      fun _ h => subset_closure (fun m => D.side_low hs i h (subset_closure m))
    apply closure_minimal sub (isClosed_closure.preimage (D.side_cont s))
    rw [closure_Iio]
    exact self_mem_Iic

lemma side_block {s : Icc (-u) u} (hs : |s.val| = u) (i : ℤ) (t : ℝ) :
    D.side s t ∈ D.block i ↔ t ∈ Icc (D.t i) (D.t (i+1)) := by
  constructor
  · intro h
    exact ⟨le_of_not_gt (fun l => D.side_low hs i l h.1),
      le_of_not_gt (fun l => h.2 (D.side_high hs (i+1) l))⟩
  · intro h
    constructor
    · rcases h.1.eq_or_lt with e|l
      · exact ((D.side_cut hs i t).mpr e.symm).1
      · exact subset_closure (D.side_high hs i l)
    · rcases h.2.eq_or_lt with e|l
      · have m := (D.side_cut hs (i+1) t).mpr e
        rw [frontier,(D.op _).interior_eq] at m
        exact m.2
      · exact fun m => D.side_low hs (i+1) l (subset_closure m)


open Transport JointTopology.CollarComparison

lemma passage (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (i : ℤ) : ∃ a b, D.t i ∈ Ioo a b ∧
      Nonempty (Passage A.level A.horizontal (BandMap.imageCore f d u)
        (BandMap.sides f d u) a b) := by
  let j := point (d := d) (u := u) f
  have hj : Continuous j := (BandMap.range_open hU hf).continuous.comp continuous_subtype_val
  have smooth : ContDiffOn ℝ ∞ (fderiv ℝ A.level) (range (Subtype.val ∘ f)) :=
    A.smooth.snd.fderiv_of_isOpen (BandMap.range_open hU hf).isOpen_range (by simp)
  have c : IsClosed A.critical := isClosed_eq
    (smooth.continuousOn.comp_continuous hj (fun x => mem_range_self x.val)) continuous_const
  have o : IsOpen (H A '' A.critical)ᶜ := (A.proper.isClosedMap _ c).isOpen_compl
  have n : D.t i ∉ H A '' A.critical := by
    rintro ⟨x,h,e⟩
    obtain ⟨z,hz⟩ := D.good i _ (mem_range_self x.val) e 1
    rw [Function.comp_apply,show fderiv ℝ A.level (f x.val).val = 0 from h] at hz
    exact zero_ne_one hz
  obtain ⟨a,b,_,m,s⟩ := exists_Icc_mem_subset_of_mem_nhds (o.mem_nhds n)
  exact ⟨a,b,Icc_mem_nhds_iff.mp m,A.regular_passage hU hf hd reg
    (fun x hx h => s (show H A x ∈ Icc a b from hx) ⟨x,h,rfl⟩)⟩

lemma side_data {s : Icc (-u) u} (hs : |s.val| = u) (t : ℝ) :
    point f (D.side s t) ∈ BandMap.sides f d u ∧
    A.horizontal (point f (D.side s t)) = s.val := by
  have e : (C.toBand (coord (D.side s t))).1 = s.val :=
    congrArg (fun y : Icc (-u) u × ℝ => y.1.val) ((strip C D.uv).symm_apply_apply (s,t))
  have m : d (D.side s t).val = u := by rw [← C.width]; exact (congrArg abs e).trans hs
  exact ⟨⟨_,m,rfl⟩,(congrArg Prod.fst (A.fixed _ m).self_of_nhds).trans e⟩

lemma seam (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) (pos : 0 < u)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    {s : Icc (-u) u} (hs : |s.val| = u) (i : ℤ) :
    frontier (D.upper i) =
      connectedComponentIn {x | H A x = D.t i} (D.side s (D.t i)) := by
  let t := D.t i
  let z := D.side s t
  let K := connectedComponentIn {x | H A x = t} z
  refine Subset.antisymm ((D.connected_pieces pos i).1.subset_connectedComponentIn
    ((D.side_cut hs i _).mpr rfl) (D.boundary i)) ?_
  obtain ⟨a,b,⟨l,r⟩,⟨P⟩⟩ := D.passage hU hf hd reg i
  let j := point (d := d) (u := u) f
  have hj : IsEmbedding j := (BandMap.range_open hU hf).isEmbedding.comp IsEmbedding.subtypeVal
  have mz : z ∈ K := mem_connectedComponentIn (D.side_level hs t)
  have eq (x) (m : x ∈ K) : A.level (j x) = t :=
    connectedComponentIn_subset {x | H A x = t} z m
  have fullK (x) (m : x ∈ K) : j x ∈ full A.level (BandMap.imageCore f d u) a b :=
    ⟨⟨x.val,x.property,rfl⟩,show A.level (j x) ∈ Icc a b by rw [eq x m]; exact ⟨l.le,r.le⟩⟩
  letI : Nonempty (Core d u) := ⟨z⟩
  let F (c : ℝ) (x : Core d u) := Function.invFun j (P.project c (j x))
  have rep {c : ℝ} (mc : c ∈ Icc a b) (x) (m : x ∈ K) : j (F c x) = P.project c (j x) := by
    obtain ⟨p,hp,e⟩ := (P.lands mc (fullK x m)).1
    exact Function.invFun_eq ⟨⟨p,hp⟩,e⟩
  have image (c : ℝ) (mc : c ∈ Icc a b) :
      IsPreconnected (F c '' K) ∧ D.side s c ∈ F c '' K ∧
      ∀ x ∈ F c '' K, H A x = c := by
    have smooth (x) : Nice A.level (j x) :=
      ⟨_,(BandMap.range_open hU hf).isOpen_range,mem_range_self x.val,A.smooth.snd⟩
    refine ⟨isPreconnected_connectedComponentIn.image _ ?_,⟨z,mz,hj.injective ?_⟩,?_⟩
    · apply hj.continuousOn_iff.mpr
      have cp : ContinuousOn (P.project c ∘ j) K := fun x hx =>
        ((P.germs mc (fullK x hx) (smooth x)).1.diff.continuousAt.comp
          hj.continuous.continuousAt).continuousWithinAt
      exact cp.congr (rep mc)
    · rw [rep mc z mz]
      obtain ⟨_,_,uniq⟩ := A.fiber_edge D.uv c s.val hs
      have e := (P.germs mc (fullK z mz) (smooth z)).2.2.2 (D.side_data hs t).1
      exact (uniq _ ⟨P.lands mc (fullK z mz),e.1,
        e.2.self_of_nhds.trans (D.side_data hs t).2⟩).trans
        (uniq _ ⟨⟨⟨_,(D.side s c).property,rfl⟩,D.side_level hs c⟩,D.side_data hs c⟩).symm
    · rintro _ ⟨x,m,rfl⟩
      change A.level (j (F c x)) = c
      rw [rep mc x m]
      exact (P.lands mc (fullK x m)).2
  intro x mx
  have mt : t ∈ Icc a b := ⟨l.le,r.le⟩
  have fx : F t x = x := by
    apply hj.injective
    rw [rep mt x mx,Passage.project,eq x mx,sub_self]
    exact (P.zero _ (fullK x mx)).self_of_nhds
  have cf : ContinuousAt (fun c => F c x) t := by
    apply hj.continuousAt_iff.mpr
    have e : (j ∘ fun c => F c x) =ᶠ[𝓝 t] fun c => P.project c (j x) := by
      filter_upwards [Icc_mem_nhds l r] with c hc
      exact rep hc x mx
    apply (continuousAt_congr e).mpr
    exact (P.to_level mt (fullK x mx)).nice.diff.continuousAt.comp
      (f := fun c : ℝ => (c - A.level (j x),j x)) (x := t) (by fun_prop)
  rw [frontier_eq_closure_inter_closure,← fx]
  constructor
  · apply (cf.continuousWithinAt (s := Ioc t b)).mem_closure
      (by rw [closure_Ioc r.ne]; exact ⟨le_rfl,r.le⟩)
    intro c mc
    obtain ⟨p,m,e⟩ := image c ⟨l.le.trans mc.1.le,mc.2⟩
    refine p.subset_of_closure_inter_subset (D.op i) ⟨_,m,D.side_high hs i mc.1⟩ ?_
      (mem_image_of_mem _ mx)
    intro y h
    by_contra n
    have bdy : y ∈ frontier (D.upper i) := ⟨h.1,fun k => n (interior_subset k)⟩
    exact mc.1.ne ((show H A y = t from D.boundary i bdy).symm.trans (e y h.2))
  · apply (cf.continuousWithinAt (s := Ico a t)).mem_closure
      (by rw [closure_Ico l.ne]; exact ⟨l.le,le_rfl⟩)
    intro c mc
    obtain ⟨p,m,e⟩ := image c ⟨mc.1,mc.2.le.trans r.le⟩
    have h : F c '' K ⊆ (closure (D.upper i))ᶜ := by
      apply p.subset_of_closure_inter_subset isClosed_closure.isOpen_compl
        ⟨_,m,D.side_low hs i mc.2⟩
      intro y hy
      by_contra n
      have a' : y ∈ closure (D.upper i) := not_not.mp n
      have bdy : y ∈ frontier (D.upper i) := by
        refine ⟨a',fun k => ?_⟩
        obtain ⟨w,mw,nw⟩ := mem_closure_iff.mp hy.1 _ isOpen_interior k
        exact nw (subset_closure (interior_subset mw))
      exact mc.2.ne ((e y hy.2).symm.trans (D.boundary i bdy))
    exact fun n => h (mem_image_of_mem _ mx) (subset_closure n)
end Cuts

/-- Remaining compact problem. The two end cuts can be taken on arbitrary
regular levels in the indicated windows. -/
def CompactRepair : Prop :=
  ∀ {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ} {C : BandChart U d v}
    (A : BandMap f C u), IsOpen U → IsEmbedding f → Continuous d → 0 < u →
    (∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
    Tilt.MorseOn A.level (range (Subtype.val ∘ f)) →
    Tilt.Distinct A.level (range (Subtype.val ∘ f)) →
    ∀ (D : Cuts A) (i : ℤ), ∃ g, D.Repair i g

theorem reduce_to_compact (repair : CompactRepair) : strip_cancelSpec := by
  intro l r a b _ _ U B f hf p c v w u hw hwu huv axes d reg C _ _ _ _
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hp : Continuous p := by
    rcases axes with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact continuous_fst
    · exact continuous_snd
  have hd : Continuous d := ((hp.comp continuous_subtype_val).sub continuous_const).abs
  obtain ⟨A,close,fix⟩ := smooth_band_approximation hU hf hd C hwu huv reg
    (lt_min one_pos (sub_pos.mpr hwu)) (min_le_right _ _)
  have near₀ (x : Core d u) : dist (H A x) (C.height x) < 1 := by
    exact (lt_of_le_of_lt (le_max_right _ _) (close x.val)).trans_le (min_le_left _ _)
  obtain ⟨s,ws,su⟩ := exists_between hwu
  let j := Subtype.val ∘ f
  have hj := BandMap.range_open hU hf
  have smooth : ContDiffOn ℝ ∞ A.level (range j) := A.smooth.snd
  obtain ⟨g,dg,eq,der,bnd,mor,dis⟩ := Tilt.relative_morse
    (middle_open (u := s) hU hf hd) (smooth.mono (image_subset_range _ _)) smooth
  have off (x : U) (hx : s ≤ d x) : j x ∈ (middleImage f d s)ᶜ := by
    rw [mem_compl_iff,middleImage,hj.injective.mem_set_image]
    exact not_lt.mpr hx
  obtain ⟨M,hM⟩ := A.replace_level hf g dg bnd (by
    intro x hx
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (su.trans_eq hx.symm))]
      with y hy
    exact eq (off y (le_of_lt hy)))
  have lev : M.level = g := by funext y; unfold BandMap.level; rw [hM]
  have near (x : Core d u) : dist (H M x) (C.height x) < 4 := by
    apply (dist_triangle _ (H A x) _).trans_lt
    have h : dist (H M x) (H A x) < 3 := by
      unfold H
      rw [lev]
      exact bnd _
    linarith [near₀ x]
  have inner (y) (m : y ∈ range j) (crit : fderiv ℝ g y = 0) : y ∈ middleImage f d s := by
    obtain ⟨x,rfl⟩ := m
    rcases lt_or_ge (d x) s with l|r
    · exact ⟨x,l,rfl⟩
    have out := ws.trans_le r
    have z := der (j x) (off x r) ((smooth.contDiffAt
      (hj.isOpen_range.mem_nhds (mem_range_self x))).differentiableAt (by simp))
    apply False.elim
    apply A.regular_at_fixed hU hf x (reg x out.le) _ (z.symm.trans crit)
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds out)] with y hy
    exact fix y (le_of_lt hy)
  have morse : Tilt.MorseOn M.level (range j) := by
    rw [lev]
    exact fun y m z => mor y (inner y m z) z
  have distinct : Tilt.Distinct M.level (range j) := by
    rw [lev]
    exact fun y m z x n w => dis y (inner y m z) z x (inner x n w) w
  choose t ht good using fun i : ℤ => M.cut hU hf
    (show 12 * (i : ℝ) < 12 * (i : ℝ) + 1 by linarith)
  let edge (s : ℝ) := (strip C huv) (⟨u,neg_le_self (hw.trans hwu).le,le_rfl⟩,s)
  have e (s : ℝ) : C.height (edge s) = s :=
    congrArg Prod.snd ((strip C huv).symm_apply_apply (⟨u,neg_le_self (hw.trans hwu).le,le_rfl⟩,s))
  let D : Cuts M := ⟨t,ht,good,fun i => edge (t i - 5),fun i => edge (t i + 5),
    fun i => ⟨e _,e _⟩,near,huv⟩
  exact D.glue hU hf hd (repair M hU hf hd (hw.trans hwu)
    (fun x hx => reg x (hwu.le.trans hx.ge)) morse distinct D)

namespace Pair
open Real

/-- Longitudinal data for cancellation. Only points where the old profile
fails to increase need the new profile to lie below the old one. -/
structure Lowering (h k : ℝ → ℝ) : Prop where
  old : ContDiff ℝ ∞ h
  new : ContDiff ℝ ∞ k
  fixed : ∀ t, t ≤ 0 ∨ 3 ≤ t → k t = h t
  inc : ∀ t ∈ Icc (0 : ℝ) 3, 0 < deriv k t
  lower : ∀ t ∈ Icc (0 : ℝ) 3, deriv h t ≤ 0 → k t ≤ h t

def gate (r z : ℝ) := smoothTransition (1 - z^2 / r^2)

def change (h k : ℝ → ℝ) (r : ℝ) (p : Plane) :=
  model h p + gate r p.2 * (k p.1 - h p.1)

def box (r : ℝ) := Icc (0 : ℝ) 3 ×ˢ Icc (-r) r

variable {h k : ℝ → ℝ} {r : ℝ}

lemma gate_smooth (r : ℝ) : ContDiff ℝ ∞ (gate r) :=
  smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_id.pow 2).div_const _))

lemma gate_sign (r z : ℝ) : deriv (gate r) z * z ≤ 0 := by
  have d := (smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have hz := ((((hasDerivAt_id' z).pow 2).div_const (r^2)).const_sub 1)
  have e : deriv (gate r) z =
      deriv smoothTransition (1 - z^2 / r^2) * (-(2 * z / r^2)) := by
    unfold gate
    simpa [Function.comp_def,Pi.pow_def] using
      ((d (1 - z^2 / r^2)).hasDerivAt.comp z hz).deriv
  rw [e,show ∀ a : ℝ, a * (-(2 * z / r^2)) * z = -(a * 2 * z^2 / r^2) by intro a; ring]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg
    (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)) (sq_nonneg _)) (sq_nonneg _))

lemma change_smooth (L : Lowering h k) (r : ℝ) : ContDiff ℝ ∞ (change h k r) :=
  ((L.old.comp contDiff_fst).add (contDiff_snd.pow 2)).add
    (((gate_smooth r).comp contDiff_snd).mul ((L.new.comp contDiff_fst).sub
      (L.old.comp contDiff_fst)))

lemma change_out (L : Lowering h k) (hr : 0 < r) {p : Plane} (m : p ∉ box r) :
    change h k r p = model h p := by
  unfold change
  by_cases a : p.1 ∈ Icc (0 : ℝ) 3
  · have n : ¬ |p.2| ≤ r := fun b => m ⟨a,abs_le.mp b⟩
    have e : gate r p.2 = 0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr
      ((one_le_div (sq_pos_of_pos hr)).mpr (by nlinarith [lt_of_not_ge n,sq_abs p.2])))
    rw [e,zero_mul,add_zero]
  · have eq := L.fixed p.1 (by simp only [mem_Icc] at a; grind)
    rw [eq,sub_self,mul_zero,add_zero]

lemma partial_nonzero {g : Plane → ℝ} (dg : Differentiable ℝ g)
    {a v : Plane} {l : ℝ → Plane} {b t : ℝ}
    (hl : HasDerivAt l v t) (e : l t = a) (d : HasDerivAt (g ∘ l) b t)
    (n : b ≠ 0) : fderiv ℝ g a ≠ 0 := by
  subst a
  intro z
  have m := d.unique ((dg (l t)).hasFDerivAt.comp_hasDerivAt t hl)
  rw [z] at m
  exact n m

lemma change_rank (L : Lowering h k) {p : Plane} (m : p ∈ box r) :
    fderiv ℝ (change h k r) p ≠ 0 := by
  obtain ⟨t,z⟩ := p
  have dg := (change_smooth L r).differentiable (by simp)
  have mt : t ∈ Icc (0 : ℝ) 3 := m.1
  have dh := (L.old.differentiable (by simp) t).hasDerivAt
  have dk := (L.new.differentiable (by simp) t).hasDerivAt
  have pos := L.inc t mt
  have main (n : 0 < deriv h t + gate r z * (deriv k t - deriv h t)) :
      fderiv ℝ (change h k r) (t,z) ≠ 0 := by
    apply partial_nonzero dg (l := fun y => (y,z))
      (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t z)) rfl _ n.ne'
    exact (dh.add_const (z^2)).add ((dk.sub dh).const_mul (gate r z))
  by_cases zero : z = 0
  · apply main
    simp [zero,gate,smoothTransition.one,pos]
  rcases lt_or_ge 0 (deriv h t) with a|a
  · apply main
    have b : 0 ≤ gate r z := smoothTransition.nonneg _
    have c : gate r z ≤ 1 := smoothTransition.le_one _
    rcases le_total (deriv h t) (deriv k t) with l|l
    · exact add_pos_of_pos_of_nonneg a (mul_nonneg b (sub_nonneg.mpr l))
    · nlinarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr l)]
  have dz := ((gate_smooth r).differentiable (by simp) z).hasDerivAt
  have diff : HasDerivAt (fun y : ℝ => change h k r (t,y))
      (2*z + deriv (gate r) z * (k t - h t)) z := by
    have ds : HasDerivAt (fun y : ℝ => y^2) (2*z) z := by
      simp_rw [sq]
      have e := (hasDerivAt_id' z).mul (hasDerivAt_id' z)
      simp only [one_mul,mul_one,← two_mul] at e
      exact e
    exact (ds.const_add (h t)).add (dz.mul_const (k t - h t))
  apply partial_nonzero dg (l := fun y => (t,y))
    (HasDerivAt.prodMk (hasDerivAt_const z t) (hasDerivAt_id' z)) rfl diff
  intro e
  have b := mul_nonneg_of_nonpos_of_nonpos (gate_sign r z) (sub_nonpos.mpr (L.lower t mt a))
  nlinarith [congrArg (fun w : ℝ => w*z) e, sq_pos_of_ne_zero zero]

lemma mix_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : c ≤ 1) :
    0 < a + c * (b - a) := by
  rcases le_total a b with l|l
  · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hc (sub_nonneg.mpr l))
  · nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr l)]

lemma flat {t : ℝ} (ht : 1 ≤ t) : deriv smoothTransition t = 0 := by
  apply IsLocalMax.deriv_eq_zero
  exact Eventually.of_forall fun y => (smoothTransition.le_one y).trans_eq
    (smoothTransition.one_of_one_le ht).symm

lemma Profile.lowering (P : Profile h) : ∃ k, Lowering h k := by
  obtain ⟨a,b,lt,lo,hi⟩ := P.gap
  let q := fun t : ℝ => a + ((b-a)/4) * t
  let w := fun t : ℝ => smoothTransition t * smoothTransition (3-t)
  let k := fun t => h t + w t * (q t - h t)
  have qw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 3) : a ≤ q t ∧ q t ≤ b := by
    unfold q
    constructor <;> nlinarith [ht.1,ht.2]
  have dq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  have dw : ContDiff ℝ ∞ w := smoothTransition.contDiff.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  refine ⟨k,P.smooth,P.smooth.add (dw.mul (dq.sub P.smooth)),?_,?_,?_⟩
  · intro t ht
    obtain e|e := ht
    · simp [k,w,smoothTransition.zero_of_nonpos e]
    · simp [k,w,smoothTransition.zero_of_nonpos (show 3-t ≤ 0 by linarith)]
  · intro t ht
    have d := (smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    have dwt : HasDerivAt w
        (deriv smoothTransition t * smoothTransition (3-t) +
         smoothTransition t * (deriv smoothTransition (3-t) * (-1))) t :=
      (d t).hasDerivAt.mul ((d (3-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub 3))
    have dht := (P.smooth.differentiable (by simp) t).hasDerivAt
    have dqt : HasDerivAt q ((b-a)/4) t := by
      simpa [q] using (((hasDerivAt_id' t).const_mul ((b-a)/4)).const_add a)
    have e := (dht.add (dwt.mul (dqt.sub dht))).deriv
    change 0 < deriv (h + w * (q - h)) t
    rw [e, Pi.sub_apply]
    have m : 0 < (b-a)/4 := by linarith
    have l : 0 ≤ w t := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    have r : w t ≤ 1 := le_trans (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _))
      (smoothTransition.le_one _)
    rcases le_or_gt t 1 with u|u
    · rw [flat (show 1 ≤ 3-t by linarith),smoothTransition.one_of_one_le
        (show 1 ≤ 3-t by linarith)]
      have c := mix_pos (P.ends t ht (.inl u)) m l r
      have n := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := t))
        (sub_nonneg.mpr ((lo t ⟨ht.1,u⟩).trans (qw t ht).1))
      linarith
    rw [flat u.le,smoothTransition.one_of_one_le u.le]
    rcases le_or_gt 2 t with v|v
    · have c := mix_pos (P.ends t ht (.inr v)) m l r
      have n := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := 3-t))
        (sub_nonneg.mpr ((qw t ht).2.trans (hi t ht (.inl v))))
      linarith
    · have v' : 1 ≤ 3-t := by linarith
      simp [w,flat v',smoothTransition.one_of_one_le v',smoothTransition.one_of_one_le u.le,m]
  · intro t ht n
    have l : 0 ≤ w t := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos l
      (sub_nonpos.mpr ((qw t ht).2.trans (hi t ht (.inr n)))))

/-- Coordinates around a cancelling arc. The sign accommodates cancellation
against a maximum by reversing the height. -/
structure Tube (g : Plane → ℝ) where
  e : OpenPartialHomeomorph Plane Plane
  h : ℝ → ℝ
  r : ℝ
  σ : ℝ
  nonzero : σ ≠ 0
  width : 0 < r
  profile : Profile h
  covers : box r ⊆ e.source
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  formula : ∀ p ∈ e.source, g (e p) = σ * model h p

namespace Tube
variable {g : Plane → ℝ} (T : Tube g)

def region := T.e '' box T.r

lemma compact : IsCompact T.region :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (T.e.continuousOn.mono T.covers)

def patch (k : ℝ → ℝ) (y : Plane) :=
  if y ∈ T.region then T.σ * change T.h k T.r (T.e.symm y) else g y

lemma outside (k : ℝ → ℝ) {y : Plane} (m : y ∉ T.region) :
    T.patch k =ᶠ[𝓝 y] g := by
  filter_upwards [T.compact.isClosed.isOpen_compl.eventually_mem m] with z hz
  exact ite_eq_right hz

lemma in_chart (L : Lowering T.h k) {p : Plane} (m : p ∈ T.e.source) :
    T.patch k (T.e p) = T.σ * change T.h k T.r p := by
  by_cases n : T.e p ∈ T.region
  · rw [patch,ite_eq_left n,T.e.left_inv m]
  · rw [patch,ite_eq_right n,T.formula p m,change_out L T.width (fun a => n ⟨p,a,rfl⟩)]

lemma smooth_patch (L : Lowering T.h k) {y : Plane} (m : y ∈ T.region) :
    ContDiffAt ℝ ∞ (T.patch k) y := by
  have t : y ∈ T.e.target := by
    obtain ⟨p,hp,rfl⟩ := m
    exact T.e.map_source (T.covers hp)
  have c : ContDiffAt ℝ ∞ (fun z => T.σ * change T.h k T.r (T.e.symm z)) y :=
    contDiffAt_const.mul ((change_smooth L T.r).contDiffAt.comp y
      (T.inverse.contDiffAt (T.e.open_target.mem_nhds t)))
  apply c.congr_of_eventuallyEq
  filter_upwards [T.e.open_target.eventually_mem t] with z hz
  exact (congrArg (T.patch k) (T.e.right_inv hz)).symm.trans
    (T.in_chart L (T.e.map_target hz))

lemma regular_patch (L : Lowering T.h k) {y : Plane} (m : y ∈ T.region) :
    fderiv ℝ (T.patch k) y ≠ 0 := by
  obtain ⟨p,hp,rfl⟩ := m
  intro z
  have a := T.covers hp
  have d := ((T.smooth_patch L (mem_image_of_mem _ hp)).differentiableAt
    (by simp)).hasFDerivAt
  rw [z] at d
  have b := ((T.smooth.contDiffAt (T.e.open_source.mem_nhds a)).differentiableAt
    (by simp)).hasFDerivAt
  have e : change T.h k T.r =ᶠ[𝓝 p] fun x => T.σ⁻¹ * T.patch k (T.e x) := by
    filter_upwards [T.e.open_source.eventually_mem a] with x hx
    rw [T.in_chart L hx,inv_mul_cancel_left₀ T.nonzero]
  have dz := ((d.comp p b).const_smul T.σ⁻¹).congr_of_eventuallyEq e
  exact change_rank L hp (by simpa using dz.fderiv)

end Tube

lemma invertible_of_inj {L : Plane →L[ℝ] Plane} (inj : Function.Injective L) :
    L.IsInvertible := by
  have bij : Function.Bijective L := ⟨inj,
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv,rfl⟩

/-- The inverse function theorem simultaneously along a compact set. -/
lemma compact_chart {F : Plane → Plane} {K : Set Plane} (c : IsCompact K)
    (sm : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y)
    (rank : ∀ x ∈ K, Function.Injective (fderiv ℝ F x))
    (inj : InjOn F K) :
    ∃ e : OpenPartialHomeomorph Plane Plane, (⇑e : Plane → Plane) = F ∧ K ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let V := interior {x | ContDiffAt ℝ ∞ F x ∧ (fderiv ℝ F x).IsInvertible}
  have kv : K ⊆ V := by
    intro x m
    have dh : ContinuousAt (fderiv ℝ F) x :=
      ((sm x m).self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
    exact mem_interior_iff_mem_nhds.mpr ((sm x m).and
      (dh.eventually (invertible_of_inj (rank x m)).eventually_nhds))
  have atV (x) (m : x ∈ V) : ContDiffAt ℝ ∞ F x ∧
      ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt F (L : Plane →L[ℝ] Plane) x := by
    obtain ⟨d,L,e⟩ := interior_subset m
    exact ⟨d,L,by rw [e]; exact (d.differentiableAt (by simp)).hasFDerivAt⟩
  have loc : IsLocalHomeomorphOn F V := by
    intro x m
    obtain ⟨d,L,b⟩ := atV x m
    have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    exact ⟨d.toOpenPartialHomeomorph F b n,d.mem_toOpenPartialHomeomorph_source b n,rfl⟩
  let W := interior {p : Plane × Plane | F p.1 = F p.2 → p.1 = p.2}
  have sub : K ×ˢ K ⊆ W := by
    rintro ⟨x,y⟩ ⟨a,b⟩
    apply mem_interior_iff_mem_nhds.mpr
    rw [nhds_prod_eq]
    by_cases eq : F x = F y
    · obtain rfl := (show x = y from inj a b eq)
      obtain ⟨e,m,rfl⟩ := loc x (kv a)
      have o := e.open_source.mem_nhds m
      exact mem_of_superset (prod_mem_prod o o) fun _ h => e.injOn h.1 h.2
    · have u : ContinuousAt (fun p : Plane × Plane => F p.1) (x,y) :=
        (loc.continuousAt (kv a)).comp continuousAt_fst
      have v : ContinuousAt (fun p : Plane × Plane => F p.2) (x,y) :=
        (loc.continuousAt (kv b)).comp continuousAt_snd
      rw [← nhds_prod_eq]
      exact ((u.ne_iff_eventually_ne v).mp eq).mono fun _ h e => (h e).elim
  obtain ⟨U,T,o,q,a,b,h⟩ := generalized_tube_lemma c c isOpen_interior sub
  let S := V ∩ (U ∩ T)
  have op : IsOpen S := isOpen_interior.inter (o.inter q)
  have si : InjOn F S := fun x mx y my => interior_subset (h
    (show (x,y) ∈ U ×ˢ T from ⟨mx.2.1,my.2.2⟩))
  have home := loc.mono (show S ⊆ V from inter_subset_left)
  have om : IsOpenMap (S.domRestrict F) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    change 𝓝 (F x.val) ≤ map (F ∘ Subtype.val) (𝓝 x)
    rw [← map_map,op.isOpenEmbedding_subtypeVal.map_nhds_eq,home.map_nhds_eq x.property]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict si.toPartialEquiv home.continuousOn om op
  refine ⟨e,rfl,fun x m => ⟨kv m,a m,b m⟩,?_,?_⟩
  · intro x m
    exact (atV x (show x ∈ S from m).1).1.contDiffWithinAt
  · intro y m
    obtain ⟨dy,L,hy⟩ := atV _ (show e.symm y ∈ S from e.map_target m).1
    exact (e.contDiffAt_symm (f₀' := L) m hy dy).contDiffWithinAt

def axis : Set Plane := Icc (0 : ℝ) 3 ×ˢ {(0 : ℝ)}

lemma axis_compact : IsCompact axis := isCompact_Icc.prod isCompact_singleton

lemma diag_chart (dh : ContDiff ℝ ∞ h) {K : Set ℝ} (c : IsCompact K)
    (reg : ∀ t ∈ K, deriv h t ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (⇑e : Plane → Plane) = (fun p => (p.1,h p.2)) ∧
      (∀ t ∈ K, (t,t) ∈ e.source) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let F : Plane → Plane := fun p => (p.1,h p.2)
  have s : ContDiff ℝ ∞ F := contDiff_fst.prodMk (dh.comp contDiff_snd)
  let D := (fun t : ℝ => (t,t)) '' K
  have a : IsCompact D := c.image (by fun_prop)
  have inj : InjOn F D := by
    rintro _ ⟨t,_,rfl⟩ _ ⟨r,_,rfl⟩ e
    exact congrArg (fun t : ℝ => (t,t)) (show t = r from congrArg Prod.fst e)
  have rank : ∀ p ∈ D, Function.Injective (fderiv ℝ F p) := by
    rintro _ ⟨t,m,rfl⟩
    have e := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (t,t))).prodMk
      ((dh.differentiable (by simp) t).hasFDerivAt.comp (t,t) (hasFDerivAt_snd (p := (t,t))))).fderiv
    unfold F
    change Function.Injective (fderiv ℝ (fun x : Plane => (x.1,(h ∘ Prod.snd) x)) (t,t))
    rw [e]
    intro x y z
    have b : fderiv ℝ h t x.2 = fderiv ℝ h t y.2 := congrArg Prod.snd z
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at b
    have a := congrArg Prod.fst z
    exact Prod.ext a (mul_right_cancel₀ (reg t m) b)
  obtain ⟨e,he,sub,_,d⟩ := compact_chart a (fun _ _ => Eventually.of_forall
    fun _ => s.contDiffAt) rank inj
  exact ⟨e,he,fun t m => sub ⟨t,m,rfl⟩,d⟩

/-- A branch of the longitudinal coordinate. At turning points the original
tube is already in Morse coordinates. At all other points invert h locally. -/
lemma branch {q : Plane → ℝ} (dh : ContDiff ℝ ∞ h)
    (dq : ∀ p ∈ axis, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ q y)
    (eq : ∀ t ∈ Icc (0 : ℝ) 3, ∀ᶠ s in 𝓝 t, q (s,0) = h s)
    (turn : ∀ t ∈ Icc (0 : ℝ) 3, deriv h t = 0 → q =ᶠ[𝓝 (t,0)] model h) :
    ∃ L : Plane → ℝ, ∀ t ∈ Icc (0 : ℝ) 3,
      (∀ᶠ s in 𝓝 t, L (s,0) = s) ∧
      (∀ᶠ p in 𝓝 ((t,0) : Plane), ContDiffAt ℝ ∞ L p ∧ q p = h (L p) + p.2^2) := by
  let V := {p : Plane | q =ᶠ[𝓝 p] model h}
  have o : IsOpen V := isOpen_setOfPred_eventually_nhds
  let K := Icc (0 : ℝ) 3 ∩ (fun t => (t,(0:ℝ))) ⁻¹' Vᶜ
  have c : IsCompact K := isCompact_Icc.inter_right (o.isClosed_compl.preimage (by fun_prop))
  obtain ⟨e,he,m,de⟩ := diag_chart dh c (fun t ht z => ht.2 (turn t ht.1 z))
  let B := fun p : Plane => (p.1,q p - p.2^2)
  let L := fun p : Plane => if q p = model h p then p.1 else (e.symm (B p)).2
  refine ⟨L,fun t mt => ⟨?_,?_⟩⟩
  · filter_upwards [eq t mt] with s hs
    simp [L,model,hs]
  by_cases n : (t,(0:ℝ)) ∈ V
  · filter_upwards [o.eventually_mem n] with p hp
    have a : q =ᶠ[𝓝 p] model h := hp
    have b : L =ᶠ[𝓝 p] Prod.fst := a.mono fun y hy => ite_eq_left hy
    exact ⟨contDiffAt_fst.congr_of_eventuallyEq b,by rw [b.self_of_nhds]; exact a.self_of_nhds⟩
  have mem := m t ⟨mt,n⟩
  have bt : B (t,0) ∈ e.target := by
    rw [show B (t,0) = e (t,t) by simp [B,he,(eq t mt).self_of_nhds]]
    exact e.map_source mem
  have cb : ∀ᶠ p in 𝓝 ((t,0) : Plane), ContDiffAt ℝ ∞ B p := by
    filter_upwards [dq (t,0) ⟨mt,rfl⟩] with p dp
    exact contDiffAt_fst.prodMk (dp.sub (contDiffAt_snd.pow 2))
  have near : ∀ᶠ p in 𝓝 ((t,0) : Plane), (p.1,p.1) ∈ e.source :=
    (continuous_fst.prodMk continuous_fst).continuousAt.eventually (e.open_source.eventually_mem mem)
  have formula : L =ᶠ[𝓝 ((t,0) : Plane)] fun p => (e.symm (B p)).2 := by
    filter_upwards [near] with p hp
    by_cases a : q p = model h p
    · have b : B p = e (p.1,p.1) := by simp [B,a,model,he]
      simp only [L,ite_eq_left a,b,e.left_inv hp]
    · exact ite_eq_right a
  filter_upwards [cb,eventually_eventually_nhds.mpr formula,
    cb.self_of_nhds.continuousAt.eventually (e.open_target.eventually_mem bt)] with p cp fp mp
  refine ⟨((de.contDiffAt (e.open_target.mem_nhds mp)).comp p cp).snd.congr_of_eventuallyEq fp,?_⟩
  rw [show L p = (e.symm (B p)).2 from fp.self_of_nhds]
  have a := congrArg Prod.snd (e.right_inv mp)
  rw [he] at a
  exact (sub_eq_iff_eq_add.mp (show q p - p.2^2 = h (e.symm (B p)).2 from a.symm))

lemma axis_rank {L : Plane → ℝ} {t : ℝ} (a : ∀ᶠ s in 𝓝 t, L (s,0) = s)
    (d : ContDiffAt ℝ ∞ L (t,0)) :
    Function.Injective (fderiv ℝ (fun p : Plane => (L p,p.2)) (t,0)) := by
  have b := (d.differentiableAt (by simp)).hasFDerivAt
  have e := (b.prodMk hasFDerivAt_snd).fderiv
  rw [e]
  have c : HasDerivAt (fun s => L (s,0)) 1 t :=
    (hasDerivAt_id' t).congr_of_eventuallyEq a
  have j := HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (0:ℝ))
  have w : fderiv ℝ L (t,0) (1,0) = 1 := (b.comp_hasDerivAt t j).unique c
  intro x y hxy
  have e₂ := congrArg Prod.snd hxy
  change x.2 = y.2 at e₂
  have e₁ : fderiv ℝ L (t,0) x = fderiv ℝ L (t,0) y := congrArg Prod.fst hxy
  have n : x - y = (x.1 - y.1) • ((1,0) : Plane) := by ext <;> simp [e₂]
  have z := congrArg (fderiv ℝ L (t,0)) n
  rw [map_sub,e₁,sub_self,map_smul,w,smul_eq_mul,mul_one] at z
  exact Prod.ext (sub_eq_zero.mp z.symm) e₂

lemma thin {s : Set Plane} (o : IsOpen s) (m : axis ⊆ s) :
    ∃ r : ℝ, 0 < r ∧ box r ⊆ s := by
  obtain ⟨U,V,_,op,a,b,sub⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton o m
  obtain ⟨ε,hε,l⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (b (mem_singleton (0 : ℝ))))
  refine ⟨ε/2,by positivity,fun p hp => sub ⟨a hp.1,l ?_⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (abs_le.mpr hp.2).trans_lt (by linarith)

/-- An arbitrary parametrization transverse to an embedded arc. Only the
germs at the turning points are required to be in Morse normal form. -/
structure Ribbon (g : Plane → ℝ) where
  E : Plane → Plane
  h : ℝ → ℝ
  σ : ℝ
  nonzero : σ ≠ 0
  profile : Profile h
  smooth : ∀ p ∈ axis, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ E y
  rank : ∀ p ∈ axis, Function.Injective (fderiv ℝ E p)
  inj : InjOn E axis
  value : ∀ t ∈ Icc (0 : ℝ) 3, ∀ᶠ s in 𝓝 t, g (E (s,0)) = σ * h s
  turn : ∀ t ∈ Icc (0 : ℝ) 3, deriv h t = 0 →
    ∀ᶠ p in 𝓝 ((t,0) : Plane), g (E p) = σ * model h p

lemma Ribbon.rectify {g : Plane → ℝ} (R : Ribbon g) {V : Set Plane}
    (o : IsOpen V) (m : MapsTo R.E axis V) (sm : ContDiffOn ℝ ∞ g V) :
    ∃ T : Tube g, T.region ⊆ V ∧ R.E '' axis ⊆ T.region := by
  let q := fun p => R.σ⁻¹ * g (R.E p)
  have dq (p) (hp : p ∈ axis) : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ q y := by
    have c := R.smooth p hp
    filter_upwards [c,c.self_of_nhds.continuousAt.eventually (o.eventually_mem (m hp))] with y d hy
    exact contDiffAt_const.mul ((sm.contDiffAt (o.mem_nhds hy)).comp y d)
  have eq (t) (mt : t ∈ Icc (0 : ℝ) 3) : ∀ᶠ s in 𝓝 t, q (s,0) = R.h s := by
    filter_upwards [R.value t mt] with s hs
    unfold q
    rw [hs,inv_mul_cancel_left₀ R.nonzero]
  have turn (t) (mt : t ∈ Icc (0 : ℝ) 3) (n : deriv R.h t = 0) :
      q =ᶠ[𝓝 (t,0)] model R.h := by
    filter_upwards [R.turn t mt n] with p hp
    unfold q
    rw [hp,inv_mul_cancel_left₀ R.nonzero]
  obtain ⟨L,hL⟩ := branch R.profile.smooth dq eq turn
  let F := fun p : Plane => (L p,p.2)
  have fix (p) (hp : p ∈ axis) : F p = p := by
    obtain ⟨t,z⟩ := p
    obtain ⟨a,b⟩ := hp
    change z = 0 at b
    subst z
    exact Prod.ext (hL t a).1.self_of_nhds rfl
  have dF (p) (hp : p ∈ axis) : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F y := by
    obtain ⟨t,z⟩ := p
    obtain ⟨a,b⟩ := hp
    change z = 0 at b
    subst z
    filter_upwards [(hL t a).2] with y hy
    exact hy.1.prodMk contDiffAt_snd
  have rank (p) (hp : p ∈ axis) : Function.Injective (fderiv ℝ F p) := by
    obtain ⟨t,z⟩ := p
    obtain ⟨a,b⟩ := hp
    change z = 0 at b
    subst z
    exact axis_rank (hL t a).1 (hL t a).2.self_of_nhds.1
  obtain ⟨e,he,se,de,ie⟩ := compact_chart axis_compact R.smooth R.rank R.inj
  obtain ⟨f,hf,sf,df,if'⟩ := compact_chart axis_compact dF rank
    (fun p hp r hr h => (fix p hp).symm.trans (h.trans (fix r hr)))
  let W := interior {p | q p = model R.h (F p)}
  have w : axis ⊆ W := by
    rintro ⟨t,z⟩ ⟨a,b⟩
    change z = 0 at b
    subst z
    exact mem_interior_iff_mem_nhds.mpr ((hL t a).2.mono fun _ h => h.2)
  let B := f.symm.trans (e.restrOpen W isOpen_interior)
  have onAxis (p) (hp : p ∈ axis) : p ∈ f.target ∧ f.symm p = p := by
    have a : f p = p := by rw [hf]; exact fix p hp
    exact ⟨a ▸ f.map_source (sf hp),by simpa only [a] using f.left_inv (sf hp)⟩
  have baxis : axis ⊆ B.source := by
    intro p hp
    obtain ⟨a,b⟩ := onAxis p hp
    exact ⟨a,show f.symm p ∈ e.source ∩ W by rw [b]; exact ⟨se hp,w hp⟩⟩
  have same (p) (hp : p ∈ axis) : B p = R.E p := by
    change e (f.symm p) = R.E p
    rw [(onAxis p hp).2,he]
  have ds : ContDiffOn ℝ ∞ B B.source := by
    intro p hp
    exact ((de.contDiffAt (e.open_source.mem_nhds hp.2.1)).comp p
      (if'.contDiffAt (f.open_target.mem_nhds hp.1))).contDiffWithinAt
  have di : ContDiffOn ℝ ∞ B.symm B.target := by
    intro p hp
    exact ((df.contDiffAt (f.open_source.mem_nhds hp.2)).comp p
      (ie.contDiffAt (e.open_target.mem_nhds hp.1.1))).contDiffWithinAt
  have formula (p) (hp : p ∈ B.source) : g (B p) = R.σ * model R.h p := by
    have e1 : q (f.symm p) = model R.h (F (f.symm p)) := interior_subset (s := {z | q z = model R.h (F z)}) (a := f.symm p) hp.2.2
    rw [← hf,f.right_inv hp.1] at e1
    change g (e (f.symm p)) = _
    rw [he,← e1]
    exact (mul_inv_cancel_left₀ R.nonzero _).symm
  obtain ⟨r,hr,b⟩ := thin (B.continuousOn.isOpen_inter_preimage B.open_source o)
    (fun p hp => ⟨baxis hp,show B p ∈ V by rw [same p hp]; exact m hp⟩)
  refine ⟨⟨B,R.h,r,R.σ,R.nonzero,hr,R.profile,fun _ h => (b h).1,ds,di,formula⟩,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (b hp).2
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨p,⟨hp.1,?_⟩,same p hp⟩
    change p.2 ∈ Icc (-r) r
    rw [show p.2 = 0 from hp.2]
    exact ⟨neg_nonpos.mpr hr.le,hr.le⟩

variable {α : ℝ → Plane} {E F : Plane → Plane} {t : ℝ}

lemma Frame.rank (d : DifferentiableAt ℝ α t) (e : Frame α E t) :
    Function.Injective (fderiv ℝ E (t,0)) := by
  let L := fderiv ℝ E (t,0)
  have b := (e.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨w,dw,pos⟩ := e.normal
  have a : L (1,0) = deriv α t :=
    (b.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (0:ℝ)))).unique
      (d.hasDerivAt.congr_of_eventuallyEq e.axis_eq)
  have c : L (0,1) = w :=
    (b.comp_hasDerivAt 0 (HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) t) (hasDerivAt_id' (0:ℝ)))).unique dw
  suffices ∀ y, L y = 0 → y = 0 by
    intro x y eq
    exact sub_eq_zero.mp (this _ (by rw [map_sub,show L x = L y from eq,sub_self]))
  intro y hy
  have eq : y.1 • deriv α t + y.2 • w = (0 : Plane) := by
    rw [← a,← c,← map_smul,← map_smul,← map_add,
      show y.1 • ((1,0) : Plane) + y.2 • ((0,1) : Plane) = y by ext <;> simp,hy]
  have u := congrArg Prod.fst eq
  have v := congrArg Prod.snd eq
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero] at u v
  apply Prod.ext
  · apply (mul_eq_zero.mp (show y.1 * area (deriv α t) w = 0 from ?_)).resolve_right pos.ne'
    unfold area
    linear_combination w.2 * u - w.1 * v
  · apply (mul_eq_zero.mp (show y.2 * area (deriv α t) w = 0 from ?_)).resolve_right pos.ne'
    unfold area
    linear_combination (deriv α t).1 * v - (deriv α t).2 * u

def straight (α : ℝ → Plane) (p : Plane) :=
  α p.1 + p.2 • (-(deriv α p.1).2,(deriv α p.1).1)

lemma straight_frame (d : ContDiff ℝ ∞ α) (n : deriv α t ≠ 0) : Frame α (straight α) t := by
  have c : ContDiff ℝ ∞ (deriv α) := d.deriv' (n := ∞)
  refine ⟨Eventually.of_forall (by simp [straight]),Eventually.of_forall ?_,
    ⟨(-(deriv α t).2,(deriv α t).1),?_,?_⟩⟩
  · intro y
    unfold straight
    fun_prop
  · have a := ((hasDerivAt_id' (0 : ℝ)).smul_const (-(deriv α t).2,(deriv α t).1)).const_add (α t)
    rw [one_smul] at a
    exact a
  · unfold area
    by_cases z : (deriv α t).1 = 0
    · have o : (deriv α t).2 ≠ 0 := fun h => n (Prod.ext z h)
      nlinarith [sq_pos_of_ne_zero o]
    · nlinarith [sq_pos_of_ne_zero z,sq_nonneg (deriv α t).2]

def interpolate (b : ℝ → ℝ) (E F : Plane → Plane) (p : Plane) :=
  (1 - b p.1) • E p + b p.1 • F p

lemma Frame.mix (e : Frame α E t) (f : Frame α F t)
    {b : ℝ → ℝ} (d : ContDiff ℝ ∞ b) (m : b t ∈ Icc (0 : ℝ) 1) :
    Frame α (interpolate b E F) t := by
  obtain ⟨v,dv,hv⟩ := e.normal
  obtain ⟨w,dw,hw⟩ := f.normal
  constructor
  · filter_upwards [e.axis_eq,f.axis_eq] with s he hf
    simp [interpolate,he,hf,← add_smul]
  · filter_upwards [e.smooth,f.smooth] with p ep fp
    unfold interpolate
    exact ((contDiffAt_const.sub (d.comp contDiff_fst).contDiffAt).smul ep).add
      ((d.comp contDiff_fst).contDiffAt.smul fp)
  · refine ⟨_,(dv.const_smul (1-b t)).add (dw.const_smul (b t)),?_⟩
    convert mix_pos hv hw m.1 m.2 using 1
    simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring

lemma Frame.replace (e : Frame α E t) (eq : F =ᶠ[𝓝 ((t,0) : Plane)] E) : Frame α F t := by
  obtain ⟨v,dv,pos⟩ := e.normal
  constructor
  · filter_upwards [e.axis_eq,(continuous_id.prodMk (continuous_const (y := (0:ℝ)))).continuousAt
      (x := t) |>.eventually eq] with s a b
    exact b.trans a
  · filter_upwards [e.smooth,eventually_eventually_nhds.mpr eq] with y d a
    exact d.congr_of_eventuallyEq a
  · exact ⟨_,dv.congr_of_eventuallyEq (eq.comp_tendsto
      (show ContinuousAt (fun z : ℝ => (t,z)) 0 by fun_prop)),pos⟩

lemma interp_out {b : ℝ → ℝ} (h : b =ᶠ[𝓝 t] 0) :
    interpolate b E F =ᶠ[𝓝 ((t,0) : Plane)] E := by
  filter_upwards [h.comp_tendsto (continuous_fst.continuousAt (x := ((t,0) : Plane)))] with p hp
  simp [interpolate,show b p.1 = 0 from hp]

lemma interp_in {b : ℝ → ℝ} (h : b =ᶠ[𝓝 t] 1) :
    interpolate b E F =ᶠ[𝓝 ((t,0) : Plane)] F := by
  filter_upwards [h.comp_tendsto (continuous_fst.continuousAt (x := ((t,0) : Plane)))] with p hp
  simp [interpolate,show b p.1 = 1 from hp]

namespace Curve
variable {g : Plane → ℝ} (C : Curve g)

lemma extend (S : Set ℝ) (fin : S.Finite)
    (sub : S ⊆ {t ∈ Icc (0 : ℝ) 3 | deriv C.h t = 0}) :
    ∃ E : Plane → Plane, (∀ t ∈ Icc (0 : ℝ) 3, Frame C.α E t) ∧
      ∀ t ∈ S, ∀ᶠ p in 𝓝 ((t,0) : Plane), g (E p) = C.σ * model C.h p := by
  induction S,fin using Set.Finite.induction_on with
  | empty => exact ⟨straight C.α,fun t m => straight_frame C.smooth (C.regular t m),
      fun _ m => m.elim⟩
  | @insert t S ht fin ih =>
    obtain ⟨E,a,e⟩ := ih ((subset_insert _ _).trans sub)
    have m := sub (mem_insert t S)
    obtain ⟨F,b,f⟩ := C.chart t m.1 m.2
    obtain ⟨r,pos,hr⟩ := Metric.mem_nhds_iff.mp (b.and (fin.isClosed.isOpen_compl.eventually_mem ht))
    let w : ContDiffBump t := ⟨r/4,r/2,by linarith,by linarith⟩
    have out (s : ℝ) (hs : s ∉ Metric.ball t r) : ⇑w =ᶠ[𝓝 s] 0 := by
      have d : w.rOut < dist s t := by
        change r/2 < dist s t
        exact (half_lt_self pos).trans_le (not_lt.mp hs)
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds d)] with y hy
      exact w.zero_of_le_dist (le_of_lt hy)
    refine ⟨interpolate w E F,?_,?_⟩
    · intro s ms
      by_cases h : s ∈ Metric.ball t r
      · exact (a s ms).mix (hr h).1 w.contDiff ⟨w.nonneg,w.le_one⟩
      · exact (a s ms).replace (interp_out (out _ h))
    · intro s ms
      rcases ms with rfl|ms
      · filter_upwards [interp_in (E := E) (F := F) w.eventuallyEq_one,f] with p hp fp
        rw [hp,fp]
      have h : s ∉ Metric.ball t r := fun n => (hr n).2 ms
      filter_upwards [interp_out (E := E) (F := F) (out s h),e s ms] with p hp ep
      rw [hp,ep]

lemma ribbon : ∃ R : Ribbon g, R.E '' axis = C.α '' Icc 0 3 := by
  obtain ⟨E,a,b⟩ := C.extend _ C.finite subset_rfl
  have e (p) (m : p ∈ axis) : E p = C.α p.1 := by
    rw [← (a p.1 m.1).axis_eq.self_of_nhds]
    exact congrArg E (Prod.ext rfl m.2)
  refine ⟨⟨E,C.h,C.σ,C.nonzero,C.profile,?_,?_,?_,?_,fun t mt z => b t ⟨mt,z⟩⟩,?_⟩
  · rintro ⟨t,z⟩ ⟨mt,hz⟩
    change z = 0 at hz
    subst z
    exact (a t mt).smooth
  · rintro ⟨t,z⟩ ⟨mt,hz⟩
    change z = 0 at hz
    subst z
    exact (a t mt).rank (C.smooth.differentiable (by simp) t)
  · intro p mp q mq eq
    exact Prod.ext (C.simple mp.1 mq.1 ((e p mp).symm.trans (eq.trans (e q mq))))
      ((show p.2 = 0 from mp.2).trans (show q.2 = 0 from mq.2).symm)
  · intro t mt
    filter_upwards [(a t mt).axis_eq,C.value t mt] with s h l
    rw [h,l]
  · change E '' axis = _
    ext y
    constructor
    · rintro ⟨p,m,rfl⟩
      exact ⟨_,m.1,(e p m).symm⟩
    · rintro ⟨t,m,rfl⟩
      exact ⟨(t,0),⟨m,rfl⟩,(a t m).axis_eq.self_of_nhds⟩
end Curve
end Pair

namespace Cuts
variable (D : Cuts A) (i : ℤ)

lemma freePart_open (hd : Continuous d) : IsOpen (D.freePart i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨m,h,n,p⟩
  have a : x ∈ D.upper i := interior_subset (by
    by_contra t
    exact n ⟨m.1,t⟩)
  have b : x ∉ closure (D.upper (i+1)) := fun t => p ⟨t,fun k => m.2 (interior_subset k)⟩
  filter_upwards [(D.op i).eventually_mem a,isClosed_closure.isOpen_compl.eventually_mem b,
    (hd.comp continuous_subtype_val).continuousAt.eventually (gt_mem_nhds h)] with y hy by' ly
  exact ⟨⟨subset_closure hy,fun r => by' (subset_closure r)⟩,ly,
    fun t => t.2 ((D.op i).interior_eq.symm ▸ hy : y ∈ interior (D.upper i)),fun t => by' t.1⟩

lemma edits_open (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) :
    IsOpen (D.edits i) := by
  have a := coord_open hU hd (D.freePart_open i hd) (fun _ m => m.2.1)
  have b : IsEmbedding ((D.freePart i).domRestrict (point f)) :=
    (IsEmbedding.subtypeVal.comp (hf.comp IsEmbedding.subtypeVal)).comp IsEmbedding.subtypeVal
  have e := (planar_open a b.continuous b.injective).isOpen_range
  rwa [Set.range_domRestrict] at e

open Transport JointTopology.CollarComparison

lemma cut_collar (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) (pos : 0 < u)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (x : Core d u) (m : x ∈ frontier (D.upper i)) :
    ∀ᶠ y in 𝓝 x, (H A y < D.t i → y ∉ closure (D.upper i)) ∧
      (H A y = D.t i → y ∈ frontier (D.upper i)) ∧
      (D.t i < H A y → y ∈ D.upper i) := by
  letI := D.localConn
  let s : Icc (-u) u := ⟨u,neg_le_self pos.le,le_rfl⟩
  have hs : |s.val| = u := abs_of_pos pos
  obtain ⟨a,b,⟨l,r⟩,⟨P⟩⟩ := D.passage hU hf hd reg i
  let W := H A ⁻¹' Ioo a b
  let z := D.side s (D.t i)
  let N := connectedComponentIn W z
  have c : IsPreconnected N := isPreconnected_connectedComponentIn
  have o : IsOpen N := (isOpen_Ioo.preimage
    (show Continuous (H A) from A.proper.continuous)).connectedComponentIn
  have mx : x ∈ N := by
    apply (D.connected_pieces pos i).1.subset_connectedComponentIn
      ((D.side_cut hs i _).mpr rfl) _ m
    intro p hp
    change H A p ∈ Ioo a b
    rw [show H A p = _ from D.boundary i hp]
    exact ⟨l,r⟩
  have sides : D.side s '' Ioo a b ⊆ N := by
    apply (isPreconnected_Ioo.image _ (D.side_cont s).continuousOn).subset_connectedComponentIn
      (show z ∈ D.side s '' Ioo a b from ⟨_,⟨l,r⟩,rfl⟩)
    rintro _ ⟨t,mt,rfl⟩
    change H A _ ∈ Ioo a b
    rwa [D.side_level hs]
  let j := point (d := d) (u := u) f
  have hj : IsEmbedding j := (BandMap.range_open hU hf).isEmbedding.comp IsEmbedding.subtypeVal
  have slab (p) (hp : p ∈ N) : j p ∈ full A.level (BandMap.imageCore f d u) a b :=
    ⟨⟨p.val,p.property,rfl⟩,Ioo_subset_Icc_self (connectedComponentIn_subset W z hp)⟩
  letI : Nonempty (Core d u) := ⟨x⟩
  filter_upwards [o.eventually_mem mx] with y my
  let t := H A y
  have mt : t ∈ Ioo a b := connectedComponentIn_subset W z my
  have ct := Ioo_subset_Icc_self mt
  let F := fun p => Function.invFun j (P.project t (j p))
  have rep (p) (hp : p ∈ N) : j (F p) = P.project t (j p) := by
    obtain ⟨q,hq,eq⟩ := (P.lands ct (slab p hp)).1
    exact Function.invFun_eq ⟨⟨q,hq⟩,eq⟩
  have fixed (p) (hp : p ∈ N) (eq : H A p = t) : p ∈ F '' N := by
    refine ⟨p,hp,hj.injective ?_⟩
    change A.level (j p) = t at eq
    rw [rep p hp,Passage.project,eq,sub_self]
    exact (P.zero _ (slab p hp)).self_of_nhds
  have pc : IsPreconnected (F '' N) := by
    apply c.image
    apply hj.continuousOn_iff.mpr
    have smooth (p) : Nice A.level (j p) :=
      ⟨_,(BandMap.range_open hU hf).isOpen_range,mem_range_self p.val,A.smooth.snd⟩
    have cp : ContinuousOn (P.project t ∘ j) N := fun p hp =>
      ((P.germs ct (slab p hp) (smooth p)).1.diff.continuousAt.comp
        hj.continuous.continuousAt).continuousWithinAt
    exact cp.congr rep
  have side := fixed _ (sides (mem_image_of_mem _ mt)) (D.side_level hs t)
  have mem := fixed y my rfl
  have height (p) (hp : p ∈ F '' N) : H A p = t := by
    obtain ⟨q,hq,rfl⟩ := hp
    change A.level (j (F q)) = t
    rw [rep q hq]
    exact (P.lands ct (slab q hq)).2
  refine ⟨?_,?_,?_⟩
  · intro lt
    have sub : F '' N ⊆ (closure (D.upper i))ᶜ := by
      apply pc.subset_of_closure_inter_subset isClosed_closure.isOpen_compl
        ⟨_,side,D.side_low hs i lt⟩
      intro p hp
      by_contra n
      have bdy : p ∈ frontier (D.upper i) := by
        refine ⟨not_not.mp n,fun k => ?_⟩
        obtain ⟨w,mw,nw⟩ := mem_closure_iff.mp hp.1 _ isOpen_interior k
        exact nw (subset_closure (interior_subset mw))
      exact lt.ne ((height p hp.2).symm.trans (D.boundary i bdy))
    exact sub mem
  · intro eq
    rw [D.seam hU hf hd pos reg hs i]
    change t = D.t i at eq
    apply pc.subset_connectedComponentIn _ _ mem
    · rw [← eq]
      exact side
    · exact fun p hp => (height p hp).trans eq
  · intro lt
    refine pc.subset_of_closure_inter_subset (D.op i)
      ⟨_,side,D.side_high hs i lt⟩ ?_ mem
    intro p hp
    by_contra n
    have bdy : p ∈ frontier (D.upper i) := ⟨hp.1,fun k => n (interior_subset k)⟩
    exact lt.ne ((show H A p = D.t i from D.boundary i bdy).symm.trans (height p hp.2))

def bad := {x ∈ D.freePart i | H A x ∉ Ioo (D.t i) (D.t (i+1))}

lemma bad_compact (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) (pos : 0 < u)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) :
    IsCompact (D.bad i) := by
  apply (D.compact i).of_isClosed_subset _ (fun _ m => m.1.1)
  apply isClosed_of_closure_subset
  intro x hx
  have mx := closure_minimal (show D.bad i ⊆ D.block i from fun _ m => m.1.1) (D.closed i) hx
  have n := closure_minimal (show D.bad i ⊆ H A ⁻¹' (Ioo (D.t i) (D.t (i+1)))ᶜ from
    fun _ m => m.2) (isOpen_Ioo.isClosed_compl.preimage A.proper.continuous) hx
  have ord : D.t i < D.t (i+1) := by
    have h := (D.bounds (i+1)).1
    push_cast at h
    linarith [(D.bounds i).2]
  have ch : Continuous (H A) := A.proper.continuous
  have low : x ∉ frontier (D.upper i) := by
    intro m
    have h : H A x < D.t (i+1) := lt_of_eq_of_lt (D.boundary i m) ord
    obtain ⟨y,⟨p,q⟩,b⟩ := (mem_closure_iff_nhds.mp hx) _
      (inter_mem (D.cut_collar i hU hf hd pos reg x m)
        (ch.continuousAt.eventually (gt_mem_nhds h)))
    change H A y < D.t (i+1) at q
    have r := le_of_not_gt fun a => p.1 a b.1.1.1
    exact b.2 ⟨lt_of_le_of_ne r (fun e => b.1.2.2.1 (p.2.1 e.symm)),q⟩
  have high : x ∉ frontier (D.upper (i+1)) := by
    intro m
    have h : D.t i < H A x := lt_of_lt_of_eq ord (show H A x = _ from D.boundary _ m).symm
    obtain ⟨y,⟨p,q⟩,b⟩ := (mem_closure_iff_nhds.mp hx) _
      (inter_mem (D.cut_collar (i+1) hU hf hd pos reg x m)
        (ch.continuousAt.eventually (lt_mem_nhds h)))
    change D.t i < H A y at q
    have r := le_of_not_gt fun a => b.1.1.2 (p.2.2 a)
    exact b.2 ⟨q,lt_of_le_of_ne r (fun e => b.1.2.2.2 (p.2.1 e))⟩
  refine ⟨⟨mx,lt_of_le_of_ne x.property ?_,low,high⟩,n⟩
  intro edge
  let z := (strip C D.uv).symm x
  have hs : |z.1.val| = u := (C.width x.val).trans edge
  have e : D.side z.1 z.2 = x := (strip C D.uv).apply_symm_apply x
  have b := (D.side_block hs i z.2).mp (e.symm ▸ mx)
  have a := lt_of_le_of_ne b.1 (fun eq => low (e ▸ (D.side_cut hs i _).mpr eq.symm))
  have c := lt_of_le_of_ne b.2 (fun eq => high (e ▸ (D.side_cut hs (i+1) _).mpr eq))
  exact n (show H A x ∈ Ioo _ _ by rw [← e,D.side_level hs]; exact ⟨a,c⟩)
lemma edits_subset : D.edits i ⊆ range (Subtype.val ∘ f) := by
  rintro _ ⟨x,_,rfl⟩
  exact mem_range_self x.val

lemma outside_edits (hf : IsEmbedding f) {x : Core d u} (m : x ∉ D.freePart i) :
    point f x ∉ D.edits i := by
  have h : IsEmbedding (point (d := d) (u := u) f) :=
    IsEmbedding.subtypeVal.comp (hf.comp IsEmbedding.subtypeVal)
  exact fun e => m (h.injective.mem_set_image.mp e)

variable {D i} {base g : Plane → ℝ}

lemma Stage.subset (s : D.Stage i base g) :
    D.remaining i g ⊆ D.remaining i base := by
  rintro x ⟨m,z⟩
  exact ⟨m,((s.survivor _ z).fderiv_eq (𝕜 := ℝ)).symm.trans z⟩

lemma Stage.morse (s : D.Stage i base g)
    (h : Tilt.MorseOn base (range (Subtype.val ∘ f))) :
    Tilt.MorseOn g (range (Subtype.val ∘ f)) := by
  intro y m z
  have e := s.survivor y z
  have e' : fderiv ℝ g =ᶠ[𝓝 y] fderiv ℝ base := e.fderiv
  rw [e'.fderiv_eq]
  exact h y m (e'.self_of_nhds.symm.trans z)

lemma Stage.distinct (s : D.Stage i base g)
    (h : Tilt.Distinct base (point f '' D.block i)) :
    Tilt.Distinct g (point f '' D.block i) := by
  intro x mx cx y my cy eq
  have ex := s.survivor x cx
  have ey := s.survivor y cy
  exact h x mx ((ex.fderiv_eq (𝕜 := ℝ)).symm.trans cx)
    y my ((ey.fderiv_eq (𝕜 := ℝ)).symm.trans cy)
    (ex.self_of_nhds.symm.trans (eq.trans ey.self_of_nhds))

lemma Stage.realize (s : D.Stage i base g) (hf : IsEmbedding f) :
    ∃ M : BandMap f C u, M.level = g ∧ M.horizontal = A.horizontal := by
  let j := point (d := d) (u := u) f
  have cj : Continuous j := continuous_subtype_val.comp (hf.continuous.comp continuous_subtype_val)
  have cg : Continuous (g ∘ j) :=
    s.smooth.continuousOn.comp_continuous cj (fun x => mem_range_self x.val)
  have h : IsProperMap (g ∘ j) := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨cg,fun K hK => ?_⟩
    apply ((D.compact i).union (A.proper.isCompact_preimage hK)).of_isClosed_subset
      (hK.isClosed.preimage cg)
    intro x mx
    by_cases a : x ∈ D.block i
    · exact Or.inl a
    have m := D.outside_edits i hf (x := x) (fun h => a h.1)
    right
    change g (point f x) ∈ K at mx
    rw [(s.exterior _ m).self_of_nhds] at mx
    exact mx
  refine ⟨⟨fun y => (A.horizontal y,g y),A.smooth.fst.prodMk s.smooth,?_,A.inside,h⟩,rfl,rfl⟩
  intro x hx
  have m := D.outside_edits i hf (x := ⟨x,hx.le⟩) (fun h => hx.not_lt h.2.1)
  have e : g =ᶠ[𝓝 (f x).val] A.level := s.exterior _ m
  filter_upwards [A.fixed x hx,
    (continuous_subtype_val.comp hf.continuous).continuousAt.eventually e] with y hy ey
  exact (Prod.ext rfl ey : (A.horizontal (f y).val,g (f y).val) = A.map (f y).val).trans hy

lemma Stage.cancel (s : D.Stage i base g) (T : Pair.Tube g) (inside : T.region ⊆ D.edits i)
    (hit : ∃ x ∈ D.remaining i g, point f x ∈ T.region) :
    ∃ G, D.Stage i base G ∧ D.remaining i G ⊂ D.remaining i g := by
  obtain ⟨k,L⟩ := T.profile.lowering
  have outside (y) (z : fderiv ℝ (T.patch k) y = 0) : T.patch k =ᶠ[𝓝 y] g :=
    T.outside k (fun hy => T.regular_patch L hy z)
  refine ⟨T.patch k,⟨?_,?_,?_⟩,?_,?_⟩
  · intro y m
    by_cases a : y ∈ T.region
    · exact (T.smooth_patch L a).contDiffWithinAt
    exact (s.smooth y m).congr_of_eventuallyEq_of_mem ((T.outside k a).filter_mono nhdsWithin_le_nhds) m
  · intro y m
    exact (T.outside k (fun h => m (inside h))).trans (s.exterior _ m)
  · intro y z
    have e := outside y z
    exact e.trans (s.survivor y ((e.fderiv_eq (𝕜 := ℝ)).symm.trans z))
  · rintro x ⟨m,z⟩
    exact ⟨m,((outside _ z).fderiv_eq (𝕜 := ℝ)).symm.trans z⟩
  · obtain ⟨x,m,hx⟩ := hit
    exact fun sub => T.regular_patch L hx (sub m).2

lemma Stage.finish (s : D.Stage i base g) (hU : IsOpen U) (hf : IsEmbedding f)
    (empty : ¬ (D.remaining i g).Nonempty) : D.Repair i g := by
  refine ⟨fun x _ => s.smooth.contDiffAt ((BandMap.range_open hU hf).isOpen_range.mem_nhds
    (mem_range_self x.val)),fun x m z => empty ⟨x,m,z⟩,?_⟩
  intro x _ e
  apply s.exterior
  apply D.outside_edits i hf
  rintro ⟨_,l,n,o⟩
  exact e.elim l.ne (fun h => h.elim n o)

end Cuts


namespace Cuts
variable (D : Cuts A) (i : ℤ)

lemma Seed.finite {D : Cuts A} {i : ℤ} {b : Plane → ℝ} (B : D.Seed i b)
    (hU : IsOpen U) (hf : IsEmbedding f) : (D.remaining i b).Finite := by
  obtain ⟨M,e,_⟩ := B.start.realize hf
  have h : Tilt.MorseOn M.level (range (Subtype.val ∘ f)) := e.symm ▸ B.morse
  have c := (D.compact i).image M.proper.continuous
  obtain ⟨a,la⟩ := c.bddBelow
  obtain ⟨b',lb⟩ := c.bddAbove
  apply (M.critical_finite hU hf h a b').subset
  rintro x ⟨m,z⟩
  refine ⟨⟨la (mem_image_of_mem _ m),lb (mem_image_of_mem _ m)⟩,?_⟩
  change fderiv ℝ M.level (point f x) = 0
  rwa [e]

lemma critical_free (hU : IsOpen U) (hf : IsEmbedding f)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) :
    D.block i ∩ A.critical ⊆ D.freePart i := by
  rintro x ⟨m,h⟩
  exact ⟨m,A.critical_interior hU hf reg x h,
    fun r => D.cut_regular i x r h,fun r => D.cut_regular (i+1) x r h⟩

open Tilt

set_option maxHeartbeats 800000 in
lemma seed (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) (pos : 0 < u)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    (mor : MorseOn A.level (range (Subtype.val ∘ f))) :
    ∃ b, D.Seed i b := by
  let j := point (d := d) (u := u) f
  let V := range (Subtype.val ∘ f)
  let S := j '' D.block i
  have oV : IsOpen V := (BandMap.range_open hU hf).isOpen_range
  have cj : Continuous j := (BandMap.range_open hU hf).continuous.comp continuous_subtype_val
  have cs : IsCompact S := (D.compact i).image cj
  let K := j '' (D.bad i ∪ (D.block i ∩ A.critical))
  have ck : IsCompact K := ((D.bad_compact i hU hf hd pos reg).union
    (D.finite_critical hU hf mor i).isCompact).image cj
  have sub : K ⊆ D.edits i := image_mono (union_subset (fun _ m => m.1)
    (D.critical_free i hU hf reg))
  obtain ⟨Ω,o,ko,cl⟩ := ck.exists_isOpen_closure_subset
    ((D.edits_open i hU hf hd).mem_nhdsSet.mpr sub)
  have ov : Ω ⊆ V := subset_closure.trans (cl.trans (D.edits_subset i))
  obtain ⟨ρ,dρ,bρ,supp,one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) o ck.isClosed ko
  let a := D.t i
  let b := D.t (i+1)
  have ab : a < b := by
    have e := (D.bounds (i+1)).1
    push_cast at e
    unfold a b
    linarith [(D.bounds i).2]
  let m := (a+b)/2
  let h := fun y => A.level y + ρ y * (m - A.level y)
  have dA : ContDiffOn ℝ ∞ A.level V := A.smooth.snd
  have dh : ContDiffOn ℝ ∞ h V :=
    dA.add (dρ.contDiffOn.mul (contDiffOn_const.sub dA))
  let L := fun z : Param × Plane => m + affine z.1 z.2
  have cL : Continuous L := by unfold L affine; fun_prop
  have ins : ({0} : Set Param) ×ˢ S ⊆ L ⁻¹' Ioo a b := by
    rintro ⟨p,x⟩ ⟨e,_⟩
    change p = 0 at e
    subst p
    change a < m + affine 0 x ∧ m + affine 0 x < b
    rw [show affine 0 x = 0 by simp [affine],add_zero]
    unfold m
    constructor <;> linarith
  obtain ⟨U',W,oU,_,zU,sW,hw⟩ := generalized_tube_lemma isCompact_singleton cs
    (isOpen_Ioo.preimage cL) ins
  have nz (y : Plane) (hy : y ∈ Ω) : ρ y ≠ 0 :=
    show y ∈ Function.support ρ from supp.symm ▸ hy
  obtain ⟨p,mp,mg,dg⟩ := (dense_of_mem_residual
    (generic_tilt o (dh.mono ov) dρ nz)).inter_open_nonempty _ oU
      ⟨0,zU (mem_singleton _)⟩
  let g := perturb h ρ p
  have ext' (y : Plane) (hy : y ∉ D.edits i) : g =ᶠ[𝓝 y] A.level := by
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem
      (show y ∉ closure Ω from fun r => hy (cl r))] with x hx
    have a : ρ x = 0 := Function.notMem_support.mp (by
      rw [supp]
      exact fun r => hx (subset_closure r))
    simp [g,perturb,h,a]
  have der (y) (my : y ∈ V) (out : y ∉ Ω) : fderiv ℝ g y = fderiv ℝ A.level y := by
    have e : ρ y = 0 := Function.notMem_support.mp (by rwa [supp])
    have min : IsLocalMin ρ y := Eventually.of_forall fun z =>
      e.le.trans (bρ (mem_range_self z)).1
    have da := ((dA.contDiffAt (oV.mem_nhds my)).differentiableAt (by simp)).hasFDerivAt
    have dr := (dρ.differentiable (by simp) y).hasFDerivAt
    have dp : HasFDerivAt (affine p) p.2 y := p.2.hasFDerivAt.const_add p.1
    have d := ((da.add (dr.mul (da.const_sub m))).add (dr.mul dp)).fderiv
    simp only [e,min.fderiv_eq_zero,zero_smul,smul_zero,add_zero] at d
    exact d
  have inner (x) (mx : x ∈ S) (z : fderiv ℝ g x = 0) : x ∈ Ω := by
    by_contra n
    obtain ⟨y,my,rfl⟩ := mx
    have crit : y ∈ A.critical := (der _ (mem_range_self y.val) n).symm.trans z
    exact n (ko ⟨y,.inr ⟨my,crit⟩,rfl⟩)
  refine ⟨g,⟨smooth_perturb dh dρ p,ext',fun _ _ => EventuallyEq.rfl⟩,?_,?_,?_⟩
  · intro y my cy
    by_cases n : y ∈ Ω
    · exact mg y n cy
    by_cases t : y ∈ D.edits i
    · exact (n (inner y (image_mono (show D.freePart i ⊆ D.block i from
        fun _ h => h.1) t) cy)).elim
    have e := ext' y t
    have d : fderiv ℝ g =ᶠ[𝓝 y] fderiv ℝ A.level := e.fderiv
    rw [d.fderiv_eq]
    exact mor y my (d.self_of_nhds.symm.trans cy)
  · exact fun x mx cx y my cy => dg x (inner x mx cx) cx y (inner y my cy) cy
  · rintro _ ⟨x,hx,rfl⟩
    have q : m + affine p (j x) ∈ Ioo a b :=
      hw (show (p,j x) ∈ U' ×ˢ W from ⟨mp,sW ⟨x,hx.1,rfl⟩⟩)
    have E : g (j x) = (1 - ρ (j x)) * H A x + ρ (j x) * (m + affine p (j x)) := by
      change A.level (j x) + ρ (j x) * (m - A.level (j x)) + ρ (j x) * affine p (j x) =
        (1 - ρ (j x)) * A.level (j x) + ρ (j x) * (m + affine p (j x))
      ring
    change g (j x) ∈ Ioo a b
    rw [E]
    by_cases n : H A x ∈ Ioo a b
    · have l := bρ (mem_range_self (f := ρ) (j x))
      exact convex_Ioo a b n q (sub_nonneg.mpr l.2) l.1 (sub_add_cancel _ _)
    · rw [(one _).mp (show j x ∈ K from ⟨x,.inl ⟨hx,n⟩,rfl⟩)]
      simpa using q


variable {D i} {base g : Plane → ℝ}

lemma Stage.critical_bounds (s : D.Stage i base g) (B0 : D.Seed i base)
    (hU : IsOpen U) (hf : IsEmbedding f)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x)
    {x : Core d u} (m : x ∈ D.remaining i g) :
    x ∈ D.freePart i ∧ g (point f x) ∈ Ioo (D.t i) (D.t (i+1)) := by
  have a : x ∈ D.freePart i := by
    by_contra n
    have e := s.exterior _ (D.outside_edits i hf n)
    have z : x ∈ A.critical := (e.fderiv_eq (𝕜 := ℝ)).symm.trans m.2
    exact n (D.critical_free i hU hf reg ⟨m.1,z⟩)
  refine ⟨a,?_⟩
  rw [(s.survivor _ m.2).self_of_nhds]
  exact B0.bounds _ ⟨x,a,rfl⟩

lemma Stage.range_bounds (s : D.Stage i base g) (B0 : D.Seed i base)
    (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d)
    (reg : ∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) :
    MapsTo g (D.edits i) (Ioo (D.t i) (D.t (i+1))) := by
  let j := point (d := d) (u := u) f
  let K := j '' D.block i
  have c : IsCompact K := (D.compact i).image
    ((BandMap.range_open hU hf).continuous.comp continuous_subtype_val)
  have dK : ContinuousOn g K :=
    s.smooth.continuousOn.mono (by rintro _ ⟨x,_,rfl⟩; exact mem_range_self x.val)
  have h : D.t i < D.t (i+1) := by
    have l := (D.bounds (i+1)).1
    push_cast at l
    linarith [(D.bounds i).2]
  have sub : D.edits i ⊆ K := image_mono (fun _ m => m.1)
  have ext (y) (my : y ∈ K) (e : IsExtrOn g K y) :
      g y ∈ Icc (D.t i) (D.t (i+1)) := by
    obtain ⟨x,m,rfl⟩ := my
    by_cases a : x ∈ D.freePart i
    · have n := mem_of_superset ((D.edits_open i hU hf hd).mem_nhds
        (show j x ∈ D.edits i from ⟨x,a,rfl⟩)) sub
      exact Ioo_subset_Icc_self (s.critical_bounds B0 hU hf reg
        (x := x) ⟨m,(e.isLocalExtr n).fderiv_eq_zero⟩).2
    rw [show g (j x) = H A x from (s.exterior _ (D.outside_edits i hf a)).self_of_nhds]
    by_cases l : x ∈ frontier (D.upper i)
    · rw [show H A x = _ from D.boundary i l]; exact ⟨le_rfl,h.le⟩
    by_cases r : x ∈ frontier (D.upper (i+1))
    · rw [show H A x = _ from D.boundary (i+1) r]; exact ⟨h.le,le_rfl⟩
    have dx : d x.val = u := le_antisymm x.property (not_lt.mp fun k => a ⟨m,k,l,r⟩)
    let z := (strip C D.uv).symm x
    have hs : |z.1.val| = u := (C.width x.val).trans dx
    have eq : D.side z.1 z.2 = x := (strip C D.uv).apply_symm_apply x
    have b := (D.side_block hs i z.2).mp (eq.symm ▸ m)
    rw [← eq,D.side_level hs]
    exact b
  intro y my
  have n := mem_of_superset ((D.edits_open i hU hf hd).mem_nhds my) sub
  have z (e : IsExtrOn g K y) : g y ∈ Ioo (D.t i) (D.t (i+1)) := by
    obtain ⟨x,m,rfl⟩ := my
    exact (s.critical_bounds B0 hU hf reg
      (x := x) ⟨m.1,(e.isLocalExtr n).fderiv_eq_zero⟩).2
  obtain ⟨a,ma,la⟩ := c.exists_isMinOn ⟨_,sub my⟩ dK
  obtain ⟨b,mb,lb⟩ := c.exists_isMaxOn ⟨_,sub my⟩ dK
  constructor
  · by_contra! l
    exact (z (.inl (fun _ m => (l.trans (ext a ma (.inl la)).1).trans (la m)))).1.not_ge l
  · by_contra! l
    exact (z (.inr (fun _ m => (lb m).trans ((ext b mb (.inr lb)).2.trans l)))).2.not_ge l

end Cuts

/-- Geometric input for the finite induction. -/
def ArcExistence : Prop :=
  ∀ {U B : Set Plane} {f : U → B} {d : U → ℝ} {u v : ℝ} {C : BandChart U d v}
    (A : BandMap f C u), IsOpen U → IsEmbedding f → Continuous d → 0 < u →
    (∀ x : U, d x = u → matchesAt (ambient Subtype.val) (ambient Subtype.val) f x) →
    Tilt.MorseOn A.level (range (Subtype.val ∘ f)) →
    Tilt.Distinct A.level (range (Subtype.val ∘ f)) →
    ∀ (D : Cuts A) (i : ℤ) (base : Plane → ℝ), D.Seed i base →
    ∀ g, D.Stage i base g → (D.remaining i g).Nonempty →
      ∃ T : Pair.Tube g, T.region ⊆ D.edits i ∧ ∃ x ∈ D.remaining i g, Cuts.point f x ∈ T.region

theorem repair_of_arcs (arcs : ArcExistence) : CompactRepair := by
  intro U B f d u v C A hU hf hd hu reg morse dist D i
  obtain ⟨base,B0⟩ := D.seed i hU hf hd hu reg morse
  have fin := B0.finite hU hf
  have aux (n : ℕ) (g : Plane → ℝ) (s : D.Stage i base g) (b : (D.remaining i g).ncard ≤ n) :
      ∃ G, D.Repair i G := by
    induction n using Nat.strong_induction_on generalizing g with
    | h n ih =>
      by_cases a : (D.remaining i g).Nonempty
      · obtain ⟨T,sub,hit⟩ := arcs A hU hf hd hu reg morse dist D i base B0 g s a
        obtain ⟨G,sG,r⟩ := s.cancel T sub hit
        exact ih _ ((Set.ncard_lt_ncard r (fin.subset s.subset)).trans_le b) G sG le_rfl
      exact ⟨g,s.finish hU hf a⟩
  exact aux _ base B0.start le_rfl

theorem reduce_to_arcs (arcs : ArcExistence) : strip_cancelSpec :=
  reduce_to_compact (repair_of_arcs arcs)

theorem arcs_of_curves (curves : CurveExistence) : ArcExistence := by
  intro U B f d u v C A hU hf hd hu reg morse dist D i base B0 g s ne
  obtain ⟨P,sub,x,m,hit⟩ := curves A hU hf hd hu reg morse dist D i base B0 g s ne
  obtain ⟨R,e⟩ := P.ribbon
  rw [← e] at sub hit
  obtain ⟨T,inside,covers⟩ := R.rectify (D.edits_open i hU hf hd)
    (mapsTo_iff_image_subset.mpr sub) (s.smooth.mono (D.edits_subset i))
  exact ⟨T,inside,x,m,covers hit⟩

theorem reduce_to_curves (curves : CurveExistence) : strip_cancelSpec :=
  reduce_to_arcs (arcs_of_curves curves)

namespace Crossing

lemma side_log {g : ℝ → ℂ} (c : Continuous g) (n : ∀ t, |t| ≤ 1 → g t ≠ 0) :
    ∃ f : ℝ → ℂ, Continuous f ∧ ∀ t, |t| ≤ 1 → Complex.exp (f t) = g t := by
  let s := fun t : ℝ => max (-1) (min t 1)
  have a (t) : |s t| ≤ 1 := abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  let k : C(ℝ,{z : ℂ // z ≠ 0}) := ⟨fun t => ⟨g (s t),n _ (a _)⟩,
    (c.comp (show Continuous s by unfold s; fun_prop)).subtype_mk _⟩
  obtain ⟨L,⟨_,e⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    k 0 (Complex.log (g (s 0))) (Subtype.ext (Complex.exp_log (n _ (a _))))
  refine ⟨L,L.continuous,fun t h => ?_⟩
  have r : Complex.exp (L t) = g (s t) := congrArg Subtype.val (congrFun e t)
  rw [r,show s t = t by simp [s,min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]]

variable {F : Plane → ℂ}

/-- Opposite edges of a square match. A nonzero boundary map therefore
has a single continuous logarithm on the boundary. -/
lemma outer_log (c : Continuous F) (nz : ∀ x, ‖x‖ = 1 → F x ≠ 0)
    (v : ∀ t, F (-1,t) = F (1,t)) (h : ∀ t, F (t,-1) = F (t,1)) :
    ∃ L : Plane → ℂ, Continuous L ∧ ∀ p, ‖p‖ = 1 → Complex.exp (L p) = F p := by
  obtain ⟨a,ca,ea⟩ := side_log (g := fun t => F (t,1))
    (c.comp (continuous_id.prodMk continuous_const))
    (fun t ht => nz _ (by simp [Prod.norm_def,Real.norm_eq_abs,max_eq_right ht]))
  obtain ⟨b,cb,eb⟩ := side_log (g := fun t => F (1,t))
    (c.comp (continuous_const.prodMk continuous_id))
    (fun t ht => nz _ (by simp [Prod.norm_def,Real.norm_eq_abs,max_eq_left ht]))
  have n := nz (1,1) (by simp [Prod.norm_def])
  refine ⟨fun p => a p.1 + b p.2 - a 1,by fun_prop,?_⟩
  rintro ⟨x,y⟩ m
  change max ‖x‖ ‖y‖ = 1 at m
  simp only [Real.norm_eq_abs] at m
  obtain ⟨hx,hy⟩ := max_le_iff.mp m.le
  simp only [Complex.exp_sub,Complex.exp_add,ea x hx,eb y hy,ea 1 (by norm_num)]
  rcases max_choice |x| |y| with k|k
  · have l := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (k.symm.trans m)
    rcases l with rfl|rfl <;> simp [v,mul_div_cancel_left₀ _ n]
  · have l := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (k.symm.trans m)
    rcases l with rfl|rfl <;> simp [h,mul_div_cancel_right₀ _ n]

lemma no_inner_log {r : ℝ} (pos : 0 < r) (L : Circle → ℂ) (c : Continuous L)
    (eq : ∀ z : Circle, Complex.exp (L z) = (r : ℂ) * z.val) : False := by
  have a : Continuous (fun z : Circle => (L z).im) := Complex.continuous_im.comp c
  have b : Continuous (fun z : Circle => (L (-z)).im) := a.comp continuous_neg
  have e : ∃ z : Circle, (L z).im = (L (-z)).im := by
    rcases le_total (L 1).im (L (-1)).im with l|l
    · exact intermediate_value_univ₂ (a := (1 : Circle)) (b := -1) a b l (by simpa using l)
    · exact intermediate_value_univ₂ (a := (-1 : Circle)) (b := 1) a b (by simpa using l) l
  obtain ⟨z,hz⟩ := e
  have re (x : Circle) : Real.exp (L x).re = r := by
    rw [← Complex.norm_exp,eq,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos pos]
  have same := Complex.ext (Real.exp_injective ((re z).trans (re (-z)).symm)) hz
  have t := congrArg Complex.exp same
  rw [eq,eq] at t
  have e := mul_left_cancel₀ (show (r : ℂ) ≠ 0 from by exact_mod_cast pos.ne') t
  have zz : z.val = 0 := by
    change z.val = -z.val at e
    linear_combination e / 2
  have := Circle.norm_coe z
  simp [zz] at this

lemma radial_lift (c : Continuous F)
    (nz : ∀ x, 0 < ‖x‖ → ‖x‖ ≤ 1 → F x ≠ 0)
    (v : ∀ t, F (-1,t) = F (1,t)) (h : ∀ t, F (t,-1) = F (t,1))
    (p : Circle → Plane) (cp : Continuous p)
    (pos : ∀ z, 0 < ‖p z‖) (bound : ∀ z, ‖p z‖ ≤ 1) :
    ∃ L : Circle → ℂ, Continuous L ∧ ∀ z, Complex.exp (L z) = F (p z) := by
  obtain ⟨L,cl,el⟩ := outer_log c (fun x e => nz x (by rw [e]; norm_num) e.le) v h
  let R := fun a : unitInterval × Circle =>
    ((1 - (a.1 : ℝ)) / ‖p a.2‖ + (a.1 : ℝ)) • p a.2
  have cr : Continuous R := by
    unfold R
    have n : ∀ a : unitInterval × Circle, ‖p a.2‖ ≠ 0 := fun a => (pos a.2).ne'
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
      (cp.comp continuous_snd).norm n).add
      (continuous_subtype_val.comp continuous_fst)).smul (cp.comp continuous_snd)
  have normR (a : unitInterval × Circle) :
      ‖R a‖ = (1 - (a.1 : ℝ)) + (a.1 : ℝ) * ‖p a.2‖ := by
    have n := pos a.2
    unfold R
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (add_nonneg (div_nonneg (sub_nonneg.mpr a.1.property.2) n.le) a.1.property.1),
      add_mul,div_mul_cancel₀ _ n.ne']
  have ne (a : unitInterval × Circle) : F (R a) ≠ 0 := by
    have b := a.1.property
    apply nz
    · rw [normR]
      nlinarith [b.1,b.2,pos a.2,
        mul_nonneg (sub_nonneg.mpr b.2) (sub_nonneg.mpr (bound a.2))]
    · rw [normR]
      nlinarith [b.1,bound a.2]
  let H : C(unitInterval × Circle,{z : ℂ // z ≠ 0}) :=
    ⟨fun a => ⟨F (R a),ne a⟩,(c.comp cr).subtype_mk _⟩
  let l : C(Circle,ℂ) := ⟨fun z => L (R (0,z)),cl.comp
    (cr.comp (continuous_const.prodMk continuous_id))⟩
  have h0 (z : Circle) : H (0,z) =
      (⟨Complex.exp (l z),Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (el _ (show ‖R (0,z)‖ = 1 by rw [normR]; simp)).symm
  let M := Complex.isCoveringMap_exp.liftHomotopy H l h0
  refine ⟨fun z => M (1,z),M.continuous.comp (continuous_const.prodMk continuous_id),fun z => ?_⟩
  have eq : Complex.exp (M (1,z)) = F (R (1,z)) :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H l h0) (1,z))
  simpa [R] using eq

lemma no_single (c : Continuous F)
    (nz : ∀ x, 0 < ‖x‖ → ‖x‖ ≤ 1 → F x ≠ 0)
    (v : ∀ t, F (-1,t) = F (1,t)) (h : ∀ t, F (t,-1) = F (t,1))
    (zero : F 0 = 0) (e : OpenPartialHomeomorph Plane ℂ)
    (m : (0 : Plane) ∈ e.source) (eq : ⇑e = F) : False := by
  have e0 : e 0 = 0 := by rw [eq,zero]
  have a : (0 : ℂ) ∈ e.target := e0 ▸ e.map_source m
  have b : e.symm 0 = 0 := by simpa only [e0] using e.left_inv m
  have nb : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.target ∧ ‖e.symm z‖ < 1 :=
    (e.open_target.eventually_mem a).and ((e.continuousAt_symm a).norm.eventually
      (gt_mem_nhds (by simp [b])))
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp nb
  let r := ε/2
  have hr : 0 < r := half_pos he
  let q := fun z : Circle => (r : ℂ) * z.val
  have t (z) : q z ∈ e.target ∧ ‖e.symm (q z)‖ < 1 := by
    apply sub
    rw [Metric.mem_ball,dist_zero_right]
    unfold q
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact half_lt_self he
  have cp : Continuous (e.symm ∘ q) := e.continuousOn_symm.comp_continuous
    (by unfold q; fun_prop) (fun z => (t z).1)
  have id (z : Circle) : F (e.symm (q z)) = q z := by rw [← eq,e.right_inv (t z).1]
  have n (z : Circle) : 0 < ‖e.symm (q z)‖ := by
    apply norm_pos_iff.mpr
    intro l
    have f := id z
    rw [l,zero] at f
    exact (mul_ne_zero (show (r : ℂ) ≠ 0 from by exact_mod_cast hr.ne') z.coe_ne_zero) f.symm
  obtain ⟨G,cg,g⟩ := radial_lift c nz v h _ cp n (fun z => (t z).2.le)
  exact no_inner_log hr G cg (fun z => (g z).trans (id z))

/-- Two closed paths cannot meet just once transversally in the plane. -/
lemma loops (a b : ℝ → Plane) (ca : Continuous a) (cb : Continuous b)
    (ea : a (-1) = a 1) (eb : b (-1) = b 1) (ab : a 0 = b 0)
    (sm : ContDiffAt ℝ 1 (fun p : Plane => a p.1 - b p.2) 0)
    (rank : Function.Injective (fderiv ℝ (fun p : Plane => a p.1 - b p.2) 0)) :
    ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ (x ≠ 0 ∨ y ≠ 0) ∧ a x = b y := by
  by_contra neg
  let D := fun p : Plane => a p.1 - b p.2
  let J : Plane ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Plane,Module.finrank_prod,Complex.finrank_real_complex])
  let F := J ∘ D
  have nz (p : Plane) (hp : 0 < ‖p‖) (m : ‖p‖ ≤ 1) : F p ≠ 0 := by
    intro e
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at m
    have eq := J.injective (show J (D p) = J 0 from e.trans (map_zero J).symm)
    refine neg ⟨p.1,p.2,m.1,m.2,?_,sub_eq_zero.mp eq⟩
    by_contra! z
    exact (norm_pos_iff.mp hp) (Prod.ext z.1 z.2)
  have bij : Function.Bijective (fderiv ℝ D 0) :=
    ⟨rank,(LinearMap.injective_iff_surjective (f := (fderiv ℝ D 0).toLinearMap)).mp rank⟩
  let L := (LinearEquiv.ofBijective (fderiv ℝ D 0).toLinearMap bij).toContinuousLinearEquiv
  have d : HasFDerivAt F ((L.trans J : Plane ≃L[ℝ] ℂ) : Plane →L[ℝ] ℂ) 0 :=
    J.hasFDerivAt.comp 0 (sm.differentiableAt one_ne_zero).hasFDerivAt
  have s : ContDiffAt ℝ 1 F 0 := J.contDiff.contDiffAt.comp 0 sm
  have c : Continuous F := J.continuous.comp ((ca.comp continuous_fst).sub (cb.comp continuous_snd))
  exact no_single c nz (fun t => by simp [F,D,ea]) (fun t => by simp [F,D,eb])
    (by simp [F,D,ab]) (s.toOpenPartialHomeomorph F d one_ne_zero)
    (s.mem_toOpenPartialHomeomorph_source d one_ne_zero) rfl

lemma close_path {a : ℝ → Plane} {r : ℝ} {S : Set Plane}
    (pr : 0 < r) (sr : r < 1) (ca : ContinuousOn a (Icc (-r) r))
    (inS : ∀ t ∈ Icc (-r) r, t ≠ 0 → a t ∈ S)
    (path : JoinedIn S (a r) (a (-r))) :
    ∃ b : ℝ → Plane, Continuous b ∧ b (-1) = b 1 ∧ b =ᶠ[𝓝 0] a ∧
      ∀ t, t ≠ 0 → b t ∈ S := by
  obtain ⟨γ,hγ⟩ := path
  let k := fun t => min r (max (-r) t)
  let f := fun t => γ.extend ((t-r)/(1-r))
  have m (t) : k t ∈ Icc (-r) r :=
    ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  have e : k r = r := min_eq_left (le_max_right _ _)
  refine ⟨fun t => if t ≤ r then a (k t) else f t,?_,?_,?_,?_⟩
  · have c : Continuous (a ∘ k) := ca.comp_continuous (by unfold k; fun_prop) m
    exact c.if_le (γ.continuous_extend.comp (by fun_prop :
      Continuous (fun t : ℝ => (t-r)/(1-r)))) continuous_id continuous_const
      (by intro x h; change x = r at h; subst x; simp [e,f])
  · dsimp only; rw [ite_eq_left (by linarith : (-1:ℝ) ≤ r),ite_eq_right (not_le.mpr sr)]
    unfold f k
    rw [max_eq_left (by linarith : (-1:ℝ) ≤ -r),min_eq_right (by linarith : -r ≤ r),
      div_self (by linarith : (1:ℝ)-r ≠ 0),γ.extend_one]
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr pr) pr] with t ht
    simp [k,ht.2.le,max_eq_right ht.1.le]
  · intro t n
    dsimp only
    split
    next h =>
      refine inS _ (m _) ?_
      unfold k
      rw [min_eq_right (max_le (by linarith) h)]
      rcases max_choice (-r) t with k|k <;> rw [k] <;> first | exact n | linarith
    next =>
      obtain ⟨u,hu⟩ := (show f t ∈ range γ by rw [← γ.extend_range]; exact mem_range_self _)
      exact hu ▸ hγ u

lemma axes {φ : Plane → Plane} {r : ℝ} {g : Plane → ℝ}
    (pr : 0 < r) (sr : r < 1) (d : ContDiffAt ℝ 1 φ 0)
    (rank : Function.Injective (fderiv ℝ φ 0))
    (ca : ContinuousOn (fun t => φ (t,0)) (Icc (-r) r))
    (cb : ContinuousOn (fun t => φ (0,t)) (Icc (-r) r))
    (high : ∀ t ∈ Icc (-r) r, t ≠ 0 → g (φ 0) < g (φ (t,0)))
    (low : ∀ t ∈ Icc (-r) r, t ≠ 0 → g (φ (0,t)) < g (φ 0)) :
    ¬ JoinedIn {x | g (φ 0) < g x} (φ (r,0)) (φ (-r,0)) ∨
    ¬ JoinedIn {x | g x < g (φ 0)} (φ (0,r)) (φ (0,-r)) := by
  by_contra! h
  obtain ⟨a,ac,ae,ag,ap⟩ := close_path pr sr ca high h.1
  obtain ⟨b,bc,be,bg,bp⟩ := close_path pr sr cb low h.2
  let u : Plane → Plane := fun x => (x.1,0)
  let v : Plane → Plane := fun x => (0,x.2)
  let J := (φ ∘ u) - (φ ∘ v)
  have e : (fun x : Plane => a x.1 - b x.2) =ᶠ[𝓝 0] J := by
    filter_upwards [ag.comp_tendsto (continuous_fst.continuousAt (x := (0:Plane))),
      bg.comp_tendsto (continuous_snd.continuousAt (x := (0:Plane)))] with y ha hb
    exact congrArg₂ (· - ·) ha hb
  have su : ContDiffAt ℝ 1 u 0 := contDiffAt_fst.prodMk contDiffAt_const
  have sv : ContDiffAt ℝ 1 v 0 := contDiffAt_const.prodMk contDiffAt_snd
  have dj : ContDiffAt ℝ 1 J 0 := (d.comp (f := u) (0:Plane) su).sub (d.comp (f := v) (0:Plane) sv)
  have du := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:Plane))).prodMk
    (hasFDerivAt_const (0:ℝ) (0:Plane) (𝕜 := ℝ))
  have dv := (hasFDerivAt_const (0:ℝ) (0:Plane) (𝕜 := ℝ)).prodMk
    (hasFDerivAt_snd (p := (0:Plane)))
  have pd := (d.differentiableAt one_ne_zero).hasFDerivAt
  have inj : Function.Injective (fderiv ℝ (fun p : Plane => a p.1 - b p.2) 0) := by
    rw [e.fderiv_eq]
    have de := ((pd.comp (f := u) (0:Plane) du).sub (pd.comp (f := v) (0:Plane) dv)).fderiv
    unfold J u v
    rw [de]
    intro x y q
    change fderiv ℝ φ 0 (x.1,0) - fderiv ℝ φ 0 (0,x.2) =
      fderiv ℝ φ 0 (y.1,0) - fderiv ℝ φ 0 (0,y.2) at q
    rw [← map_sub,← map_sub] at q
    simpa [Prod.ext_iff] using rank q
  have a0 : a 0 = φ 0 := ag.self_of_nhds
  have b0 : b 0 = φ 0 := bg.self_of_nhds
  obtain ⟨x,y,_,_,n,eq⟩ := loops a b ac bc ae be (a0.trans b0.symm)
    (dj.congr_of_eventuallyEq e) inj
  by_cases hx : x = 0
  · subst x
    have l : g (b y) < g (φ 0) := bp y (n.resolve_left (not_not.mpr rfl))
    exact l.ne (congrArg g (eq.symm.trans a0))
  have l : g (φ 0) < g (a x) := ap x hx
  rw [eq] at l
  by_cases hy : y = 0
  · subst y
    exact l.ne (congrArg g b0.symm)
  exact l.not_ge (le_of_lt (bp y hy))

open Quadratic Specs.D04.C05.Morse

def planar : Plane ≃L[ℝ] Coord :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm

lemma form (x y : ℝ) : standardQuadratic 1 (planar (x,y)) = x^2 - y^2 := by
  have a : planar (x,y) 0 = x := rfl
  have b : planar (x,y) 1 = y := rfl
  simp [standardQuadratic,Fin.sum_univ_two,a,b]

/-- At least one pair of opposite half-axes of a saddle is separated
even in the full planar strict sublevel or superlevel. -/
lemma saddle {g : Plane → ℝ} (e : OpenPartialHomeomorph Coord Plane)
    (m : (0:Coord) ∈ e.source) (de : ContDiffOn ℝ ∞ e e.source)
    (di : ContDiffOn ℝ ∞ e.symm e.target)
    (eq : ∀ x ∈ e.source, g (e x) = g (e 0) + standardQuadratic 1 x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      ¬ JoinedIn {x | g (e 0) < g x} (e (planar (r,0))) (e (planar (-r,0))) ∨
      ¬ JoinedIn {x | g x < g (e 0)} (e (planar (0,r))) (e (planar (0,-r))) := by
  let φ := e ∘ planar
  have h0 : φ 0 = e 0 := by simp [φ]
  have cd := de.contDiffAt (e.open_source.mem_nhds m)
  have ds := di.contDiffAt (e.open_target.mem_nhds (e.map_source m))
  have inv := (((ds.differentiableAt (by simp)).hasFDerivAt.comp 0
    (cd.differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (e.eventually_left_inverse m)))
  have j : Function.Injective (fderiv ℝ e 0) := by
    intro x y h
    have t := congrArg (fderiv ℝ e.symm (e 0)) h
    change (fderiv ℝ e.symm (e 0)).comp (fderiv ℝ e 0) x =
      (fderiv ℝ e.symm (e 0)).comp (fderiv ℝ e 0) y at t
    rw [inv] at t
    exact t
  have pp : planar 0 ∈ e.source := by simpa using m
  have dd := de.contDiffAt (e.open_source.mem_nhds pp)
  have d : ContDiffAt ℝ 1 φ 0 :=
    (dd.comp (f := (⇑planar : Plane → Coord)) 0 planar.contDiff.contDiffAt).of_le (by simp)
  have k : Function.Injective (fderiv ℝ φ 0) := by
    unfold φ
    rw [((dd.differentiableAt (by simp)).hasFDerivAt.comp 0 planar.hasFDerivAt).fderiv,map_zero]
    exact j.comp planar.injective
  have a : ∀ᶠ t : ℝ in 𝓝 0, planar (t,0) ∈ e.source ∧ planar (0,t) ∈ e.source := by
    have c : Continuous (fun t : ℝ => planar (t,0)) := by fun_prop
    have b : Continuous (fun t : ℝ => planar (0,t)) := by fun_prop
    exact (c.continuousAt.eventually (e.open_source.eventually_mem pp)).and
      (b.continuousAt.eventually (e.open_source.eventually_mem pp))
  obtain ⟨δ,pδ,u⟩ := Metric.mem_nhds_iff.mp a
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds pδ),
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with r hr dr sr
  have sub (t : ℝ) (ht : t ∈ Icc (-r) r) :=
    u (show t ∈ Metric.ball (0:ℝ) δ by rw [Metric.mem_ball,Real.dist_eq,sub_zero]
                                       exact (abs_le.mpr ht).trans_lt dr)
  refine axes (φ := φ) (g := g) hr sr d k
    (de.continuousOn.comp (by fun_prop : ContinuousOn (fun t : ℝ => planar (t,0)) _)
      (fun t ht => (sub t ht).1))
    (de.continuousOn.comp (by fun_prop : ContinuousOn (fun t : ℝ => planar (0,t)) _)
      (fun t ht => (sub t ht).2)) ?_ ?_ |>.imp ?_ ?_
  all_goals try (rw [h0]; exact id)
  · intro t ht n
    rw [h0,show φ (t,0) = e (planar (t,0)) from rfl,eq _ (sub t ht).1,form]
    nlinarith [sq_pos_of_ne_zero n]
  · intro t ht n
    rw [h0,show φ (0,t) = e (planar (0,t)) from rfl,eq _ (sub t ht).2,form]
    nlinarith [sq_pos_of_ne_zero n]

end Crossing

section
variable {W K V : Set Plane} {x y : Plane}

lemma closure_path (o : IsOpen W) (m : y ∈ W)
    (h : y ∈ closure (pathComponentIn W x)) : JoinedIn W x y := by
  obtain ⟨z,a,b⟩ := mem_closure_iff.mp h _ (o.pathComponentIn y) (JoinedIn.refl m)
  exact (show JoinedIn W x z from b).trans (show JoinedIn W y z from a).symm

lemma join_piece (o : IsOpen W) (c : IsPreconnected K) (sub : K ⊆ W)
    (a : x ∈ K) (b : y ∈ K) : JoinedIn W x y :=
  c.subset_of_closure_inter_subset (o.pathComponentIn x)
    ⟨x,a,JoinedIn.refl (sub a)⟩ (fun _ m => closure_path o (sub m.2) m.1) b

/-- A branch which cannot reach the boundary has an interior minimum in its component. -/
lemma trapped_minimum {g : Plane → ℝ} {t : ℝ}
    (k : IsCompact K) (c : ContinuousOn g K) (o : IsOpen V) (s : V ⊆ K)
    (w : IsOpen W) (eq : ∀ z ∈ K, z ∈ W ↔ g z < t)
    (a : x ∈ K) (b : x ∈ W)
    (trap : ∀ z ∈ K, JoinedIn W x z → z ∈ V) :
    ∃ z ∈ V, JoinedIn W x z ∧ g z ≤ g x ∧ IsLocalMin g z := by
  let P := pathComponentIn W x
  have m : x ∈ K ∩ closure P := ⟨a,subset_closure (JoinedIn.refl b)⟩
  obtain ⟨z,h,l⟩ := (k.inter_right (isClosed_closure (s := P))).exists_isMinOn
    ⟨x,m⟩ (c.mono inter_subset_left)
  have j := closure_path w ((eq z h.1).mpr ((l m).trans_lt ((eq x a).mp b))) h.2
  have v := trap z h.1 j
  refine ⟨z,v,j,l m,?_⟩
  exact l.isLocalMin (inter_mem (mem_of_superset (o.mem_nhds v) s)
    (mem_of_superset ((w.pathComponentIn x).mem_nhds j) subset_closure))

end

namespace Cuts

lemma boundary_join {D : Cuts A} {i j : ℤ} {J : Set ℝ} {W : Set Plane}
    (hf : IsEmbedding f) (pos : 0 < u) (o : IsOpen W)
    (endpt : j = i ∨ j = i+1) (ord : OrdConnected J) (low : D.t j ∈ J)
    (unique : ∀ k, k = i ∨ k = i+1 → D.t k ∈ J → k = j)
    (ext : ∀ x ∉ D.freePart i, point f x ∈ W ↔ H A x ∈ J)
    {x y : Core d u} (mx : x ∈ D.block i) (my : y ∈ D.block i)
    (nx : x ∉ D.freePart i) (ny : y ∉ D.freePart i)
    (wx : point f x ∈ W) (wy : point f y ∈ W) :
    JoinedIn W (point f x) (point f y) := by
  let p := point (d := d) (u := u) f
  have cp : Continuous p := continuous_subtype_val.comp (hf.continuous.comp continuous_subtype_val)
  have reach (z : Core d u) (m : z ∈ D.block i) (n : z ∉ D.freePart i)
      (w : p z ∈ W) : ∃ a ∈ frontier (D.upper j), JoinedIn W (p z) (p a) := by
    have h := (ext z n).mp w
    have cut (k) (b : k = i ∨ k = i+1) (e : z ∈ frontier (D.upper k)) :
        ∃ a ∈ frontier (D.upper j), JoinedIn W (p z) (p a) := by
      rw [D.boundary k e] at h
      exact ⟨z,unique k b h ▸ e,JoinedIn.refl w⟩
    by_cases l : z ∈ frontier (D.upper i)
    · exact cut i (.inl rfl) l
    by_cases r : z ∈ frontier (D.upper (i+1))
    · exact cut _ (.inr rfl) r
    have dx : d z.val = u := le_antisymm z.property (not_lt.mp fun k => n ⟨m,k,l,r⟩)
    let q := (strip C D.uv).symm z
    have hs : |q.1.val| = u := (C.width z.val).trans dx
    have e : D.side q.1 q.2 = z := (strip C D.uv).apply_symm_apply z
    rw [← e,D.side_level hs] at h
    refine ⟨_,(D.side_cut hs j _).mpr rfl,?_⟩
    have ct := cp.comp (D.side_cont q.1)
    refine join_piece o ((isPreconnected_uIcc (a := q.2) (b := D.t j)).image
      (p ∘ D.side q.1) ct.continuousOn) ?_ ⟨q.2,left_mem_uIcc,congrArg p e⟩
      ⟨D.t j,right_mem_uIcc,rfl⟩
    rintro _ ⟨t,mt,rfl⟩
    have dside : d (D.side q.1 t).val = u := by
      rw [← C.width]
      exact (congrArg (fun a : Icc (-u) u × ℝ => |a.1.val|)
        ((strip C D.uv).symm_apply_apply (q.1,t))).trans hs
    apply (ext _ (fun a => a.2.1.ne dside)).mpr
    rw [D.side_level hs]
    exact ord.uIcc_subset h low mt
  obtain ⟨a,ma,ja⟩ := reach x mx nx wx
  obtain ⟨b,mb,jb⟩ := reach y my ny wy
  refine ja.trans ((join_piece o ((D.connected_pieces pos j).1.image p cp.continuousOn)
    ?_ (mem_image_of_mem _ ma) (mem_image_of_mem _ mb)).trans jb.symm)
  rintro _ ⟨z,mz,rfl⟩
  have nj : z ∉ D.freePart i := by
    intro h
    rcases endpt with rfl|rfl
    · exact h.2.2.1 mz
    · exact h.2.2.2 mz
  apply (ext _ nj).mpr
  rwa [D.boundary j mz]

/-- For either sign of the height, one separated branch is confined away from
the boundary. It contains a local minimum of the signed height. -/
lemma Stage.branch {D : Cuts A} {i j : ℤ} {base g : Plane → ℝ} (s : D.Stage i base g)
    (hU : IsOpen U) (hf : IsEmbedding f) (hd : Continuous d) (pos : 0 < u)
    (φ : ℝ → ℝ) (cφ : Continuous φ) (t : ℝ)
    (ord : OrdConnected {r | φ r < t})
    (endpt : j = i ∨ j = i+1) (low : φ (D.t j) < t)
    (unique : ∀ k, k = i ∨ k = i+1 → φ (D.t k) < t → k = j)
    {x y : Plane} (mx : x ∈ D.edits i) (my : y ∈ D.edits i)
    (lx : φ (g x) < t) (ly : φ (g y) < t)
    (sep : ¬ JoinedIn {z | φ (g z) < t} x y) :
    ∃ a, (a = x ∨ a = y) ∧
      (∀ z ∈ point f '' D.block i, JoinedIn (range (Subtype.val ∘ f) ∩ {z | φ (g z) < t}) a z → z ∈ D.edits i) ∧
      ∃ z ∈ D.edits i, JoinedIn {z | φ (g z) < t} a z ∧
        φ (g z) ≤ φ (g a) ∧ IsLocalMin (φ ∘ g) z := by
  let K := point f '' D.block i
  let W := range (Subtype.val ∘ f) ∩ {z | φ (g z) < t}
  have c := cφ.comp_continuousOn s.smooth.continuousOn
  have o : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨m,h⟩
    have n := (BandMap.range_open hU hf).isOpen_range.mem_nhds m
    exact inter_mem n ((c.continuousAt n) (gt_mem_nhds h))
  have wk : K ⊆ range (Subtype.val ∘ f) := by
    rintro _ ⟨a,_,rfl⟩
    exact mem_range_self a.val
  have sub : D.edits i ⊆ K := image_mono fun _ h => h.1
  have ext (z) (n : z ∉ D.freePart i) : point f z ∈ W ↔ φ (H A z) < t := by
    have e : g (point f z) = H A z := (s.exterior _ (D.outside_edits i hf n)).self_of_nhds
    change (_ ∧ φ (g (point f z)) < t) ↔ _
    rw [e,and_iff_right (show point f z ∈ range (Subtype.val ∘ f) from mem_range_self z.val)]
  let trap := fun a => ∀ z ∈ K, JoinedIn W a z → z ∈ D.edits i
  have alt : trap x ∨ trap y := by
    by_contra! h
    unfold trap at h
    push Not at h
    obtain ⟨⟨_,⟨a,ma,rfl⟩,ja,na⟩,_,⟨b,mb,rfl⟩,jb,nb⟩ := h
    have jn := boundary_join hf pos o endpt ord low unique ext ma mb
      (fun q => na ⟨a,q,rfl⟩) (fun q => nb ⟨b,q,rfl⟩) ja.target_mem jb.target_mem
    exact sep ((ja.trans (jn.trans jb.symm)).mono inter_subset_right)
  obtain ⟨a,e,m,l,b⟩ : ∃ a, (a = x ∨ a = y) ∧ a ∈ D.edits i ∧ φ (g a) < t ∧ trap a :=
    alt.elim (fun h => ⟨x,.inl rfl,mx,lx,h⟩) (fun h => ⟨y,.inr rfl,my,ly,h⟩)
  have ck : IsCompact K := (D.compact i).image
    ((BandMap.range_open hU hf).continuous.comp continuous_subtype_val)
  obtain ⟨z,mz,jz,le,minz⟩ := trapped_minimum (t := t) ck (c.mono wk)
    (D.edits_open i hU hf hd) sub o (fun _ h => and_iff_right (wk h))
    (sub m) ⟨wk (sub m),l⟩ b
  exact ⟨a,e,b,z,mz,jz.mono inter_subset_right,le,minz⟩
end Cuts

namespace Pass
variable {g : Plane → ℝ} {U V K : Set Plane} {p : Plane}

def below (U : Set Plane) (g : Plane → ℝ) (t : ℝ) := U ∩ {x | g x < t}

lemma op (o : IsOpen U) (c : ContinuousOn g U) (t : ℝ) : IsOpen (below U g t) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨m,h⟩
  have n := o.mem_nhds m
  exact inter_mem n ((c.continuousAt n) (gt_mem_nhds h))

/-- A compact barrier above level t confines the component even at a slightly higher level. -/
lemma barrier (c : ContinuousOn g U) {t : ℝ} (v : IsOpen V) (k : IsCompact (closure V))
    (s : closure V ⊆ U) (m : p ∈ V) (l : g p ≤ t)
    (b : ∀ x ∈ frontier V, t < g x) :
    ∃ r > t, pathComponentIn (below U g r) p ⊆ V := by
  have h : ∃ r > t, ∀ x ∈ frontier V, r ≤ g x := by
    by_cases a : (frontier V).Nonempty
    · have f := k.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := V))
      obtain ⟨x,mx,lx⟩ := f.exists_isMinOn a (c.mono (frontier_subset_closure.trans s))
      exact ⟨_,b x mx,fun _ h => lx h⟩
    exact ⟨t+1,by linarith,fun x hx => (a ⟨x,hx⟩).elim⟩
  obtain ⟨r,rt,hr⟩ := h
  have a : p ∈ below U g r := ⟨s (subset_closure m),l.trans_lt rt⟩
  refine ⟨r,rt,(isPathConnected_pathComponentIn a).isConnected.isPreconnected.subset_of_closure_inter_subset
    v ⟨p,mem_pathComponentIn_self a,m⟩ ?_⟩
  rintro x ⟨mx,hx⟩
  by_contra n
  exact (hr x ⟨mx,fun h => n (interior_subset h)⟩).not_gt (pathComponentIn_subset hx).2

def Lower (U : Set Plane) (g : Plane → ℝ) (x : Plane) : Prop :=
  ∀ p, x ∈ closure (pathComponentIn (below U g (g x)) p) →
    ∀ᶠ y in 𝓝 x, g y ≤ g x → y ∈ closure (pathComponentIn (below U g (g x)) p)

lemma strict_start (c : ContinuousOn g U) (v : IsOpen V) (k : IsCompact K) (s : V ⊆ K) (u : K ⊆ U)
    (m : p ∈ V) (l : ∀ᶠ y in 𝓝 p, y ≠ p → g p < g y) :
    ∃ r > g p, pathComponentIn (below U g r) p ⊆ V := by
  obtain ⟨W,o,mw,h⟩ := (isCompact_singleton (x := p)).exists_isOpen_closure_subset
    (show {y | y ∈ V ∧ (y ≠ p → g p < g y)} ∈ 𝓝ˢ ({p} : Set Plane) by
      rw [nhdsSet_singleton]; exact (v.eventually_mem m).and l)
  have mp := mw (mem_singleton p)
  obtain ⟨r,lt,sub⟩ := barrier c o (k.of_isClosed_subset isClosed_closure (fun _ z => s (h z).1)) (fun _ z => u (s (h z).1)) mp le_rfl
    (fun x hx => (h hx.1).2 (by rintro rfl; exact hx.2 (o.interior_eq.symm ▸ mp)))
  exact ⟨r,lt,sub.trans (fun _ z => (h (subset_closure z)).1)⟩

lemma escape (o : IsOpen U) (c : ContinuousOn g U) (v : IsOpen V) (k : IsCompact K)
    (conn : IsPreconnected K) (s : V ⊆ K) (u : K ⊆ U) (exit : ¬ K ⊆ V)
    (m : p ∈ V) (l : ∀ᶠ y in 𝓝 p, y ≠ p → g p < g y)
    (locality : ∀ x ∈ K, Lower U g x) :
    ∃ (t : ℝ) (P : Set Plane), g p < t ∧ P ⊆ V ∧ closure P ⊆ K ∧
      (∀ x ∈ closure P, g x ≤ t) ∧
      (∀ x ∈ closure P, g x < t → x ∈ P) ∧
      (∀ x ∈ closure P, ∀ᶠ y in 𝓝 x, g y ≤ t → y ∈ closure P) ∧
      ¬ closure P ⊆ V := by
  let S := {r : ℝ | pathComponentIn (below U g r) p ⊆ V}
  obtain ⟨r,hr,sr⟩ := strict_start c v k s u m l
  have ne : S.Nonempty := ⟨r,sr⟩
  obtain ⟨b,_,hb⟩ := k.exists_isMaxOn ⟨p,s m⟩ (c.mono u)
  have bd : BddAbove S := by
    refine ⟨g b,fun t ht => le_of_not_gt fun lt => exit fun x hx => ht ?_⟩
    exact join_piece (op o c t) conn (fun z hz => ⟨u hz,(hb hz).trans_lt lt⟩) (s m) hx
  let t := sSup S
  let P := pathComponentIn (below U g t) p
  have lt : g p < t := hr.trans_le (le_csSup bd sr)
  have sub : P ⊆ V := by
    rintro x ⟨γ,hγ⟩
    have cc : Continuous (g ∘ γ) :=
      c.comp_continuous γ.continuous (fun z => (hγ z).1)
    obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cc.continuousOn
    obtain ⟨w,sw,lw⟩ := exists_lt_of_lt_csSup ne (show g (γ a) < t from (hγ a).2)
    exact sw ⟨γ,fun z => ⟨(hγ z).1,(ha (mem_univ z)).trans_lt lw⟩⟩
  have cl := closure_minimal (sub.trans s) k.isClosed
  have le (x) (h : x ∈ closure P) : g x ≤ t :=
    ContinuousWithinAt.closure_le h ((c x (u (cl h))).mono (sub.trans (s.trans u)))
      continuousWithinAt_const (fun _ a => (pathComponentIn_subset a).2.le)
  have mem (x) (h : x ∈ closure P) (a : g x < t) : x ∈ P :=
    closure_path (op o c t) ⟨u (cl h),a⟩ h
  have loc (x) (h : x ∈ closure P) : ∀ᶠ y in 𝓝 x, g y ≤ t → y ∈ closure P := by
    rcases (le x h).eq_or_lt with e|a
    · have L := locality x (cl h)
      unfold P at h ⊢
      rw [← e] at h ⊢
      exact L p h
    filter_upwards [((op o c t).pathComponentIn p).eventually_mem (mem x h a)] with y hy
    exact fun _ => subset_closure hy
  refine ⟨t,P,lt,sub,cl,le,mem,loc,?_⟩
  intro inc
  have n : {y | y ∈ V ∧ (g y ≤ t → y ∈ closure P)} ∈ 𝓝ˢ (closure P) :=
    mem_nhdsSet_iff_forall.mpr fun x hx => (v.eventually_mem (inc hx)).and (loc x hx)
  obtain ⟨W,ow,mw,cw⟩ := (k.of_isClosed_subset isClosed_closure cl).exists_isOpen_closure_subset n
  have sw : closure W ⊆ V := fun _ h => (cw h).1
  have kw := k.of_isClosed_subset isClosed_closure (sw.trans s)
  have mp : p ∈ P := mem_pathComponentIn_self ⟨u (s m),lt⟩
  obtain ⟨a,la,sa⟩ := barrier c ow kw (sw.trans (s.trans u)) (mw (subset_closure mp)) lt.le
    (fun x hx => lt_of_not_ge fun e => hx.2 (ow.interior_eq.symm ▸ mw ((cw hx.1).2 e)))
  exact la.not_ge (le_csSup bd (show a ∈ S from sa.trans (subset_closure.trans sw)))
end Pass
end Cancellation
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
